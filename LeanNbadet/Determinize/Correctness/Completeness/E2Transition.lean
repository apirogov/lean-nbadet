/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E2

/-!
# completeness E2 — the transition spec and next-component connections

A named spec for the identity transition's merge (the `σ.choose` argument of
`msComponentTransition`/`transSliceM`), plus the rfl-connections between the
next component and the transition output.

## Contents
- `msComponentTransition_arity_eq`, `nextComp_sets_mem`, `nextComp_rank_eq`,
  `target_pos_eq_grp_count`, `rankIdx_succ_eq_grp_kSlot`.
- `right_core` and `right_no_entry` (det:1841–1913).
- `merged_rank_below_count_le`, `bad_step`.
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## The transition spec and the next-component connections

A named spec for the identity transition's merge (the `σ.choose` argument of
`msComponentTransition`/`transSliceM`), plus the two rfl-connections between
a component's projections and the transition slice.  This avoids the
internal-argument plumbing entirely. -/

/-- The merge spec of the identity transition at `(c, x)`. -/
noncomputable def pipeSpec [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  (identityMergeStrategy Q).choose (prune (step nba c x)).slice
    (prune (step nba c x)).domRank (prune (step nba c x)).green
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)


/-- The arity of the next component is the merged slice's length. -/
lemma msComponentTransition_arity_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity
      = (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)).length := by
  unfold msComponentTransition preSliceToComponentNormalize preSliceToComponent
  change (normalize (mergeSlice (prune (step nba c x)).slice _)).length
    = (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)).length
  rw [normalize_length, mergeSlice_length, mergeSlice_length]
  rfl

/-- **A merged group's state lies in the next component's set** — the
    membership half of the component connection. -/
lemma nextComp_sets_mem [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (j : Fin ((pipeSpec nba c x hpos).grpMax + 1))
    (hj : (j : ℕ) < (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity)
    {q : Q}
    (hq : q ∈ (mergedEntry (prune (step nba c x)).slice (pipeSpec nba c x hpos) j).s) :
    q ∈ (msComponentTransition nba c x (identityMergeStrategy Q) hpos).sets ⟨j, hj⟩ := by
  have hj' : (j : ℕ)
      < (normalize (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos))).length := by
    rw [normalize_length, ← msComponentTransition_arity_eq nba c x hpos]
    exact hj
  have h1 : q ∈ ((normalize (mergeSlice (prune (step nba c x)).slice
      (pipeSpec nba c x hpos))).get ⟨(j : ℕ), hj'⟩).s := by
    simp only [normalize]
    rw [List.get_eq_getElem, List.getElem_mapIdx, mergeSlice_getElem]
    exact hq
  exact h1

/-- **The next component's rank is the merged rank** — the rank half of the
    component connection. -/
lemma nextComp_rank_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (j : Fin ((pipeSpec nba c x hpos).grpMax + 1))
    (hj : (j : ℕ) < (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity) :
    (((msComponentTransition nba c x (identityMergeStrategy Q) hpos).rank ⟨j, hj⟩ : Fin _) : ℕ)
      = ((normalize (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos))).get
          ⟨(j : ℕ), by
            rw [normalize_length, ← msComponentTransition_arity_eq nba c x hpos]
            exact hj⟩).r := rfl

/-- **A successor's target position is the merged group of its step-position's
    survivor** (the identity transition): any step pre-entry position carrying
    `q` determines the level-`(t+1)` position of `q`. -/
lemma target_pos_eq_grp_count [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t : ℕ}
    {pE : ℕ} (hpE : pE < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
    {q : Q} (hqE : q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[pE]'hpE).s)
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    ∃ (u : ℕ) (hu : u < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      u = (((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).take pE).filter
            (fun e : PreEntry Q => e.s.Nonempty)).length
      ∧ (j' : ℕ) = ((pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t)
            (htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t)))).grp ⟨u, hu⟩ : ℕ) := by
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  obtain ⟨u, hu, huset, hucount⟩ :=
    prune_slice_getElem_of_nonempty (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      pE hpE ⟨q, hqE⟩
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hqmem : q ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨u, hu⟩).s := by
    rw [List.get_eq_getElem, huset]
    exact hqE
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  have hgE_lt : (sp.grp ⟨u, hu⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
  have hq_comp : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_mem nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hgE_lt hq_merged
  have hj'_eq : j' = (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ :
      Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeq nba hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  exact ⟨u, hu, hucount, by rw [hj'_eq]⟩

/-- **The next level's rank-`k` position is the k-slot's merged group**: the
    dense normalized rank of the k-group is `k` (the frozen count), and ranks
    are injective. -/
lemma rankIdx_succ_eq_grp_kSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t) :
    ((rankIdx nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) : ℕ)
      = ((pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t)
            (htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t)))).grp
          (kSlot nba hne htotal w (le_trans R.hi₀ ht) (R.hlt t ht) (R.hk_nred t ht)) : ℕ) := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  set kS : Fin ((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).length :=
    kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) with hkS
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get kS).r = k
      :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r = v :=
    fun v hv => frozen_all_below nba hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le kS hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
  have hgK_lt : (sp.grp kS)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax kS)
  have hcomp_rankM : (((msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
      (identityMergeStrategy Q) hposN).rank
      ⟨sp.grp kS, hgK_lt⟩ : Fin _) : ℕ) = k := by
    refine (nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩ hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp kS) (by
          rw [mergeSlice_length]
          exact Nat.lt_succ_of_le (sp.grp_le_grpMax kS))]
    rw [mergeSlice_getElem (j := ⟨sp.grp kS, mergeSlotOf_lt_grpMax sp kS⟩) (hj := _)]
    rw [hgk_rank]
    exact hcount_eq
  have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
      (⟨sp.grp kS, hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ) = k :=
    hcomp_rankM
  have hri_eq : (rankIdx nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _)
      = (⟨sp.grp kS, hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    (((pipeSeq nba hne htotal w (t + 1)).comp).rank_injective
      (Fin.ext ((rankIdx_spec nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega))).trans hcomp_rank.symm)))
  exact congrArg Fin.val hri_eq

/-- **The core of the right-side no-entry:** a state in a pre-entry strictly
    right of the rank-`k` child, surviving strictly right of the k-slot,
    reaches a next-level position strictly right of the rank-`k` set.  The
    argument: its group is strictly right of the k-group (C2 / C1), the
    k-group is the rank-`k` set at the next level, and target sets are
    disjoint. -/
lemma right_core [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {pE : ℕ} (hpE : pE < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
    {q : Q} (hqE : q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[pE]'hpE).s)
    (hlt_count : (kSlot nba hne htotal w (le_trans R.hi₀ ht) (R.hlt t ht)
        (R.hk_nred t ht) : Fin _)
      < (((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).take pE).filter
          (fun e : PreEntry Q => e.s.Nonempty)).length)
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    (rankIdx nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) < j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  -- the surviving member at the take-count of `pE`
  obtain ⟨u, hu, huset, hucount⟩ :=
    prune_slice_getElem_of_nonempty (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      pE hpE ⟨q, hqE⟩
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hklt_u : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _) < u :=
    hucount ▸ hlt_count
  -- the transition spec
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hgrp := MergeSpec.grp_lt_of_right sp hk_le
    (p := ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) hslot
    ⟨u, hu⟩ hklt_u
  -- q lies in the merged group of `u`
  have hqmem : q ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨u, hu⟩).s := by
    rw [List.get_eq_getElem, huset]
    exact hqE
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  -- the next component's connections (via `pipeSeq_comp_succ`, defeq)
  have hgE_lt : (sp.grp ⟨u, hu⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
  have hq_compM : q ∈ (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
      (identityMergeStrategy Q) hposN).sets ⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ :=
    nextComp_sets_mem nba _ (w t) hposN ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩
      hgE_lt hq_merged
  have hq_comp : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    hq_compM
  have hj'_eq : j' = ⟨sp.grp ⟨u, hu⟩, hgE_lt⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeq nba hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  -- the rank-`k` position at the next level is the k-group
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r
        = v :=
    fun v hv => frozen_all_below nba hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
            hkSl_lt⟩⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le _ hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
  have hgK_lt : (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax _)
  have hcomp_rankM : (((msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
      (identityMergeStrategy Q) hposN).rank
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin _) : ℕ) = k := by
    refine (nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
            hkSl_lt⟩⟩ hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) (by
          rw [mergeSlice_length]
          exact Nat.lt_succ_of_le (sp.grp_le_grpMax _))]
    rw [mergeSlice_getElem
      (j := ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
            hkSl_lt⟩⟩) (hj := _)]
    rw [hgk_rank]
    exact hcount_eq
  have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
      (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ) = k :=
    hcomp_rankM
  have hri_eq : (rankIdx nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _)
      = (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
          hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    (((pipeSeq nba hne htotal w (t + 1)).comp).rank_injective
      (Fin.ext ((rankIdx_spec nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega))).trans hcomp_rank.symm)))
  rw [hri_eq, hj'_eq]
  exact Fin.lt_def.mpr (by simpa only [Fin.val_mk] using hgrp)

/-- **Right side no-entry** (thesis det:1895–1898): a state reached from a
    node strictly right of the rank-`k` set lands strictly right of the
    rank-`k` set at the next level. -/
theorem right_no_entry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : (rankIdx nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht) : Fin _) < j)
    {q : Q} (hq : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t))
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    (rankIdx nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) : Fin _) < j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  -- the rank-k child position
  have hp_k : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hrank_k : ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[
      2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1]'hp_k).r = k := by
    rw [step_entry_rightChild nba _ (w t) _ hp_k]
    exact rankIdx_spec nba hne htotal w k t hi1 (R.hlt t ht)
  have huniq : ∀ (a b : ℕ)
      (ha : a < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
      (hb : b < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).r
        = ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).map (·.r)).Pairwise (· ≠ ·)
        from step_ranks_nodup_gen nba _ (w t))
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt (by
          rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt (by
          rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hq' : q ∈ leftChild nba ((pipeSeq nba hne htotal w t).comp) j (w t)
      ∨ q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
    have hqq := hq
    rw [reducedSucc_eq_leftChild_union_rightChild] at hqq
    exact hqq
  have hgtL : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < 2 * (j : ℕ) := by
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    have := j.isLt
    have := hj
    omega
  have hgtR : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < 2 * (j : ℕ) + 1 := by
    have := j.isLt
    have := hj
    omega
  -- the child entry's pre-position and its state
  have hchild : (∃ (hpE : 2 * (j : ℕ)
        < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ)]'hpE).s)
    ∨ (∃ (hpE : 2 * (j : ℕ) + 1
        < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ) + 1]'hpE).s) := by
    rcases hq' with hL | hR
    · have hpE : 2 * (j : ℕ)
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
        rw [step_length]; have := j.isLt; omega
      refine Or.inl ⟨hpE, ?_⟩
      rw [step_entry_leftChild nba _ (w t) j hpE]; exact hL
    · have hpE : 2 * (j : ℕ) + 1
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
        rw [step_length]; have := j.isLt; omega
      refine Or.inr ⟨hpE, ?_⟩
      rw [step_entry_rightChild nba _ (w t) j hpE]; exact hR
  rcases hchild with ⟨hpE, hqE⟩ | ⟨hpE, hqE⟩
  · exact right_core nba hne htotal w R ht hpE hqE
      (kSlot_lt_count_of_right (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
        (step_pairwise_disjoint nba _ (w t))
        (2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
        huniq (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
        hpE hgtL)
      j' hqj'
  · exact right_core nba hne htotal w R ht hpE hqE
      (kSlot_lt_count_of_right (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
        (step_pairwise_disjoint nba _ (w t))
        (2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
        huniq (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
        hpE hgtR)
      j' hqj'

/-- The number of merged ranks below `d` is at most `d` (distinct values in
    `{0, …, d-1}`). -/
lemma merged_rank_below_count_le {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {d : ℕ}
    (h_dist : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    ((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).length ≤ d := by
  have hnod := mergeSlice_ranks_nodup σ h_dist
  have hnodf : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < d)) (l := _)))
  have hcard : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map
      (·.r)).toFinset.card ≤ d := by
    have hsub : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map
        (·.r)).toFinset ⊆ Finset.range d := by
      intro x hx
      rw [Finset.mem_range]
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [List.mem_filter] at he
      exact decide_eq_true_iff.mp he.2
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_range] at h1
  rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
  exact hcard

/-- **The lineage step** (thesis det:1878–1885): a set with dense rank below
    `k` always has a non-accepting reduced successor whose lineage keeps a
    dense rank below `k` — the rank can never go red or green, so the set
    lies on a bad path. -/
lemma bad_step [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : ((pipeSeq nba hne htotal w t).comp.rank j : ℕ) < k) :
    ∃ j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity,
      ((pipeSeq nba hne htotal w (t + 1)).comp.rank j' : ℕ) < k
      ∧ dagEdge nba hne htotal w t j j'
      ∧ ¬ dagMarked nba hne htotal w t j j' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  -- the right child's surviving entry, with its exact rank
  obtain ⟨idx, hidx, hset, hrank⟩ :=
    rc_survives_position_exact nba ((pipeSeq nba hne htotal w t).comp) (w t) k j hdom hj
  -- a non-accepting successor
  have hne_rc : (rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t)).Nonempty := by
    have hmem_rc : (⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
        (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q)
        ∈ step nba ((pipeSeq nba hne htotal w t).comp) (w t) :=
      rightChild_rank_is_original nba _ j (w t)
    exact nonempty_of_rank_lt_domRank _ _
      hmem_rc (by simpa only [Fin.val_eq_val] using lt_of_lt_of_le hj hdom)
  obtain ⟨q, hqR⟩ := hne_rc
  have hqΔ : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := hqR.1
  have hqF : q ∉ nba.accept := hqR.2
  -- the target position: the merged group of `idx`, normalized
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank := hdom
  have hidx_m : idx < ((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).length :=
    hidx
  have hqmem : q ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨idx, hidx⟩).s := by
    rw [hset]
    exact ⟨hqR.1, hqR.2⟩
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩).s :=
    mem_mergedEntry_of_mem sp hqmem
  have hgrp_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩).r
      = (((pipeSeq nba hne htotal w t).comp).rank j : ℕ) :=
    mergedEntry_rank_eq_of_member sp (by omega : (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)
      ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank) ⟨idx, hidx⟩ hrank
  have hgrp_lt : (sp.grp ⟨idx, hidx⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩)
  have hqj'' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_mem nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩ hgrp_lt hq_merged
  refine ⟨(⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity),
    ?_, ?_, ?_⟩
  · -- the target's dense rank stays below `k`
    have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
        (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ)
        = ((normalize (mergeSlice (prune (step nba ((pipeSeq nba hne htotal w t).comp)
            (w t))).slice sp)).get
            ⟨sp.grp ⟨idx, hidx⟩, by
              rw [normalize_length, mergeSlice_length]
              exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩)⟩).r :=
      nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
        ⟨sp.grp ⟨idx, hidx⟩, mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩ hgrp_lt
    rw [hcomp_rank]
    have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨idx, hidx⟩) (by
        rw [mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨idx, hidx⟩))]
    rw [mergeSlice_getElem (j := ⟨sp.grp ⟨idx, hidx⟩,
      mergeSlotOf_lt_grpMax sp ⟨idx, hidx⟩⟩) (hj := _)]
    rw [hgrp_rank]
    have := merged_rank_below_count_le sp hdist
      (d := (((pipeSeq nba hne htotal w t).comp).rank j : ℕ))
    omega
  · -- the edge exists
    refine ⟨q, ?_⟩
    change q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t)
      ∩ (pipeSeq nba hne htotal w (t + 1)).comp.sets
          (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    exact ⟨hqΔ, hqj''⟩
  · -- the edge is unmarked
    intro hmarked
    exact hqF (hmarked (by
      change q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t)
        ∩ (pipeSeq nba hne htotal w (t + 1)).comp.sets
            (⟨sp.grp ⟨idx, hidx⟩, hgrp_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
      exact ⟨hqΔ, hqj''⟩))


end LeanNbadet.Determinize.Completeness
