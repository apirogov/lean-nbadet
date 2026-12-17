/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoReloc.ParentProfileSeams

/-!
# Relocate-aware slot equality and left-child profile seams

The slot prelude/equality and bundle lemmas, the full right-child `≥k`
rank-profile monotonicity theorem, and the weakened left-child survivor/group
definitions.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

/-- **`<k` slot prelude (modular):** a `< k` `finalComp` rank has a pruned-slice
    position in its merge group whose rank is `< k`.  RankShift-scale port of
    the generic `merged_prelude_of_lt_k`. -/
lemma mergedRightChildFinalCompSlot_slot_prelude (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (j' : Fin (finalComp nba s x dec σs i).arity)
    (hj'k : ((finalComp nba s x dec σs i).rank j').val < k) :
    ∃ (l : ℕ) (hl : l < (pruneTuple nba s x dec i).slice.length),
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
          hm).grp
          ⟨l, hl⟩ = (j' : ℕ)
      ∧ ((pruneTuple nba s x dec i).slice[l]'hl).r < k := by
  classical
  let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g; rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]; exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]; exact hgtop g⟩
          : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hj'le : (j' : ℕ) ≤ σm.grpMax := by
    have h1 : (j' : ℕ) < σm.grpMax + 1 := by
      rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact j'.isLt
    exact Nat.le_of_lt_succ h1
  obtain ⟨l, hl⟩ := σm.grp_surj (j' : ℕ) hj'le
  refine ⟨l, l.isLt, hl, ?_⟩
  by_contra hge'
  have hge'k : k ≤ ((pruneTuple nba s x dec i).slice[l]'l.isLt).r := Nat.le_of_not_lt hge'
  have hmem : ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      σm.grp i' = σm.grp ⟨l.val, l.isLt⟩ → k ≤ ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r :=
          by
    intro i' hi'
    by_contra hlt
    have hlt' : ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r < k := Nat.lt_of_not_le hlt
    have hsingle := σm.lt_k_single i' (Nat.lt_of_lt_of_le hlt' hk)
      ⟨l.val, l.isLt⟩ (hi'.symm)
    have hEq : (⟨l.val, l.isLt⟩ : Fin (pruneTuple nba s x dec i).slice.length) = i' := Fin.ext
        hsingle
    subst hEq
    exact absurd hge'k hlt
  have hM1 := mergedEntry_ge_of_members_ge σm
    ⟨σm.grp l, by have := σm.grp_le_grpMax l; omega⟩ k hmem
  have hfin : k ≤ ((finalComp nba s x dec σs i).rank j').val := by
    rw [finalComp_rank_val, hget_me j']
    have hme_eq : (mergedEntry (pruneTuple nba s x dec i).slice σm
        ⟨(j' : ℕ), hgtop j'⟩).r = (mergedEntry (pruneTuple nba s x dec i).slice σm
          ⟨σm.grp l, by have := σm.grp_le_grpMax l; omega⟩).r := by
      exact congrArg (fun f : Fin (σm.grpMax + 1) =>
        (mergedEntry (pruneTuple nba s x dec i).slice σm f).r) (Fin.ext hl.symm)
    rw [hme_eq]
    exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1
  omega

/-- **Survivor slot identification (`hslot_ω`/`hψ_img` bundle field):** the
    `mergedRightChildFinalCompSlot` group of position `p` equals the merge-slot-map image of the
    filter-count of its RC position `2p+1`. -/
lemma mergedRightChildFinalCompSlot_slot_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      = mergeSlotMapω
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x
              dec)
              hm)
          ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (p : ℕ))).filter
            (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  let a := (rightChild_survivor_pos nba s x dec i p hneP).choose
  let ha := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have ha_s := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[1 + 2 * (p : ℕ)]'hlen).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hpos
  have hneP' : (ps[1 + 2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hneP
  have ha_s' : ((prune ps).slice[a]'ha).s = (ps[1 + 2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (1 + 2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (1 + 2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (1 + 2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (pruneTuple nba s x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [mergedRightChildFinalCompSlot_val]
  rw [mergedRightChildSlot_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **`hω_lt` bundle field:** the merge-slot-map image of a pruned-slice position
    lands in `finalComp`'s arity. -/
lemma mergedRightChildFinalCompSlot_mergeSlotMapω_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (m : ℕ) (hm_len : m < (pruneTuple nba s x dec i).slice.length) :
    mergeSlotMapω
        (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
            hm) m
      < (finalComp nba s x dec σs i).arity := by
  unfold mergeSlotMapω
  rw [dite_eq_left hm_len]
  have h1 := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
    (mGreen nba s x dec) hm).grp_le_grpMax ⟨m, hm_len⟩
  have h2 := finalComp_arity_eq_grpMax nba s x dec σs i hm
  omega

/-- **`finalComp.toPreSlice.get` rank bridge.** -/
lemma finalComp_toPreSlice_get_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hb : (g : ℕ) < (finalComp nba s x dec σs i).toPreSlice.length) :
    ((finalComp nba s x dec σs i).toPreSlice.get ⟨(g : ℕ), hb⟩).r
      = ((finalComp nba s x dec σs i).rank g).val := by
  rw [List.get_eq_getElem, toPreSlice_getElem]

/-- **`hD_le` bundle field:** display slice at slot-map image `≤` pruned rank. -/
lemma mergedRightChildFinalCompSlot_bundle_D_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (m : ℕ) (hm_len : m < (pruneTuple nba s x dec i).slice.length) :
    ((finalComp nba s x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω
            (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x
                dec) hm)
            m,
          (by
            rw [MComponent.toPreSlice_length]
            exact mergedRightChildFinalCompSlot_mergeSlotMapω_lt nba s x dec σs i hm m hm_len)⟩).r
      ≤ ((pruneTuple nba s x dec i).slice[m]'hm_len).r := by
  let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
  have hωgrp : mergeSlotMapω σm m = σm.grp ⟨m, hm_len⟩ := by
    unfold mergeSlotMapω; rw [dite_eq_left hm_len]
  have hωlt : mergeSlotMapω σm m < (finalComp nba s x dec σs i).arity :=
    mergedRightChildFinalCompSlot_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
  have hgrp_lt : σm.grp ⟨m, hm_len⟩ < (finalComp nba s x dec σs i).arity := by
    rw [hωgrp] at hωlt; exact hωlt
  let g : Fin (finalComp nba s x dec σs i).arity := ⟨mergeSlotMapω σm m, hωlt⟩
  let g' : Fin (finalComp nba s x dec σs i).arity := ⟨σm.grp ⟨m, hm_len⟩, hgrp_lt⟩
  have hgg : g = g' := Fin.ext hωgrp
  have hgtop : ∀ (f : Fin (finalComp nba s x dec σs i).arity), (f : ℕ) < σm.grpMax + 1 := by
    intro f; rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]; exact f.isLt
  have hget_me : ∀ (f : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get f).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(f : ℕ), hgtop f⟩).r := by
    intro f
    have hg_eq : (f : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(f : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]; exact hgtop f⟩
          : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(f : ℕ), hgtop f⟩
  have heqfin : (⟨(g : ℕ), hgtop g⟩ : Fin (σm.grpMax + 1)) = ⟨(g' : ℕ), hgtop g'⟩ := by
    apply Fin.ext
    exact hωgrp
  change ((finalComp nba s x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω σm m, by rw [MComponent.toPreSlice_length]; exact hωlt⟩).r
      ≤ ((pruneTuple nba s x dec i).slice[m]'hm_len).r
  calc ((finalComp nba s x dec σs i).toPreSlice.get
          ⟨mergeSlotMapω σm m, by rw [MComponent.toPreSlice_length]; exact hωlt⟩).r
      = ((finalComp nba s x dec σs i).rank g).val :=
        finalComp_toPreSlice_get_rank nba s x dec σs i g _
    _ = rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i).get g).r :=
        finalComp_rank_val nba s x dec σs i g
    _ = rankShift (allRanks nba s x dec σs)
          ((mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r) := by
        rw [hget_me g]
    _ = rankShift (allRanks nba s x dec σs)
          ((mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g' : ℕ), hgtop g'⟩).r) := by
        rw [show (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r
            = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g' : ℕ), hgtop g'⟩).r from
          congrArg (fun f : Fin (σm.grpMax + 1) =>
            (mergedEntry (pruneTuple nba s x dec i).slice σm f).r) heqfin]
    _ ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g' : ℕ), hgtop g'⟩).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((pruneTuple nba s x dec i).slice[m]'hm_len).r := by
        apply mergedEntry_rank_le_of_grp' σm ⟨m, hm_len⟩ ⟨(g' : ℕ), hgtop g'⟩
        rfl

/-- **Full right-child `≥k` seam:** for `c.rank p ≥ k`,
    `profileLEk k (rankProfile finalComp (mergedRightChildFinalCompSlot p)) (rankProfile c p)`.
    Dispatches
    root / `parent<k` / parent-chain gap / all-`≥k` with the constructed slot-map bundle. -/
theorem mergedRightChildFinalCompSlot_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildFinalCompSlot nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  obtain ⟨a0, ha0, _, _⟩ := rightChild_survivor_pos nba s x dec i p hneP
  have hm : 0 < (pruneTuple nba s x dec i).slice.length := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · exact mergedRightChildFinalCompSlot_profileLEk_ge_root nba s x dec σs i p hneP hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact mergedRightChildFinalCompSlot_profileLEk_ge_parent nba s x dec σs i hk kdom hdense dlt p
        q hq.symm hqk hneP hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
        σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
            hm
      let ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k :=
        mergeSlotMap σm hk
      let J := 1 + 2 * (p : ℕ)
      have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
      have hJ : J < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
      have hJset : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s
          = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
        relocated_preSlice_sets_rightChild nba s x i p hposJ
      have hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hneP
      have hJp₁ : 2 * (p : ℕ) ≤ J := by omega
      have hJp₂ : J ≤ 2 * (p : ℕ) + 1 := by omega
      have hωlt : ∀ m : ℕ, m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length →
          ωs.ω m < (finalComp nba s x dec σs i).arity := by
        intro m hm_len
        change mergeSlotMapω σm m < _
        exact mergedRightChildFinalCompSlot_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
      have hDlen : (finalComp nba s x dec σs i).arity
          = (finalComp nba s x dec σs i).toPreSlice.length :=
        (MComponent.toPreSlice_length _).symm
      have hrk : ∀ i' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank i' : ℕ)
            = ((finalComp nba s x dec σs i).toPreSlice.get
                ⟨i'.val, (by rw [← hDlen]; exact i'.isLt)⟩).r := by
        intro i'
        exact (finalComp_toPreSlice_get_rank nba s x dec σs i i'
          (by rw [MComponent.toPreSlice_length]; exact i'.isLt)).symm
      have hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k →
          ((finalComp nba s x dec σs i).rank (mergedRightChildSlotOrDefault nba s x dec σs i dlt
              j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dlt j
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
        exact mergedRightChildFinalCompSlot_rank_le' nba s x dec σs i j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (finalComp nba s x dec σs i).parent (mergedRightChildSlotOrDefault nba s x dec σs i dlt j)
            = Option.map (mergedRightChildSlotOrDefault nba s x dec σs i dlt) ((s.comps i).parent j)
                :=
        fun j hj => mergedRightChildSlotOrDefault_parent nba s x dec σs i hk kdom dlt hj
      have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
          ((s.comps i).rank q' : ℕ) < k := by
        intro j hj q' hq'
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
        rw [Fin.lt_def] at this; omega
      have hclassify : ∀ (z : ℕ)
          (hz : z < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r < k →
          (∃ m : Fin (s.comps i).arity,
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r
              = ((s.comps i).rank m : ℕ))
          ∨ s.poolSize ≤ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r := by
        intro z hz hlt
        exact pruneTuple_pruned_lt_domRank_origin nba s x dec i k kdom _
          (List.mem_map.mpr ⟨_, List.getElem_mem hz, rfl⟩) hlt
      have hpre_lt_k : ∀ j' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank j').val < k →
          ∃ (l : ℕ) (hl : l < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
            ωs.ω l = (j' : ℕ) ∧
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice.get ⟨l, hl⟩).r < k := by
        intro j' hj'
        obtain ⟨l, hl, hgrp, hr⟩ := mergedRightChildFinalCompSlot_slot_prelude nba s x dec σs i hk
            hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
          = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length :=
        mergedRightChildFinalCompSlot_slot_eq nba s x dec σs i hm p hneP
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (mergedRightChildSlotOrDefault nba s x dec σs i dlt j').val
            = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (j':ℕ))).filter
                (·.s.Nonempty)).length := by
        intro j' hj'
        rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dlt j'
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j' hj')]
        exact mergedRightChildFinalCompSlot_slot_eq nba s x dec σs i hm j' _
      have h_inj : ∀ (a b : ℕ)
          (ha : a < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length)
          (hb : b < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length), a ≠ b →
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[a]'ha).r
            ≠ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[b]'hb).r :=
        ranks_injective_of_map_nodup (prune_ranks_nodup _
          (toPreSlice_ranks_nodup ((mReloc nba s x).comps i)))
      rcases RankTuple.chain_descent_lt_split (s.comps i).toRankTuple k q hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par, hchild_k,
            hchild_chain⟩ | hall_ge
      · exact parentProfileGapMod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q t₀ child (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) J kdom h_inj ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mergedRightChildFinalCompSlot_bundle_D_le nba s x dec σs i hm)
          (mergedRightChildSlotOrDefault nba s x dec σs i dlt) hψ_rank hψ_parent h_parent_stays
              hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (mergedRightChildFinalCompSlot_rank_ge nba s x dec σs i hk kdom hdense p hneP hge)
              hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact parentProfileAllGeMod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) J ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mergedRightChildFinalCompSlot_bundle_D_le nba s x dec σs i hm) hq.symm hall_ge hge
              hslot_ω hJ hJne hJp₁ hJp₂
/-- **Survivor position of the weakened left child.**  Modular analogue of
    `rightChild_survivor_pos` for the left-child slot `2p`. -/
lemma leftChild_survivor_pos (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (pruneTuple nba s x dec i).slice.length),
      ((pruneTuple nba s x dec i).slice[a]'ha).s
        = (MComponent.leftChild nba (s.comps i) p x
            \ Relocate.Wi σ (mStep nba s x).comps i) ∧
      ((pruneTuple nba s x dec i).slice[a]'ha).r
        ≤ s.poolSize + s.offset i + (p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have h2p : 2 * (p : ℕ) < (s.comps i).arity * 2 := by have := p.isLt; omega
  set jL : Fin ((s.comps i).arity * 2) := ⟨2 * (p : ℕ), h2p⟩ with hjL
  have hsplit : (s.comps i).stepSplit jL = (p, ⟨0, by omega⟩) := by
    have hprod := MComponent.stepSplit_eq_prod (s.comps i) (p : ℕ) p.isLt ⟨0, by omega⟩
    have hfin : (⟨(⟨0, by omega⟩ : Fin 2).val + 2 * (p : ℕ),
        by have := p.isLt; omega⟩ : Fin ((s.comps i).arity * 2)) = jL := by
      apply Fin.ext; simp [hjL]
    rwa [hfin] at hprod
  have hvalL : ((s.comps i).stepSplit jL).2.val = 0 := by rw [hsplit]
  have hsetL : (s.comps i).stepSet nba x jL = MComponent.leftChild nba (s.comps i) p x := by
    rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x) (j := jL) hvalL, hsplit]
  have hrankL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val
      = s.poolSize + s.offset i + (p : ℕ) := by
    have h1 : ((s.comps i).stepSplit jL).1 = p := congrArg Prod.fst hsplit
    have hr := MComponent.stepRank_left (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := hstepb) (j := jL) hvalL
    have hval : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val
        = s.poolSize + s.offset i + (((s.comps i).stepSplit jL).1 : ℕ) :=
      congrArg Fin.val hr
    rw [hval, h1]
  set e0 : PreEntry Q :=
    ⟨(s.comps i).stepSet nba x jL,
      ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val⟩ with he0
  have he0_mem : e0 ∈ ((mStep nba s x).comps i).toPreSlice := by
    change e0 ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨jL, rfl⟩
  have heW_mem : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q)
      ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)) :=
    List.mem_map.mpr ⟨e0, he0_mem, rfl⟩
  have hne' : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s.Nonempty := by
    have hset : e0.s = MComponent.leftChild nba (s.comps i) p x := hsetL
    change (e0.s \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
    rw [hset]; exact hne
  obtain ⟨a, ha, hsa, hsr⟩ :=
    pruneTuple_survivor_pos nba s x dec i _ heW_mem hne'
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hsa]
    have he0s : e0.s = MComponent.leftChild nba (s.comps i) p x := hsetL
    change (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s
      = (MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i)
    rw [he0s]
  · exact le_trans hsr (le_of_eq hrankL)

/-- **Merged slot of a weakened left child.**  For a source position `p` whose
    `Wᵢ`-weakened left child is nonempty, `mergedLeftChildSlot p` is the merge-spec group
    index of the canonical surviving entry of that child, re-typed at the
    merged-group arity.  The object is the merge group containing the surviving
    weakened left-child entry. -/
noncomputable def mergedLeftChildSlot (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grpMax + 1) :=
  ⟨(σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
    ⟨(leftChild_survivor_pos nba s x dec i p hne).choose,
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp_le_grpMax _)⟩

/-- **The `finalComp`-typed left-child group:** the final-component slot index
    of the merge group containing the surviving weakened left-child entry. -/
noncomputable def mergedLeftChildFinalCompSlot (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin (finalComp nba s x dec σs i).arity :=
  Fin.cast (finalComp_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).symm
    (mergedLeftChildSlot nba s x dec σs i p hne)

end LeanNbadet.Determinize
