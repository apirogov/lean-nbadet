/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof.Analysis
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc

/-!
# Direct modular profile monotonicity at the global rank scale

Global-dense rank-profile monotonicity facts for the direct modular proof:
the weakened right-child group suite (`mergedRightChildFinalCompSlot`,
`mergedRightChildSlotOrDefault`) and profile
non-worsening across a transition.  The generalized left-child group
machinery continues in `DirectProof/ChildSlot.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

section

variable [Fintype Q]

/-! ## Global-dense `hmono_step` (faithful scale: `toRankTuple`, thesis global ranks) -/

/-- **`mergedRightChildFinalCompSlot` group contains the whole weakened right
    child:** the final-component-typed slot subset fact, via
    `mergedRightChildSlot_mergedEntry`. -/
lemma mergedRightChildFinalCompSlot_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ⊆ (finalComp nba s x dec σs i).sets (mergedRightChildFinalCompSlot nba s x dec σs i p hne) :=
          by
  intro q hq
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mergedRightChildSlot nba s x dec σs i p hne with hg0
  have hq_slice : q ∈ ((pruneTuple nba s x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (mergedRightChildSlot_val nba s x dec σs i p hne).symm
  have hq_me : q ∈ (mergedEntry (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [mergedRightChildFinalCompSlot_val, hg0]

/-- **One-step profile non-worsening via the total `mergedRightChildSlotOrDefault`** (no global
    nonemptiness hypothesis): the `finalComp` successsor's rank profile at the
    `mergedRightChildSlotOrDefault`-image of a `< k` position is `profileLEk`-dominated by the
    original
    position's rank profile.  `hne` is derived from rank via
    `rc_weakened_nonempty_of_rank_lt`. -/
lemma step_profile_mono_mergedRightChildSlotOrDefault (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildSlotOrDefault nba s x dec σs i dflt p))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple
    (fun q => mergedRightChildSlotOrDefault nba s x dec σs i dflt q)
    (fun q => ((s.comps i).rank q : ℕ) < k)
    (fun q hq => by
      have hne_q := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hq
      rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hne_q]
      exact mergedRightChildFinalCompSlot_rank_le nba s x dec σs i hk kdom q hne_q hq)
    (fun q hq => mergedRightChildSlotOrDefault_parent nba s x dec σs i hk kdom dflt hq)
    (fun q hq q' hq' => by
      have hlt := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
      rw [Fin.lt_def] at hlt; omega)
    k p hp

omit [Fintype Q] in
/-- **Relocated component left-child set at `2j`:** `leftChild(j) \ Wᵢ`. -/
lemma relocated_sets_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) :=
    MComponent.stepSplit_eq_of_val (s.comps i) ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      (j : ℕ) j.isLt ⟨0, by omega⟩ (by simp)
  have hvalL : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]
  have hsetL : (s.comps i).stepSet nba x ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = MComponent.leftChild nba (s.comps i) j x := by
    rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x)
      (j := ⟨2 * (j : ℕ), by have := j.isLt; omega⟩) hvalL, hsplit]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hcast : (⟨2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
      = Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
  change ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩ = _
  rw [show ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩
      = StepState.relocatedSets (mStep nba s x) i ⟨2 * (j : ℕ), hpos⟩ from rfl]
  rw [hcast, StepState.relocatedSets_castSucc, Relocate.Scircle]
  rw [show ((mStep nba s x).comps i).sets ⟨2 * (j : ℕ), hpos'⟩
      = MComponent.leftChild nba (s.comps i) j x from hsetL]

omit [Fintype Q] in
/-- **Relocated pre-slice left-child set at `2j`:** `leftChild(j) \ Wᵢ`. -/
lemma relocated_preSlice_sets_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hj : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hj)).s
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  rw [toPreSlice_getElem]
  exact relocated_sets_leftChild nba s x i j hj

/-- **Left-child group is left of the `mergedRightChildFinalCompSlot` group.** -/
lemma leftChild_group_le_mergedRightChildFinalCompSlot (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    ∃ (g : Fin (finalComp nba s x dec σs i).arity),
      q ∈ (finalComp nba s x dec σs i).sets g ∧
      (g : ℕ) ≤ (mergedRightChildFinalCompSlot nba s x dec σs i p
        (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp) : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length]; rfl
  have hlen' : ps.length = ((mReloc nba s x).comps i).arity := by
    rw [hps, MComponent.toPreSlice_length]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hp21 : 1 + 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hsetL : ((ps[2 * (p : ℕ)]'hp2)).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [← hlen']; exact hp2)
  have hsetR : ((ps[1 + 2 * (p : ℕ)]'hp21)).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [← hlen']; exact hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp
  have hne_rc' : (ps[1 + 2 * (p : ℕ)]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ)) hp2 hp21 (by omega)
      hne_lc hne_rc'
  have hsL' : ((pruneTuple nba s x dec i).slice[aL]'haL).s = (ps[2 * (p:ℕ)]'hp2).s := hsL
  have hsR' : ((pruneTuple nba s x dec i).slice[aR]'haR).s = (ps[1 + 2 * (p:ℕ)]'hp21).s := hsR
  have hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := rightChild_survivor_pos nba s x dec i p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hsetRsp : ((pruneTuple nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (ps[1 + 2 * (p:ℕ)]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((pruneTuple nba s x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (pruneTuple nba s x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := finalComp_sets_mergedEntry nba σ σs dec s x i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (mergedRightChildFinalCompSlot nba s x dec σs i p hne_rc : ℕ) = (σm.grp ⟨aR, haR⟩ :
      ℕ) := by
      have h1 : (mergedRightChildFinalCompSlot nba s x dec σs i p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [mergedRightChildFinalCompSlot_val]
        exact mergedRightChildSlot_val nba s x dec σs i p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (pruneTuple nba s x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (mergedRightChildFinalCompSlot nba s x dec σs i p hne_rc : ℕ)
    omega

/-- **Left-child profile bridge (abstract state).**  For a tracked accepting
    successor `q` of position `p`'s weakened left child, `profileLEk k` holds of
    (`rankProfileOf q`) vs (`rankProfile (mergedRightChildSlotOrDefault p)`) at the global scale. -/
lemma leftChild_profile_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildSlotOrDefault nba s x dec σs i dflt p)) := by
  obtain ⟨elem, helem⟩ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp
  obtain ⟨g, hmem_g, hgle⟩ :=
    leftChild_group_le_mergedRightChildFinalCompSlot nba s x dec σs i kdom p hp q hq hqW
  have hsub := mergedRightChildFinalCompSlot_subset nba s x dec σs i p ⟨elem, helem⟩
  have helem_set : elem ∈ (finalComp nba s x dec σs i).sets
      (mergedRightChildFinalCompSlot nba s x dec σs i p ⟨elem, helem⟩) := hsub helem
  have helem_qt : elem ∈ (finalComp nba s x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (finalComp nba s x dec σs i).toRankTuple k helem_qt hqt
    (mergedRightChildFinalCompSlot nba s x dec σs i p ⟨elem, helem⟩) helem_set g hmem_g hgle
  have helem_prof : RankTuple.rankProfileOf
      (finalComp nba s x dec σs i).toRankTuple elem helem_qt
      = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildFinalCompSlot nba s x dec σs i p ⟨elem, helem⟩) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (finalComp nba s x dec σs i).toRankTuple) elem helem_qt
      (mergedRightChildFinalCompSlot nba s x dec σs i p ⟨elem, helem⟩) helem_set
  have hor : mergedRightChildSlotOrDefault nba s x dec σs i dflt p
      = mergedRightChildFinalCompSlot nba s x dec σs i p ⟨elem, helem⟩ :=
    mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt p ⟨elem, helem⟩
  rw [hor, ← helem_prof]
  exact hmono

/-- **Rank identity stability below `k`:** if `allRanks` is dense below `k` (the
    consequence of "no event below `k`", `allRanks_dense_below_of_no_events`) and
    a `finalComp` entry's merged rank is `< k`, then its global rank equals the
    merged rank — the surviving set keeps its rank identity across the step. -/
lemma finalComp_rank_eq_merged_of_lt_k (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : ((mergedSlices nba s x dec σs i).get g).r < k) :
    ((finalComp nba s x dec σs i).rank g).val
      = ((mergedSlices nba s x dec σs i).get g).r := by
  rw [finalComp_rank_val]
  exact rankShift_allRanks_eq_of_density nba s x dec σs
    (fun v hv => hdense v (lt_trans hv hg))

/-- **Right-child group map preserves rank identity below `k`:** for a `< k` position `p`, the
    `finalComp` global rank of `mergedRightChildFinalCompSlot p` is *exactly* `(s.comps i).rank p`
    (given global density below `k`).  This is the "surviving set keeps its rank
    across the step" identity used to link global rank pools. -/
lemma mergedRightChildFinalCompSlot_finalComp_rank_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i p hne)).val
      = ((s.comps i).rank p : ℕ) := by
  have hme := mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk
  rw [finalComp_rank_eq_merged_of_lt_k nba s x dec σs i hdense
    (mergedRightChildFinalCompSlot nba s x dec σs i p hne) (by rw [hme]; exact hjk)]
  exact hme

/-- **`finalComp` rank reflection `≥ k` (global):** if `allRanks` is dense below
    `k` and an entry's merged rank is `≥ k`, then its `finalComp` global rank is
    also `≥ k`.  Global replacement for the base's per-tuple
    `merged_normalize_rank_ge_k_of_group_ge`, using `rankShift` monotonicity and
    the stable `k` boundary. -/
lemma finalComp_rank_ge_k_of_merged_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : k ≤ ((mergedSlices nba s x dec σs i).get g).r) :
    k ≤ ((finalComp nba s x dec σs i).rank g).val := by
  rw [finalComp_rank_val]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hg

lemma leftChild_group_le_mergedRightChildFinalCompSlot_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    ∃ (g : Fin (finalComp nba s x dec σs i).arity),
      q ∈ (finalComp nba s x dec σs i).sets g ∧
      (g : ℕ) ≤ (mergedRightChildFinalCompSlot nba s x dec σs i p
        hneP : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length]; rfl
  have hlen' : ps.length = ((mReloc nba s x).comps i).arity := by
    rw [hps, MComponent.toPreSlice_length]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hp21 : 1 + 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hsetL : ((ps[2 * (p : ℕ)]'hp2)).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [← hlen']; exact hp2)
  have hsetR : ((ps[1 + 2 * (p : ℕ)]'hp21)).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [← hlen']; exact hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := hneP
  have hne_rc' : (ps[1 + 2 * (p : ℕ)]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ)) hp2 hp21 (by omega)
      hne_lc hne_rc'
  have hsL' : ((pruneTuple nba s x dec i).slice[aL]'haL).s = (ps[2 * (p:ℕ)]'hp2).s := hsL
  have hsR' : ((pruneTuple nba s x dec i).slice[aR]'haR).s = (ps[1 + 2 * (p:ℕ)]'hp21).s := hsR
  have hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := rightChild_survivor_pos nba s x dec i p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hsetRsp : ((pruneTuple nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (ps[1 + 2 * (p:ℕ)]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((pruneTuple nba s x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (pruneTuple nba s x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := finalComp_sets_mergedEntry nba σ σs dec s x i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (mergedRightChildFinalCompSlot nba s x dec σs i p hne_rc : ℕ) = (σm.grp ⟨aR, haR⟩ :
      ℕ) := by
      have h1 : (mergedRightChildFinalCompSlot nba s x dec σs i p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [mergedRightChildFinalCompSlot_val]
        exact mergedRightChildSlot_val nba s x dec σs i p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (pruneTuple nba s x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (mergedRightChildFinalCompSlot nba s x dec σs i p hne_rc : ℕ)
    omega

/-- **Left-child `≥k` seam:** for an accepting successor `q ∈ leftChild p` (with
    weakened right child nonempty) and `c.rank p ≥ k`,
    `profileLEk k (rankProfileOf finalComp q) (rankProfile c p)` — via
    `leftChild_group_le_mergedRightChildFinalCompSlot_of_nonempty` + `profile_monotone`, then the
    right-child `≥k` seam `mergedRightChildFinalCompSlot_profileLEk_ge`. -/
theorem mergedRightChildFinalCompSlot_profileLEk_ge_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  obtain ⟨g, hqmem, hgle⟩ :=
    leftChild_group_le_mergedRightChildFinalCompSlot_of_nonempty nba s x dec σs i p hneP q hq hqW
  have hsub := mergedRightChildFinalCompSlot_subset nba s x dec σs i p hneP
  have hneP' := hneP
  obtain ⟨elem, helem⟩ := hneP'
  have helem_set : elem ∈ (finalComp nba s x dec σs i).sets
      (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) := hsub helem
  have helem_qt : elem ∈ (finalComp nba s x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone (finalComp nba s x dec σs i).toRankTuple k
    helem_qt hqt (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) helem_set g hqmem hgle
  have helem_prof : RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple
        elem helem_qt
      = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) :=
    RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba s x dec σs i).toRankTuple)
      elem helem_qt (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) helem_set
  rw [helem_prof] at hmono
  exact profileLEk_trans k hmono
    (mergedRightChildFinalCompSlot_profileLEk_ge nba s x dec σs i hk kdom hdense dlt p hneP hge)

end

end LeanNbadet.Determinize
