/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof.ProfileMono

/-!
# Direct modular left-child profile machinery

The generalized left-child group machinery (`mergedLeftChildFinalCompSlot`, `mergedLeftChildSlot`):
survivor and
rank/group facts, rank-profile monotonicity across the left seam and parent
cases, and the left-visit strict profile decrease used by the direct modular
analysis.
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

/-! ### Generalized left-child group machinery

The right-child group map (`mergedRightChildSlot`/`mergedRightChildFinalCompSlot`) is built from a
*survivor witness*
in the right-child slot `1 + 2p`.  The left-child `≥k` seam needs the analogous
merge group over the **left** slot `2p` (which may be nonempty even when the
right child is empty).  This section ports the witness/rank/subset facts to the
left slot (`mergedLeftChildSlot`/`mergedLeftChildFinalCompSlot`). -/

/-- The merge-spec group value of `mergedLeftChildSlot`. -/
lemma mergedLeftChildSlot_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedLeftChildSlot nba s x dec σs i p hne : ℕ)
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose,
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩ := rfl

/-- The value of `mergedLeftChildFinalCompSlot` is the merge-spec group value of
    `mergedLeftChildSlot`. -/
@[simp] lemma mergedLeftChildFinalCompSlot_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val = (mergedLeftChildSlot nba s x dec σs
        i p hne).val := rfl

/-- **The weakened left child lies in the `mergedLeftChildFinalCompSlot` group.** -/
lemma mergedLeftChildFinalCompSlot_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ⊆ (finalComp nba s x dec σs i).sets (mergedLeftChildFinalCompSlot nba s x dec σs i p hne) :=
          by
  intro q hq
  set hsp := leftChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mergedLeftChildSlot nba s x dec σs i p hne with hg0
  have hq_slice : q ∈ ((pruneTuple nba s x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (mergedLeftChildSlot_val nba s x dec σs i p hne).symm
  have hq_me : q ∈ (mergedEntry (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [mergedLeftChildFinalCompSlot_val, hg0]

omit [Fintype Q] in
/-- **Relocated left-child rank at `2j`:** the relocated pre-slice's rank at the
    left-child position `2j` is the fresh rank `poolSize + offset + j`. -/
lemma relocated_rank_leftChild_cs (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩)).val
      = s.poolSize + s.offset i + (j : ℕ) := by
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
  have hrankL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).val
      = s.poolSize + s.offset i + (j : ℕ) := by
    have hp1 : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
      rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_left hvalL]
    dsimp only
    rw [hp1]
  rw [show ((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩)
      = StepState.relocatedRank (mStep nba s x) i (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩) from rfl]
  rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
  exact hrankL

omit [Fintype Q] in
/-- **Relocated left-child entry at `2j`:** the relocated pre-slice's entry at
    the left-child position `2j` is `⟨leftChild(j) \ Wᵢ, poolSize + offset + j⟩`. -/
lemma relocated_entry_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hset : ((mReloc nba s x).comps i).sets
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_sets_leftChild nba s x i j hpos
  rw [hset]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool
        (by
          have h1 := s.offset_add_arity_le_total i
          change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
          omega) := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hr : (((mReloc nba s x).comps i).rank
      ⟨2 * (j : ℕ), hpos⟩).val
      = s.poolSize + s.offset i + (j : ℕ) := by
    have hcast : (⟨2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
    have hr1 : (((mReloc nba s x).comps i).rank ⟨2 * (j : ℕ), hpos⟩).val
        = (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩)).val :=
      congrArg (fun z => (((mReloc nba s x).comps i).rank z).val) hcast
    rw [hr1]
    exact relocated_rank_leftChild_cs nba s x i j hpos'
  rw [hr]

/-- **Rank floor (`≥k`) for the left-child group:** for `c.rank p ≥ k`, the
    `finalComp` rank of `mergedLeftChildFinalCompSlot p` is `≥ k` (given global density below `k`),
    using the fresh-rank / green-floor dichotomy at the left slot. -/
lemma mergedLeftChildFinalCompSlot_rank_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((finalComp nba s x dec σs i).rank (mergedLeftChildFinalCompSlot nba s x dec σs i p
        hne)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · have hlt : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((pruneTuple nba s x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val
      = σm.grp ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩ :=
    (mergedLeftChildFinalCompSlot_val nba s x dec σs i p hne).trans
      (mergedLeftChildSlot_val nba s x dec σs i p hne)
  have hmem : ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      σm.grp i' = (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val →
      k ≤ ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r < dominantRank nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
          : Fin (pruneTuple nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r
          = ((pruneTuple nba s x dec i).slice[
            (leftChild_survivor_pos nba s x dec i p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm
      ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val, hgtop
          (mergedLeftChildFinalCompSlot nba s x dec σs i p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mergedLeftChildFinalCompSlot nba s x dec σs i p hne)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1

/-- **The left-child group's slot form:** `mergedLeftChildFinalCompSlot p` equals the merge-slot-map
    image of the survivor count at the left-child position `2p`. -/
lemma mergedLeftChildFinalCompSlot_slot_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val
      = mergeSlotMapω
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x
              dec)
              hm)
          ((((mReloc nba s x).comps i).toPreSlice.take (2 * (p : ℕ))).filter
            (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  let a := (leftChild_survivor_pos nba s x dec i p hne).choose
  let ha := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have ha_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (p : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hneP' : (ps[2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s' : ((prune ps).slice[a]'ha).s = (ps[2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (pruneTuple nba s x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [mergedLeftChildFinalCompSlot_val]
  rw [mergedLeftChildSlot_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Dense-rank bound for the left-child group:** `finalComp.rank (mergedLeftChildFinalCompSlot p)
    ≤ c.rank p`.  When the right child is empty, `prune_absorb_empty_rank_le`
    lets the left survivor inherit rank `≤ c.rank p`; when nonempty, the left
    survivor's pruned rank is the fresh rank `≥ poolSize`, which together with
    `c.rank p < poolSize ≤ domRank` forces the `<k`-merge singleton, and the
    merged/dense rank is bounded by `c.rank p` via the green-floor dichotomy. -/
lemma mergedLeftChildFinalCompSlot_rank_le_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mergedLeftChildFinalCompSlot nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have hentryR : (ps[1 + 2 * (p : ℕ)]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_rightChild nba s x i p hposR
  have hsetR : (ps[1 + 2 * (p : ℕ)]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposR
  have he_empty : ¬ (ps[1 + 2 * (p : ℕ)]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [relocated_preSlice_sets_leftChild nba s x i p hpos]; exact hne
  -- the absorbing survivor
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ))
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  -- identify the absorbing survivor with the canonical left survivor
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    hset_L
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hpr_le : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r
      ≤ ((s.comps i).rank p : ℕ) := by
    have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
      have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
      rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
        ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
    have h1 : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := rfl
    calc ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := h1
      _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
      _ = e'.r := congrArg PreEntry.r hw_eq
      _ ≤ ((s.comps i).rank p : ℕ) := he'r
  -- now bound the finalComp rank via rankShift ≤ mergedEntry ≤ pruned rank
  rw [finalComp_rank_val]
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set g0 : Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mergedLeftChildSlot nba s x dec σs i p hne with hg0
  have hgetidx : ((mergedLeftChildFinalCompSlot nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length))
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mergedLeftChildFinalCompSlot_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  calc rankShift (allRanks nba s x dec σs)
        (mergedEntry (pruneTuple nba s x dec i).slice
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm) (mergedLeftChildSlot nba s x dec σs i p hne)).r
      ≤ (mergedEntry (pruneTuple nba s x dec i).slice
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm) (mergedLeftChildSlot nba s x dec σs i p hne)).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm)
          ⟨aL, haL_lt⟩ (mergedLeftChildSlot nba s x dec σs i p hne)
          (mergedLeftChildSlot_val nba s x dec σs i p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hpr_le

/-- **Left-child `≥k` seam, root branch:** if `p` is a rank-tree root, `c.rank p
    ≥ k`, and the right child is empty, then
    `profileLEk k (rankProfile finalComp (mergedLeftChildFinalCompSlot p)) (rankProfile c p)`. -/
theorem mergedLeftChildFinalCompSlot_profileLEk_ge_root (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedLeftChildFinalCompSlot nba s x dec σs i p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p (mergedLeftChildFinalCompSlot nba s x dec σs i p
        hne)
    hpar hge (mergedLeftChildFinalCompSlot_rank_le_rank nba s x dec σs i p hne hrc_empty)

/-- **`mergedLeftChildFinalCompSlot p` lies left of `mergedRightChildSlotOrDefault q`** for `p`'s
    parent `q` of rank `<
    k`:
    the left-child slot `2p` precedes the right-child slot `1 + 2q` (as `p < q`),
    and the `<k`-anchor at `q`'s survivor forces strict separation. -/
lemma mergedLeftChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent (nba : NA.Buchi Q
    Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((pruneTuple nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < dominantRank nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s
      x
      dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba
      s
      x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mergedLeftChildFinalCompSlot_val nba s x dec σs i p hneP).trans
      (mergedLeftChildSlot_val nba s x dec σs i p hneP)
  have hvalQ : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mergedRightChildFinalCompSlot_val nba s x dec σs i q hneQ).trans
      (mergedRightChildSlot_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot

/-- **Left survivor's pruned rank `≤ c.rank p` when the right child is empty:**
    `prune_absorb_empty_rank_le` lets the left survivor inherit the empty right
    child's rank `≤ c.rank p`. -/
lemma mergedLeftChildFinalCompSlot_survivor_pruned_rank_le_empty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((pruneTuple nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hne).choose]'
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have hentryR : (ps[1 + 2 * (p : ℕ)]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_rightChild nba s x i p hposR
  have hsetR : (ps[1 + 2 * (p : ℕ)]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposR
  have he_empty : ¬ (ps[1 + 2 * (p : ℕ)]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [relocated_preSlice_sets_leftChild nba s x i p hpos]; exact hne
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ))
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
    have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
    rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
      ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
  have h1 : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r
      = ((prune ps).slice[aL]'haL_ps).r := rfl
  calc ((pruneTuple nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hne).choose]'
        (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r
      = ((prune ps).slice[aL]'haL_ps).r := h1
    _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
    _ = e'.r := congrArg PreEntry.r hw_eq
    _ ≤ ((s.comps i).rank p : ℕ) := he'r

omit [Fintype Q] in
/-- **Window rank bound from the left slot:** every relocated-pre-slice entry
    strictly between `2p` and `2q+1` has rank `≥ c.rank p`.  (The left entry at
    `2p` itself is excluded; positions in `(2p, 2q+1)` are the right child of `p`
    or children of `j ∈ (p, q)`, all of rank `≥ c.rank p`.) -/
lemma mReloc_window_rank_ge_left (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 2 * (p : ℕ) < m) (hm2 : m < 1 + 2 * (q : ℕ))
    (hmlen : m < ((mReloc nba s x).comps i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ) ≤ (((mReloc nba s x).comps i).toPreSlice[m]'hmlen).r := by
  rcases Nat.lt_or_ge m (1 + 2 * (p : ℕ)) with hlt | hge
  · -- m = 2p + 1 is impossible (m > 2p and m < 2p+1); so m ∈ (2p, 2p+1) empty
    omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · -- m = 1 + 2p: the right-child entry of p, rank = c.rank p
      have hm : m = 1 + 2 * (p : ℕ) := heq.symm
      subst hm
      have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by
        rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
        have h2 := q.isLt
        have hpq : (p : ℕ) < (q : ℕ) :=
          RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
        omega
      have hentry := relocated_entry_rightChild nba s x i p hposR
      have hlen : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length]; exact hposR
      have hget : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hmlen)
          = (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hlen) := rfl
      rw [hget, hentry]
    · -- m > 1 + 2p: defer to the right-child window lemma
      exact mReloc_window_rank_ge nba s x i p q hpar m hgt hm2 hmlen

/-- **`mergedLeftChildFinalCompSlot`-window minimality:** for `k'` strictly between
    `mergedLeftChildFinalCompSlot p` and
    `mergedRightChildSlotOrDefault q` (`q` = parent of `p`, rank `< k`), the `finalComp` rank at
    `mergedLeftChildFinalCompSlot p` is `≤` that at `k'`. -/
lemma mergedLeftChildFinalCompSlot_min_window (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
      (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val →
      ((finalComp nba s x dec σs i).rank (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP)).val
        ≤ ((finalComp nba s x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hneQ] at h2
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q (by rw [harity]; omega)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- p's survivor count
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [harity]; omega)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- merge spec
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mergedLeftChildFinalCompSlot_val nba s x dec σs i p hneP).trans
      (mergedLeftChildSlot_val nba s x dec σs i p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (pruneTuple nba s x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (pruneTuple nba s x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
        = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x
            dec)
          hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ :=
      (mergedRightChildFinalCompSlot_val nba s x dec σs i q hneQ).trans
        (mergedRightChildSlot_val nba s x dec σs i q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
  have hk'bound : (k' : ℕ) < σm.grpMax + 1 := hgtop k'
  obtain ⟨m', hm'⟩ := σm.grp_surj (k' : ℕ) (by omega)
  have hcnt_gt : ((ps.take Jp).filter (·.s.Nonempty)).length < (m' : ℕ) := by
    by_contra hle
    have hmono := σm.mono m' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle)
    rw [hm'] at hmono
    rw [hu_cnt] at h1
    omega
  have hcnt_lt' : (m' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
    by_contra hle
    have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ m'
      (Nat.le_of_not_lt hle)
    rw [hq_val] at h2
    omega
  have hB_win : ∀ (j : ℕ), Jp < j → j < Jq → ∀ hj : j < ps.length,
      ((s.comps i).rank p : ℕ) ≤ (ps[j]'hj).r :=
    fun j hj1 hj2 hj => mReloc_window_rank_ge_left nba s x i p q hpar j hj1 hj2 hj
  have hmem : ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    have hi1 : ((ps.take Jp).filter (·.s.Nonempty)).length < (i' : ℕ) := by
      by_contra hle
      have hmono := σm.mono i' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hu_cnt] at h1
      omega
    have hi2 : (i' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
      by_contra hle
      have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ i'
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hq_val] at h2
      omega
    exact prune_slice_rank_ge_between_slots ps hdisj ((s.comps i).rank p : ℕ) Jp Jq
      hlenP hlenQ (by omega) hneQ' hB_win i'.val i'.isLt hi1 hi2
  have hM1 : ((s.comps i).rank p : ℕ)
      ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (pruneTuple nba s x dec i).slice σm
      ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop
          (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (pruneTuple nba s x dec i).slice σm
          ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop _⟩).r
        ≤ ((pruneTuple nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
            haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
            ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          mergedLeftChildFinalCompSlot_survivor_pruned_rank_le_empty nba s x dec i p hneP hrc_empty
  rw [finalComp_rank_val, finalComp_rank_val]
  apply rankShift_mono
  rw [hget_me (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP), hget_me k']
  exact le_trans hvu hM1

/-- **Left-child `≥k` seam, `parent < k` branch (RC-empty):** for `c.rank p ≥ k`
    with parent `q` of rank `< k` and empty right child,
    `profileLEk k (rankProfile finalComp (mergedLeftChildFinalCompSlot p)) (rankProfile c p)`. -/
theorem mergedLeftChildFinalCompSlot_profileLEk_ge_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((finalComp nba s x dec σs i).rank (mergedRightChildSlotOrDefault nba s x dec σs i dflt
          j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
    exact mergedRightChildFinalCompSlot_rank_le' nba s x dec σs i j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (finalComp nba s x dec σs i).parent (mergedRightChildSlotOrDefault nba s x dec σs i dflt j)
        = Option.map (mergedRightChildSlotOrDefault nba s x dec σs i dflt) ((s.comps i).parent j) :=
    fun j hj => mergedRightChildSlotOrDefault_parent nba s x dec σs i hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this; omega
  have hu_lt : (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val :=
    mergedLeftChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent nba s x dec σs i hk kdom
        dflt p q hpar hqk
        hneP
  have hmin := mergedLeftChildFinalCompSlot_min_window nba s x dec σs i kdom dflt p q hpar hqk hneP
      hrc_empty
  have hge₁ : k ≤ ((finalComp nba s x dec σs i).rank
      (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP)).val :=
    mergedLeftChildFinalCompSlot_rank_ge nba s x dec σs i hk kdom hdense p hneP hge
  have hle₁ : ((finalComp nba s x dec σs i).rank
      (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP)).val ≤ ((s.comps i).rank p : ℕ) :=
    mergedLeftChildFinalCompSlot_rank_le_rank nba s x dec σs i p hneP hrc_empty
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p q
    (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP) (mergedRightChildSlotOrDefault nba s x
        dec σs i dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **Left-child `≥k` seam (all branches, `hneP`-free):** for `c.rank p ≥ k`
    with a nonempty weakened left child,
    `profileLEk k (rankProfile finalComp (mergedLeftChildFinalCompSlot p)) (rankProfile c p)`.
    Root case uses the dense-rank bound from `prune_absorb_empty_rank_le`;
    parent branches reuse the generic run-stabilization lemmas at the left slot `J = 2p`. -/
theorem mergedLeftChildFinalCompSlot_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedLeftChildFinalCompSlot nba s x dec σs i p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  obtain ⟨a0, ha0, _, _⟩ := leftChild_survivor_pos nba s x dec i p hne
  have hm : 0 < (pruneTuple nba s x dec i).slice.length := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · -- root branch: dense-rank bound from the absorb/green-floor dichotomy
    exact mergedLeftChildFinalCompSlot_profileLEk_ge_root nba s x dec σs i p hne hrc_empty hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact mergedLeftChildFinalCompSlot_profileLEk_ge_parent nba s x dec σs i hk kdom hdense dlt p
        q hq.symm hqk
        hne hrc_empty hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
        σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
            hm
      let ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k :=
        mergeSlotMap σm hk
      let J := 2 * (p : ℕ)
      have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
      have hJ : J < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
      have hJset : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s
          = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
        relocated_preSlice_sets_leftChild nba s x i p hposJ
      have hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hne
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
      have hslot_ω : (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val
          = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length :=
        mergedLeftChildFinalCompSlot_slot_eq nba s x dec σs i hm p hne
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
          p q t₀ child (mergedLeftChildFinalCompSlot nba s x dec σs i p hne) J kdom h_inj ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mergedRightChildFinalCompSlot_bundle_D_le nba s x dec σs i hm)
          (mergedRightChildSlotOrDefault nba s x dec σs i dlt) hψ_rank hψ_parent h_parent_stays
              hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (mergedLeftChildFinalCompSlot_rank_ge nba s x dec σs i hk kdom hdense p hne hge)
              hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact parentProfileAllGeMod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q (mergedLeftChildFinalCompSlot nba s x dec σs i p hne) J ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mergedRightChildFinalCompSlot_bundle_D_le nba s x dec σs i hm) hq.symm hall_ge hge
              hslot_ω hJ hJne hJp₁ hJp₂

/-- **Left-child `≥k` seam, `hneP`-free (both RC cases).**  For an accepting
    successor `q ∈ leftChild p \ Wᵢ` and `c.rank p ≥ k`,
    `profileLEk k (rankProfileOf finalComp q) (rankProfile c p)`:
    if the right child is nonempty, route through `mergedRightChildFinalCompSlot p`; if empty, the
    left
    survivor absorbs the empty right-child entry (`mergedLeftChildFinalCompSlot_profileLEk_ge`). -/
theorem leftChild_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty := ⟨q, hq, hqW⟩
  by_cases hrc : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
  · exact mergedRightChildFinalCompSlot_profileLEk_ge_leftChild nba s x dec σs i hk kdom hdense dlt
      p hrc hge q hqt hq hqW
  · -- RC empty: q lies in the mergedLeftChildFinalCompSlot group; rewrite to the group profile.
    have hqset : q ∈ (finalComp nba s x dec σs i).sets (mergedLeftChildFinalCompSlot nba s x dec σs
        i p hne) :=
      mergedLeftChildFinalCompSlot_subset nba s x dec σs i p hne ⟨hq, hqW⟩
    have hprof : RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt
        = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
          (mergedLeftChildFinalCompSlot nba s x dec σs i p hne) :=
      RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba s x dec σs i).toRankTuple)
        q hqt (mergedLeftChildFinalCompSlot nba s x dec σs i p hne) hqset
    rw [hprof]
    exact mergedLeftChildFinalCompSlot_profileLEk_ge nba s x dec σs i hk kdom hdense dlt p hne hrc
        hge

/-- **Rank floor (`≥k`) for the left-child group from a pool bound:** if
    `k ≤ poolSize` then the `finalComp` rank of `mergedLeftChildFinalCompSlot p` is `≥ k` (the left
    fresh rank is `poolSize + offset + p ≥ k`, or the green floor applies). -/
lemma mergedLeftChildFinalCompSlot_rank_ge_of_pool (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpool : k ≤ s.poolSize) :
    k ≤ ((finalComp nba s x dec σs i).rank (mergedLeftChildFinalCompSlot nba s x dec σs i p
        hne)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((pruneTuple nba s x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((pruneTuple nba s x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val
      = σm.grp ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩ :=
    (mergedLeftChildFinalCompSlot_val nba s x dec σs i p hne).trans
      (mergedLeftChildSlot_val nba s x dec σs i p hne)
  have hmem : ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      σm.grp i' = (mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val →
      k ≤ ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r < dominantRank nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
          : Fin (pruneTuple nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r
          = ((pruneTuple nba s x dec i).slice[
            (leftChild_survivor_pos nba s x dec i p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm
      ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val, hgtop
          (mergedLeftChildFinalCompSlot nba s x dec σs i p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mergedLeftChildFinalCompSlot nba s x dec σs i p hne).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mergedLeftChildFinalCompSlot nba s x dec σs i p hne)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1

omit [Fintype Q] in
/-- **`hinf` for the accepting run:** the accepting run visits accepting states
    infinitely often at the successor index.  Discharges the `hinf` input of
    `mRun_step3_4_of_dominantRank` when `u = acceptingRun`. -/
lemma acceptingRun_inf_accept_succ (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ᶠ n in Filter.atTop, acceptingRun nba w haccept (n + 1) ∈ nba.accept := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k, hk_ge, hk_acc⟩ :=
    (Filter.frequently_atTop.mp (acceptingRun_inf_accept nba w haccept)) (N + 1)
  refine ⟨k - 1, ?_, ?_⟩
  · omega
  · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    rw [hk1]; exact hk_acc

/-- **`kdom` from the event bound:** if `k ≤ dominantRank` and `k` is below the `A = ∅`
    sentinel `2|Q|+1`, then `k ≤ tuple i`'s dominating rank (either `pruneA ≠ []`
    and `dominantRank ≤ domRank`, or `pruneA = []` and `domRank` is the sentinel). -/
lemma dominantRank_domRank_ge (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba s x dec) (hkbound : k < 2 * Fintype.card Q + 1) :
    k ≤ (pruneTuple nba s x dec i).domRank := by
  by_cases hA : pruneA ((mReloc nba s x).comps i).toPreSlice = []
  · have hdr : (pruneTuple nba s x dec i).domRank = 2 * Fintype.card Q + 1 := by
      change (prune ((mReloc nba s x).comps i).toPreSlice).domRank = _
      rw [prune_domRank', hA]
      rfl
    rw [hdr]; omega
  · exact le_trans hk (dominantRank_le_pruneTuple_domRank nba s x dec i hA)

/-- **Profile transport of the RC `mergedRightChildSlotOrDefault` group below `k`** (faithful
    `hpsiσ_rankProfile_eq` analogue): if `c.rank p < k`, the global-rank profile
    of `mergedRightChildSlotOrDefault dlt p` in `finalComp` equals the old profile of `p`.  Proven
    by
    strong induction on `c.rank p`, using `mergedRightChildSlotOrDefault_parent` (parent transport)
    and
    `mergedRightChildFinalCompSlot_finalComp_rank_eq` (rank value transport). -/
lemma mergedRightChildSlotOrDefault_rankProfile_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity) :
    ∀ (p : Fin (s.comps i).arity), ((s.comps i).rank p : ℕ) < k →
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildSlotOrDefault nba s x dec σs i dlt p)
      = RankTuple.rankProfile (s.comps i).toRankTuple p := by
  intro p
  suffices H : ∀ (n : ℕ) (p : Fin (s.comps i).arity), ((s.comps i).rank p : ℕ) = n →
      ((s.comps i).rank p : ℕ) < k →
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildSlotOrDefault nba s x dec σs i dlt p)
      = RankTuple.rankProfile (s.comps i).toRankTuple p from
    H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hjk
    have hne_p := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hjk
    have hpsi_p : mergedRightChildSlotOrDefault nba s x dec σs i dlt p =
        mergedRightChildFinalCompSlot nba s x dec σs i p
        hne_p :=
      mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dlt p hne_p
    have hrank_p : ((finalComp nba s x dec σs i).rank
        (mergedRightChildSlotOrDefault nba s x dec σs i dlt p)).val = ((s.comps i).rank p : ℕ) := by
      rw [hpsi_p]
      exact mergedRightChildFinalCompSlot_finalComp_rank_eq nba s x dec σs i hk kdom hdense p hne_p
          hjk
    cases hpar : (s.comps i).parent p with
    | none =>
      rw [RankTuple.rankProfile_root (s.comps i).toRankTuple hpar,
        RankTuple.rankProfile_root (finalComp nba s x dec σs i).toRankTuple
          (by rw [mergedRightChildSlotOrDefault_parent nba s x dec σs i hk kdom dlt hjk, hpar];
              rfl)]
      rw [hrank_p]
    | some q =>
      have hqk : ((s.comps i).rank q : ℕ) < k := by
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar
        rw [Fin.lt_def] at this; omega
      have hqlt : ((s.comps i).rank q : ℕ) < n := by
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar
        rw [Fin.lt_def] at this; omega
      have hparent : (finalComp nba s x dec σs i).parent
          (mergedRightChildSlotOrDefault nba s x dec σs i dlt p) = some
              (mergedRightChildSlotOrDefault nba s x dec σs i dlt q) := by
        rw [mergedRightChildSlotOrDefault_parent nba s x dec σs i hk kdom dlt hjk, hpar]; rfl
      rw [RankTuple.rankProfile_cons_parent (finalComp nba s x dec σs i).toRankTuple hparent,
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar,
        ih ((s.comps i).rank q : ℕ) hqlt q rfl hqk, hrank_p]

/-- **`mergedLeftChildFinalCompSlot p` lies left of `mergedRightChildSlotOrDefault q`** for `p ≤ q`
    of rank `< k`:
    the left-child slot `2p` precedes the right-child slot `1 + 2q` (as `p ≤ q`),
    and the `<k`-anchor at `q`'s survivor forces strict separation. -/
lemma mergedLeftChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpq : p ≤ q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpqn : (p : ℕ) ≤ (q : ℕ) := hpq
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((pruneTuple nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < dominantRank nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s
      x
      dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba
      s
      x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mergedLeftChildFinalCompSlot nba s x dec σs i p hneP).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mergedLeftChildFinalCompSlot_val nba s x dec σs i p hneP).trans
      (mergedLeftChildSlot_val nba s x dec σs i p hneP)
  have hvalQ : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mergedRightChildFinalCompSlot_val nba s x dec σs i q hneQ).trans
      (mergedRightChildSlot_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot

/-- **Left-visit strict profile decrease (core of run-stabilization Case B):** at a
    state `S`/symbol `x`, for claimer `p ≤ q` with `(S.comps i).rank q < k`, the
    `mergedLeftChildFinalCompSlot p` profile is strictly `profileLT`-smaller than the
    `mergedRightChildSlotOrDefault q`
    profile in `finalComp S x`.  From the strict slot order + `rp_idx`. -/
lemma mRun_left_visit_profileLT (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (S : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba S x dec)
    (kdom : k ≤ (pruneTuple nba S x dec i).domRank)
    (dlt : Fin (finalComp nba S x dec σs i).arity)
    (p q : Fin (S.comps i).arity) (hpq : p ≤ q)
    (hqk : ((S.comps i).rank q : ℕ) < k)
    (hne_p : (MComponent.leftChild nba (S.comps i) p x
      \ Relocate.Wi σ (mStep nba S x).comps i).Nonempty) :
    profileLT
      (RankTuple.rankProfile (finalComp nba S x dec σs i).toRankTuple
        (mergedLeftChildFinalCompSlot nba S x dec σs i p hne_p))
      (RankTuple.rankProfile (finalComp nba S x dec σs i).toRankTuple
        (mergedRightChildSlotOrDefault nba S x dec σs i dlt q)) :=
  (RankTuple.rp_idx ((finalComp nba S x dec σs i).toRankTuple)).mp
    (mergedLeftChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_le nba S x dec σs i hk kdom
        dlt p q hpq hqk hne_p)

end

end LeanNbadet.Determinize
