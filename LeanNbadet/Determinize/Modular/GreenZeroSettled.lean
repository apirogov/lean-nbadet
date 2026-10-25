/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RankZero
public import LeanNbadet.Determinize.Prune.Absorption

/-!
# Green-`0` implies the settled (leftmost-successor) condition

The `r = 0` completeness analysis uses the settled-tuple hypothesis `hΔ` to rule
out rank `0` being red (`mPruneOf_zero_not_red_of_settled`).  This module proves
the dual direction for the tuple where rank `0` is green: a green rank `0`
forces the relocated leftmost entries to be non-empty, hence `hΔ`.

Contrapositive of `zero_not_mem_slice_of_two_head_empty`: if both head entries
of the relocated pre-slice (left/right child of position `0`) are empty, the
rank-`0` empty entry cannot be absorbed (nothing non-empty precedes it), so rank
`0` cannot survive (be green).

Thesis references: `opt:238–244`, `det:1454–1532`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

/-- The relocated pre-slice entry at index `0` is the left child (intersected
    with `prt i`) of the leftmost step position, with fresh rank
    `poolSize + offset i`. -/
lemma mStep_reloc_toPreSlice_zero (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (harS : 0 < (s.comps i).arity)
    (h0 : 0 < ((mStep nba s x).relocatedComp i).toPreSlice.length) :
    ((mStep nba s x).relocatedComp i).toPreSlice[0]'h0 =
      (⟨(s.comps i).leftChild nba ⟨0, harS⟩ x ∩ σ.prt i,
        s.poolSize + s.offset i⟩ : PreEntry Q) := by
  have harStep : 0 < ((mStep nba s x).comps i).arity := by
    simp only [MacroState.mStep, MComponent.step]; omega
  have hidx : 0 < ((mStep nba s x).relocatedComp i).arity := by
    simpa [MComponent.toPreSlice_length] using h0
  rw [toPreSlice_getElem]
  congr 1
  · rw [show (⟨0, by simpa [MComponent.toPreSlice] using h0⟩
        : Fin ((mStep nba s x).relocatedComp i).arity) = ⟨0, hidx⟩ from Fin.ext rfl]
    change (mStep nba s x).relocatedSets i ⟨0, hidx⟩ = _
    rw [show (⟨0, hidx⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc (⟨0, harStep⟩ : Fin ((mStep nba s x).comps i).arity)
        from Fin.ext rfl]
    rw [StepState.relocatedSets_castSucc_eq_inter]
    congr 1
    simp only [MacroState.mStep, MComponent.step, MComponent.stepSet]
    rw [stepSplit_zero (s.comps i) harS]
    simp
  · rw [show (⟨0, by simpa [MComponent.toPreSlice] using h0⟩
        : Fin ((mStep nba s x).relocatedComp i).arity) = ⟨0, hidx⟩ from Fin.ext rfl]
    change ((mStep nba s x).relocatedRank i ⟨0, hidx⟩).val = _
    rw [show (⟨0, hidx⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc (⟨0, harStep⟩ : Fin ((mStep nba s x).comps i).arity)
        from Fin.ext rfl]
    rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
    exact mStep_rank_zero nba σ s x i harS harStep

/-- The relocated pre-slice entry at index `1` is the right child (intersected
    with `prt i`) of the leftmost step position, with the inherited rank of
    position `0`. -/
lemma mStep_reloc_toPreSlice_one (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (harS : 0 < (s.comps i).arity)
    (h1 : 1 < ((mStep nba s x).relocatedComp i).toPreSlice.length) :
    ((mStep nba s x).relocatedComp i).toPreSlice[1]'h1 =
      (⟨(s.comps i).rightChild nba ⟨0, harS⟩ x ∩ σ.prt i,
        ((s.comps i).rank ⟨0, harS⟩).val⟩ : PreEntry Q) := by
  have harStep1 : 1 < ((mStep nba s x).comps i).arity := by
    simp only [MacroState.mStep, MComponent.step]; omega
  have hidx : 1 < ((mStep nba s x).relocatedComp i).arity := by
    simpa [MComponent.toPreSlice_length] using h1
  rw [toPreSlice_getElem]
  congr 1
  · rw [show (⟨1, by simpa [MComponent.toPreSlice] using h1⟩
        : Fin ((mStep nba s x).relocatedComp i).arity) = ⟨1, hidx⟩ from Fin.ext rfl]
    change (mStep nba s x).relocatedSets i ⟨1, hidx⟩ = _
    rw [show (⟨1, hidx⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc (⟨1, harStep1⟩ : Fin ((mStep nba s x).comps i).arity)
        from Fin.ext rfl]
    rw [StepState.relocatedSets_castSucc_eq_inter]
    congr 1
    simp only [MacroState.mStep, MComponent.step, MComponent.stepSet]
    rw [stepSplit_one (s.comps i) harS]
    simp
  · rw [show (⟨1, by simpa [MComponent.toPreSlice] using h1⟩
        : Fin ((mStep nba s x).relocatedComp i).arity) = ⟨1, hidx⟩ from Fin.ext rfl]
    change ((mStep nba s x).relocatedRank i ⟨1, hidx⟩).val = _
    rw [show (⟨1, hidx⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc (⟨1, harStep1⟩ : Fin ((mStep nba s x).comps i).arity)
        from Fin.ext rfl]
    rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
    simp only [MacroState.mStep, MComponent.step]
    have hsp1 : (s.comps i).stepSplit
        (⟨1, harStep1⟩ : Fin ((s.comps i).arity * 2)) =
        ((⟨0, harS⟩ : Fin (s.comps i).arity), (⟨1, by omega⟩ : Fin 2)) :=
      stepSplit_one (s.comps i) harS
    simp only [MComponent.stepRank, hsp1]
    simp

/-- **Green rank `0` implies the settled leftmost-successor condition.**  For a
    tuple whose leftmost position carries rank `0` (`hr0`), green rank `0` in
    the prune of the relocated component forces `reducedSucc` of the leftmost
    set to meet `prt i`. -/
lemma reducedSucc_zero_inter_prt_nonempty_of_green_zero [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (harS : 0 < (s.comps i).arity)
    (hr0 : ((s.comps i).rank ⟨0, harS⟩).val = 0)
    (hgreen : 0 ∈ (mPruneOf nba s x dec i).green) :
    ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ σ.prt i).Nonempty := by
  classical
  have hlen0 : 0 < ((mStep nba s x).relocatedComp i).toPreSlice.length := by
    simp only [MComponent.toPreSlice_length, StepState.relocatedComp,
      MacroState.mStep, MComponent.step]; omega
  have hlen1 : 1 < ((mStep nba s x).relocatedComp i).toPreSlice.length := by
    simp only [MComponent.toPreSlice_length, StepState.relocatedComp,
      MacroState.mStep, MComponent.step]; omega
  let e0 : PreEntry Q := ((mStep nba s x).relocatedComp i).toPreSlice[0]'hlen0
  let e1 : PreEntry Q := ((mStep nba s x).relocatedComp i).toPreSlice[1]'hlen1
  let rest : PreSlice Q := ((mStep nba s x).relocatedComp i).toPreSlice.drop 2
  have hdec : ((mStep nba s x).relocatedComp i).toPreSlice = e0 :: e1 :: rest := by
    change ((mStep nba s x).relocatedComp i).toPreSlice
      = ((mStep nba s x).relocatedComp i).toPreSlice[0]'hlen0
        :: ((mStep nba s x).relocatedComp i).toPreSlice[1]'hlen1
        :: ((mStep nba s x).relocatedComp i).toPreSlice.drop 2
    conv_lhs => rw [← List.drop_zero (l := ((mStep nba s x).relocatedComp i).toPreSlice)]
    rw [List.drop_eq_getElem_cons (i := 0) hlen0]
    rw [List.drop_eq_getElem_cons (i := 1) hlen1]
  have he0s : e0.s = (s.comps i).leftChild nba ⟨0, harS⟩ x ∩ σ.prt i := by
    change (((mStep nba s x).relocatedComp i).toPreSlice[0]'hlen0).s = _
    rw [mStep_reloc_toPreSlice_zero nba σ s x i harS hlen0]
  have he1s : e1.s = (s.comps i).rightChild nba ⟨0, harS⟩ x ∩ σ.prt i := by
    change (((mStep nba s x).relocatedComp i).toPreSlice[1]'hlen1).s = _
    rw [mStep_reloc_toPreSlice_one nba σ s x i harS hlen1]
  have he1r : e1.r = 0 := by
    change (((mStep nba s x).relocatedComp i).toPreSlice[1]'hlen1).r = 0
    rw [mStep_reloc_toPreSlice_one nba σ s x i harS hlen1]
    exact hr0
  have hrest : ∀ e ∈ rest, e.r ≠ 0 := by
    intro e he
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
    rw [List.length_drop] at hk
    have hk2 : k + 2 < ((mStep nba s x).relocatedComp i).toPreSlice.length := by omega
    have hk2 : 2 + k < ((mStep nba s x).relocatedComp i).toPreSlice.length := by omega
    have hget : e = ((mStep nba s x).relocatedComp i).toPreSlice[2 + k]'hk2 := by
      rw [← hke]
      simp only [rest, List.getElem_drop]
    rw [hget, toPreSlice_getElem]
    change (((mStep nba s x).relocatedComp i).rank
      ⟨2 + k, by simpa [MComponent.toPreSlice] using hk2⟩).val ≠ 0
    intro hzero
    have he1r' : (((mStep nba s x).relocatedComp i).rank
          ⟨1, by simpa [MComponent.toPreSlice] using hlen1⟩).val = 0 := by
      have h := he1r
      simp only [e1, toPreSlice_getElem] at h
      exact h
    have hval : (((mStep nba s x).relocatedComp i).rank
          ⟨2 + k, by simpa [MComponent.toPreSlice] using hk2⟩).val
        = (((mStep nba s x).relocatedComp i).rank
          ⟨1, by simpa [MComponent.toPreSlice] using hlen1⟩).val := by
      rw [hzero, he1r']
    have hEqRank : ((mStep nba s x).relocatedComp i).rank
          ⟨2 + k, by simpa [MComponent.toPreSlice] using hk2⟩
        = ((mStep nba s x).relocatedComp i).rank
          ⟨1, by simpa [MComponent.toPreSlice] using hlen1⟩ := Fin.ext hval
    have hidx := ((mStep nba s x).relocatedComp i).rank_injective hEqRank
    have hk1 : 2 + k = 1 := by simpa using congrArg Fin.val hidx
    omega
  have hgreen' : 0 ∈ (prune ((mStep nba s x).relocatedComp i).toPreSlice
      (dec := dec)).slice.map (·.r) := by
    have h := hgreen
    change 0 ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).green at h
    have h' : (mReloc nba s x).comps i = (mStep nba s x).relocatedComp i := rfl
    rw [h'] at h
    exact (green_iff_in_slice_and_ranksAtEmpty
      ((mStep nba s x).relocatedComp i).toPreSlice (dec := dec) 0).mp h |>.1
  by_contra hΔ
  have hunion : (s.comps i).leftChild nba ⟨0, harS⟩ x
      ∪ (s.comps i).rightChild nba ⟨0, harS⟩ x
      = (s.comps i).reducedSucc nba ⟨0, harS⟩ x := by
    rw [MComponent.leftChild, MComponent.rightChild]
    exact Set.inter_union_sdiff _ _
  have hle : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ σ.prt i)
      = ((s.comps i).leftChild nba ⟨0, harS⟩ x ∩ σ.prt i)
        ∪ ((s.comps i).rightChild nba ⟨0, harS⟩ x ∩ σ.prt i) := by
    rw [← hunion, Set.union_inter_distrib_right]
  have hΔ' : ¬ (((s.comps i).leftChild nba ⟨0, harS⟩ x ∩ σ.prt i)
      ∪ ((s.comps i).rightChild nba ⟨0, harS⟩ x ∩ σ.prt i)).Nonempty := by
    rw [← hle]; exact hΔ
  have he0e : ¬ e0.s.Nonempty := by
    rw [he0s]; intro h
    exact hΔ' (h.mono (fun q hq => Or.inl hq))
  have he1e : ¬ e1.s.Nonempty := by
    rw [he1s]; intro h
    exact hΔ' (h.mono (fun q hq => Or.inr hq))
  have hnot := zero_not_mem_slice_of_two_head_empty e0 e1 rest
    (dec := dec) he0e he1e he1r hrest
  rw [← hdec] at hnot
  exact hnot hgreen'

end LeanNbadet.Determinize
