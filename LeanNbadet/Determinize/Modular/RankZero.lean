/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition

/-!
# Rank-`0` red elimination for the modular construction (M5 Layer 3)

The `r = 0` case of the modular completeness analysis (obligation #3) needs
that rank `0` is not red in the settled tuple.  This module contains the
prune-level core (`prune_zero_not_red_of_two_head` is in `Prune/Absorption`)
lifted through `MComponent.step` and `relocate`:

* `stepSplit_zero`/`stepSplit_one` decode the flat step positions `0`/`1`;
* `mComponent_step_zero_not_red` — rank `0` is not red in a step output when
  the leftmost parent has a reduced successor;
* `mStep_relocatedComp_zero_not_red` — the relocated-component bridge, via
  `Relocate.Scircle_eq_inter_prt`;
* `mStep_rank_zero` — the fresh left-child rank is `poolSize + offset i`;
* `mPruneOf_zero_not_red_of_settled` — the `mPruneOf` form, with the settled
  hypothesis `hΔ : reducedSucc(0) ∩ prt i ≠ ∅`.

Thesis references: `opt:NNN` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

omit [Fintype Q] in
/-- The flat step position `0` decodes to `(0, 0)` (left child of position `0`). -/
lemma stepSplit_zero {pool : ℕ} (c : MComponent Q pool) (har : 0 < c.arity) :
    c.stepSplit (⟨0, by omega⟩ : Fin (c.arity * 2)) =
      ((⟨0, by omega⟩ : Fin c.arity), (⟨0, by omega⟩ : Fin 2)) := by
  simp only [MComponent.stepSplit]
  ext <;> simp [finProdFinEquiv]

omit [Fintype Q] in
/-- The flat step position `1` decodes to `(0, 1)` (right child of position `0`). -/
lemma stepSplit_one {pool : ℕ} (c : MComponent Q pool) (har : 0 < c.arity) :
    c.stepSplit (⟨1, by omega⟩ : Fin (c.arity * 2)) =
      ((⟨0, by omega⟩ : Fin c.arity), (⟨1, by omega⟩ : Fin 2)) := by
  simp only [MComponent.stepSplit]
  ext <;> simp [finProdFinEquiv]

/-- **Rank `0` is not red after a modular step** when the leftmost parent has a
    reduced successor and the fresh left-child rank `pool + off` is positive.
    The rank-`0` entry is the right child of the rank-`0` parent (left-child
    ranks are fresh, hence positive), so the leftmost parent's children provide
    the non-empty prefix required by `prune_zero_not_red_of_two_head`. -/
lemma mComponent_step_zero_not_red {pool : ℕ} (nba : NA.Buchi Q Symbol)
    (c : MComponent Q pool)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] (x : Symbol) (off poolSize' : ℕ)
    (h : pool + off + c.arity ≤ poolSize')
    (har : 0 < c.arity) (hΔ : (c.reducedSucc nba ⟨0, har⟩ x).Nonempty)
    (hoff : pool + off ≠ 0) :
    0 ∉ (prune (MComponent.step nba c x off poolSize' h).toPreSlice).red := by
  classical
  have hlen : 2 ≤ (MComponent.step nba c x off poolSize' h).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 ≤ c.arity * 2
    omega
  have h0 : 0 < (MComponent.step nba c x off poolSize' h).toPreSlice.length := by omega
  have h1 : 1 < (MComponent.step nba c x off poolSize' h).toPreSlice.length := by omega
  have hdecomp : (MComponent.step nba c x off poolSize' h).toPreSlice =
      (MComponent.step nba c x off poolSize' h).toPreSlice[0]'h0 ::
      (MComponent.step nba c x off poolSize' h).toPreSlice[1]'h1 ::
      (MComponent.step nba c x off poolSize' h).toPreSlice.drop 2 := by
    conv_lhs => rw [← List.drop_zero (l := (MComponent.step nba c x off poolSize' h).toPreSlice)]
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]
  have hget0 : (MComponent.step nba c x off poolSize' h).toPreSlice[0]'h0 =
      (⟨c.leftChild nba ⟨0, har⟩ x, pool + off⟩ : PreEntry Q) := by
    rw [toPreSlice_getElem]
    simp only [MComponent.step, MComponent.stepSet, MComponent.stepRank,
      stepSplit_zero c har]
    simp
  have hget1 : (MComponent.step nba c x off poolSize' h).toPreSlice[1]'h1 =
      (⟨c.rightChild nba ⟨0, har⟩ x, (c.rank ⟨0, har⟩).val⟩ : PreEntry Q) := by
    rw [toPreSlice_getElem]
    simp only [MComponent.step, MComponent.stepSet, MComponent.stepRank,
      stepSplit_one c har]
    simp
  have he0r : ((MComponent.step nba c x off poolSize' h).toPreSlice[0]'h0).r ≠ 0 := by
    rw [hget0]; simpa using hoff
  have hne : ((MComponent.step nba c x off poolSize' h).toPreSlice[0]'h0).s.Nonempty ∨
      ((MComponent.step nba c x off poolSize' h).toPreSlice[1]'h1).s.Nonempty := by
    rw [hget0, hget1]
    have hun : c.reducedSucc nba ⟨0, har⟩ x =
        c.leftChild nba ⟨0, har⟩ x ∪ c.rightChild nba ⟨0, har⟩ x := by
      rw [MComponent.leftChild, MComponent.rightChild]
      exact (Set.inter_union_sdiff _ _).symm
    rw [hun] at hΔ
    rcases Set.union_nonempty.mp hΔ with hL | hR
    · exact Or.inl hL
    · exact Or.inr hR
  rw [hdecomp]
  exact prune_zero_not_red_of_two_head _ _ _ he0r hne

/-- **Rank `0` is not red after `relocate`** when some reduced successor of the
    leftmost parent of the step input stays in `prt i` (the settled-tuple
    regime) and the fresh left-child rank is positive.  The relocated
    component's first two entries are `S_circle` of the step's left/right child
    of position `0`, i.e. `leftChild ∩ prt i` and `rightChild ∩ prt i`; their
    union is `reducedSucc(0) ∩ prt i`, non-empty by hypothesis, so
    `prune_zero_not_red_of_two_head` applies. -/
lemma mStep_relocatedComp_zero_not_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] (s : MacroState Q σ)
    (x : Symbol) (i : Fin σ.m) (harS : 0 < (s.comps i).arity)
    (hΔ : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ σ.prt i).Nonempty)
    (harStep : 0 < ((MacroState.mStep nba s x).comps i).arity)
    (hoff : ((((MacroState.mStep nba s x).comps i).rank ⟨0, harStep⟩)).val ≠ 0) :
    0 ∉ (prune ((MacroState.mStep nba s x).relocatedComp i).toPreSlice).red := by
  classical
  have har : 0 < ((MacroState.mStep nba s x).comps i).arity := harStep
  have har2 : 1 < ((MacroState.mStep nba s x).comps i).arity := by
    have h : ((MacroState.mStep nba s x).comps i).arity = (s.comps i).arity * 2 := rfl
    omega
  have hlen : 2 ≤ ((MacroState.mStep nba s x).relocatedComp i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 ≤ ((MacroState.mStep nba s x).comps i).arity + 1
    omega
  have h0 : 0 < ((MacroState.mStep nba s x).relocatedComp i).toPreSlice.length := by omega
  have h1 : 1 < ((MacroState.mStep nba s x).relocatedComp i).toPreSlice.length := by omega
  have hdecomp : ((MacroState.mStep nba s x).relocatedComp i).toPreSlice =
      ((MacroState.mStep nba s x).relocatedComp i).toPreSlice[0]'h0 ::
      ((MacroState.mStep nba s x).relocatedComp i).toPreSlice[1]'h1 ::
      ((MacroState.mStep nba s x).relocatedComp i).toPreSlice.drop 2 := by
    conv_lhs => rw [← List.drop_zero
      (l := ((MacroState.mStep nba s x).relocatedComp i).toPreSlice)]
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]
  have hun : (s.comps i).leftChild nba ⟨0, harS⟩ x ∪ (s.comps i).rightChild nba ⟨0, harS⟩ x =
      (s.comps i).reducedSucc nba ⟨0, harS⟩ x := by
    rw [MComponent.leftChild, MComponent.rightChild]
    exact Set.inter_union_sdiff _ _
  have hsetid0 : ((MacroState.mStep nba s x).comps i).sets (⟨0, har⟩ :
      Fin ((MacroState.mStep nba s x).comps i).arity) = (s.comps i).leftChild nba ⟨0, harS⟩ x := by
    rw [show ((MacroState.mStep nba s x).comps i).sets = (s.comps i).stepSet nba x from rfl]
    change (s.comps i).stepSet nba x (⟨0, har⟩ : Fin ((s.comps i).arity * 2)) =
      (s.comps i).leftChild nba ⟨0, harS⟩ x
    have hsp0 : (s.comps i).stepSplit (⟨0, har⟩ : Fin ((s.comps i).arity * 2)) =
        ((⟨0, harS⟩ : Fin (s.comps i).arity), (⟨0, by omega⟩ : Fin 2)) := by
      simp only [MComponent.stepSplit]
      ext <;> simp [finProdFinEquiv]
    simp only [MComponent.stepSet]
    rw [hsp0]
    simp
  have hsetid1 : ((MacroState.mStep nba s x).comps i).sets (⟨1, har2⟩ :
      Fin ((MacroState.mStep nba s x).comps i).arity) = (s.comps i).rightChild nba ⟨0, harS⟩ x := by
    rw [show ((MacroState.mStep nba s x).comps i).sets = (s.comps i).stepSet nba x from rfl]
    change (s.comps i).stepSet nba x (⟨1, har2⟩ : Fin ((s.comps i).arity * 2)) =
      (s.comps i).rightChild nba ⟨0, harS⟩ x
    have hsp1 : (s.comps i).stepSplit (⟨1, har2⟩ : Fin ((s.comps i).arity * 2)) =
        ((⟨0, harS⟩ : Fin (s.comps i).arity), (⟨1, by omega⟩ : Fin 2)) := by
      simp only [MComponent.stepSplit]
      ext <;> simp [finProdFinEquiv]
    simp only [MComponent.stepSet]
    rw [hsp1]
    simp
  have he0r : (((MacroState.mStep nba s x).relocatedComp i).toPreSlice[0]'h0).r ≠ 0 := by
    rw [toPreSlice_getElem]
    simp only [StepState.relocatedComp]
    change (StepState.relocatedRank (MacroState.mStep nba s x) i
      (Fin.castSucc (⟨0, har⟩ : Fin ((MacroState.mStep nba s x).comps i).arity))).val ≠ 0
    rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
    exact hoff
  have hne : (((MacroState.mStep nba s x).relocatedComp i).toPreSlice[0]'h0).s.Nonempty ∨
      (((MacroState.mStep nba s x).relocatedComp i).toPreSlice[1]'h1).s.Nonempty := by
    rw [toPreSlice_getElem, toPreSlice_getElem]
    simp only [StepState.relocatedComp]
    change (StepState.relocatedSets (MacroState.mStep nba s x) i
        (Fin.castSucc (⟨0, har⟩ : Fin ((MacroState.mStep nba s x).comps i).arity))).Nonempty ∨
      (StepState.relocatedSets (MacroState.mStep nba s x) i
        (Fin.castSucc (⟨1, har2⟩ : Fin ((MacroState.mStep nba s x).comps i).arity))).Nonempty
    rw [StepState.relocatedSets_castSucc, StepState.relocatedSets_castSucc,
      Relocate.Scircle_eq_inter_prt, Relocate.Scircle_eq_inter_prt]
    rw [hsetid0, hsetid1]
    have hpos : (((s.comps i).leftChild nba ⟨0, harS⟩ x ∩ σ.prt i) ∪
        ((s.comps i).rightChild nba ⟨0, harS⟩ x ∩ σ.prt i)).Nonempty := by
      rw [← Set.union_inter_distrib_right, hun]
      exact hΔ
    exact Set.union_nonempty.mp hpos
  rw [hdecomp]
  exact prune_zero_not_red_of_two_head _ _ _ he0r hne

omit [Fintype Q] in
/-- The fresh rank of the left child at flat position `0` is `poolSize + offset i`. -/
lemma mStep_rank_zero (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (s : MacroState Q σ)
    (x : Symbol) (i : Fin σ.m) (harS : 0 < (s.comps i).arity)
    (harStep : 0 < ((MacroState.mStep nba s x).comps i).arity) :
    ((((MacroState.mStep nba s x).comps i).rank ⟨0, harStep⟩)).val
      = s.poolSize + s.offset i := by
  simp only [MacroState.mStep, MComponent.step]
  have hsp0 : (s.comps i).stepSplit (⟨0, harStep⟩ : Fin ((s.comps i).arity * 2)) =
      ((⟨0, harS⟩ : Fin (s.comps i).arity), (⟨0, by omega⟩ : Fin 2)) := by
    simp only [MComponent.stepSplit]
    ext <;> simp [finProdFinEquiv]
  simp only [MComponent.stepRank, hsp0]
  simp

/-- **`mPruneOf` rank-`0` not red under the settled-tuple hypothesis:** the
    relocated-component form of `mStep_relocatedComp_zero_not_red`, with the
    positivity and arity hypotheses discharged (`harStep` from `harS`,
    `hoff` from `mStep_rank_zero`). -/
lemma mPruneOf_zero_not_red_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (harS : 0 < (s.comps i).arity)
    (hΔ : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ σ.prt i).Nonempty)
    (hpool : s.poolSize + s.offset i ≠ 0) :
    0 ∉ (mPruneOf nba s x dec i).red := by
  have harStep : 0 < ((MacroState.mStep nba s x).comps i).arity := by
    have h : ((MacroState.mStep nba s x).comps i).arity = (s.comps i).arity * 2 := rfl
    omega
  have hoff : ((((MacroState.mStep nba s x).comps i).rank ⟨0, harStep⟩)).val ≠ 0 := by
    rw [mStep_rank_zero nba σ s x i harS harStep]; exact hpool
  rw [mPruneOf, mReloc]
  exact mStep_relocatedComp_zero_not_red nba σ s x i harS hΔ harStep hoff

end MacroState

end LeanNbadet.Determinize
