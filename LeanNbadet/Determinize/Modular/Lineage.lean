/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Dpa

/-!
# The lineage framework (M5 Layer 3)

The general-`m` completeness analysis needs to know how a tuple's tracked set
`Qt_i` evolves along the modular run, and that in the terminal tuple the
rank-`0` set's lineage is carried.  This module develops that infrastructure:

* `finalComp_Qt_eq` — the exact advance identity
  `Qt_i(n+1) = (setImage(Qt_i(n)) ∪ Wall) ∩ prt i`.

Thesis references: `opt` = `optimizations.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

/-- **The tracked-set advance identity:** the successor tuple's tracked set is
    the successor image of the current tracked set, unioned with the wrongly
    placed states `Wall`, restricted to the responsibility `prt i`. -/
lemma finalComp_Qt_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt =
      (nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer) ∩ σ.prt i := by
  have h1 : (finalComp nba s x dec σs i).Qt = ((mReloc nba s x).comps i).Qt :=
    Set.Subset.antisymm (finalComp_Qt_subset nba s x dec σs i)
      (mReloc_Qt_subset_finalComp nba s x dec σs i)
  rw [h1]
  simp only [mReloc, relocate]
  rw [StepState.relocatedComp_Qt]
  congr 1
  congr 1
  simp only [mStep]
  exact MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool _

/-- **Not-red means carried:** if a rank `r` of tuple `i`'s relocated component
    is not red at step `n`, then the rank-`r` set is a non-empty survivor in the
    pruned slice.  So `r ∉ red_i` eventually (the `TailComplete` conjunct) says
    the rank-`r` lineage is carried. -/
lemma not_red_mem_slice_of_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {r : ℕ} (hr : r ∈ (((mReloc nba s x).comps i).toPreSlice.map (·.r)))
    (h : r ∉ (mPruneOf nba s x dec i).red) :
    r ∈ (mPruneOf nba s x dec i).slice.map (·.r) := by
  by_contra hc
  refine h ((red_iff _ r).mpr ⟨?_, hc⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hmem := imgAlphaHat_mem_of_mem ((mReloc nba s x).comps i).toPreSlice e he
  rwa [her] at hmem

/-- **A non-empty relocated entry is not green:** if a non-empty entry of tuple
    `i`'s relocated pre-slice has rank `r`, then `r ∉ green_i`. -/
lemma mPruneOf_not_green_of_nonempty_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (e : PreEntry Q) (he : e ∈ ((mReloc nba s x).comps i).toPreSlice)
    (hne : e.s.Nonempty) {r : ℕ} (hr : e.r = r) :
    r ∉ (mPruneOf nba s x dec i).green :=
  not_green_of_nonempty_entry _ e he hne (toPreSlice_ranks_nodup _) hr

/-- **A non-empty right child is not green:** if the rank-`r` right child of
    tuple `i`'s component (at the step symbol `x`) has a state in `prt i`, then
    `r ∉ green_i` (the modular `k_not_green_of_rightChild_nonempty`). -/
lemma mPruneOf_not_green_of_rightChild_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (j : Fin (s.comps i).arity) {q : Q}
    (hq : q ∈ MComponent.rightChild nba (s.comps i) j x) (hqprt : q ∈ σ.prt i) :
    ((s.comps i).rank j : ℕ) ∉ (mPruneOf nba s x dec i).green := by
  set p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (⟨1, by omega⟩ : Fin 2)) with hp
  have hsplit : (s.comps i).stepSplit p = (j, (⟨1, by omega⟩ : Fin 2)) := by
    rw [hp, MComponent.stepSplit, Equiv.symm_apply_apply]
  have hset : ((mReloc nba s x).comps i).sets (Fin.castSucc p) =
      MComponent.rightChild nba (s.comps i) j x ∩ σ.prt i := by
    simp only [mReloc, relocate, StepState.relocatedComp, StepState.relocatedSets_castSucc,
      mStep, MComponent.step, MComponent.stepSet, hsplit, Relocate.Scircle_eq_inter_prt]
    simp
  have hrank : (((mReloc nba s x).comps i).rank (Fin.castSucc p)).val
      = ((s.comps i).rank j : ℕ) := by
    simp only [mReloc, relocate, StepState.relocatedComp, StepState.relocatedRank_castSucc,
      Fin.val_castLE, mStep, MComponent.step, MComponent.stepRank, hsplit]
    simp
  have hmem : (⟨MComponent.rightChild nba (s.comps i) j x ∩ σ.prt i,
      ((s.comps i).rank j : ℕ)⟩ : PreEntry Q) ∈ ((mReloc nba s x).comps i).toPreSlice := by
    rw [MComponent.toPreSlice]
    refine List.mem_ofFn.mpr ⟨Fin.castSucc p, ?_⟩
    rw [hset, hrank]
  have hne : (MComponent.rightChild nba (s.comps i) j x ∩ σ.prt i).Nonempty := ⟨q, hq, hqprt⟩
  exact mPruneOf_not_green_of_nonempty_entry nba σ s x dec i _ hmem hne rfl

/-! ## The rank-`r` slot (modular `kSlot`) -/

/-- The position of the rank-`r` entry in the pruned slice of tuple `i'` at
    step `t` (the modular analogue of `kSlot`). -/
noncomputable def mSlot (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.map
      (·.r)) :
    Fin ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.length) :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hr),
    by simpa [List.length_map] using (Classical.choose_spec (List.mem_iff_getElem.mp hr)).1⟩

/-- The slot's rank is `r`. -/
lemma mSlot_spec (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.map
      (·.r)) :
    ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get
      (mSlot nba σ σs dec w t i' r hr)).r = r := by
  have h := (Classical.choose_spec (List.mem_iff_getElem.mp hr)).2
  rw [List.getElem_map] at h
  rw [List.get_eq_getElem]
  exact h

end LeanNbadet.Determinize
