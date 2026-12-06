/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Prelim.Konig

/-!
# Correctness of the accepting-SCC breakpoint family

This file develops the correctness proof for the thesis breakpoint heuristic
with the combined rejecting/accepting store (`acceptingBreakpointFamily`).
The intended setup is a single tuple responsible for `A`, the union of all
accepting SCCs, whose states are all accepting; every other NBA state lives in
the background store.

The first layer proves the structural invariants: the relocation branches of
`acceptingBreakpointRelocateStore`, the exact tracked-set update, and the
tracking/reachability invariant for runs.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-! ## Relocation branches -/

/-- Exact tracked set after standard relocation. -/
lemma standardRelocate_Qt {poolSize : ℕ} (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).Qt = (c.Qt \ wrong) ∪ incoming := by
  ext q
  simp only [MComponent.Qt, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last =>
      right
      simpa only [standardRelocate_sets_last] using hj
    | cast j' =>
      left
      rw [standardRelocate_sets_castSucc] at hj
      exact ⟨⟨j', hj.1⟩, hj.2⟩
  · rintro (⟨⟨j, hq⟩, hnot⟩ | hin)
    · exact ⟨Fin.castSucc j, by
        rw [standardRelocate_sets_castSucc]
        exact ⟨hq, hnot⟩⟩
    · exact ⟨Fin.last c.arity, by rw [standardRelocate_sets_last]; exact hin⟩

/-- `removeWrong` keeps exactly the states outside the wrong set. -/
lemma removeWrong_Qt {poolSize poolSize' : ℕ} (hle : poolSize ≤ poolSize')
    (c : MComponent Q poolSize) (wrong : Set Q) :
    (MComponent.removeWrong hle c wrong).Qt = c.Qt \ wrong := by
  ext q
  simp only [MComponent.Qt, MComponent.removeWrong, Set.mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨j, hq, hnot⟩
    exact ⟨⟨j, hq⟩, hnot⟩
  · rintro ⟨⟨j, hq⟩, hnot⟩
    exact ⟨j, hq, hnot⟩

/-- At a breakpoint the relocated tuple is the incoming/background `A`-part. -/
lemma acceptingBreakpointRelocateStore_fst_Qt_of_empty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1.Qt = incoming ∪ (store ∩ A) := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_left hQt]
  dsimp only
  rw [standardRelocate_Qt, hQt]
  simp

/-- At a breakpoint the relocated component is the standard relocation of the
    stepped component with the incoming/background `A`-part appended. -/
lemma acceptingBreakpointRelocateStore_fst_of_empty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1
      = standardRelocate c wrong (incoming ∪ (store ∩ A)) freshRank poolSize'
          hfresh hle hpoolFresh (by rw [hQt]; exact Set.disjoint_empty _) := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_left hQt]

/-- Outside a breakpoint the relocated component is the stepped component with
    the wrong states removed. -/
lemma acceptingBreakpointRelocateStore_fst_of_nonempty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1 = MComponent.removeWrong hle c wrong := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_right hQt]

/-- Outside a breakpoint the relocated tuple is the stepped tuple minus wrong
    states. -/
lemma acceptingBreakpointRelocateStore_fst_Qt_of_nonempty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1.Qt = c.Qt \ wrong := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_right hQt]
  dsimp only
  exact removeWrong_Qt hle c wrong

/-- At a breakpoint the deferred set is empty. -/
lemma acceptingBreakpointRelocateStore_deferred_of_empty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2.1 = ∅ := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_left hQt]

/-- Outside a breakpoint wrong and incoming states are deferred to the store. -/
lemma acceptingBreakpointRelocateStore_deferred_of_nonempty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2.1 = wrong ∪ incoming := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_right hQt]

/-- At a breakpoint exactly the `A`-part of the store is released. -/
lemma acceptingBreakpointRelocateStore_released_of_empty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2.2 = store ∩ A := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_left hQt]

/-- Outside a breakpoint nothing is released. -/
lemma acceptingBreakpointRelocateStore_released_of_nonempty {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2.2 = ∅ := by
  unfold acceptingBreakpointRelocateStore
  rw [dite_eq_right hQt]

/-- The pre-slice of `removeWrong` is the old pre-slice with the wrong states
    removed and ranks unchanged. -/
lemma toPreSlice_removeWrong {poolSize poolSize' : ℕ} (hle : poolSize ≤ poolSize')
    (c : MComponent Q poolSize) (wrong : Set Q) :
    (MComponent.removeWrong hle c wrong).toPreSlice
      = c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)) := by
  rw [MComponent.toPreSlice, MComponent.toPreSlice, List.map_ofFn]
  exact List.ofFn_inj.mpr (by
    funext i
    rfl)

/-- The pre-slice of a standard relocation is the old pre-slice (with the
    wrong states removed, ranks unchanged) followed by the fresh incoming set. -/
lemma toPreSlice_standardRelocate (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).toPreSlice
      = (c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)))
        ++ [(⟨incoming, freshRank⟩ : PreEntry Q)] := by
  rw [MComponent.toPreSlice]
  change (List.ofFn (fun i : Fin (Nat.succ c.arity) =>
      (⟨(standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).sets i,
        ((standardRelocate c wrong incoming freshRank poolSize'
          hfresh hle hpoolFresh hin).rank i).val⟩ : PreEntry Q)))
    = (c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)))
        ++ [(⟨incoming, freshRank⟩ : PreEntry Q)]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · rw [MComponent.toPreSlice, List.map_ofFn, List.ofFn_inj]
    funext i
    simp [standardRelocate]
  · simp [standardRelocate]

/-! ## Tracking after relocation, prune and merge -/

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- Every state tracked after relocation survives pruning and merging. -/
lemma relocCompFam_Qt_subset_finalCompCFam (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    (s.relocCompFam p nba x i).Qt ⊆ (s.finalCompCFam p nba x dec σs i).Qt := by
  intro q hq
  have hq' : q ∈ ⋃ e ∈ (s.relocCompFam p nba x i).toPreSlice, (e : PreEntry Q).s := by
    have hq0 : q ∈ ⋃ j : Fin (s.relocCompFam p nba x i).toPreSlice.length,
        ((s.relocCompFam p nba x i).toPreSlice.get j).s := by
      rw [MacroState.toPreSlice_Qt]
      exact hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq0
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨List.get_mem _ _, hj⟩⟩
  have h2 : q ∈ ⋃ e ∈ (s.pruneCompFam p nba x dec i).slice, (e : PreEntry Q).s :=
    prune_preserves_union _ (dec := dec) hq'
  have h4 : q ∈ ⋃ e ∈ s.mergedFam p nba x dec σs i, (e : PreEntry Q).s := by
    by_cases hm : 0 < (s.pruneCompFam p nba x dec i).slice.length
    · rw [mergedPosFam s p nba x dec σs i hm]
      exact mergeSlice_union _ q h2
    · rw [mergedNegFam s p nba x dec σs i hm]
      exfalso
      have hnil : (s.pruneCompFam p nba x dec i).slice = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
      rw [hnil] at h2
      simp at h2
  rw [MComponent.Qt]
  change q ∈ ⋃ j : Fin (s.mergedFam p nba x dec σs i).length,
    ((s.mergedFam p nba x dec σs i).get j).s
  simp only [Set.mem_iUnion] at h4 ⊢
  obtain ⟨e, he, hqe⟩ := h4
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨⟨j, hj⟩, hqe⟩

end RawState

/-! ## The tracked-state invariant -/

namespace RawState

variable {σ : ModularSetup Q}

/-- All states represented by a raw state: the store plus every tuple. -/
def Tracked (s : RawState Q σ) : Set Q :=
  s.store ∪ ⋃ i, (s.comps i).Qt

@[simp] lemma mem_tracked {s : RawState Q σ} {q : Q} :
    q ∈ s.Tracked ↔ q ∈ s.store ∨ ∃ i : Fin σ.m, q ∈ (s.comps i).Qt := by
  simp [Tracked]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

omit [Fintype Q] in
/-- A stepped tuple state either survives relocation or is deferred. -/
lemma mem_relocCompFam_of_mem_step (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    {q : Q} (hq : q ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt) :
    q ∈ (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ∨
      q ∈ (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1 := by
  by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
  · exact absurd hq (by simp [hQt])
  · have hQt' : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := hQt
    have hfst := acceptingBreakpointRelocateStore_fst_Qt_of_nonempty A
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
      (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
      (s.SnewFam (acceptingBreakpointFamily σ A) nba x i) (s.stepStoreFam
        (acceptingBreakpointFamily σ A) nba x)
      (s.stepPool + i.val) (s.stepPool + σ.m)
      (by have := i.isLt; omega) (by omega) (by omega)
      (by
        rw [SnewFam]
        refine Set.disjoint_left.mpr ?_
        intro q hq hq'
        exact hq.2 hq')
      hQt'
    have hdef := acceptingBreakpointRelocateStore_deferred_of_nonempty A
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
      (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
      (s.SnewFam (acceptingBreakpointFamily σ A) nba x i) (s.stepStoreFam
        (acceptingBreakpointFamily σ A) nba x)
      (s.stepPool + i.val) (s.stepPool + σ.m)
      (by have := i.isLt; omega) (by omega) (by omega)
      (by
        rw [SnewFam]
        refine Set.disjoint_left.mpr ?_
        intro q hq hq'
        exact hq.2 hq')
      hQt'
    change q ∈ (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).1.Qt ∨
      q ∈ (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1
    rw [show (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).1.Qt
        = (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt
          \ s.WiFam (acceptingBreakpointFamily σ A) nba x i from hfst]
    by_cases hq' : q ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt
        \ s.WiFam (acceptingBreakpointFamily σ A) nba x i
    · exact Or.inl hq'
    · right
      rw [show (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1
          = s.WiFam (acceptingBreakpointFamily σ A) nba x i
            ∪ s.SnewFam (acceptingBreakpointFamily σ A) nba x i from hdef]
      exact Or.inl (by by_contra hqWi; exact hq' ⟨hq, hqWi⟩)

omit [Fintype Q] in
/-- The stepped component tracks every successor of a tracked tuple state. -/
lemma mem_stepCompFam_of_mem_comp (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') :
    q' ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
  rw [stepCompFam]
  change q' ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
    (s.offset i) s.stepPool _).Qt
  rw [MComponent.step_Qt]
  exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩

omit [Fintype Q] in
/-- The stepped store tracks every successor of a stored state. -/
lemma mem_stepStoreFam_of_mem_store (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) {q q' : Q}
    (hq : q ∈ s.store) (htr : nba.Tr q x q') :
    q' ∈ s.stepStoreFam (acceptingBreakpointFamily σ A) nba x := by
  rw [stepStoreFam]
  change q' ∈ nba.setImage s.store x ∩ (Set.univ : Set Q)
  rw [Set.inter_univ]
  exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩

omit [Fintype Q] in
/-- Released states are put into the relocated tuple. -/
lemma acceptingBreakpointRelocateStore_released_subset_fst {poolSize : ℕ} (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2.2 ⊆
    (acceptingBreakpointRelocateStore A c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1.Qt := by
  by_cases hQt : c.Qt = ∅
  · rw [acceptingBreakpointRelocateStore_released_of_empty A c wrong incoming store
      freshRank poolSize' hfresh hle hpoolFresh hin hQt,
      acceptingBreakpointRelocateStore_fst_Qt_of_empty A c wrong incoming store
      freshRank poolSize' hfresh hle hpoolFresh hin hQt]
    intro q hq
    exact Or.inr hq
  · rw [acceptingBreakpointRelocateStore_released_of_nonempty A c wrong incoming store
      freshRank poolSize' hfresh hle hpoolFresh hin hQt]
    exact Set.empty_subset _

omit [Fintype Q] in
/-- A stepped store state either stays in the store or is released into a tuple. -/
lemma mem_relocStateFam_store_or_comp_of_mem_stepStore (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol) {q : Q}
    (hq : q ∈ s.stepStoreFam (acceptingBreakpointFamily σ A) nba x) :
    q ∈ (s.relocStateFam (acceptingBreakpointFamily σ A) nba x).store ∨
      ∃ i : Fin σ.m, q ∈ (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
  classical
  by_cases hrel : q ∈ ⋃ i, (s.relocCompStoreFam
      (acceptingBreakpointFamily σ A) nba x i).2.2
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hrel
    exact Or.inr ⟨i, acceptingBreakpointRelocateStore_released_subset_fst A
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
      (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
      (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
      (s.stepPool + i.val) (s.stepPool + σ.m)
      (by have := i.isLt; omega) (by omega) (by omega)
      (by
        rw [SnewFam]
        refine Set.disjoint_left.mpr ?_
        intro q hq hq'
        exact hq.2 hq') hi⟩
  · left
    change q ∈ ((s.stepStoreFam (acceptingBreakpointFamily σ A) nba x \
        ⋃ i, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.2)
      ∪ ⋃ i, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1)
    exact Or.inl ⟨hq, hrel⟩

/-- **One-step tracking.** Every successor of a tracked state is tracked after
    the family transition (store plus all tuples). -/
lemma tracked_finalStepFam (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).Tracked := by
  rw [mem_tracked] at hq ⊢
  rcases hq with hstore | ⟨i, hi⟩
  · rcases mem_relocStateFam_store_or_comp_of_mem_stepStore nba s A x
      (mem_stepStoreFam_of_mem_store nba s A x hstore htr) with hnew | ⟨j, hj⟩
    · left
      exact hnew
    · right
      exact ⟨j, relocCompFam_Qt_subset_finalCompCFam
        (acceptingBreakpointFamily σ A) nba s x dec σs j hj⟩
  · have hstep := mem_stepCompFam_of_mem_comp nba s A x i hi htr
    rcases mem_relocCompFam_of_mem_step nba s A x i hstep with hcomp | hdef
    · right
      exact ⟨i, relocCompFam_Qt_subset_finalCompCFam
        (acceptingBreakpointFamily σ A) nba s x dec σs i hcomp⟩
    · left
      change q' ∈ ((s.stepStoreFam (acceptingBreakpointFamily σ A) nba x \
          ⋃ j, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x j).2.2)
        ∪ ⋃ j, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x j).2.1)
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hdef⟩)

omit [Fintype Q] in
/-- A breakpoint-tuple successor that stays in the tuple's responsibility set
    survives relocation into the same tuple. -/
lemma relocCompFamQtOfMemCompOfMemPrt (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (i : Fin σ.m) (hrule : p.component.ruleOf i = acceptingBreakpointComponentRule A)
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q')
    (hprt : q' ∈ σ.prt i) :
    q' ∈ (s.relocCompFam p nba x i).Qt := by
  have hstep : q' ∈ (s.stepCompFam p nba x i).Qt := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hrule,
      acceptingBreakpointComponentRule, MComponent.step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  have hQt : (s.stepCompFam p nba x i).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hstep⟩
  rw [RawState.relocCompFam_eq]
  simp only [hrule, acceptingBreakpointComponentRule]
  rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty A
    (s.stepCompFam p nba x i)
    (s.WiFam p nba x i)
    (s.SnewFam p nba x i)
    (s.stepStoreFam p nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m) (by have := i.isLt; omega) (by omega)
    (by omega) _ hQt]
  exact ⟨hstep, fun hqW => hqW.2 hprt⟩

omit [Fintype Q] in
/-- A standard-tuple successor that stays in the tuple's responsibility set
    survives relocation into the same tuple. -/
lemma relocCompFamQtOfMemCompOfMemPrtOfStandard (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (i : Fin σ.m)
    (hrule : p.component.ruleOf i = standardComponentRule) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    q' ∈ (s.relocCompFam p nba x i).Qt := by
  have hstep : q' ∈ (s.stepCompFam p nba x i).Qt := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hrule, standardComponentRule, MComponent.step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  rw [RawState.relocCompFam_eq]
  simp only [hrule, standardComponentRule]
  rw [standardRelocate_Qt (s.stepCompFam p nba x i)
    (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
  exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩

omit [Fintype Q] in
/-- In the mixed family (breakpoint at `i0`, standard elsewhere), a tracked
    successor that stays in tuple `i`'s responsibility set stays in tuple `i`. -/
lemma breakpointWithStandardFamily_relocCompFamQtOfMemCompOfMemPrt
    (nba : NA.Buchi Q Symbol) (i0 : Fin σ.m) (A : Set Q)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    q' ∈ (s.relocCompFam (breakpointWithStandardFamily σ i0 A) nba x i).Qt := by
  by_cases hi : i = i0
  · subst hi
    exact relocCompFamQtOfMemCompOfMemPrt _ nba s A x i
      (breakpointWithStandardFamily_ruleOf_self σ i A) hq htr hprt
  · exact relocCompFamQtOfMemCompOfMemPrtOfStandard _ nba s x i
      (breakpointWithStandardFamily_ruleOf_ne σ i0 i A hi) hq htr hprt

/-- Run tracking in the mixed family: a run that starts in tuple `i` and stays
    in `i`'s responsibility set is tracked by tuple `i` at every step. -/
lemma runFamMemCompOfMemPrt (nba : NA.Buchi Q Symbol)
    (i0 : Fin σ.m) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (s0 : RawState Q σ) (w : ωSequence Symbol)
    {u : ℕ → Q} (i : Fin σ.m) (h0 : u 0 ∈ (s0.comps i).Qt)
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (breakpointWithStandardFamily σ i0 A)
      nba dec σs s0 w n).comps i).Qt := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [RawState.runFam_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact RawState.breakpointWithStandardFamily_relocCompFamQtOfMemCompOfMemPrt
      nba i0 A _ (w n) i ih (hrun n) (hprt (n + 1))

/-- Run tracking in the all-breakpoint family: a run that starts in tuple `i`
    and stays in `i`'s responsibility set is tracked by tuple `i` at every
    step. -/
lemma runFamMemCompOfMemPrtBreakpoint (nba : NA.Buchi Q Symbol)
    (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (s0 : RawState Q σ) (w : ωSequence Symbol)
    {u : ℕ → Q} (i : Fin σ.m) (h0 : u 0 ∈ (s0.comps i).Qt)
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (acceptingBreakpointFamily σ A)
      nba dec σs s0 w n).comps i).Qt := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [RawState.runFam_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact RawState.relocCompFamQtOfMemCompOfMemPrt (acceptingBreakpointFamily σ A)
      nba _ A (w n) i rfl ih (hrun n) (hprt (n + 1))

omit [Fintype Q] in
/-- A state released from the store by a breakpoint tuple enters that tuple. -/
lemma relocCompFamQtOfReleased (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (i : Fin σ.m) (hrule : p.component.ruleOf i = acceptingBreakpointComponentRule A)
    {q : Q} (hq : q ∈ (s.relocCompStoreFam p nba x i).2.2) :
    q ∈ (s.relocCompFam p nba x i).Qt := by
  rw [RawState.relocCompStoreFam_eq] at hq
  rw [RawState.relocCompFam_eq]
  simp only [hrule, acceptingBreakpointComponentRule] at hq ⊢
  exact acceptingBreakpointRelocateStore_released_subset_fst A
    (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) _ hq

/-- The final (pruned and merged) tuple is contained in the relocated tuple. -/
lemma finalCompCFam_Qt_subset_relocCompFam (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    (s.finalCompCFam p nba x dec σs i).Qt ⊆ (s.relocCompFam p nba x i).Qt := by
  intro q hq
  rw [MComponent.Qt] at hq
  simp only [Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  have hmem : q ∈ ⋃ e ∈ s.mergedFam p nba x dec σs i, (e : PreEntry Q).s :=
    Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨List.get_mem _ _, hj⟩⟩
  have hprune : q ∈ ⋃ k : Fin (s.relocCompFam p nba x i).toPreSlice.length,
      ((s.relocCompFam p nba x i).toPreSlice.get k).s := by
    by_cases hm : 0 < (s.pruneCompFam p nba x dec i).slice.length
    · rw [mergedPosFam s p nba x dec σs i hm] at hmem
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨e, he, hqe⟩ := hmem
      rw [mergeSlice_eq, List.mem_ofFn] at he
      obtain ⟨g, rfl⟩ := he
      rw [mem_mergedEntry_s] at hqe
      obtain ⟨l, _, hl⟩ := hqe
      have hsub := prune_slice_entry_s_subset
        ((s.relocCompFam p nba x i).toPreSlice) (dec := dec) l
      exact hsub hl
    · rw [mergedNegFam s p nba x dec σs i hm] at hmem
      simp at hmem
  rw [← MacroState.toPreSlice_Qt (s.relocCompFam p nba x i)]
  exact hprune

/-! ## Predecessors of relocated states -/

omit [Fintype Q] in
/-- Wall membership comes from the stepped store or a stepped tuple. -/
lemma mem_stepStore_or_stepComp_of_mem_WallFam (A : Set Q)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) {q : Q}
    (hq : q ∈ s.WallFam (acceptingBreakpointFamily σ A) nba x) :
    q ∈ s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∨
      ∃ j, q ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x j).Qt := by
  dsimp only [WallFam, acceptingBreakpointFamily, backgroundStoreRule] at hq
  rcases hq with hq | hq
  · left
    exact hq.1
  · right
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    exact ⟨j, hj.1⟩

omit [Fintype Q] in
lemma SnewFam_subset_WallFam (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol) (i : Fin σ.m) :
    s.SnewFam (acceptingBreakpointFamily σ A) nba x i ⊆
      s.WallFam (acceptingBreakpointFamily σ A) nba x := by
  intro q hq
  rw [SnewFam] at hq
  exact hq.1.1

omit [Fintype Q] in
lemma WiFam_subset_stepCompFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) :
    s.WiFam p nba x i ⊆ (s.stepCompFam p nba x i).Qt := by
  intro q hq
  exact hq.1

omit [Fintype Q] in
/-- A stepped store state has a stored predecessor. -/
lemma exists_pred_of_mem_stepStoreFam (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) {q' : Q}
    (hq : q' ∈ s.stepStoreFam (acceptingBreakpointFamily σ A) nba x) :
    ∃ q ∈ s.store, nba.Tr q x q' := by
  rw [stepStoreFam] at hq
  change q' ∈ nba.setImage s.store x ∩ (Set.univ : Set Q) at hq
  rw [Set.inter_univ] at hq
  rwa [LTS.mem_setImage] at hq

omit [Fintype Q] in
/-- A stepped tuple state has a tuple predecessor. -/
lemma exists_pred_of_mem_stepCompFam (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m) {q' : Q}
    (hq : q' ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt) :
    ∃ q ∈ (s.comps i).Qt, nba.Tr q x q' := by
  rw [stepCompFam] at hq
  change q' ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
    (s.offset i) s.stepPool _).Qt at hq
  rw [MComponent.step_Qt] at hq
  rwa [LTS.mem_setImage] at hq

omit [Fintype Q] in
/-- A wall state has a tracked predecessor. -/
lemma exists_pred_of_mem_WallFam (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) {q' : Q}
    (hq : q' ∈ s.WallFam (acceptingBreakpointFamily σ A) nba x) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  rcases mem_stepStore_or_stepComp_of_mem_WallFam A nba s x hq with hstore | ⟨j, hj⟩
  · obtain ⟨q, hq, htr⟩ := exists_pred_of_mem_stepStoreFam nba s A x hstore
    exact ⟨q, mem_tracked.mpr (Or.inl hq), htr⟩
  · obtain ⟨q, hq, htr⟩ := exists_pred_of_mem_stepCompFam nba s A x j hj
    exact ⟨q, mem_tracked.mpr (Or.inr ⟨j, hq⟩), htr⟩

omit [Fintype Q] in
/-- The family relocation is exactly `acceptingBreakpointRelocateStore`. -/
lemma relocCompFam_eq_relocStore (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m) :
    s.relocCompFam (acceptingBreakpointFamily σ A) nba x i
      = (acceptingBreakpointRelocateStore A
          (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
          (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
          (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
          (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
          (s.stepPool + i.val) (s.stepPool + σ.m)
          (by have := i.isLt; omega) (by omega) (by omega)
          (by
            rw [SnewFam]
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            exact hq.2 hq')).1 := by
  rw [RawState.relocCompFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  rfl

omit [Fintype Q] in
/-- At a breakpoint exactly the `A`-part of the stepped store is released. -/
lemma relocCompStoreFam_released_of_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅) :
    (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.2 =
      s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A := by
  have hin : Disjoint (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompStoreFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  exact acceptingBreakpointRelocateStore_released_of_empty A _ _ _ _ _ _ _ _ _ hin hQt

omit [Fintype Q] in
/-- Outside a breakpoint nothing is released. -/
lemma relocCompStoreFam_released_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅) :
    (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.2 = ∅ := by
  have hin : Disjoint (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompStoreFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  exact acceptingBreakpointRelocateStore_released_of_nonempty A _ _ _ _ _ _ _ _ _ hin hQt

omit [Fintype Q] in
/-- Exact relocated tuple at a breakpoint. -/
lemma relocCompFam_Qt_of_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅) :
    (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt =
      s.SnewFam (acceptingBreakpointFamily σ A) nba x i
        ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A) := by
  have hin : Disjoint (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  exact acceptingBreakpointRelocateStore_fst_Qt_of_empty A
    (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
    (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
    (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
    (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

omit [Fintype Q] in
/-- Exact relocated tuple outside a breakpoint. -/
lemma relocCompFam_Qt_of_nonempty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅) :
    (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt =
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt
        \ s.WiFam (acceptingBreakpointFamily σ A) nba x i := by
  have hin : Disjoint (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  exact acceptingBreakpointRelocateStore_fst_Qt_of_nonempty A
    (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
    (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
    (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
    (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

omit [Fintype Q] in
/-- Deferred set at a breakpoint is empty. -/
lemma relocCompStoreFam_deferred_of_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅) :
    (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1 = ∅ := by
  have hin : Disjoint (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompStoreFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  exact acceptingBreakpointRelocateStore_deferred_of_empty A
    (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
    (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
    (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
    (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

omit [Fintype Q] in
/-- Deferred set outside a breakpoint is `wrong ∪ incoming`. -/
lemma relocCompStoreFam_deferred_of_nonempty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅) :
    (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1 =
      s.WiFam (acceptingBreakpointFamily σ A) nba x i
        ∪ s.SnewFam (acceptingBreakpointFamily σ A) nba x i := by
  have hin : Disjoint (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  rw [RawState.relocCompStoreFam_eq]
  unfold acceptingBreakpointFamily acceptingBreakpointComponentRule
  exact acceptingBreakpointRelocateStore_deferred_of_nonempty A
    (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
    (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
    (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
    (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

omit [Fintype Q] in
/-- A relocated tuple state has a tracked predecessor. -/
lemma exists_pred_of_mem_relocCompFam (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m) {q' : Q}
    (hq : q' ∈ (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
  · rw [RawState.relocCompFam_Qt_of_empty nba s A x i hQt] at hq
    rcases hq with hq | hq
    · exact exists_pred_of_mem_WallFam nba s A x
        (SnewFam_subset_WallFam nba s A x i hq)
    · obtain ⟨q, hq, htr⟩ := exists_pred_of_mem_stepStoreFam nba s A x hq.1
      exact ⟨q, mem_tracked.mpr (Or.inl hq), htr⟩
  · rw [relocCompFam_Qt_of_nonempty nba s A x i hQt] at hq
    obtain ⟨q, hq, htr⟩ := exists_pred_of_mem_stepCompFam nba s A x i hq.1
    exact ⟨q, mem_tracked.mpr (Or.inr ⟨i, hq⟩), htr⟩

/-- **One-step predecessor.** Every tracked state of the family successor has a
    tracked predecessor with the transition label. -/
lemma exists_pred_of_mem_finalStepFam (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {q' : Q}
    (hq : q' ∈ (s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).Tracked) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  rw [mem_tracked] at hq
  rcases hq with hstore | ⟨i, hi⟩
  · change q' ∈ ((s.stepStoreFam (acceptingBreakpointFamily σ A) nba x \
      ⋃ j, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x j).2.2)
      ∪ ⋃ j, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x j).2.1) at hstore
    rcases hstore with hstep | hdefer
    · obtain ⟨q, hq, htr⟩ := exists_pred_of_mem_stepStoreFam nba s A x hstep.1
      exact ⟨q, mem_tracked.mpr (Or.inl hq), htr⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hdefer
      by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x j).Qt = ∅
      · rw [relocCompStoreFam_deferred_of_empty nba s A x j hQt] at hj
        exact absurd hj (by simp)
      · rw [relocCompStoreFam_deferred_of_nonempty nba s A x j hQt] at hj
        rcases hj with hwrong | hincoming
        · obtain ⟨q, hq, htr⟩ := exists_pred_of_mem_stepCompFam nba s A x j
            (WiFam_subset_stepCompFam (acceptingBreakpointFamily σ A) nba s x j hwrong)
          exact ⟨q, mem_tracked.mpr (Or.inr ⟨j, hq⟩), htr⟩
        · exact exists_pred_of_mem_WallFam nba s A x
            (SnewFam_subset_WallFam nba s A x j hincoming)
  · have hrel := finalCompCFam_Qt_subset_relocCompFam
      (acceptingBreakpointFamily σ A) nba s x dec σs i hi
    exact exists_pred_of_mem_relocCompFam nba s A x i hrel

omit [Fintype Q] in
/-- The initial state of the breakpoint family tracks exactly the NBA start
    states. -/
lemma initFam_tracked (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (_A : Set Q) :
    (initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ).Tracked = nba.start := by
  ext q
  rw [mem_tracked]
  constructor
  · rintro (hstore | ⟨i, hi⟩)
    · exact hstore.1.1
    · have hhi : q ∈ nba.start ∩ σ.prt i := by
        simpa [initFam, MComponent.Qt] using hi
      exact hhi.1
  · intro hq
    by_cases hU : ∃ i : Fin σ.m, q ∈ σ.prt i
    · right
      obtain ⟨i, hi⟩ := hU
      refine ⟨i, ?_⟩
      simpa [initFam, MComponent.Qt] using (show q ∈ nba.start ∩ σ.prt i from ⟨hq, hi⟩)
    · left
      refine ⟨⟨hq, ?_⟩, Set.mem_univ _⟩
      intro hmem
      exact hU (Set.mem_iUnion.mp hmem)

end RawState

/-- The breakpoint DPA with the thesis-faithful 1-based parity encoding. -/
noncomputable def breakpointDPA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    DPA (RawState Q σ) Symbol where
  tr := fun s x => s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs
  start := RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ
  prio := fun s x => s.prioFamFaithful (acceptingBreakpointFamily σ A) nba x dec

@[simp] theorem breakpointDPA_run_apply [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (breakpointDPA nba σ A dec σs).run w n
      = RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, RawState.runFam_succ, ih]; rfl

@[simp] theorem breakpointDPA_prioSeq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (breakpointDPA nba σ A dec σs).prioSeq w n
      = RawState.prioFamFaithful
          ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
            (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n))
          (acceptingBreakpointFamily σ A) nba (w n) dec := by
  rw [DPA.prioSeq, breakpointDPA_run_apply]
  rfl

namespace BreakpointReach

variable {σ : ModularSetup Q} [Fintype Q]

/-- `ReachAt n q`: `q` is the endpoint of an NBA run prefix of length `n` from
    an initial state on the word `w`. -/
def ReachAt (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) (n : ℕ) (q : Q) : Prop :=
  ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
    (∀ k < n, nba.Tr (u k) (w k) (u (k + 1))) ∧ u n = q

/-- Every state tracked by the breakpoint family run is reachable. -/
theorem tracked_run_reach (nba : NA.Buchi Q Symbol) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q}
    (hq : q ∈ (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).Tracked) :
    ReachAt nba w n q := by
  induction n generalizing q with
  | zero =>
    refine ⟨fun _ => q, ?_, ?_, rfl⟩
    · have hinit : q ∈ (RawState.initFam
          (backgroundStoreRule (Set.univ : Set Q)) nba σ).Tracked := by
        simpa only [RawState.runFam_zero] using hq
      rwa [RawState.initFam_tracked nba σ A] at hinit
    · intro k hk
      omega
  | succ n ih =>
    have hq' : q ∈ ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).finalStepFam
        (acceptingBreakpointFamily σ A) nba (w n) dec σs).Tracked := by
      simpa only [RawState.runFam_succ] using hq
    obtain ⟨p, hp, htr⟩ := RawState.exists_pred_of_mem_finalStepFam nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec σs hq'
    obtain ⟨u, hu0, hustep, hun⟩ := ih hp
    refine ⟨fun k => if k ≤ n then u k else q, ?_, ?_, ?_⟩
    · simpa using hu0
    · intro k hk
      by_cases hkn : k < n
      · have h1 : k ≤ n := le_of_lt hkn
        have h2 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
        simpa [h1, h2] using hustep k hkn
      · have hk_eq : k = n := by omega
        subst k
        have h1 : n ≤ n := le_rfl
        have h2 : ¬ n + 1 ≤ n := by omega
        simpa [h1, h2, hun] using htr
    · have h : ¬ n + 1 ≤ n := by omega
      simp [h]

end BreakpointReach

/-! ## Pruning an empty prefix followed by one nonempty entry -/

/-- Leading empty entries are discarded by `pruneWalk`; if the last entry is
    nonempty, it survives with its own rank. -/
lemma pruneWalk_empties_append_singleton (ps : PreSlice Q) (e : PreEntry Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h : ∀ x ∈ ps, ¬ x.s.Nonempty) (he : e.s.Nonempty) :
    ∀ (tr : List ℕ) (acc : PruneWalkResult Q),
      (pruneWalk (ps ++ [e]) none tr acc).sliceRev
        = ⟨e.s, e.r⟩ :: acc.sliceRev := by
  induction ps with
  | nil =>
    intro tr acc
    simp only [List.nil_append, pruneWalk, he, ite_eq_left]
    rfl
  | cons x xs ih =>
    intro tr acc
    have hx : ¬ x.s.Nonempty := h x (by simp)
    simp only [List.cons_append, pruneWalk, ite_eq_right hx]
    exact ih (fun y hy => h y (by simp [hy])) (x.r :: tr) _

/-- The pruned slice of an all-empty prefix followed by one nonempty entry is
    exactly that entry, with its original rank. -/
lemma prune_slice_empties_append_singleton (ps : PreSlice Q) (e : PreEntry Q)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h : ∀ x ∈ ps, ¬ x.s.Nonempty) (he : e.s.Nonempty) :
    (prune (ps ++ [e])).slice.map (·.r) = [e.r] := by
  have hw := pruneWalk_empties_append_singleton ps e h he [] ⟨[], [], []⟩
  change ((pruneWalk (ps ++ [e]) none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse.map
    (·.r)) = [e.r]
  rw [hw]
  simp
/-- **Rank 0 is red after a breakpoint relocation.**  If the stepped component
    is empty but still carries rank 0, then the relocated tuple keeps that empty
    rank-0 entry and adds at most one fresh nonempty set.  `prune` therefore
    removes rank 0 and reports it in `red`. -/
lemma zero_mem_red_of_standardRelocate
    (c : MComponent Q poolSize) (wrong incoming : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅)
    {h0lt : 0 < poolSize} (h0 : (⟨0, h0lt⟩ : Fin poolSize) ∈ c.rankSet)
    (hfreshpos : 0 < freshRank) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (prune ((standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).toPreSlice)).red := by
  rw [toPreSlice_standardRelocate]
  have hemp : ∀ x ∈ c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)),
      ¬ x.s.Nonempty := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hse : e.s = ∅ := by
      rw [MComponent.toPreSlice] at he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      have hsub : c.sets j ⊆ c.Qt := Set.subset_iUnion (fun j => c.sets j) j
      rw [hQt] at hsub
      exact Set.subset_empty_iff.mp hsub
    simp [hse]
  obtain ⟨j, hj⟩ := h0
  have hmem : (⟨c.sets j \ wrong, (0:ℕ)⟩ : PreEntry Q)
      ∈ c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)) := by
    apply List.mem_map.mpr
    refine ⟨⟨c.sets j, (c.rank j).val⟩, ?_, ?_⟩
    · rw [MComponent.toPreSlice]
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    · simp [hj]
  have himg : 0 ∈ (pruneWalk
      (c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)) ++
        [(⟨incoming, freshRank⟩ : PreEntry Q)]) none [] ⟨[], [], []⟩).imgAlphaHat :=
    imgAlphaHat_mem_of_mem _ _ (List.mem_append_left _ hmem)
  rw [red_iff]
  refine ⟨himg, ?_⟩
  by_cases hinc : incoming.Nonempty
  · rw [prune_slice_empties_append_singleton _ _ hemp hinc]
    simpa using (Nat.ne_of_gt hfreshpos).symm
  · have hempty : ∀ x ∈ c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)) ++
        [(⟨incoming, freshRank⟩ : PreEntry Q)], ¬ x.s.Nonempty := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hemp x hx
      · simp only [List.mem_singleton] at hx
        subst hx
        simpa using hinc
    have hmap := prune_slice_map_s_eq_filter_nonempty
      (c.toPreSlice.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)) ++
        [(⟨incoming, freshRank⟩ : PreEntry Q)])
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by
      have := hempty x hx; simpa using this)] at hmap
    simp only [List.map_nil] at hmap
    have hslice : (prune (List.map (fun e => (⟨e.s \ wrong, e.r⟩ : PreEntry Q)) c.toPreSlice
        ++ [(⟨incoming, freshRank⟩ : PreEntry Q)])).slice = [] :=
      List.map_eq_nil_iff.mp hmap
    rw [hslice]
    simp


namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- A breakpoint whose stepped component still has rank 0 puts rank 0 into the
    tuple's red set. -/
lemma zero_mem_pruneCompFam_red_of_breakpoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅)
    {h0lt : 0 < s.stepPool}
    (h0 : (⟨0, h0lt⟩ : Fin s.stepPool)
      ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).rankSet) :
    0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).red := by
  have hfreshpos : 0 < s.stepPool + i.val := by omega
  have hin : Disjoint
      (s.SnewFam (acceptingBreakpointFamily σ A) nba x i
        ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A))
      (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
    rw [hQt]
    exact Set.disjoint_empty _
  have hred := zero_mem_red_of_standardRelocate
    (c := s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
    (wrong := s.WiFam (acceptingBreakpointFamily σ A) nba x i)
    (incoming := s.SnewFam (acceptingBreakpointFamily σ A) nba x i
      ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A))
    (freshRank := s.stepPool + i.val) (poolSize' := s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt h0 hfreshpos
  rw [pruneCompFam, pruneCompOf_eq]
  rw [relocCompFam_eq_relocStore]
  rw [acceptingBreakpointRelocateStore_fst_of_empty A _ _ _ _ _ _ _ _ _ _ hQt]
  exact hred

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- With the faithful encoding, a transition whose minimal event is a red
    rank 0 has priority 1. -/
lemma prioFamFaithful_eq_one_of_red_zero (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h0red : 0 ∈ s.redFam p nba x dec)
    (h0green : 0 ∉ s.greenFam p nba x dec) :
    s.prioFamFaithful p nba x dec = 1 := by
  classical
  have h0ev : 0 ∈ s.eventsFam p nba x dec := by
    rw [eventsFam]
    exact Set.mem_union_right _ h0red
  have hne : (s.eventsFam p nba x dec).Nonempty := ⟨0, h0ev⟩
  have hk : s.mKFam p nba x dec = 0 := by
    unfold mKFam
    rw [dite_eq_left hne]
    exact le_antisymm (Nat.sInf_le h0ev) (Nat.zero_le _)
  unfold prioFamFaithful
  rw [hk]
  simp only [h0green, ite_false]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- At a breakpoint the pruned slice is either empty or the single fresh
    restart set. -/
lemma pruneCompFam_slice_ranks_of_breakpoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅) :
    (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.map (·.r) = [] ∨
      (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.map (·.r)
        = [s.stepPool + i.val] := by
  rw [pruneCompFam, pruneCompOf_eq, relocCompFam_eq_relocStore]
  rw [acceptingBreakpointRelocateStore_fst_of_empty A _ _ _ _ _ _ _ _ _ _ hQt]
  rw [toPreSlice_standardRelocate]
  have hemp : ∀ y ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (acceptingBreakpointFamily σ A) nba x i, e.r⟩ : PreEntry Q)),
      ¬ y.s.Nonempty := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    have hse : e.s = ∅ := by
      rw [MComponent.toPreSlice] at he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      have hsub : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).sets j
          ⊆ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt :=
        Set.subset_iUnion
          (fun j => (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).sets j) j
      rw [hQt] at hsub
      exact Set.subset_empty_iff.mp hsub
    simp [hse]
  by_cases hinc : (s.SnewFam (acceptingBreakpointFamily σ A) nba x i
      ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A)).Nonempty
  · right
    rw [prune_slice_empties_append_singleton _ _ hemp hinc]
  · left
    have hempty : ∀ y ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (acceptingBreakpointFamily σ A) nba x i, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (acceptingBreakpointFamily σ A) nba x i
            ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A),
          s.stepPool + i.val⟩ : PreEntry Q)], ¬ y.s.Nonempty := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hemp y hy
      · simp only [List.mem_singleton] at hy
        subst hy
        simpa using hinc
    have hmap := prune_slice_map_s_eq_filter_nonempty
      ((s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (acceptingBreakpointFamily σ A) nba x i, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (acceptingBreakpointFamily σ A) nba x i
            ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A),
          s.stepPool + i.val⟩ : PreEntry Q)])
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by
      have := hempty x hx; simpa using this)] at hmap
    simp only [List.map_nil] at hmap
    have hslice : (prune ((s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (acceptingBreakpointFamily σ A) nba x i, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (acceptingBreakpointFamily σ A) nba x i
            ∪ (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A),
          s.stepPool + i.val⟩ : PreEntry Q)])).slice = [] :=
      List.map_eq_nil_iff.mp hmap
    rw [hslice]
    simp

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- At a breakpoint the breakpoint rule does not report rank 0 as green: the
    surviving slice is empty or the fresh restart set, whose rank is positive. -/
lemma zero_not_mem_breakpoint_green_of_breakpoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅)
    (h0lt : 0 < s.stepPool) :
    0 ∉ ((acceptingBreakpointComponentRule A).signals nba
      (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i)).1 := by
  intro hg
  simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
    at hg
  obtain ⟨e, he, her, _q, _hq, _hacc⟩ := hg
  have hslice := pruneCompFam_slice_ranks_of_breakpoint nba s A x dec i hQt
  have h0slice : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.map
      (·.r) := List.mem_map.mpr ⟨e, he, her⟩
  rcases hslice with hnil | hsingle
  · rw [hnil] at h0slice
    simp at h0slice
  · rw [hsingle] at h0slice
    simp only [List.mem_singleton] at h0slice
    omega

/-- In the single-tuple case, a breakpoint with rank 0 has no green rank 0. -/
lemma zero_not_mem_greenFam_of_breakpoint_single (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅)
    (h0lt : 0 < s.stepPool) :
    0 ∉ s.greenFam (acceptingBreakpointFamily σ A) nba x dec := by
  intro hg
  rw [greenFam_eq] at hg
  simp only [Set.mem_iUnion] at hg
  obtain ⟨j, hj⟩ := hg
  have hji : j = i := Fin.ext (by
    have hjlt := j.isLt
    have hilt := i.isLt
    omega)
  rw [hji] at hj
  exact zero_not_mem_breakpoint_green_of_breakpoint nba s A x dec i hQt h0lt hj

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- **Breakpoint priority is 1.**  In the single-tuple case, a breakpoint whose
    stepped component still carries rank 0 has faithful priority `1`. -/
lemma prioFamFaithful_eq_one_of_breakpoint_single (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅)
    {h0lt : 0 < s.stepPool}
    (h0 : (⟨0, h0lt⟩ : Fin s.stepPool)
      ∈ (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).rankSet) :
    s.prioFamFaithful (acceptingBreakpointFamily σ A) nba x dec = 1 := by
  apply prioFamFaithful_eq_one_of_red_zero
  · rw [redFam_eq]
    exact Set.mem_iUnion.mpr ⟨i, by
      simpa [acceptingBreakpointFamily, acceptingBreakpointComponentRule,
        deterministicComponentRule] using
        zero_mem_pruneCompFam_red_of_breakpoint nba s A x dec i hQt h0⟩
  · exact zero_not_mem_greenFam_of_breakpoint_single nba s A x dec i hσ hQt h0lt

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- The faithful encoding is green exactly at even priorities. -/
lemma even_prioFamFaithful_iff (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    Even (s.prioFamFaithful p nba x dec)
      ↔ s.mKFam p nba x dec ∈ s.greenFam p nba x dec := by
  classical
  unfold prioFamFaithful
  by_cases h : s.mKFam p nba x dec ∈ s.greenFam p nba x dec
  · simp only [h, ite_true]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨s.mKFam p nba x dec + 1, by omega⟩
  · simp only [h, ite_false]
    constructor
    · rintro ⟨t, ht⟩
      omega
    · intro hc
      exact False.elim hc

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]


end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- Every state in a pruned entry is tracked by the relocated tuple. -/
lemma pruneCompFam_entry_mem_reloc (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {e : PreEntry Q}
    (he : e ∈ (s.pruneCompFam p nba x dec i).slice) {q : Q} (hq : q ∈ e.s) :
    q ∈ (s.relocCompFam p nba x i).Qt := by
  let c := s.relocCompFam p nba x i
  have he' : e ∈ (prune c.toPreSlice).slice := by
    simpa only [pruneCompFam, c] using he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he'
  have hsub := prune_slice_entry_s_subset c.toPreSlice (dec := dec) ⟨k, hk⟩
  have hqpre : q ∈ ⋃ j : Fin c.toPreSlice.length, (c.toPreSlice.get j).s := by
    refine hsub ?_
    rw [List.get_eq_getElem, hget]
    exact hq
  rw [← MacroState.toPreSlice_Qt c]
  exact hqpre

/-- A state in the final tuple of the successor is reachable at the next time. -/
lemma reach_of_mem_finalCompFam_run (nba : NA.Buchi Q Symbol) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (i : Fin σ.m) {q : Q}
    (hq : q ∈ ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).finalCompCFam
        (acceptingBreakpointFamily σ A) nba (w n) dec σs i).Qt) :
    BreakpointReach.ReachAt nba w (n + 1) q := by
  have htrack : q ∈ ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).finalStepFam
        (acceptingBreakpointFamily σ A) nba (w n) dec σs).Tracked := by
    rw [mem_tracked]
    exact Or.inr ⟨i, hq⟩
  exact BreakpointReach.tracked_run_reach nba A dec σs w (n + 1)
    (by simpa only [runFam_succ] using htrack)

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

omit [Fintype Q] in
/-- Outside a breakpoint, with `prt i = univ`, the relocated pre-slice is the
    stepped pre-slice. -/
lemma relocCompFam_toPreSlice_eq_step_of_nonbreakpoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅) :
    (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice
      = (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice := by
  rw [relocCompFam_eq_relocStore]
  rw [acceptingBreakpointRelocateStore_fst_of_nonempty A
    (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i)
    (s.WiFam (acceptingBreakpointFamily σ A) nba x i)
    (s.SnewFam (acceptingBreakpointFamily σ A) nba x i)
    (s.stepStoreFam (acceptingBreakpointFamily σ A) nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [SnewFam]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq') hQt]
  rw [toPreSlice_removeWrong]
  have hw : s.WiFam (acceptingBreakpointFamily σ A) nba x i = ∅ := by
    simp [WiFam, hprt]
  rw [hw]
  simp

/-- A nonempty green set at a run step yields a reachable state at the next
    time. -/
lemma exists_reach_of_greenFam_run (nba : NA.Buchi Q Symbol) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ)
    (hgreen : (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).greenFam
        (acceptingBreakpointFamily σ A) nba (w n) dec)).Nonempty) :
    ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q := by
  obtain ⟨a, ha⟩ := hgreen
  rw [greenFam_eq] at ha
  simp only [Set.mem_iUnion] at ha
  obtain ⟨i, hi⟩ := ha
  rw [acceptingBreakpointFamily_ruleOf] at hi
  simp only [acceptingBreakpointComponentRule, deterministicComponentRule,
    Set.mem_ofPred_eq] at hi
  obtain ⟨e, he, _her, q, hq, _hacc⟩ := hi
  have hqreloc := pruneCompFam_entry_mem_reloc (acceptingBreakpointFamily σ A)
    nba (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
    (w n) dec i he hq
  have hqfinal := relocCompFam_Qt_subset_finalCompCFam (acceptingBreakpointFamily σ A)
    nba (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
    (w n) dec σs i hqreloc
  exact ⟨q, reach_of_mem_finalCompFam_run nba A dec σs w n i hqfinal⟩

end RawState

namespace BreakpointSound

open Filter

variable {Q Symbol : Type*}

/-- Reachability truncates to earlier times. -/
lemma reachAt_truncate (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    {n m : ℕ} {q : Q} (h : BreakpointReach.ReachAt nba w m q) (hn : n ≤ m) :
    ∃ q', BreakpointReach.ReachAt nba w n q' := by
  obtain ⟨u, hu0, hustep, hum⟩ := h
  refine ⟨u n, u, hu0, ?_, rfl⟩
  intro k hk
  exact hustep k (lt_of_lt_of_le hk hn)

/-- If a reachable state occurs at arbitrarily late times, then every time has
    a reachable state (truncate a longer run prefix). -/
lemma reachable_nonempty_all (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (hfreq : ∃ᶠ m in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q) :
    ∀ n, ∃ q : Q, BreakpointReach.ReachAt nba w n q := by
  intro n
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨m, hm, q, hq⟩ := hfreq n
  exact reachAt_truncate nba w hq hm

/-- Infinitely many reachable times yield an infinite NBA run on the word. -/
lemma exists_infinite_run_of_frequently_reach [Finite Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol)
    (hfreq : ∃ᶠ m in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      ∀ n, nba.Tr (u n) (w n) (u (n + 1)) := by
  obtain ⟨f, hfS, hfR⟩ := konig_finite
    (fun n => {q : Q | BreakpointReach.ReachAt nba w n q})
    (fun n q q' => nba.Tr q (w n) q')
    (reachable_nonempty_all nba w hfreq)
    (fun n => Set.toFinite _)
    (by
      intro i q' hq'
      obtain ⟨u, hu0, hustep, hum⟩ := hq'
      refine ⟨u i, ?_, ?_⟩
      · exact ⟨u, hu0, fun k hk => hustep k (Nat.lt_of_lt_of_le hk (Nat.le_succ i)), rfl⟩
      · simpa [hum] using hustep i (Nat.lt_succ_self i))
  refine ⟨f, ?_, hfR⟩
  obtain ⟨u, hu0, _hustep, hum⟩ := hfS 0
  simpa [hum] using hu0

/-- **Soundness of the breakpoint DPA for an all-accepting NBA.**  If every NBA
    state is accepting, any infinite run is accepting, so it suffices to turn
    infinitely many DPA green events into infinitely many reachable states and
    apply König's lemma. -/
theorem breakpointDPA_sound_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ)
    (h : ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨e, heven, hinf, _hmin⟩ := h
  have hgreenfreq : ∃ᶠ n in atTop, (((RawState.runFam (acceptingBreakpointFamily σ A)
      nba dec σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).greenFam
        (acceptingBreakpointFamily σ A) nba (w n) dec)).Nonempty := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    obtain ⟨n, hn, hpn⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpn' : RawState.prioFamFaithful
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        (acceptingBreakpointFamily σ A) nba (w n) dec = e := by
      rw [← breakpointDPA_prioSeq]
      exact hpn
    have heven' : Even (RawState.prioFamFaithful
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        (acceptingBreakpointFamily σ A) nba (w n) dec) := by
      rw [hpn']
      exact heven
    exact Set.nonempty_of_mem
      ((RawState.even_prioFamFaithful_iff (acceptingBreakpointFamily σ A) nba
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        (w n) dec).mp heven')
  have hreachfreq : ∃ᶠ n in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q :=
    hgreenfreq.mono (fun n hn => RawState.exists_reach_of_greenFam_run nba A dec σs w n hn)
  have hreachfreq' : ∃ᶠ m in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q := by
    rw [Filter.frequently_atTop] at hreachfreq ⊢
    intro N
    obtain ⟨n, hn, q, hq⟩ := hreachfreq (N + 1)
    exact ⟨n + 1, by omega, q, hq⟩
  obtain ⟨u, hu0, hustep⟩ := exists_infinite_run_of_frequently_reach nba w hreachfreq'
  refine ⟨u, ⟨hu0, hustep⟩, ?_⟩
  exact Filter.Frequently.of_forall (fun n => by simp [hacc])


end BreakpointSound

/-- Two-head green form: if the first entry has positive rank and is nonempty,
    and the second entry is an empty rank-0 entry, then rank `0` is green. -/
lemma prune_zero_green_of_two_head (e0 e1 : PreEntry Q) (rest : PreSlice Q)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (he0 : e0.r ≠ 0) (h : e0.s.Nonempty ∨ e1.s.Nonempty)
    (he1r : e1.r = 0) (he1 : ¬ e1.s.Nonempty) :
    0 ∈ (prune (e0 :: e1 :: rest)).green := by
  have hnotred := prune_zero_not_red_of_two_head e0 e1 rest he0 h
  have hhat : 0 ∈ (pruneWalk (e0 :: e1 :: rest) none [] ⟨[], [], []⟩).imgAlphaHat := by
    simpa [he1r] using imgAlphaHat_mem_of_mem (e0 :: e1 :: rest) e1
      (List.mem_cons_of_mem _ (List.mem_cons_self))
  rw [green_iff_in_slice_and_ranksAtEmpty]
  constructor
  · by_contra hs
    exact hnotred ((red_iff _ 0).mpr ⟨hhat, hs⟩)
  · have hmem := ranksAtEmpty_mem_of_empty (e0 :: e1 :: rest) e1
      (List.mem_cons_of_mem _ (List.mem_cons_self)) he1
    simpa [he1r] using hmem

/-- Two-head green form using the first two positions of a list. -/
lemma prune_zero_green_of_get_two (ps : PreSlice Q) (h2 : 2 ≤ ps.length)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0r : (ps.get ⟨0, by omega⟩).r ≠ 0)
    (hne : (ps.get ⟨0, by omega⟩).s.Nonempty ∨ (ps.get ⟨1, by omega⟩).s.Nonempty)
    (h1r : (ps.get ⟨1, by omega⟩).r = 0)
    (h1empty : ¬ (ps.get ⟨1, by omega⟩).s.Nonempty) :
    0 ∈ (prune ps).green := by
  obtain ⟨e0, e1, rest, hps⟩ : ∃ e0 e1 rest, ps = e0 :: e1 :: rest := by
    cases ps with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b rest => exact ⟨a, b, rest, rfl⟩
  subst hps
  exact prune_zero_green_of_two_head e0 e1 rest (by simpa using h0r)
    (by simpa using hne) (by simpa using h1r) (by simpa using h1empty)

namespace MComponent

variable {poolSize : ℕ}

lemma stepSplit_zero (c : MComponent Q poolSize) (h : 0 < c.arity) :
    c.stepSplit ⟨0, by omega⟩ = (⟨0, h⟩, (0 : Fin 2)) := by
  simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat]

lemma stepSplit_one (c : MComponent Q poolSize) (h : 0 < c.arity) :
    c.stepSplit ⟨1, by omega⟩ = (⟨0, h⟩, (1 : Fin 2)) := by
  simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat]

end MComponent

/-- On a total all-accepting NBA, the stepped component's pruned pre-slice has
    rank 0 green whenever the first set is nonempty and has rank 0. -/
lemma step_prune_green_zero (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < c.arity)
    (hne : (c.sets ⟨0, har⟩).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (prune (c.step nba x off poolSize' h).toPreSlice).green := by
  let s := c.step nba x off poolSize' h
  have h2 : 2 ≤ s.toPreSlice.length := by
    simp only [s, MComponent.toPreSlice_length, MComponent.step]
    omega
  apply prune_zero_green_of_get_two s.toPreSlice h2
  · -- first rank is the fresh positive rank
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_zero c har,
      Fin.val_zero, add_zero]
    have hpool : 0 < poolSize := by
      have := (c.rank ⟨0, har⟩).isLt
      omega
    simp only [ite_true]
    omega
  · -- first set is nonempty (left child of the leftmost set)
    left
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
      Fin.val_zero, ite_true]
    have hred := c.reducedSucc_zero_nonempty nba har x hne htotal
    simpa [MComponent.leftChild, hacc] using hred
  · -- second rank is the inherited rank 0
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_one c har]
    exact hr0
  · -- second set is the empty right child
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_one c har]
    simp [MComponent.rightChild, hacc]
/-- If the first tuple set is nonempty and has rank 0, and the NBA is total and
    all-accepting, then rank 0 is green in the family signal of that tuple. -/
lemma greenFam_zero_of_first_rank_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    0 ∈ s.greenFam (acceptingBreakpointFamily σ A) nba x dec := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨q', htr⟩ := htotal q x
    have hqQt : q ∈ (s.comps i).Qt := Set.mem_iUnion.mpr ⟨⟨0, har⟩, hq⟩
    have := RawState.mem_stepCompFam_of_mem_comp nba s A x i hqQt htr
    exact Set.Nonempty.ne_empty ⟨q', this⟩
  have hgreenStep :
      0 ∈ (prune (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice).green := by
    simpa only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using step_prune_green_zero nba (s.comps i) x (s.offset i)
      s.stepPool (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      hacc htotal har hne hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hgreenPrune : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).green := by
    rw [RawState.pruneCompFam, RawState.pruneCompOf_eq, hpre]
    exact hgreenStep
  have himg : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.map (·.r) :=
    (green_iff_in_slice_and_ranksAtEmpty _ 0).mp hgreenPrune |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp himg
  have hene : e.s.Nonempty := prune_keeps_nonempty _ e he
  obtain ⟨q, hq⟩ := hene
  have hqacc : q ∈ nba.accept := by rw [hacc]; exact Set.mem_univ q
  have hsig : 0 ∈ ((acceptingBreakpointComponentRule A).signals nba
      (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i)).1 := by
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
    exact ⟨e, he, her, q, hq, hqacc⟩
  rw [RawState.greenFam_eq]
  exact Set.mem_iUnion.mpr ⟨i, by simpa [acceptingBreakpointFamily_ruleOf] using hsig⟩


namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- If rank 0 is green, the faithful priority is exactly 2. -/
lemma prioFamFaithful_eq_two_of_green_zero (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h0green : 0 ∈ s.greenFam p nba x dec) :
    s.prioFamFaithful p nba x dec = 2 := by
  classical
  have h0ev : 0 ∈ s.eventsFam p nba x dec := by
    rw [eventsFam]
    exact Set.mem_union_left _ h0green
  have hne : (s.eventsFam p nba x dec).Nonempty := ⟨0, h0ev⟩
  have hk : s.mKFam p nba x dec = 0 := by
    unfold mKFam
    rw [dite_eq_left hne]
    exact le_antisymm (Nat.sInf_le h0ev) (Nat.zero_le _)
  unfold prioFamFaithful
  rw [hk]
  simp only [h0green, ite_true]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- Under the single-tuple all-accepting total invariant, the faithful priority
    at the state is exactly 2. -/
lemma prioFamFaithful_eq_two_of_first_rank_zero (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    s.prioFamFaithful (acceptingBreakpointFamily σ A) nba x dec = 2 :=
  RawState.prioFamFaithful_eq_two_of_green_zero _ _ _ _ _
    (greenFam_zero_of_first_rank_zero nba s A x dec i hprt hacc htotal har hne hr0)

end RawState
/-- **Completeness reduction for the total all-accepting case.**  If the
    first-position invariant holds at every step, the priority is constantly
    `2`, hence the breakpoint DPA accepts. -/
theorem breakpointDPA_accepts_of_invariant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hInv : ∀ n, ∃ har : 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).sets
            ⟨0, har⟩).Nonempty ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).rank
            ⟨0, har⟩).val = 0) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  have hprio : ∀ n, (breakpointDPA nba σ A dec σs).prioSeq w n = 2 := by
    intro n
    obtain ⟨har, hne, hr0⟩ := hInv n
    rw [breakpointDPA_prioSeq]
    exact RawState.prioFamFaithful_eq_two_of_first_rank_zero nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec i hprt hacc htotal har hne hr0
  refine ⟨2, ⟨1, by omega⟩, ?_, ?_⟩
  · exact Filter.Frequently.of_forall hprio
  · intro p hp hf
    obtain ⟨n, hn⟩ := hf.exists
    rw [hprio n] at hn
    omega

/-- The first pruned slot of a two-head pre-slice is the first set itself, with
    consolidated rank `0`. -/
lemma prune_slice_head_two_head (e0 e1 : PreEntry Q) (rest : PreSlice Q)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (he0 : e0.s.Nonempty) (he1 : ¬ e1.s.Nonempty) (he1r : e1.r = 0)
    (hdisj : (e0 :: e1 :: rest).Pairwise (fun a b => Disjoint a.s b.s)) :
    ∃ h0 : 0 < (prune (e0 :: e1 :: rest)).slice.length,
      ((prune (e0 :: e1 :: rest)).slice[0]'h0).s = e0.s ∧
      ((prune (e0 :: e1 :: rest)).slice[0]'h0).r = 0 := by
  have hlen : 0 < (e0 :: e1 :: rest).length := by simp
  obtain ⟨a, ha, has, ha0⟩ :=
    prune_slice_getElem_of_nonempty (e0 :: e1 :: rest) 0 hlen he0
  obtain ⟨e', he', hes, her⟩ :=
    prune_absorb_empty_rank_le (e0 :: e1 :: rest) 0 1 e0 e1
      (by simp) (by simp) (by omega)
      (by intro i hi0 hi1 x hx; exfalso; omega)
      he0 he1
  have he'r : e'.r = 0 := by omega
  obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp he'
  have hset : ((prune (e0 :: e1 :: rest)).slice[a]'ha).s
      = ((prune (e0 :: e1 :: rest)).slice[b]'hb).s := by
    rw [has, hbe]
    exact hes.symm
  have hab : a = b := prune_slice_set_injective _ hdisj a b ha hb hset
  have ha0' : a = 0 := by simpa using ha0
  have hb0 : b = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [ha0'] using ha
  · simpa [ha0'] using has
  · have hbr : ((prune (e0 :: e1 :: rest)).slice[b]'hb).r = 0 := by
      rw [hbe]
      exact he'r
    simpa [hb0] using hbr

/-- The first merged entry is nonempty and has rank `0` when the first input
    entry is nonempty with rank `0`. -/
lemma mergeSlice_head (ps : PreSlice Q) {k : ℕ} (σ : MergeSpec ps k) (hne : 0 < ps.length)
    (h0ne : (ps[0]'hne).s.Nonempty) (h0r : (ps[0]'hne).r = 0) :
    ∃ h0 : 0 < (mergeSlice ps σ).length,
      ((mergeSlice ps σ)[0]'h0).s.Nonempty ∧ ((mergeSlice ps σ)[0]'h0).r = 0 := by
  have hgrp0 : σ.grp ⟨0, hne⟩ = 0 := σ.start0
  have hlen : 0 < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := h0ne
    refine ⟨q, ?_⟩
    rw [mergeSlice_getElem σ ⟨0, by omega⟩ hlen]
    rw [mem_mergedEntry_s]
    exact ⟨⟨0, hne⟩, hgrp0, hq⟩
  · rw [mergeSlice_getElem σ ⟨0, by omega⟩ hlen]
    have hvK : (0:ℕ) ≤ k := Nat.zero_le k
    have := mergedEntry_rank_eq_of_member σ hvK ⟨0, hne⟩ h0r
    simpa [hgrp0] using this

/-- The identity merge strategy leaves the pruned slice unchanged. -/
lemma mergedFam_identity [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (hne : 0 < (s.pruneCompFam p nba x dec i).slice.length) :
    s.mergedFam p nba x dec (identityMergeStrategy Q) i
      = (s.pruneCompFam p nba x dec i).slice := by
  rw [RawState.mergedPosFam s p nba x dec (identityMergeStrategy Q) i hne]
  exact mergeSlice_identity hne

/-- The first final-tuple entry is nonempty with rank 0 if the first pruned
    entry is, under the identity merge strategy. -/
lemma finalCompCFam_head_identity [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    {h0 : 0 < (s.pruneCompFam p nba x dec i).slice.length}
    (hne : ((s.pruneCompFam p nba x dec i).slice[0]'h0).s.Nonempty)
    (hr : ((s.pruneCompFam p nba x dec i).slice[0]'h0).r = 0) :
    ∃ har : 0 < (s.finalCompCFam p nba x dec (identityMergeStrategy Q) i).arity,
      ((s.finalCompCFam p nba x dec (identityMergeStrategy Q) i).sets ⟨0, har⟩).Nonempty ∧
      ((s.finalCompCFam p nba x dec (identityMergeStrategy Q) i).rank ⟨0, har⟩).val = 0 := by
  have hmerged := mergedFam_identity p nba s x dec i h0
  have hlen : 0 < (s.mergedFam p nba x dec (identityMergeStrategy Q) i).length := by
    rw [hmerged]; exact h0
  refine ⟨by simp [RawState.finalCompCFam, RawState.finalCompCOf, hlen], ?_, ?_⟩
  · change ((s.mergedFam p nba x dec (identityMergeStrategy Q) i).get ⟨0, hlen⟩).s.Nonempty
    simpa [hmerged, List.get_eq_getElem] using hne
  · have hr0e : ((s.mergedFam p nba x dec (identityMergeStrategy Q) i)[0]'(by
        simp [hlen])).r = 0 := by
      simpa [hmerged] using hr
    simp [RawState.finalCompCFam, RawState.finalCompCOf, rankShift, hr0e,
      List.sum_ofFn]

/-- First-pruned-slot form of the two-head lemma, using the first two list
    positions. -/
lemma prune_slice_head_get_two (ps : PreSlice Q) (h2 : 2 ≤ ps.length)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0ne : (ps.get ⟨0, by omega⟩).s.Nonempty)
    (h1empty : ¬ (ps.get ⟨1, by omega⟩).s.Nonempty)
    (h1r : (ps.get ⟨1, by omega⟩).r = 0)
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    ∃ h0 : 0 < (prune ps).slice.length,
      ((prune ps).slice.get ⟨0, h0⟩).s = (ps.get ⟨0, by omega⟩).s ∧
      ((prune ps).slice.get ⟨0, h0⟩).r = 0 := by
  obtain ⟨e0, e1, rest, hps⟩ : ∃ e0 e1 rest, ps = e0 :: e1 :: rest := by
    cases ps with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b rest => exact ⟨a, b, rest, rfl⟩
  subst hps
  have h := prune_slice_head_two_head e0 e1 rest (by simpa using h0ne)
    (by simpa using h1empty) (by simpa using h1r) (by simpa using hdisj)
  simpa [List.get_eq_getElem] using h

/-- On a total all-accepting NBA, the first pruned entry of the step is the
    leftmost left child, nonempty, with consolidated rank `0`. -/
lemma step_prune_head (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < c.arity)
    (hne : (c.sets ⟨0, har⟩).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∃ h0 : 0 < (prune (c.step nba x off poolSize' h).toPreSlice).slice.length,
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).s.Nonempty ∧
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).r = 0 := by
  let s := c.step nba x off poolSize' h
  have h2 : 2 ≤ s.toPreSlice.length := by
    simp only [s, MComponent.toPreSlice_length, MComponent.step]
    omega
  obtain ⟨h0, hs, hr⟩ := prune_slice_head_get_two s.toPreSlice h2
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
        Fin.val_zero, ite_true]
      have hred := c.reducedSucc_zero_nonempty nba har x hne htotal
      simpa [MComponent.leftChild, hacc] using hred)
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_one c har]
      simp [MComponent.rightChild, hacc])
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_one c har]
      exact hr0)
    (by simpa only [s] using toPreSlice_pairwise_disjoint s)
  refine ⟨h0, ?_, hr⟩
  rw [hs]
  rw [List.get_eq_getElem, toPreSlice_getElem]
  simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
    Fin.val_zero, ite_true]
  have hred := c.reducedSucc_zero_nonempty nba har x hne htotal
  simpa [MComponent.leftChild, hacc] using hred


lemma step_prune_head_of_left (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ)
    (har : 0 < c.arity)
    (hleft : (c.leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∃ h0 : 0 < (prune (c.step nba x off poolSize' h).toPreSlice).slice.length,
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).s.Nonempty ∧
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).r = 0 := by
  let s := c.step nba x off poolSize' h
  have h2 : 2 ≤ s.toPreSlice.length := by
    simp only [s, MComponent.toPreSlice_length, MComponent.step]
    omega
  obtain ⟨h0, hs, hr⟩ := prune_slice_head_get_two s.toPreSlice h2
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
        Fin.val_zero, ite_true]
      exact hleft)
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_one c har]
      simp [MComponent.rightChild, hacc])
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_one c har]
      exact hr0)
    (by simpa only [s] using toPreSlice_pairwise_disjoint s)
  refine ⟨h0, ?_, hr⟩
  rw [hs]
  rw [List.get_eq_getElem, toPreSlice_getElem]
  simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
    Fin.val_zero, ite_true]
  exact hleft

/-- The first final-tuple entry is nonempty with rank 0 if the first pruned
    entry is, for an arbitrary merge strategy. -/
lemma finalCompCFam_head [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    {h0 : 0 < (s.pruneCompFam p nba x dec i).slice.length}
    (hne : ((s.pruneCompFam p nba x dec i).slice[0]'h0).s.Nonempty)
    (hr : ((s.pruneCompFam p nba x dec i).slice[0]'h0).r = 0) :
    ∃ har : 0 < (s.finalCompCFam p nba x dec σs i).arity,
      ((s.finalCompCFam p nba x dec σs i).sets ⟨0, har⟩).Nonempty ∧
      ((s.finalCompCFam p nba x dec σs i).rank ⟨0, har⟩).val = 0 := by
  have hmerged := RawState.mergedPosFam s p nba x dec σs i h0
  obtain ⟨hm, hms, hmr⟩ := mergeSlice_head
    (s.pruneCompFam p nba x dec i).slice
    (σs.choose (s.pruneCompFam p nba x dec i).slice (s.mKFam p nba x dec)
      (s.greenFam p nba x dec) h0) h0 hne hr
  have hlen : 0 < (s.mergedFam p nba x dec σs i).length := by
    rw [hmerged]
    exact hm
  refine ⟨by simp [RawState.finalCompCFam, RawState.finalCompCOf, hlen], ?_, ?_⟩
  · change ((s.mergedFam p nba x dec σs i).get ⟨0, hlen⟩).s.Nonempty
    simpa [hmerged, List.get_eq_getElem] using hms
  · have hr0e : ((s.mergedFam p nba x dec σs i)[0]'(by simp [hlen])).r = 0 := by
      simpa [hmerged] using hmr
    simp [RawState.finalCompCFam, RawState.finalCompCOf, rankShift, hr0e,
      List.sum_ofFn]


/-- Preservation of the first-position invariant for one transition, under the
    identity merge strategy. -/
lemma first_inv_finalStep [Fintype Q] (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    ∃ har' : 0 < ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec
        σs).comps i).arity,
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).sets
        ⟨0, har'⟩).Nonempty ∧
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).rank
        ⟨0, har'⟩).val = 0 := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨q', htr⟩ := htotal q x
    have hqQt : q ∈ (s.comps i).Qt := Set.mem_iUnion.mpr ⟨⟨0, har⟩, hq⟩
    have := RawState.mem_stepCompFam_of_mem_comp nba s A x i hqQt htr
    exact Set.Nonempty.ne_empty ⟨q', this⟩
  obtain ⟨h0, hs, hr⟩ := step_prune_head nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    hacc htotal har hne hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hhead :
      ∃ h0' : 0 < (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length,
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).s.Nonempty ∧
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).r = 0 := by
    simpa [RawState.pruneCompFam, hpre] using ⟨h0, hs, hr⟩
  obtain ⟨h0', hs', hr'⟩ := hhead
  simpa only [RawState.finalStepFam, RawState.finalStepOf] using
    finalCompCFam_head (acceptingBreakpointFamily σ A) nba s x dec σs i
      (h0 := h0') hs' hr'


lemma first_inv_finalStep_of_left [Fintype Q] (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (har : 0 < (s.comps i).arity)
    (hleft : ((s.comps i).leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    ∃ har' : 0 < ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec
        σs).comps i).arity,
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).sets
        ⟨0, har'⟩).Nonempty ∧
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).rank
        ⟨0, har'⟩).val = 0 := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hleft
    have h0lt : 0 < (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).arity := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
        acceptingBreakpointComponentRule, MComponent.step]
      omega
    refine Set.Nonempty.ne_empty ⟨q, Set.mem_iUnion.mpr ⟨⟨0, h0lt⟩, ?_⟩⟩
    change q ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool _).sets ⟨0, h0lt⟩
    simp only [MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero (s.comps i) har,
      Fin.val_zero, ite_true]
    exact hq
  obtain ⟨h0, hs, hr⟩ := step_prune_head_of_left nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    hacc har hleft hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hhead :
      ∃ h0' : 0 < (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length,
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).s.Nonempty ∧
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).r = 0 := by
    simpa [RawState.pruneCompFam, hpre] using ⟨h0, hs, hr⟩
  obtain ⟨h0', hs', hr'⟩ := hhead
  simpa only [RawState.finalStepFam, RawState.finalStepOf] using
    finalCompCFam_head (acceptingBreakpointFamily σ A) nba s x dec σs i
      (h0 := h0') hs' hr'

/-- The first-position invariant holds at every step of the run, under identity
    merge, for a total all-accepting NBA with nonempty start. -/
lemma first_inv_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstart : nba.start.Nonempty) :
    ∀ n, ∃ har : 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec
        σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
          nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec
          σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
            nba σ) w n).comps i).sets ⟨0, har⟩).Nonempty ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec
          σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
            nba σ) w n).comps i).rank ⟨0, har⟩).val = 0 := by
  intro n
  induction n with
  | zero =>
    have hi0 : i.val = 0 := by
      have := i.isLt
      omega
    refine ⟨by simp [RawState.initFam], ?_, ?_⟩
    · simpa [RawState.initFam, hprt] using hstart
    · simp [RawState.initFam, hi0]
  | succ n ih =>
    obtain ⟨har, hne, hr0⟩ := ih
    have hnext := first_inv_finalStep nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec σs i (hprt i) hacc htotal har hne hr0
    simpa only [RawState.runFam_succ] using hnext

/-- Completeness on the total all-accepting class with identity merge: the
    breakpoint DPA accepts every word (the NBA accepts every word because it is
    total, all-accepting, and has a nonempty start). -/
theorem breakpointDPA_accepts_of_total_all_accept [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstart : nba.start.Nonempty) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  refine breakpointDPA_accepts_of_invariant nba σ A dec σs w i
    (hprt i) hacc htotal ?_
  intro n
  exact first_inv_run nba σ A dec σs w i hσ hprt hacc htotal hstart n

/-- **Language theorem for the breakpoint heuristic on the total all-accepting
    class (identity merge).**  The breakpoint DPA recognizes exactly the NBA
    language. -/
theorem breakpointDPA_language_total_all_accept [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstart : nba.start.Nonempty) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w
      ↔ ωAcceptor.Accepts nba w := by
  constructor
  · exact BreakpointSound.breakpointDPA_sound_of_all_accept nba σ A dec σs w hacc
  · intro _h
    exact breakpointDPA_accepts_of_total_all_accept nba σ A dec σs w i hσ hprt hacc
      htotal hstart


/-- **Completeness from an eventually-holding invariant.**  It is enough that
    the first-position invariant holds eventually; then the priority sequence
    is eventually `2` and the DPA accepts. -/
theorem breakpointDPA_accepts_of_eventually_invariant [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hInv : ∀ᶠ n in Filter.atTop, ∃ har : 0 < ((RawState.runFam
        (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).sets
            ⟨0, har⟩).Nonempty ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).rank
            ⟨0, har⟩).val = 0) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hInv
  have hprio : ∀ n, N ≤ n → (breakpointDPA nba σ A dec σs).prioSeq w n = 2 := by
    intro n hn
    obtain ⟨har, hne, hr0⟩ := hN n hn
    rw [breakpointDPA_prioSeq]
    exact RawState.prioFamFaithful_eq_two_of_first_rank_zero nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec i hprt hacc htotal har hne hr0
  have hev : ∀ᶠ n in Filter.atTop, (breakpointDPA nba σ A dec σs).prioSeq w n = 2 :=
    Filter.eventually_atTop.mpr ⟨N, hprio⟩
  refine ⟨2, ⟨1, by omega⟩, hev.frequently, ?_⟩
  intro p hp hf
  rw [Filter.frequently_atTop] at hf
  obtain ⟨n, hn, hpn⟩ := hf N
  rw [hprio n hn] at hpn
  omega

namespace MergeSpec

/-- The number of merged groups is at most the number of input entries. -/
lemma grpMax_succ_le_length {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    σ.grpMax + 1 ≤ ps.length := by
  have hle : ∀ (n : ℕ) (h : n < ps.length), σ.grp ⟨n, h⟩ ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h
      have h0' : σ.grp ⟨0, h⟩ = 0 := σ.start0
      omega
    | succ m ih =>
      intro h
      have hm : m < ps.length := by omega
      have hskip' : σ.grp ⟨m + 1, h⟩ ≤ σ.grp ⟨m, hm⟩ + 1 := σ.noSkip ⟨m, hm⟩ h
      have hprev := ih hm
      omega
  have hL : (ps.length - 1 : ℕ) < ps.length := by have := σ.ps_ne; omega
  have hgm : σ.grpMax = σ.grp ⟨ps.length - 1, hL⟩ := rfl
  have hleL := hle (ps.length - 1) hL
  omega

end MergeSpec

/-- Pruning never increases the number of entries: empty entries are dropped
    and adjacent blocks are consolidated. -/
lemma prune_slice_length_le (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    (prune ps).slice.length ≤ ps.length := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hlen : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hmap
    simpa using this
  rw [hlen]
  exact List.length_filter_le _ _

/-- In a list of even length whose odd positions are empty, at most half the
    entries are nonempty. -/
lemma filter_nonempty_length_le_of_odd_empty (n : ℕ) :
    ∀ (ps : PreSlice Q) [_dec : ∀ s : Set Q, Decidable s.Nonempty],
      ps.length = 2 * n →
      (∀ j (hj : j < ps.length), j % 2 = 1 → ¬ (ps[j]'hj).s.Nonempty) →
      (ps.filter (·.s.Nonempty)).length ≤ n := by
  induction n with
  | zero =>
    intro ps _ hlen _
    have hnil : ps = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    simp
  | succ n ih =>
    intro ps _ hlen hodd
    cases ps with
    | nil => simp at hlen
    | cons a ps =>
      cases ps with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        omega
      | cons b rest =>
        have hb' : ¬ b.s.Nonempty := hodd 1 (by simp) (by norm_num)
        have hlen' : rest.length = 2 * n := by
          simp only [List.length_cons] at hlen
          omega
        have hodd' : ∀ j (hj : j < rest.length), j % 2 = 1 →
            ¬ (rest[j]'hj).s.Nonempty := by
          intro j hj hp
          have hpos : j + 2 < (a :: b :: rest).length := by simp; omega
          have hpar : (j + 2) % 2 = 1 := by
            rw [Nat.add_mod]
            simp [hp]
          have := hodd (j + 2) hpos hpar
          simpa using this
        have ih' := ih rest hlen' hodd'
        have hfilter : (a :: b :: rest).filter (·.s.Nonempty)
            = (if a.s.Nonempty then [a] else []) ++ rest.filter (·.s.Nonempty) := by
          have hb_bool : decide b.s.Nonempty = false := by simpa using hb'
          rw [List.filter_cons, List.filter_cons]
          simp only [hb_bool]
          by_cases ha : decide a.s.Nonempty = true
          · rw [ite_eq_left ha]
            have ha' : a.s.Nonempty := by simpa using ha
            simp [ha']
          · rw [ite_eq_right ha]
            have ha' : ¬ a.s.Nonempty := by simpa using ha
            simp [ha']
        rw [hfilter]
        have hbound : ((if a.s.Nonempty then [a] else []) ++ rest.filter
            (·.s.Nonempty)).length ≤ 1 + (rest.filter (·.s.Nonempty)).length := by
          by_cases ha : a.s.Nonempty <;> simp [ha]
        omega

/-- Under an all-accepting NBA, only the even (left-child) positions of a step
    pre-slice can be nonempty. -/
lemma step_preSlice_filter_nonempty_length_le (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (hacc : nba.accept = Set.univ)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ((c.step nba x off poolSize' h).toPreSlice.filter (·.s.Nonempty)).length
      ≤ c.arity := by
  apply filter_nonempty_length_le_of_odd_empty (n := c.arity)
  · simp only [MComponent.toPreSlice_length, MComponent.step]
    omega
  · intro j hj hp
    have hj2 : j < c.arity * 2 := by
      simpa only [MComponent.toPreSlice_length, MComponent.step] using hj
    have hpar : (c.stepSplit ⟨j, hj2⟩).2.val = 1 := by
      have hmod : (c.stepSplit ⟨j, hj2⟩).2.val = j % 2 := rfl
      omega
    have hne : ¬ (c.stepSplit ⟨j, hj2⟩).2.val = 0 := by omega
    have hentry : (c.step nba x off poolSize' h).toPreSlice[j]'hj =
        (⟨c.rightChild nba (c.stepSplit ⟨j, hj2⟩).1 x,
          ((c.step nba x off poolSize' h).rank ⟨j, hj2⟩).val⟩ : PreEntry Q) := by
      rw [toPreSlice_getElem]
      simp only [MComponent.step, MComponent.stepSet, hne, ite_false]
    rw [hentry]
    simp [MComponent.rightChild, hacc]

/-- The final tuple arity is at most the pruned slice length. -/
lemma finalCompCFam_arity_le_prune [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    (s.finalCompCFam p nba x dec σs i).arity
      ≤ (s.pruneCompFam p nba x dec i).slice.length := by
  change (s.mergedFam p nba x dec σs i).length
    ≤ (s.pruneCompFam p nba x dec i).slice.length
  by_cases h : 0 < (s.pruneCompFam p nba x dec i).slice.length
  · have hmerged := RawState.mergedPosFam s p nba x dec σs i h
    rw [hmerged, mergeSlice_length]
    exact MergeSpec.grpMax_succ_le_length _
  · have hmerged := RawState.mergedNegFam s p nba x dec σs i h
    rw [hmerged]
    simp

/-- The pruned slice length is the number of nonempty pre-slice entries. -/
lemma prune_slice_length_eq_filter (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have := congrArg List.length hmap
  simpa using this

/-- With all responsibilities `univ` and an empty store, the incoming set is
    empty. -/
lemma SnewFam_eq_empty_of_prt_univ (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅) :
    s.SnewFam (acceptingBreakpointFamily σ A) nba x i = ∅ := by
  have himg : nba.setImage s.store x = ∅ := by
    rw [hstore, Set.eq_empty_iff_forall_notMem]
    intro q hq
    rw [LTS.mem_setImage] at hq
    obtain ⟨p, hp, _⟩ := hq
    exact hp
  have hstepStore : s.stepStoreFam (acceptingBreakpointFamily σ A) nba x = ∅ := by
    simp [RawState.stepStoreFam, RawState.stepStoreOf, himg]
  unfold RawState.SnewFam RawState.WallFam
  rw [hstepStore]
  simp [RawState.WiFam, hprt, acceptingBreakpointFamily, backgroundStoreRule_carrier]

/-- With an empty store the stepped background store is empty. -/
lemma stepStoreFam_eq_empty_of_store_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (hstore : s.store = ∅) :
    s.stepStoreFam (acceptingBreakpointFamily σ A) nba x = ∅ := by
  have himg : nba.setImage s.store x = ∅ := by
    rw [hstore, Set.eq_empty_iff_forall_notMem]
    intro q hq
    rw [LTS.mem_setImage] at hq
    obtain ⟨p, hp, _⟩ := hq
    exact hp
  simp [RawState.stepStoreFam, RawState.stepStoreOf, himg]

/-- Under `prt i = univ`, an empty store, and all-accepting `accept = univ`,
    the relocated pre-slice has at most the old arity many nonempty entries. -/
lemma relocCompFam_filter_length_le_arity (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅)
    (hacc : nba.accept = Set.univ) :
    ((s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.filter
      (·.s.Nonempty)).length ≤ (s.comps i).arity := by
  by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
  · have hstep := step_preSlice_filter_nonempty_length_le nba (s.comps i) x
      (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      hacc
    have hwrong : s.WiFam (acceptingBreakpointFamily σ A) nba x i = ∅ := by
      simp [RawState.WiFam, hprt i]
    have hsn := SnewFam_eq_empty_of_prt_univ nba s A x i hprt hstore
    have hstepStore := stepStoreFam_eq_empty_of_store_empty nba s A x hstore
    have hstoreA : s.stepStoreFam (acceptingBreakpointFamily σ A) nba x
        ∩ A = ∅ := by
      rw [hstepStore]
      simp
    rw [RawState.relocCompFam_eq_relocStore,
      acceptingBreakpointRelocateStore_fst_of_empty A _ _ _ _ _ _ _ _ _ _ hQt,
      toPreSlice_standardRelocate]
    simp only [hwrong, hsn, hstoreA, Set.sdiff_empty, Set.union_empty]
    simpa [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using hstep
  · rw [RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i (hprt i) hQt]
    simpa only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using
      (step_preSlice_filter_nonempty_length_le nba (s.comps i) x (s.offset i) s.stepPool
        (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) hacc)

/-- **Arity nonincrease.**  With all responsibilities `univ`, an empty store,
    and an all-accepting NBA, the successor tuple has at most the old arity. -/
lemma finalStepFam_arity_le_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅)
    (hacc : nba.accept = Set.univ) :
    ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).arity
      ≤ (s.comps i).arity := by
  have h1 := finalCompCFam_arity_le_prune (acceptingBreakpointFamily σ A) nba s x dec σs i
  have h2 : (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length
      ≤ ((s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.filter
        (·.s.Nonempty)).length :=
    le_of_eq (prune_slice_length_eq_filter
      ((s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice))
  have h3 := relocCompFam_filter_length_le_arity nba s A x dec i hprt hstore hacc
  exact le_trans (le_trans h1 h2) h3

/-- If in addition the first entry is empty, at most `n-1` entries are
    nonempty. -/
lemma filter_nonempty_length_le_pred_of_odd_empty (n : ℕ) (hn : 0 < n) :
    ∀ (ps : PreSlice Q) [_dec : ∀ s : Set Q, Decidable s.Nonempty],
      ps.length = 2 * n →
      (∀ j (hj : j < ps.length), j % 2 = 1 → ¬ (ps[j]'hj).s.Nonempty) →
      (∀ h0 : 0 < ps.length, ¬ (ps.get ⟨0, h0⟩).s.Nonempty) →
      (ps.filter (·.s.Nonempty)).length ≤ n - 1 := by
  intro ps _ hlen hodd hfirst
  cases ps with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    omega
  | cons a ps =>
    cases ps with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons b rest =>
      have ha : ¬ a.s.Nonempty := by simpa using hfirst (by simp)
      have hb' : ¬ b.s.Nonempty := hodd 1 (by simp) (by norm_num)
      have hlen' : rest.length = 2 * (n - 1) := by
        simp only [List.length_cons] at hlen
        omega
      have hodd' : ∀ j (hj : j < rest.length), j % 2 = 1 →
          ¬ (rest[j]'hj).s.Nonempty := by
        intro j hj hp
        have hpos : j + 2 < (a :: b :: rest).length := by simp; omega
        have hpar : (j + 2) % 2 = 1 := by
          rw [Nat.add_mod]
          simp [hp]
        have := hodd (j + 2) hpos hpar
        simpa using this
      have ih := filter_nonempty_length_le_of_odd_empty (n - 1) rest hlen' hodd'
      have hfilter : (a :: b :: rest).filter (·.s.Nonempty)
          = rest.filter (·.s.Nonempty) := by
        have ha_bool : decide a.s.Nonempty = false := by simpa using ha
        have hb_bool : decide b.s.Nonempty = false := by simpa using hb'
        rw [List.filter_cons, List.filter_cons]
        simp [ha_bool, hb_bool]
      rw [hfilter]
      exact ih


/-- If the first left child is empty, the filtered step slice has at most
    `arity - 1` nonempty entries. -/
lemma step_preSlice_filter_nonempty_length_le_pred (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (hacc : nba.accept = Set.univ)
    (har : 0 < c.arity)
    (hleft : ¬ (c.leftChild nba ⟨0, har⟩ x).Nonempty)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ((c.step nba x off poolSize' h).toPreSlice.filter (·.s.Nonempty)).length
      ≤ c.arity - 1 := by
  apply filter_nonempty_length_le_pred_of_odd_empty (n := c.arity) har
  · simp only [MComponent.toPreSlice_length, MComponent.step]
    omega
  · intro j hj hp
    have hj2 : j < c.arity * 2 := by
      simpa only [MComponent.toPreSlice_length, MComponent.step] using hj
    have hpar : (c.stepSplit ⟨j, hj2⟩).2.val = 1 := by
      have hmod : (c.stepSplit ⟨j, hj2⟩).2.val = j % 2 := rfl
      omega
    have hne : ¬ (c.stepSplit ⟨j, hj2⟩).2.val = 0 := by omega
    have hentry : (c.step nba x off poolSize' h).toPreSlice[j]'hj =
        (⟨c.rightChild nba (c.stepSplit ⟨j, hj2⟩).1 x,
          ((c.step nba x off poolSize' h).rank ⟨j, hj2⟩).val⟩ : PreEntry Q) := by
      rw [toPreSlice_getElem]
      simp only [MComponent.step, MComponent.stepSet, hne, ite_false]
    rw [hentry]
    simp [MComponent.rightChild, hacc]
  · intro h0
    have hentry : (c.step nba x off poolSize' h).toPreSlice.get ⟨0, h0⟩ =
        (⟨c.leftChild nba ⟨0, har⟩ x,
          ((c.step nba x off poolSize' h).rank ⟨0, by
            simp only [MComponent.step]; omega⟩).val⟩ : PreEntry Q) := by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
        Fin.val_zero, ite_true]
    rw [hentry]
    exact hleft

/-- Strict version of `relocCompFam_filter_length_le_arity`: if the first left
    child is empty, the filtered relocated pre-slice has at most `arity - 1`
    nonempty entries. -/
lemma relocCompFam_filter_length_le_arity_pred (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅)
    (hacc : nba.accept = Set.univ) (har : 0 < (s.comps i).arity)
    (hleft : ¬ ((s.comps i).leftChild nba ⟨0, har⟩ x).Nonempty) :
    ((s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.filter
      (·.s.Nonempty)).length ≤ (s.comps i).arity - 1 := by
  by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
  · have hstep := step_preSlice_filter_nonempty_length_le_pred nba (s.comps i) x
      (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      hacc har hleft
    have hwrong : s.WiFam (acceptingBreakpointFamily σ A) nba x i = ∅ := by
      simp [RawState.WiFam, hprt i]
    have hsn := SnewFam_eq_empty_of_prt_univ nba s A x i hprt hstore
    have hstepStore := stepStoreFam_eq_empty_of_store_empty nba s A x hstore
    have hstoreA : s.stepStoreFam (acceptingBreakpointFamily σ A) nba x ∩ A = ∅ := by
      rw [hstepStore]
      simp
    rw [RawState.relocCompFam_eq_relocStore,
      acceptingBreakpointRelocateStore_fst_of_empty A _ _ _ _ _ _ _ _ _ _ hQt,
      toPreSlice_standardRelocate]
    simp only [hwrong, hsn, hstoreA, Set.sdiff_empty, Set.union_empty]
    simpa [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using hstep
  · rw [RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i (hprt i) hQt]
    simpa [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using
      (step_preSlice_filter_nonempty_length_le_pred nba (s.comps i) x (s.offset i) s.stepPool
        (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) hacc har hleft)

/-- **Strict arity decrease.**  If the first set has empty reduced successors,
    the successor tuple has strictly smaller arity. -/
lemma finalStepFam_arity_lt_of_first_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅)
    (hacc : nba.accept = Set.univ) (har : 0 < (s.comps i).arity)
    (hleft : ¬ ((s.comps i).leftChild nba ⟨0, har⟩ x).Nonempty) :
    ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).arity
      < (s.comps i).arity := by
  have h1 := finalCompCFam_arity_le_prune (acceptingBreakpointFamily σ A) nba s x dec σs i
  have h2 : (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length
      ≤ ((s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice.filter
        (·.s.Nonempty)).length :=
    le_of_eq (prune_slice_length_eq_filter
      ((s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice))
  have h3 := relocCompFam_filter_length_le_arity_pred nba s A x dec i hprt hstore hacc har hleft
  have hle : ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).arity
      ≤ (s.comps i).arity - 1 := le_trans (le_trans h1 h2) h3
  omega

/-- An infinite NBA run stays tracked by the single tuple when every
    responsibility is `univ`. -/
lemma run_mem_comps_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).Qt := by
  intro n
  induction n with
  | zero =>
    have hU : (nba.start ∩ σ.prt i) = nba.start := by
      rw [hprt i, Set.inter_univ]
    simpa [RawState.initFam, MComponent.Qt, hU] using hstart
  | succ n ih =>
    have hstep := RawState.mem_stepCompFam_of_mem_comp nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) i ih (hrun n)
    have hQt : ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).stepCompFam
        (acceptingBreakpointFamily σ A) nba (w n) i).Qt ≠ ∅ :=
      Set.Nonempty.ne_empty ⟨u (n + 1), hstep⟩
    have hreloc := RawState.relocCompFam_Qt_of_nonempty nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) i hQt
    have hWi : (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).WiFam
        (acceptingBreakpointFamily σ A) nba (w n) i = ∅ := by
      simp [RawState.WiFam, hprt i]
    have hstepReloc : u (n + 1) ∈
        ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).relocCompFam
          (acceptingBreakpointFamily σ A) nba (w n) i).Qt := by
      rw [hreloc]
      simp only [hWi, Set.sdiff_empty]
      exact hstep
    exact RawState.relocCompFam_Qt_subset_finalCompCFam (acceptingBreakpointFamily σ A)
      nba (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      (w n) dec σs i (by simpa only [RawState.runFam_succ] using hstepReloc)


/-- A nonincreasing natural sequence has only finitely many strict drops. -/
lemma eventually_constant_of_nonincreasing (a : ℕ → ℕ)
    (ha : ∀ n, a (n + 1) ≤ a n) :
    ∃ N, ∀ n ≥ N, a (n + 1) = a n := by
  classical
  suffices ∀ m, ∀ a : ℕ → ℕ, a 0 ≤ m →
      (∀ n, a (n + 1) ≤ a n) → ∃ N, ∀ n ≥ N, a (n + 1) = a n from
    this (a 0) a le_rfl ha
  intro m
  induction m with
  | zero =>
    intro a ha0 ha
    refine ⟨0, ?_⟩
    intro n _
    have hle0 : ∀ k, a k ≤ a 0 := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_trans (ha k) ih
    have h0 : a n = 0 := Nat.eq_zero_of_le_zero (by
      have := hle0 n
      omega)
    have := ha n
    omega
  | succ m ih =>
    intro a ha0 ha
    by_cases hdrop : ∃ n, a (n + 1) < a n
    · let n0 := Nat.find hdrop
      have hn0 : a (n0 + 1) < a n0 := Nat.find_spec hdrop
      have hbefore : ∀ k < n0, a (k + 1) = a k := by
        intro k hk
        have hnot : ¬ a (k + 1) < a k := Nat.find_min hdrop hk
        exact le_antisymm (ha k) (Nat.le_of_not_gt hnot)
      have hle0 : a n0 ≤ a 0 := by
        induction n0 with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (ha k) ih
      have hlt : a (n0 + 1) < a 0 := lt_of_lt_of_le hn0 hle0
      have ha' : ∀ n, a (n0 + 1 + (n + 1)) ≤ a (n0 + 1 + n) := by
        intro n
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha (n0 + 1 + n)
      have hbound : a (n0 + 1) ≤ m := by omega
      obtain ⟨N', hN'⟩ := ih (fun n => a (n0 + 1 + n)) hbound ha'
      refine ⟨n0 + 1 + N', ?_⟩
      intro n hn
      by_cases hkn : n < n0
      · exact hbefore n hkn
      · have hnk : n = n0 + 1 + (n - (n0 + 1)) := by omega
        have hN := hN' (n - (n0 + 1)) (by omega)
        rw [hnk]
        simpa only [Nat.add_assoc] using hN
    · refine ⟨0, ?_⟩
      intro n _
      exact le_antisymm (ha n) (Nat.le_of_not_gt (fun hlt => hdrop ⟨n, hlt⟩))

/-- With `prt = univ` everywhere and an empty store, the successor store is
    empty. -/
lemma store_empty_finalStep_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅) :
    (s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).store = ∅ := by
  have hstepStore := stepStoreFam_eq_empty_of_store_empty nba s A x hstore
  have hrel : (⋃ i, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.2) = ∅ := by
    rw [Set.iUnion_eq_empty]
    intro i
    by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
    · rw [RawState.relocCompStoreFam_released_of_empty nba s A x i hQt, hstepStore]
      simp
    · exact RawState.relocCompStoreFam_released_of_nonempty nba s A x i hQt
  have hdef : (⋃ i, (s.relocCompStoreFam (acceptingBreakpointFamily σ A) nba x i).2.1) = ∅ := by
    rw [Set.iUnion_eq_empty]
    intro i
    by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
    · exact RawState.relocCompStoreFam_deferred_of_empty nba s A x i hQt
    · rw [RawState.relocCompStoreFam_deferred_of_nonempty nba s A x i hQt]
      have hwrong : s.WiFam (acceptingBreakpointFamily σ A) nba x i = ∅ := by
        simp [RawState.WiFam, hprt i]
      have hsn := SnewFam_eq_empty_of_prt_univ nba s A x i hprt hstore
      simp [hwrong, hsn]
  rw [RawState.finalStepFam]
  change (s.relocStateFam (acceptingBreakpointFamily σ A) nba x).store = ∅
  unfold RawState.relocStateFam RawState.relocStoreOf acceptingBreakpointFamily
  simp only [backgroundStoreRule_relocate]
  unfold acceptingBreakpointFamily at hstepStore hrel hdef
  rw [hstepStore, hrel, hdef]
  simp

/-- With `prt = univ` everywhere and positive tuple count, the run store stays
    empty. -/
lemma run_store_empty_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hσ : 0 < σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    ∀ n, (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).store = ∅ := by
  intro n
  induction n with
  | zero =>
    have hU : (⋃ j, σ.prt j) = (Set.univ : Set Q) := by
      rw [Set.eq_univ_iff_forall]
      intro q
      rw [Set.mem_iUnion]
      exact ⟨⟨0, hσ⟩, by rw [hprt]; exact Set.mem_univ q⟩
    simp [RawState.initFam, backgroundStoreRule, hU]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact store_empty_finalStep_of_prt_univ nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec σs hprt ih

/-- For an infinite tracked run, eventually the first left child is nonempty
    at every step. -/
lemma eventually_leftChild_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : 0 < σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ) :
    ∃ N, ∀ n ≥ N, ∀ har : 0 < ((RawState.runFam
        (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).leftChild
          nba ⟨0, har⟩ (w n)).Nonempty := by
  let a : ℕ → ℕ := fun n =>
    ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity
  have ha : ∀ n, a (n + 1) ≤ a n := by
    intro n
    have hstore := run_store_empty_of_prt_univ nba σ A dec σs w hσ hprt n
    simpa [a, RawState.runFam_succ] using
      finalStepFam_arity_le_of_prt_univ nba
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        A (w n) dec σs i hprt hstore hacc
  obtain ⟨N, hN⟩ := eventually_constant_of_nonincreasing a ha
  refine ⟨N, ?_⟩
  intro n hn har
  by_contra hleft
  have hstore := run_store_empty_of_prt_univ nba σ A dec σs w hσ hprt n
  have hlt := finalStepFam_arity_lt_of_first_empty nba
    (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
    A (w n) dec σs i hprt hstore hacc har hleft
  have heq := hN n hn
  have hlt' : a (n + 1) < a n := by
    simpa [a, RawState.runFam_succ] using hlt
  omega

namespace MComponent

/-- Ranks follow the tuple position order.  This is the invariant needed to
    ensure that the first position carries the minimum rank. -/
def RankMono (c : MComponent Q poolSize) : Prop :=
  ∀ i j : Fin c.arity, (i : ℕ) < (j : ℕ) → (c.rank i).val < (c.rank j).val

lemma rankMono_of_arity_le_one (c : MComponent Q poolSize) (h : c.arity ≤ 1) :
    c.RankMono := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  omega

lemma RankMono.castLE {poolSize poolSize' : ℕ} (h : poolSize ≤ poolSize')
    {c : MComponent Q poolSize} (hc : c.RankMono) :
    (MComponent.castLE h c).RankMono := by
  intro i j hij
  simpa [MComponent.castLE] using hc i j hij

lemma RankMono.removeWrong {poolSize poolSize' : ℕ} (h : poolSize ≤ poolSize')
    {c : MComponent Q poolSize} (wrong : Set Q) (hc : c.RankMono) :
    (MComponent.removeWrong h c wrong).RankMono := by
  intro i j hij
  simpa [MComponent.removeWrong] using hc i j hij

end MComponent

/-- Position-monotone ranks in a pre-slice. -/
def PreSliceRankMono (ps : PreSlice Q) : Prop :=
  ∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length),
    i < j → (ps[i]'hi).r < (ps[j]'hj).r

/-- `mergeSlice` preserves position-monotone ranks. -/
lemma mergeSlice_rankMono {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h : PreSliceRankMono ps) : PreSliceRankMono (mergeSlice ps σ) := by
  intro j l hj hl hjl
  rw [mergeSlice_getElem σ ⟨j, by simpa [mergeSlice_length] using hj⟩ hj,
    mergeSlice_getElem σ ⟨l, by simpa [mergeSlice_length] using hl⟩ hl]
  obtain ⟨i, hi_grp, hi_rank⟩ := mergedEntry_rank_mem σ
    ⟨j, by simpa [mergeSlice_length] using hj⟩
  obtain ⟨k', hk_grp, hk_rank⟩ := mergedEntry_rank_mem σ
    ⟨l, by simpa [mergeSlice_length] using hl⟩
  have hik : (i : ℕ) < k' := by
    by_contra hnot
    have hle : (k' : ℕ) ≤ i := by omega
    have hmono := σ.mono k' i hle
    have hlj : (⟨l, by simpa [mergeSlice_length] using hl⟩ : Fin (σ.grpMax + 1)).val
        ≤ (⟨j, by simpa [mergeSlice_length] using hj⟩ : Fin (σ.grpMax + 1)).val := by
      simpa [hk_grp, hi_grp] using hmono
    have hlj' : l ≤ j := by simpa using hlj
    omega
  have hlt := h i k' i.isLt k'.isLt hik
  rw [hi_rank, hk_rank]
  exact hlt

/-- `finalCompCFam` preserves position-monotone ranks when the merged slice
    ranks are position-monotone. -/
lemma finalCompCFam_rankMono [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (h : PreSliceRankMono (s.mergedFam p nba x dec σs i)) :
    (s.finalCompCFam p nba x dec σs i).RankMono := by
  intro a b hab
  change (rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get a).r)
    < (rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get b).r)
  exact rankShift_lt_of_lt_of_mem
    (RawState.memAllRanksGetFam s p nba x dec σs i a)
    (h a.val b.val a.isLt b.isLt hab)

/-- A held nonempty entry survives the rest of the prune walk with rank at
    least `B`, provided its own rank and every trailing empty rank are at least
    `B`. -/
lemma pruneWalk_held_rank_ge (back : PreSlice Q) (h : PreEntry Q) (B : ℕ)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∀ (tr : List ℕ) (acc : PruneWalkResult Q), h.s.Nonempty → B ≤ h.r →
      (∀ x ∈ tr, B ≤ x) →
      (∀ j (hj : j < back.length) (e : PreEntry Q), back[j]'hj = e →
        ¬ e.s.Nonempty → B ≤ e.r) →
      ∃ e' ∈ (pruneWalk back (some h) tr acc).sliceRev,
        e'.s = h.s ∧ B ≤ e'.r := by
  induction back with
  | nil =>
    intro tr acc hne hB htr hback
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, List.mem_cons_self, rfl, ?_⟩
    have hall : ∀ x ∈ (h.r :: tr), B ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hB
      · exact htr x hx
    exact hall _ (List.minD_mem (d := h.r) (x := h.r) tr)
  | cons hd tl ih =>
    intro tr acc hne hB htr hback
    by_cases hhd : hd.s.Nonempty
    · simp only [pruneWalk, ↓ite_eq_left hhd]
      let acc' : PruneWalkResult Q :=
        { acc with sliceRev := (⟨h.s, (h.r :: tr).minD h.r⟩ : PreEntry Q) :: acc.sliceRev,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }
      have hmemacc : (⟨h.s, (h.r :: tr).minD h.r⟩ : PreEntry Q) ∈ acc'.sliceRev :=
        List.mem_cons_self
      have hpers : (⟨h.s, (h.r :: tr).minD h.r⟩ : PreEntry Q) ∈
          (pruneWalk tl (some hd) [] acc').sliceRev :=
        sliceRev_subset_pruneWalk tl (some hd) [] acc' hmemacc
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, hpers, rfl, ?_⟩
      have hall : ∀ x ∈ (h.r :: tr), B ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hB
        · exact htr x hx
      exact hall _ (List.minD_mem (d := h.r) (x := h.r) tr)
    · simp only [pruneWalk, ↓ite_eq_right hhd]
      have hhead : B ≤ hd.r := hback 0 (by simp) hd rfl hhd
      exact ih (hd.r :: tr) _ hne hB (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hhead
        · exact htr x hx)
        (by
          intro j hj e heq he
          exact hback (j + 1) (by simpa using hj) e (by simpa using heq) he)

/-- The prune walk eventually holds a given nonempty entry with empty trailing
    list, regardless of what precedes it. -/
lemma pruneWalk_reaches_held (front : PreSlice Q) (h : PreEntry Q) (back : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] (hne : h.s.Nonempty) :
    ∀ (held : Option (PreEntry Q)) (tr : List ℕ) (acc : PruneWalkResult Q),
      ∃ acc' : PruneWalkResult Q,
        pruneWalk (front ++ h :: back) held tr acc = pruneWalk back (some h) [] acc' := by
  induction front with
  | nil =>
    intro held tr acc
    cases held with
    | none =>
      refine ⟨{ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }, ?_⟩
      simp only [List.nil_append, pruneWalk, hne, ↓ite_eq_left]
    | some hp =>
      let acc' : PruneWalkResult Q :=
        { acc with
          sliceRev := (⟨hp.s, (hp.r :: tr).minD hp.r⟩ : PreEntry Q) :: acc.sliceRev
          imgAlphaHat := h.r :: acc.imgAlphaHat }
      refine ⟨acc', ?_⟩
      simp only [List.nil_append, pruneWalk, hne, ↓ite_eq_left]
      rfl
  | cons e front ih =>
    intro held tr acc
    by_cases he : e.s.Nonempty
    · simp only [List.cons_append, pruneWalk, ↓ite_eq_left he]
      cases held with
      | none =>
        exact ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
      | some hp =>
        let acc' : PruneWalkResult Q :=
          { acc with
            sliceRev := (⟨hp.s, (hp.r :: tr).minD hp.r⟩ : PreEntry Q) :: acc.sliceRev
            imgAlphaHat := e.r :: acc.imgAlphaHat }
        exact ih (some e) [] acc'
    · simp only [List.cons_append, pruneWalk, ↓ite_eq_right he]
      let acc' : PruneWalkResult Q :=
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat }
      exact ih held (e.r :: tr) acc'

/-- A survivor from a nonempty entry `h` at position `i` has rank at least `B`
    if `B` bounds `h.r` and all empty entries after `i`. -/
lemma prune_survivor_rank_ge (ps : PreSlice Q) (i : ℕ) (hi : i < ps.length)
    (h : PreEntry Q) (heq : ps[i]'hi = h) (B : ℕ)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (hne : h.s.Nonempty) (hB : B ≤ h.r)
    (htr : ∀ j (hj : j < ps.length) (e : PreEntry Q), ps[j]'hj = e →
      i < j → ¬ e.s.Nonempty → B ≤ e.r) :
    ∃ e' ∈ (prune ps).slice, e'.s = h.s ∧ B ≤ e'.r := by
  have hsplit : ps = ps.take i ++ h :: ps.drop (i + 1) := by
    nth_rewrite 1 [← List.take_append_drop i ps]
    rw [List.drop_eq_getElem_cons hi, heq]
  obtain ⟨acc', hwalk⟩ := pruneWalk_reaches_held (ps.take i) h (ps.drop (i + 1))
    hne none [] ⟨[], [], []⟩
  have hwalk' : pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)
      = pruneWalk (ps.drop (i + 1)) (some h) [] acc' := by
    nth_rewrite 1 [hsplit]
    exact hwalk
  have hback : ∀ j (hj : j < (ps.drop (i + 1)).length) (e : PreEntry Q),
      (ps.drop (i + 1))[j]'hj = e → ¬ e.s.Nonempty → B ≤ e.r := by
    intro j hj e he hjne
    have hjlen : i + 1 + j < ps.length := by
      have := hj
      rw [List.length_drop] at this
      omega
    have hget : ps[i + 1 + j]'hjlen = e := by
      have := he
      rw [List.getElem_drop] at this
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact htr (i + 1 + j) hjlen e hget (by omega) hjne
  obtain ⟨e', he', hes, her⟩ :=
    pruneWalk_held_rank_ge (ps.drop (i + 1)) h B [] acc' hne hB (by simp) hback
  refine ⟨e', ?_, hes, her⟩
  change e' ∈ (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse
  rw [hwalk', List.mem_reverse]
  exact he'

namespace MComponent

lemma stepSplit_two_mul (c : MComponent Q poolSize) (j : Fin c.arity) :
    c.stepSplit ⟨2 * (j : ℕ), by omega⟩ = (j, (0 : Fin 2)) := by
  simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat]

lemma stepSplit_two_mul_add_one (c : MComponent Q poolSize) (j : Fin c.arity) :
    c.stepSplit ⟨2 * (j : ℕ) + 1, by omega⟩ = (j, (1 : Fin 2)) := by
  have hdiv : (2 * (j : ℕ) + 1) / 2 = (j : ℕ) := by
    rw [Nat.mul_add_div (by norm_num) (j : ℕ) 1]
    simp
  have hmod : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
  apply Prod.ext
  · apply Fin.ext
    simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat, hdiv]
  · apply Fin.ext
    simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat, hmod]

end MComponent

lemma step_entry_even (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) :
    (c.step nba x off poolSize' h).toPreSlice[2 * (j : ℕ)]'(by
      simp only [MComponent.toPreSlice_length, MComponent.step]; omega)
      = (⟨c.leftChild nba j x, poolSize + off + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  simp only [MComponent.step, MComponent.stepSet, MComponent.stepRank,
    MComponent.stepSplit_two_mul, Fin.val_zero, ite_true]

lemma step_entry_odd (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) :
    (c.step nba x off poolSize' h).toPreSlice[2 * (j : ℕ) + 1]'(by
      simp only [MComponent.toPreSlice_length, MComponent.step]; omega)
      = (⟨c.rightChild nba j x, (c.rank j).val⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  simp [MComponent.step, MComponent.stepSet, MComponent.stepRank,
    MComponent.stepSplit_two_mul_add_one]

/-- The survivor of a nonempty left child has exactly the parent's old rank,
    under an all-accepting NBA and position-monotone old ranks. -/
lemma step_prune_left_survivor_rank (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (hacc : nba.accept = Set.univ)
    (hmono : c.RankMono) (j : Fin c.arity)
    (hne : (c.leftChild nba j x).Nonempty) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∃ e ∈ (prune (c.step nba x off poolSize' h).toPreSlice).slice,
      e.s = c.leftChild nba j x ∧ e.r = (c.rank j).val := by
  classical
  let ps := (c.step nba x off poolSize' h).toPreSlice
  have hlen : 2 * (j : ℕ) + 1 < ps.length := by
    simp only [ps, MComponent.toPreSlice_length, MComponent.step]
    omega
  have hi : 2 * (j : ℕ) < ps.length := by omega
  let hh : PreEntry Q := ⟨c.leftChild nba j x, poolSize + off + (j : ℕ)⟩
  have heq : ps[2 * (j : ℕ)]'hi = hh := by
    dsimp only [ps, hh]
    rw [step_entry_even]
  have hB : (c.rank j).val ≤ hh.r := by
    dsimp only [hh]
    have := (c.rank j).isLt
    omega
  have htr : ∀ k (hk : k < ps.length) (e : PreEntry Q), ps[k]'hk = e →
      2 * (j : ℕ) < k → ¬ e.s.Nonempty → (c.rank j).val ≤ e.r := by
    intro k hk e he hik hene
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · have hk2 : k = 2 * (k / 2) := by
        have := Nat.div_add_mod k 2
        omega
      have hklt : k / 2 < c.arity := by
        have := hk
        simp only [ps, MComponent.toPreSlice_length, MComponent.step] at this
        omega
      have hk' : 2 * (k / 2) < ps.length := by omega
      have hentry := step_entry_even nba c x off poolSize' h ⟨k / 2, hklt⟩
      have heget : ps[2 * (k / 2)]'hk' = (⟨c.leftChild nba ⟨k / 2, hklt⟩ x,
          poolSize + off + (k / 2)⟩ : PreEntry Q) := by
        simpa only [ps] using hentry
      have hsame : ps[2 * (k / 2)]'hk' = e := by
        have heq1 : ps[k]? = some e := by
          rw [List.getElem?_eq_getElem hk, he]
        have heq2 : ps[2 * (k / 2)]? = some e := by
          rw [← hk2]
          exact heq1
        rw [List.getElem?_eq_getElem hk'] at heq2
        exact Option.some.inj heq2
      have hrank : e.r = poolSize + off + (k / 2) := by
        rw [← hsame, heget]
      have hkj : (j : ℕ) < k / 2 := by omega
      have := (c.rank j).isLt
      omega
    · have hk2 : k = 2 * (k / 2) + 1 := by
        have := Nat.div_add_mod k 2
        omega
      have hklt : k / 2 < c.arity := by
        have := hk
        simp only [ps, MComponent.toPreSlice_length, MComponent.step] at this
        omega
      have hk' : 2 * (k / 2) + 1 < ps.length := by omega
      have hentry := step_entry_odd nba c x off poolSize' h ⟨k / 2, hklt⟩
      have heget : ps[2 * (k / 2) + 1]'hk' = (⟨c.rightChild nba ⟨k / 2, hklt⟩ x,
          (c.rank ⟨k / 2, hklt⟩).val⟩ : PreEntry Q) := by
        simpa only [ps] using hentry
      have hsame : ps[2 * (k / 2) + 1]'hk' = e := by
        have heq1 : ps[k]? = some e := by
          rw [List.getElem?_eq_getElem hk, he]
        have heq2 : ps[2 * (k / 2) + 1]? = some e := by
          rw [← hk2]
          exact heq1
        rw [List.getElem?_eq_getElem hk'] at heq2
        exact Option.some.inj heq2
      have hrank : e.r = (c.rank ⟨k / 2, hklt⟩).val := by
        rw [← hsame, heget]
      rcases Nat.lt_or_eq_of_le (by omega : (j : ℕ) ≤ k / 2) with hlt | heqj
      · have hlt' := hmono j ⟨k / 2, hklt⟩ hlt
        omega
      · have hjj : (⟨k / 2, hklt⟩ : Fin c.arity) = j := Fin.ext heqj.symm
        rw [hjj] at hrank
        omega
  obtain ⟨e, he, hes, her⟩ :=
    prune_survivor_rank_ge ps (2 * (j : ℕ)) hi hh heq (c.rank j).val hne hB htr
  let rj : PreEntry Q := ⟨c.rightChild nba j x, (c.rank j).val⟩
  have hright_get : ps[2 * (j : ℕ) + 1]'hlen = rj := by
    dsimp only [ps, rj]
    rw [step_entry_odd]
  have hright_empty : ¬ rj.s.Nonempty := by
    dsimp only [rj]
    rw [MComponent.rightChild]
    simp [hacc]
  obtain ⟨e', he', he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (j : ℕ)) (2 * (j : ℕ) + 1)
      hh rj (List.getElem?_eq_some_iff.mpr ⟨hi, heq⟩)
      (List.getElem?_eq_some_iff.mpr ⟨hlen, hright_get⟩) (by omega)
      (by intro i' hi1 hi2 x hx; omega) hne hright_empty
  have hset : e'.s = e.s := by rw [he's, hes]
  obtain ⟨m, hm, hem⟩ := List.mem_iff_getElem.mp he
  obtain ⟨n, hn, hen⟩ := List.mem_iff_getElem.mp he'
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (c.step nba x off poolSize' h)
  have hmn : m = n := prune_slice_set_injective ps hdisj m n hm hn (by
    rw [hem, hen, hset])
  have hrank_eq : e'.r = e.r := by
    have heq1 : (prune ps).slice[m]? = some e := by
      rw [List.getElem?_eq_getElem hm, hem]
    have heq2 : (prune ps).slice[n]? = some e' := by
      rw [List.getElem?_eq_getElem hn, hen]
    rw [← hmn] at heq2
    have hee : e = e' := Option.some.inj (heq1.symm.trans heq2)
    rw [hee]
  refine ⟨e', he', ?_, ?_⟩
  · rw [he's]
  refine le_antisymm he'r ?_
  simpa [hrank_eq] using her

/-- The pruned step slice has position-monotone ranks when the component ranks
    are position-monotone and the NBA is all-accepting. -/
lemma step_prune_rankMono (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ) (hmono : c.RankMono) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    PreSliceRankMono (prune (c.step nba x off poolSize' h).toPreSlice).slice := by
  classical
  let ps := (c.step nba x off poolSize' h).toPreSlice
  intro m n hm hn hmn
  have hne_m : ((prune ps).slice[m]'hm).s.Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem hm)
  have hne_n : ((prune ps).slice[n]'hn).s.Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem hn)
  obtain ⟨i, hi, his, hine⟩ := prune_slice_mem_s_of_nonempty ps m hm hne_m
  obtain ⟨j, hj, hjs, hjne⟩ := prune_slice_mem_s_of_nonempty ps n hn hne_n
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (c.step nba x off poolSize' h)
  have hmi : m = ((ps.take i).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj i hi hine m hm his.symm
  have hnj : n = ((ps.take j).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj j hj hjne n hn hjs.symm
  have hij : i < j := by
    by_contra hnot
    have hji : j ≤ i := by omega
    have hle := filter_nonempty_position_mono ps j i hji
    omega
  have hi_even : i % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · exact h0
    · exfalso
      have hi2 : i = 2 * (i / 2) + 1 := by
        have := Nat.div_add_mod i 2
        omega
      have hilt : i / 2 < c.arity := by
        have := hi
        simp only [ps, MComponent.toPreSlice_length, MComponent.step] at this
        omega
      have hentry := step_entry_odd nba c x off poolSize' h ⟨i / 2, hilt⟩
      have hentry' : ps[i]'hi = (⟨c.rightChild nba ⟨i / 2, hilt⟩ x,
          (c.rank ⟨i / 2, hilt⟩).val⟩ : PreEntry Q) := by
        have hsome : ps[i]? = some (⟨c.rightChild nba ⟨i / 2, hilt⟩ x,
            (c.rank ⟨i / 2, hilt⟩).val⟩ : PreEntry Q) := by
          have hsome2 : ps[2 * (i / 2) + 1]? = some (⟨c.rightChild nba ⟨i / 2, hilt⟩ x,
              (c.rank ⟨i / 2, hilt⟩).val⟩ : PreEntry Q) := by
            rw [List.getElem?_eq_getElem (by
              simp only [ps, MComponent.toPreSlice_length, MComponent.step]; omega), hentry]
          rw [← hi2] at hsome2
          exact hsome2
        rw [List.getElem?_eq_getElem hi] at hsome
        exact Option.some.inj hsome
      have hzero : (ps[i]'hi).s = ∅ := by
        rw [hentry', MComponent.rightChild]
        simp [hacc]
      rw [hzero] at hine
      simp at hine
  have hj_even : j % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · exact h0
    · exfalso
      have hj2 : j = 2 * (j / 2) + 1 := by
        have := Nat.div_add_mod j 2
        omega
      have hjlt : j / 2 < c.arity := by
        have := hj
        simp only [ps, MComponent.toPreSlice_length, MComponent.step] at this
        omega
      have hentry := step_entry_odd nba c x off poolSize' h ⟨j / 2, hjlt⟩
      have hentry' : ps[j]'hj = (⟨c.rightChild nba ⟨j / 2, hjlt⟩ x,
          (c.rank ⟨j / 2, hjlt⟩).val⟩ : PreEntry Q) := by
        have hsome : ps[j]? = some (⟨c.rightChild nba ⟨j / 2, hjlt⟩ x,
            (c.rank ⟨j / 2, hjlt⟩).val⟩ : PreEntry Q) := by
          have hsome2 : ps[2 * (j / 2) + 1]? = some (⟨c.rightChild nba ⟨j / 2, hjlt⟩ x,
              (c.rank ⟨j / 2, hjlt⟩).val⟩ : PreEntry Q) := by
            rw [List.getElem?_eq_getElem (by
              simp only [ps, MComponent.toPreSlice_length, MComponent.step]; omega), hentry]
          rw [← hj2] at hsome2
          exact hsome2
        rw [List.getElem?_eq_getElem hj] at hsome
        exact Option.some.inj hsome
      have hzero : (ps[j]'hj).s = ∅ := by
        rw [hentry', MComponent.rightChild]
        simp [hacc]
      rw [hzero] at hjne
      simp at hjne
  let a : Fin c.arity := ⟨i / 2, by
    have := hi; simp only [ps, MComponent.toPreSlice_length, MComponent.step] at this; omega⟩
  let b : Fin c.arity := ⟨j / 2, by
    have := hj; simp only [ps, MComponent.toPreSlice_length, MComponent.step] at this; omega⟩
  have hia : i = 2 * (a : ℕ) := by
    have := Nat.div_add_mod i 2
    dsimp only [a]
    omega
  have hjb : j = 2 * (b : ℕ) := by
    have := Nat.div_add_mod j 2
    dsimp only [b]
    omega
  have hab : (a : ℕ) < b := by omega
  have hget_a : ps[i]'hi = (⟨c.leftChild nba a x, poolSize + off + (a : ℕ)⟩ :
      PreEntry Q) := by
      have hentry := step_entry_even nba c x off poolSize' h a
      have hsome : ps[i]? = some (⟨c.leftChild nba a x, poolSize + off + (a : ℕ)⟩ :
          PreEntry Q) := by
        have hsome2 : ps[2 * (a : ℕ)]? = some (⟨c.leftChild nba a x,
            poolSize + off + (a : ℕ)⟩ : PreEntry Q) := by
          rw [List.getElem?_eq_getElem (by
            simp only [ps, MComponent.toPreSlice_length, MComponent.step]; omega), hentry]
        rw [← hia] at hsome2
        exact hsome2
      rw [List.getElem?_eq_getElem hi] at hsome
      exact Option.some.inj hsome
  have hleft_a : (c.leftChild nba a x).Nonempty := by
    rw [hget_a] at hine
    exact hine
  have hget_b : ps[j]'hj = (⟨c.leftChild nba b x, poolSize + off + (b : ℕ)⟩ :
      PreEntry Q) := by
      have hentry := step_entry_even nba c x off poolSize' h b
      have hsome : ps[j]? = some (⟨c.leftChild nba b x, poolSize + off + (b : ℕ)⟩ :
          PreEntry Q) := by
        have hsome2 : ps[2 * (b : ℕ)]? = some (⟨c.leftChild nba b x,
            poolSize + off + (b : ℕ)⟩ : PreEntry Q) := by
          rw [List.getElem?_eq_getElem (by
            simp only [ps, MComponent.toPreSlice_length, MComponent.step]; omega), hentry]
        rw [← hjb] at hsome2
        exact hsome2
      rw [List.getElem?_eq_getElem hj] at hsome
      exact Option.some.inj hsome
  have hleft_b : (c.leftChild nba b x).Nonempty := by
    rw [hget_b] at hjne
    exact hjne
  obtain ⟨e_a, he_a, hes_a, her_a⟩ :=
    step_prune_left_survivor_rank nba c x off poolSize' h hacc hmono a hleft_a
  obtain ⟨e_b, he_b, hes_b, her_b⟩ :=
    step_prune_left_survivor_rank nba c x off poolSize' h hacc hmono b hleft_b
  have hset_a : e_a.s = ((prune ps).slice[m]'hm).s := by
    calc e_a.s = c.leftChild nba a x := hes_a
      _ = ps[i].s := congrArg PreEntry.s hget_a.symm
      _ = ((prune ps).slice[m]'hm).s := his
  have hset_b : e_b.s = ((prune ps).slice[n]'hn).s := by
    calc e_b.s = c.leftChild nba b x := hes_b
      _ = ps[j].s := congrArg PreEntry.s hget_b.symm
      _ = ((prune ps).slice[n]'hn).s := hjs
  obtain ⟨ma, hma, hmea⟩ := List.mem_iff_getElem.mp he_a
  obtain ⟨mb, hmb, hmeb⟩ := List.mem_iff_getElem.mp he_b
  have hma_m : ma = m := prune_slice_set_injective ps hdisj ma m hma hm (by
    rw [hmea, hset_a])
  have hmb_n : mb = n := prune_slice_set_injective ps hdisj mb n hmb hn (by
    rw [hmeb, hset_b])
  have hrank_m : ((prune ps).slice[m]'hm).r = (c.rank a).val := by
    have heq : (prune ps).slice[m]? = some e_a := by
      rw [← hma_m, List.getElem?_eq_getElem hma, hmea]
    rw [List.getElem?_eq_getElem hm] at heq
    have := congrArg PreEntry.r (Option.some.inj heq)
    rw [this, her_a]
  have hrank_n : ((prune ps).slice[n]'hn).r = (c.rank b).val := by
    have heq : (prune ps).slice[n]? = some e_b := by
      rw [← hmb_n, List.getElem?_eq_getElem hmb, hmeb]
    rw [List.getElem?_eq_getElem hn] at heq
    have := congrArg PreEntry.r (Option.some.inj heq)
    rw [this, her_b]
  rw [hrank_m, hrank_n]
  exact hmono a b hab

/-- At a breakpoint, with all responsibilities `univ` and an empty store, the
    relocated tuple is empty. -/
lemma relocCompFam_Qt_eq_empty_of_breakpoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅) :
    (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅ := by
  rw [RawState.relocCompFam_Qt_of_empty nba s A x i hQt]
  have hsn := SnewFam_eq_empty_of_prt_univ nba s A x i hprt hstore
  have hstepStore := stepStoreFam_eq_empty_of_store_empty nba s A x hstore
  rw [hsn, hstepStore]
  simp

/-- At a breakpoint, the final component has arity zero. -/
lemma finalCompFam_arity_eq_zero_of_breakpoint [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅) :
    (s.finalCompCFam (acceptingBreakpointFamily σ A) nba x dec σs i).arity = 0 := by
  have hreloc : (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅ :=
    relocCompFam_Qt_eq_empty_of_breakpoint nba s A x i hQt hprt hstore
  have hemp : ∀ e ∈ (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice,
      ¬ e.s.Nonempty := by
    intro e he
    have hsub : e.s ⊆ (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i).Qt := by
      rw [← MacroState.toPreSlice_Qt (s.relocCompFam (acceptingBreakpointFamily σ A) nba x i)]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hq⟩
    rw [hreloc] at hsub
    exact fun hne => by
      obtain ⟨q, hq⟩ := hne
      exact hsub hq
  have hprune : (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length = 0 := by
    rw [RawState.pruneCompFam, prune_slice_length_eq_filter]
    rw [List.filter_eq_nil_iff.mpr (fun e he => by simpa using hemp e he)]
    simp
  have hle := finalCompCFam_arity_le_prune (acceptingBreakpointFamily σ A) nba s x dec σs i
  omega

/-- Rank-order preservation for one breakpoint-family transition, under
    `prt = univ`, empty store, and all-accepting input. -/
lemma finalStepFam_RankMono_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hmono : (s.comps i).RankMono)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hstore : s.store = ∅)
    (hacc : nba.accept = Set.univ) :
    ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).RankMono := by
  by_cases hQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt = ∅
  · have harity := finalCompFam_arity_eq_zero_of_breakpoint nba s A x dec σs i hQt hprt hstore
    have hle : ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).arity
        ≤ 1 := by
      change (s.finalCompCFam (acceptingBreakpointFamily σ A) nba x dec σs i).arity ≤ 1
      omega
    exact MComponent.rankMono_of_arity_le_one _ hle
  · have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i (hprt i) hQt
    have hstepRank := step_prune_rankMono nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) hacc hmono
    have hpruneRank : PreSliceRankMono
        (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice := by
      rw [RawState.pruneCompFam, RawState.pruneCompOf_eq, hpre]
      exact hstepRank
    have hmergedRank : PreSliceRankMono
        (s.mergedFam (acceptingBreakpointFamily σ A) nba x dec σs i) := by
      by_cases hm : 0 < (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length
      · rw [RawState.mergedPosFam s (acceptingBreakpointFamily σ A) nba x dec σs i hm]
        exact mergeSlice_rankMono _ hpruneRank
      · rw [RawState.mergedNegFam s (acceptingBreakpointFamily σ A) nba x dec σs i hm]
        intro a b ha hb
        simp at ha
    exact finalCompCFam_rankMono (acceptingBreakpointFamily σ A) nba s x dec σs i hmergedRank

/-- In a rank-monotone component whose rank pool has exactly `arity` values,
    the first rank is `0`. -/
lemma first_rank_zero_of_rankMono (c : MComponent Q poolSize) (hmono : c.RankMono)
    (har : 0 < c.arity) (hpool : poolSize = c.arity) :
    (c.rank ⟨0, har⟩).val = 0 := by
  let f : Fin c.arity → Fin c.arity := fun i => Fin.cast hpool (c.rank i)
  have hf : Function.Injective f := by
    intro i j hij
    apply c.rank_injective
    exact Fin.cast_injective hpool hij
  have hsurj := Finite.surjective_of_injective hf
  obtain ⟨j, hj⟩ := hsurj ⟨0, har⟩
  have hj0 : (c.rank j).val = 0 := by
    have := congrArg Fin.val hj
    simpa [f] using this
  have hle : (c.rank ⟨0, har⟩).val ≤ (c.rank j).val := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hjz | hjp
    · have hjeq : j = ⟨0, har⟩ := Fin.ext hjz
      rw [hjeq]
    · exact le_of_lt (hmono ⟨0, har⟩ j hjp)
  omega

/-- First-rank-zero for a final component in the single-tuple setup. -/
lemma finalCompCFam_first_rank_zero [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hmono : (s.finalCompCFam p nba x dec σs i).RankMono)
    (har : 0 < (s.finalCompCFam p nba x dec σs i).arity) :
    ((s.finalCompCFam p nba x dec σs i).rank ⟨0, har⟩).val = 0 := by
  have hidx2 : (Fin.cast (by omega : 1 = σ.m) (0 : Fin 1)) = i := by
    apply Fin.ext
    simp
    have := i.isLt
    omega
  have hlen : (s.allRanksFam p nba x dec σs).length
      = (s.mergedFam p nba x dec σs i).length := by
    simp only [RawState.allRanksFam, RawState.allRanksOf, hσ]
    simp [hidx2]
  exact first_rank_zero_of_rankMono (s.finalCompCFam p nba x dec σs i) hmono har (by
    change (s.allRanksFam p nba x dec σs).length
      = (s.mergedFam p nba x dec σs i).length
    exact hlen)

/-- The rank-order invariant holds at every step of the run. -/
lemma run_RankMono_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : 0 < σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ) :
    ∀ n, ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).RankMono := by
  intro n
  induction n with
  | zero =>
    have har : ((RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ).comps i).arity
        ≤ 1 := by simp [RawState.initFam]
    exact MComponent.rankMono_of_arity_le_one _ har
  | succ n ih =>
    have hstore := run_store_empty_of_prt_univ nba σ A dec σs w hσ hprt n
    have := finalStepFam_RankMono_of_prt_univ nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec σs i ih hprt hstore hacc
    simpa only [RawState.runFam_succ] using this

/-- The first rank is `0` at every step of the run in the single-tuple setup. -/
lemma run_first_rank_zero_of_prt_univ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (har : ∀ n, 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity) :
    ∀ n, (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).rank
        ⟨0, har n⟩).val = 0 := by
  intro n
  induction n with
  | zero =>
    have hi0 : i.val = 0 := by
      have := i.isLt
      omega
    simp [RawState.initFam, hi0]
  | succ n ih =>
    have hmono := run_RankMono_of_prt_univ nba σ A dec σs w i (by omega) hprt hacc (n + 1)
    have har' : 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).finalCompCFam
          (acceptingBreakpointFamily σ A) nba (w n) dec σs i).arity := by
      change 0 < (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).finalStepFam
          (acceptingBreakpointFamily σ A) nba (w n) dec σs).comps i).arity
      simpa only [RawState.runFam_succ] using har (n + 1)
    have hrank := finalCompCFam_first_rank_zero (acceptingBreakpointFamily σ A) nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      (w n) dec σs i hσ hmono har'
    change (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).finalCompCFam
        (acceptingBreakpointFamily σ A) nba (w n) dec σs i).rank ⟨0, har'⟩).val = 0
    exact hrank

/-- Totality-free rank-0 green for the step pre-slice. -/
lemma step_prune_green_zero_of_left (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ) (har : 0 < c.arity)
    (hleft : (c.leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (prune (c.step nba x off poolSize' h).toPreSlice).green := by
  let ps := (c.step nba x off poolSize' h).toPreSlice
  obtain ⟨h0, hs, hrank⟩ :=
    step_prune_head_of_left nba c x off poolSize' h hacc har hleft hr0
  have himg : 0 ∈ (prune ps).slice.map (·.r) := by
    refine List.mem_map.mpr ⟨_, List.getElem_mem h0, ?_⟩
    simpa only [ps, List.get_eq_getElem] using hrank
  have hlen1 : 1 < ps.length := by
    simp only [ps, MComponent.toPreSlice_length, MComponent.step]
    omega
  have hentry := step_entry_odd nba c x off poolSize' h ⟨0, har⟩
  have hright : ps[1]'hlen1 = (⟨c.rightChild nba ⟨0, har⟩ x, (c.rank ⟨0, har⟩).val⟩ :
      PreEntry Q) := by
    simpa only [ps, Nat.zero_mul, Nat.zero_add] using hentry
  have hempty : ¬ (ps[1]'hlen1).s.Nonempty := by
    rw [hright, MComponent.rightChild]
    simp [hacc]
  have hrat : 0 ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
    have := ranksAtEmpty_mem_of_empty ps (ps[1]'hlen1) (List.getElem_mem hlen1) hempty
    simpa only [hright, hr0] using this
  exact (green_iff_in_slice_and_ranksAtEmpty ps 0).mpr ⟨by simpa only [ps] using himg, hrat⟩

/-- Totality-free family rank-0 green from the first-position invariant. -/
lemma greenFam_zero_of_first_rank_zero_of_left [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (har : 0 < (s.comps i).arity)
    (hleft : ((s.comps i).leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    0 ∈ s.greenFam (acceptingBreakpointFamily σ A) nba x dec := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hleft
    have h0lt : 0 < (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).arity := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
        acceptingBreakpointComponentRule, MComponent.step]
      omega
    refine Set.Nonempty.ne_empty ⟨q, Set.mem_iUnion.mpr ⟨⟨0, h0lt⟩, ?_⟩⟩
    change q ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool _).sets ⟨0, h0lt⟩
    simp only [MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero (s.comps i) har,
      Fin.val_zero, ite_true]
    exact hq
  have hgreenStep :
      0 ∈ (prune (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice).green := by
    simpa only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using step_prune_green_zero_of_left nba (s.comps i) x
      (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      hacc har hleft hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hgreenPrune : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).green := by
    rw [RawState.pruneCompFam, RawState.pruneCompOf_eq, hpre]
    exact hgreenStep
  have himg : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.map (·.r) :=
    (green_iff_in_slice_and_ranksAtEmpty _ 0).mp hgreenPrune |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp himg
  have hene : e.s.Nonempty := prune_keeps_nonempty _ e he
  obtain ⟨q, hq⟩ := hene
  have hqacc : q ∈ nba.accept := by rw [hacc]; exact Set.mem_univ q
  have hsig : 0 ∈ ((acceptingBreakpointComponentRule A).signals nba
      (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i)).1 := by
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
    exact ⟨e, he, her, q, hq, hqacc⟩
  rw [RawState.greenFam_eq]
  exact Set.mem_iUnion.mpr ⟨i, by simpa [acceptingBreakpointFamily_ruleOf] using hsig⟩

/-- Totality-free priority 2 from the first-position and first-left invariants. -/
lemma prioFamFaithful_eq_two_of_first_rank_zero_of_left [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q)) (hacc : nba.accept = Set.univ)
    (har : 0 < (s.comps i).arity)
    (hleft : ((s.comps i).leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    s.prioFamFaithful (acceptingBreakpointFamily σ A) nba x dec = 2 :=
  RawState.prioFamFaithful_eq_two_of_green_zero _ _ _ _ _
    (greenFam_zero_of_first_rank_zero_of_left nba s A x dec i hprt hacc har hleft hr0)

/-- Totality-free completeness from the eventual first-rank/first-left
    invariant. -/
theorem breakpointDPA_accepts_of_eventually_left_rank_zero [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (hInv : ∀ᶠ n in Filter.atTop, ∃ har : 0 < ((RawState.runFam
        (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).rank
            ⟨0, har⟩).val = 0 ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).leftChild
            nba ⟨0, har⟩ (w n)).Nonempty) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hInv
  have hprio : ∀ n, N ≤ n → (breakpointDPA nba σ A dec σs).prioSeq w n = 2 := by
    intro n hn
    obtain ⟨har, hr0, hleft⟩ := hN n hn
    rw [breakpointDPA_prioSeq]
    exact prioFamFaithful_eq_two_of_first_rank_zero_of_left nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec i hprt hacc har hleft hr0
  have hev : ∀ᶠ n in Filter.atTop, (breakpointDPA nba σ A dec σs).prioSeq w n = 2 :=
    Filter.eventually_atTop.mpr ⟨N, hprio⟩
  refine ⟨2, ⟨1, by omega⟩, hev.frequently, ?_⟩
  intro p hp hf
  rw [Filter.frequently_atTop] at hf
  obtain ⟨n, hn, hpn⟩ := hf N
  rw [hprio n hn] at hpn
  omega

/-- **Breakpoint completeness without `htotal`** on the all-accepting
    single-tuple class. -/
theorem breakpointDPA_accepts_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  have hpos : ∀ n, 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity := by
    intro n
    have hmem := run_mem_comps_of_prt_univ nba σ A dec σs w i hprt hstart hrun n
    exact MComponent.arity_pos_of_Qt_nonempty
      (c := ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i))
      ⟨u n, hmem⟩
  obtain ⟨N, hleftN⟩ := eventually_leftChild_nonempty nba σ A dec σs w i (by omega) hprt hacc
  refine breakpointDPA_accepts_of_eventually_left_rank_zero nba σ A dec σs w i (hprt i) hacc ?_
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  exact ⟨hpos n, run_first_rank_zero_of_prt_univ nba σ A dec σs w i hσ hprt hacc hpos n,
    hleftN n hn (hpos n)⟩

/-- **Breakpoint language theorem without `htotal`** on the all-accepting
    single-tuple class. -/
theorem breakpointDPA_language_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · exact BreakpointSound.breakpointDPA_sound_of_all_accept nba σ A dec σs w hacc
  · rintro ⟨u, hu, _hinf⟩
    rcases hu with ⟨hstart, hrun⟩
    exact breakpointDPA_accepts_of_all_accept nba σ A dec σs w i hσ hprt hacc hstart hrun

/-- Deterministic-SCC DPA with the faithful parity encoding. -/
noncomputable def deterministicDPA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) : DPA (RawState Q σ) Symbol where
  tr := fun s x => s.finalStepFam (deterministicPluginFamily σ) nba x dec σs
  start := RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ
  prio := fun s x => s.prioFamFaithful (deterministicPluginFamily σ) nba x dec

@[simp] theorem deterministicDPA_run_apply [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (deterministicDPA nba σ dec σs).run w n
      = RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, RawState.runFam_succ, ih]; rfl

@[simp] theorem deterministicDPA_prioSeq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (deterministicDPA nba σ dec σs).prioSeq w n
      = RawState.prioFamFaithful
          ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
            (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n))
          (deterministicPluginFamily σ) nba (w n) dec := by
  rw [DPA.prioSeq, deterministicDPA_run_apply]
  rfl

end LeanNbadet.Determinize
