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


end LeanNbadet.Determinize
