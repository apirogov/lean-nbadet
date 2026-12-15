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

variable {σ : ModularSetup Q} [Fintype Q]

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

namespace BreakpointReach

variable {σ : ModularSetup Q} [Fintype Q]

/-- `ReachAt n q`: `q` is the endpoint of an NBA run prefix of length `n` from
    an initial state on the word `w`. -/
def ReachAt (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) (n : ℕ) (q : Q) : Prop :=
  ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
    (∀ k < n, nba.Tr (u k) (w k) (u (k + 1))) ∧ u n = q

end BreakpointReach

/-! ## Pruning an empty prefix followed by one nonempty entry -/

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]


end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

end RawState


end LeanNbadet.Determinize
