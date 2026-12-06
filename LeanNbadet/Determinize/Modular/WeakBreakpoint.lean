/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicFamily
public import LeanNbadet.Determinize.Modular.PluginChecks

/-!
# Weak-NBA breakpoint/rejecting composition

For a weak NBA every SCC is either accepting (all states accepting) or
rejecting (no state accepting).  The intended combined heuristic then uses one
breakpoint tuple for all accepting SCCs and one standard tuple for all
rejecting SCCs, with the all-state background store.

This file sets up that two-tuple construction and records the partition facts
used by the composition proof.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- A weak NBA: every SCC is uniformly accepting or uniformly rejecting. -/
def WeakNBA (nba : NA.Buchi Q Symbol) : Prop :=
  ∀ c : NbaSCC nba, AcceptingSCC nba c ∨ RejectingSCC nba c

/-- In a weak NBA the accepting and rejecting state sets partition `Q`. -/
lemma weakNBA_union (nba : NA.Buchi Q Symbol) (hweak : WeakNBA nba) :
    acceptingStates nba ∪ rejectingStates nba = (Set.univ : Set Q) := by
  ext q
  constructor
  · intro _; exact Set.mem_univ q
  · intro _
    rcases hweak (q : NbaSCC nba) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- In a weak NBA the accepting and rejecting state sets are disjoint. -/
lemma weakNBA_disjoint (nba : NA.Buchi Q Symbol) :
    Disjoint (acceptingStates nba) (rejectingStates nba) := by
  refine Set.disjoint_left.mpr ?_
  intro q hacc hrej
  exact hrej q rfl (hacc q rfl)

/-- The two-tuple weak-NBA setup: accepting SCCs in tuple `0`, rejecting SCCs
    in tuple `1`. -/
noncomputable def weakBreakpointSetup (nba : NA.Buchi Q Symbol) :
    ModularSetup Q where
  m := 2
  prt := fun i => if (i : ℕ) = 0 then acceptingStates nba else rejectingStates nba
  prt_disjoint := by
    intro i j hij
    by_cases hi : (i : ℕ) = 0
    · have hj : (j : ℕ) ≠ 0 := by
        intro hj
        apply hij
        apply Fin.ext
        omega
      simpa [hi, hj] using weakNBA_disjoint nba
    · have hj : (j : ℕ) = 0 := by
        have hi' : (i : ℕ) = 1 := by
          have hlt := i.isLt
          change (i : ℕ) < 2 at hlt
          omega
        have hlt := j.isLt
        change (j : ℕ) < 2 at hlt
        have hne : (j : ℕ) ≠ 1 := by
          intro hj1
          apply hij
          apply Fin.ext
          omega
        omega
      simpa [hi, hj] using (weakNBA_disjoint nba).symm

/-- The weak setup's two-tuple size supports numeral `Fin` indices. -/
instance weakBreakpointSetupNeZero (nba : NA.Buchi Q Symbol) :
    NeZero (weakBreakpointSetup nba).m := ⟨by simp [weakBreakpointSetup]⟩

@[simp] lemma weakBreakpointSetup_m (nba : NA.Buchi Q Symbol) :
    (weakBreakpointSetup nba).m = 2 := rfl

@[simp] lemma weakBreakpointSetup_prt_zero (nba : NA.Buchi Q Symbol) :
    (weakBreakpointSetup nba).prt 0 = acceptingStates nba := by
  simp [weakBreakpointSetup]

@[simp] lemma weakBreakpointSetup_prt_one (nba : NA.Buchi Q Symbol) :
    (weakBreakpointSetup nba).prt 1 = rejectingStates nba := by
  simp [weakBreakpointSetup]

/-- The weak setup covers all states. -/
lemma weakBreakpointSetup_union (nba : NA.Buchi Q Symbol)
    (hweak : WeakNBA nba) :
    (⋃ i, (weakBreakpointSetup nba).prt i) = (Set.univ : Set Q) := by
  ext q
  constructor
  · intro _; exact Set.mem_univ q
  · intro _
    have hunion := weakNBA_union nba hweak
    have hq : q ∈ acceptingStates nba ∪ rejectingStates nba := by
      rw [hunion]; exact Set.mem_univ q
    rcases hq with hq | hq
    · exact Set.mem_iUnion.mpr ⟨⟨0, by simp [weakBreakpointSetup]⟩, by
        simpa [weakBreakpointSetup] using hq⟩
    · exact Set.mem_iUnion.mpr ⟨⟨1, by simp [weakBreakpointSetup]⟩, by
        simpa [weakBreakpointSetup] using hq⟩

/-- The weak-NBA combined family: breakpoint at tuple `0` (all accepting
    SCCs), standard at tuple `1` (all rejecting SCCs), background store. -/
noncomputable def weakBreakpointFamily (nba : NA.Buchi Q Symbol) :
    PluginFamily Q Symbol (weakBreakpointSetup nba) :=
  breakpointWithStandardFamily (weakBreakpointSetup nba) 0 (acceptingStates nba)

@[simp] lemma weakBreakpointFamily_rule_zero (nba : NA.Buchi Q Symbol) :
    (weakBreakpointFamily (Symbol := Symbol) nba).component.ruleOf
      0 = acceptingBreakpointComponentRule (acceptingStates nba) := by
  simp [weakBreakpointFamily]

@[simp] lemma weakBreakpointFamily_rule_one (nba : NA.Buchi Q Symbol) :
    (weakBreakpointFamily (Symbol := Symbol) nba).component.ruleOf
      1 = standardComponentRule := by
  classical
  have hne : (1 : Fin (weakBreakpointSetup nba).m) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simpa [weakBreakpointFamily] using
    breakpointWithStandardFamily_ruleOf_ne (weakBreakpointSetup nba)
      0 1 (acceptingStates nba) hne

@[simp] lemma weakBreakpointFamily_store (nba : NA.Buchi Q Symbol) :
    (weakBreakpointFamily (Symbol := Symbol) nba).store
      = backgroundStoreRule (Set.univ : Set Q) := rfl

/-- Tuple `0`'s wrong set is its stepped set outside the accepting states. -/
lemma weak_WiFam_zero (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    s.WiFam (weakBreakpointFamily nba) nba x 0
      = (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt
        \ acceptingStates nba := by
  simp [RawState.WiFam, weakBreakpointSetup_prt_zero]

/-- Tuple `0`'s incoming set lies in the accepting states. -/
lemma weak_Snew_zero_subset (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    s.SnewFam (weakBreakpointFamily nba) nba x 0 ⊆ acceptingStates nba := by
  intro q hq
  change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
    ∩ (weakBreakpointSetup nba).prt 0) \
      (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt) at hq
  simp only [weakBreakpointSetup_prt_zero, Set.mem_sdiff] at hq
  exact hq.1.2

/-- Tuple `0` (breakpoint) always relocates into the accepting states. -/
lemma weak_reloc_zero_Qt_subset (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 0).Qt
      ⊆ acceptingStates nba := by
  by_cases hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅
  · rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
        = (acceptingBreakpointRelocateStore (acceptingStates nba)
            (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
            (s.WiFam (weakBreakpointFamily nba) nba x 0)
            (s.SnewFam (weakBreakpointFamily nba) nba x 0)
            (s.stepStoreFam (weakBreakpointFamily nba) nba x)
            (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
            (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
            (by
              refine Set.disjoint_left.mpr ?_
              intro q hq hq'
              change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
                ∩ (weakBreakpointSetup nba).prt 0) \
                  (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt) at hq
              simp only [Set.mem_sdiff] at hq
              exact hq.2 hq')).1 from rfl]
    unfold acceptingBreakpointRelocateStore
    rw [dite_eq_left hQt]
    dsimp only
    rw [standardRelocate_Qt, hQt]
    simp only [Set.empty_sdiff, Set.empty_union]
    intro q hq
    rcases hq with hq | hq
    · exact weak_Snew_zero_subset nba s x hq
    · exact hq.2
  · rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
        = (acceptingBreakpointRelocateStore (acceptingStates nba)
            (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
            (s.WiFam (weakBreakpointFamily nba) nba x 0)
            (s.SnewFam (weakBreakpointFamily nba) nba x 0)
            (s.stepStoreFam (weakBreakpointFamily nba) nba x)
            (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
            (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
            (by
              refine Set.disjoint_left.mpr ?_
              intro q hq hq'
              change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
                ∩ (weakBreakpointSetup nba).prt 0) \
                  (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt) at hq
              simp only [Set.mem_sdiff] at hq
              exact hq.2 hq')).1 from rfl]
    unfold acceptingBreakpointRelocateStore
    rw [dite_eq_right hQt]
    dsimp only
    rw [removeWrong_Qt, weak_WiFam_zero]
    intro q hq
    by_contra hqA
    exact hq.2 ⟨hq.1, hqA⟩

/-- Tuple `1`'s wrong set is its stepped set outside the rejecting states. -/
lemma weak_WiFam_one (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    s.WiFam (weakBreakpointFamily nba) nba x 1
      = (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt
        \ rejectingStates nba := by
  simp [RawState.WiFam, weakBreakpointSetup_prt_one]

/-- Tuple `1`'s incoming set lies in the rejecting states. -/
lemma weak_Snew_one_subset (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    s.SnewFam (weakBreakpointFamily nba) nba x 1 ⊆ rejectingStates nba := by
  intro q hq
  change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
    ∩ (weakBreakpointSetup nba).prt 1) \
      (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt) at hq
  simp only [weakBreakpointSetup_prt_one, Set.mem_sdiff] at hq
  exact hq.1.2

/-- Tuple `1` (standard) always relocates into the rejecting states. -/
lemma weak_reloc_one_Qt_subset (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 1).Qt
      ⊆ rejectingStates nba := by
  rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 1)
      = standardRelocate (s.stepCompFam (weakBreakpointFamily nba) nba x 1)
          (s.WiFam (weakBreakpointFamily nba) nba x 1)
          (s.SnewFam (weakBreakpointFamily nba) nba x 1)
          (s.stepPool + 1) (s.stepPool + (weakBreakpointSetup nba).m)
          (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
          (by
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
              ∩ (weakBreakpointSetup nba).prt 1) \
                (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt) at hq
            simp only [Set.mem_sdiff] at hq
            exact hq.2 hq') from rfl]
  rw [standardRelocate_Qt, weak_WiFam_one]
  intro q hq
  rcases hq with hq | hq
  · by_contra hqR
    exact hq.2 ⟨hq.1, hqR⟩
  · exact weak_Snew_one_subset nba s x hq

/-- One weak-family transition keeps tuple `0` inside `A` and tuple `1` inside
    `R`. -/
lemma weak_finalStep_Qt_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    ((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).Qt
        ⊆ acceptingStates nba ∧
      ((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 1).Qt
        ⊆ rejectingStates nba := by
  constructor
  · change (s.finalCompCFam (weakBreakpointFamily nba) nba x dec σs 0).Qt
      ⊆ acceptingStates nba
    exact Set.Subset.trans
      (RawState.finalCompCFam_Qt_subset_relocCompFam (weakBreakpointFamily nba)
        nba s x dec σs 0)
      (weak_reloc_zero_Qt_subset nba s x)
  · change (s.finalCompCFam (weakBreakpointFamily nba) nba x dec σs 1).Qt
      ⊆ rejectingStates nba
    exact Set.Subset.trans
      (RawState.finalCompCFam_Qt_subset_relocCompFam (weakBreakpointFamily nba)
        nba s x dec σs 1)
      (weak_reloc_one_Qt_subset nba s x)

/-- At every step of the weak run, tuple `0` stays inside the accepting states
    and tuple `1` stays inside the rejecting states. -/
lemma weak_run_Qt_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n,
      ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0).Qt ⊆ acceptingStates nba ∧
      ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 1).Qt ⊆ rejectingStates nba := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [RawState.initFam, MComponent.Qt, weakBreakpointSetup_prt_zero]
    · simp [RawState.initFam, MComponent.Qt, weakBreakpointSetup_prt_one]
  | succ n _ih =>
    simpa only [RawState.runFam_succ] using
      weak_finalStep_Qt_subset nba
        (RawState.runFam (weakBreakpointFamily nba) nba dec σs
          (RawState.initFam (weakBreakpointFamily nba).store nba
            (weakBreakpointSetup nba)) w n)
        (w n) dec σs

/-- The weak family's stepped store is the successor image of the store. -/
@[simp] lemma weak_stepStoreFam (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    s.stepStoreFam (weakBreakpointFamily nba) nba x = nba.setImage s.store x := by
  simp [RawState.stepStoreFam, RawState.stepStoreOf, weakBreakpointFamily, backgroundStoreRule]

/-- Tuple `0`'s incoming set is disjoint from its stepped set. -/
lemma weak_Snew_zero_disjoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    Disjoint (s.SnewFam (weakBreakpointFamily nba) nba x 0)
      (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt := by
  refine Set.disjoint_left.mpr ?_
  intro q hq hq'
  change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
    ∩ (weakBreakpointSetup nba).prt 0) \
      (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt) at hq
  simp only [Set.mem_sdiff] at hq
  exact hq.2 hq'

/-- At a breakpoint tuple `0` defers nothing. -/
lemma weak_relocStore_zero_deferred_of_empty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅) :
    (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 0).2.1 = ∅ := by
  unfold RawState.relocCompStoreFam RawState.relocCompStoreOf
  simp only [weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_deferred_of_empty
    (A := acceptingStates nba)
    (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
    (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
    (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
    (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
    (freshRank := s.stepPool + 0) (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
    (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
    (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt

/-- At a breakpoint tuple `0` releases the accepting part of the stepped store. -/
lemma weak_relocStore_zero_released_of_empty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅) :
    (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 0).2.2
      = s.stepStoreFam (weakBreakpointFamily nba) nba x ∩ acceptingStates nba := by
  unfold RawState.relocCompStoreFam RawState.relocCompStoreOf
  simp only [weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_released_of_empty
    (A := acceptingStates nba)
    (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
    (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
    (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
    (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
    (freshRank := s.stepPool + 0) (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
    (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
    (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt

/-- Outside a breakpoint tuple `0` defers wrong and incoming states. -/
lemma weak_relocStore_zero_deferred_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅) :
    (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 0).2.1
      = s.WiFam (weakBreakpointFamily nba) nba x 0
        ∪ s.SnewFam (weakBreakpointFamily nba) nba x 0 := by
  unfold RawState.relocCompStoreFam RawState.relocCompStoreOf
  simp only [weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_deferred_of_nonempty
    (A := acceptingStates nba)
    (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
    (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
    (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
    (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
    (freshRank := s.stepPool + 0) (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
    (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
    (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt

/-- Outside a breakpoint tuple `0` releases nothing. -/
lemma weak_relocStore_zero_released_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅) :
    (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 0).2.2 = ∅ := by
  unfold RawState.relocCompStoreFam RawState.relocCompStoreOf
  simp only [weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_released_of_nonempty
    (A := acceptingStates nba)
    (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
    (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
    (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
    (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
    (freshRank := s.stepPool + 0) (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
    (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
    (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt

/-- Tuple `1` (standard) never defers states. -/
@[simp] lemma weak_relocStore_one_deferred (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 1).2.1 = ∅ := by
  unfold RawState.relocCompStoreFam RawState.relocCompStoreOf
  simp only [weakBreakpointFamily_rule_one, standardComponentRule]

/-- Tuple `1` (standard) never releases states. -/
@[simp] lemma weak_relocStore_one_released (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 1).2.2 = ∅ := by
  unfold RawState.relocCompStoreFam RawState.relocCompStoreOf
  simp only [weakBreakpointFamily_rule_one, standardComponentRule]

/-- At a breakpoint, a stored accepting successor is released into tuple `0`. -/
lemma weakStoreSuccMemRelocZeroOfBreakpoint (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) {q q' : Q}
    (hstore : q ∈ s.store) (htr : nba.Tr q x q')
    (hqA : q' ∈ acceptingStates nba)
    (hempty : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅) :
    q' ∈ (s.relocCompFam (weakBreakpointFamily nba) nba x 0).Qt := by
  have hstepStore : q' ∈ s.stepStoreFam (weakBreakpointFamily nba) nba x := by
    rw [weak_stepStoreFam]
    exact LTS.mem_setImage.mpr ⟨q, hstore, htr⟩
  have hrel : q' ∈ (s.relocCompStoreFam (weakBreakpointFamily nba) nba x 0).2.2 := by
    rw [weak_relocStore_zero_released_of_empty nba s x hempty]
    exact ⟨hstepStore, hqA⟩
  exact RawState.relocCompFamQtOfReleased (weakBreakpointFamily nba) nba s
    (acceptingStates nba) x 0 (weakBreakpointFamily_rule_zero nba) hrel

/-- A stepped-store state either stays in the store or is released into
    tuple `0`. -/
lemma weak_mem_store_or_reloc_zero_of_mem_stepStore
    (nba : NA.Buchi Q Symbol) (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) {q : Q}
    (hq : q ∈ s.stepStoreFam (weakBreakpointFamily nba) nba x) :
    q ∈ (s.relocStateFam (weakBreakpointFamily nba) nba x).store ∨
      q ∈ (s.relocCompFam (weakBreakpointFamily nba) nba x 0).Qt := by
  classical
  by_cases hrel : q ∈ ⋃ i, (s.relocCompStoreFam (weakBreakpointFamily nba) nba x i).2.2
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hrel
    have hi' : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have := i.isLt
      change (i : ℕ) < 2 at this
      omega
    rcases hi' with h0 | h1
    · have hieq : i = 0 := Fin.ext (by simpa using h0)
      subst hieq
      right
      exact RawState.acceptingBreakpointRelocateStore_released_subset_fst
        (acceptingStates nba)
        (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
        (s.WiFam (weakBreakpointFamily nba) nba x 0)
        (s.SnewFam (weakBreakpointFamily nba) nba x 0)
        (s.stepStoreFam (weakBreakpointFamily nba) nba x)
        (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
        (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
        (by exact weak_Snew_zero_disjoint nba s x) hi
    · have hieq : i = 1 := Fin.ext (by simpa using h1)
      subst hieq
      rw [weak_relocStore_one_released] at hi
      simp at hi
  · left
    change q ∈ (((s.stepStoreFam (weakBreakpointFamily nba) nba x \
        ⋃ i, (s.relocCompStoreFam (weakBreakpointFamily nba) nba x i).2.2)
      ∪ ⋃ i, (s.relocCompStoreFam (weakBreakpointFamily nba) nba x i).2.1))
    exact Or.inl ⟨hq, hrel⟩

/-- An accepting stepped state survives tuple `0`'s relocation. -/
lemma weak_step_to_reloc_zero_of_mem_accept
    (nba : NA.Buchi Q Symbol) (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) {q : Q} (hqA : q ∈ acceptingStates nba)
    (hq : q ∈ (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt) :
    q ∈ (s.relocCompFam (weakBreakpointFamily nba) nba x 0).Qt := by
  by_cases hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅
  · exact absurd hq (by simp [hQt])
  · rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
        = (acceptingBreakpointRelocateStore (acceptingStates nba)
            (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
            (s.WiFam (weakBreakpointFamily nba) nba x 0)
            (s.SnewFam (weakBreakpointFamily nba) nba x 0)
            (s.stepStoreFam (weakBreakpointFamily nba) nba x)
            (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
            (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
            (by exact weak_Snew_zero_disjoint nba s x)).1 from rfl]
    rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty
      (A := acceptingStates nba)
      (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
      (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
      (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
      (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
      (freshRank := s.stepPool + 0)
      (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
      (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
      (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt]
    refine ⟨hq, ?_⟩
    by_contra hqW
    rw [weak_WiFam_zero] at hqW
    exact hqW.2 hqA

/-- Tuple `0`'s stepped union is the successor image of its tracked set. -/
lemma weak_step_zero_Qt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt
      = nba.setImage (s.comps 0).Qt x := by
  rw [RawState.stepCompFam, RawState.stepCompOf]
  change (MComponent.step nba (s.comps 0) x (s.offset 0) s.stepPool _).Qt
    = nba.setImage (s.comps 0).Qt x
  rw [MComponent.step_Qt]

/-- An accepting run is tracked by tuple `0` or by the background store at
    every step. -/
lemma weak_track_accepting_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0).Qt ∨
      u n ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).store := by
  intro n
  induction n with
  | zero =>
    left
    simp [RawState.initFam, MComponent.Qt, weakBreakpointSetup_prt_zero,
      hstart, hA 0]
  | succ n ih =>
    rcases ih with hcomp | hstore
    · rw [RawState.runFam_succ]
      left
      apply RawState.relocCompFam_Qt_subset_finalCompCFam
      exact weak_step_to_reloc_zero_of_mem_accept nba _ (w n) (hA (n + 1)) (by
        rw [weak_step_zero_Qt]
        exact LTS.mem_setImage.mpr ⟨u n, hcomp, hrun n⟩)
    · rw [RawState.runFam_succ]
      have hstepStore : u (n + 1) ∈
          (RawState.runFam (weakBreakpointFamily nba) nba dec σs
            (RawState.initFam (weakBreakpointFamily nba).store nba
              (weakBreakpointSetup nba)) w n).stepStoreFam
            (weakBreakpointFamily nba) nba (w n) := by
        rw [weak_stepStoreFam]
        exact LTS.mem_setImage.mpr ⟨u n, hstore, hrun n⟩
      rcases weak_mem_store_or_reloc_zero_of_mem_stepStore nba _ (w n) hstepStore with
        hnew | hrel
      · right
        simpa [RawState.finalStepFam, RawState.finalStepOf] using hnew
      · left
        exact RawState.relocCompFam_Qt_subset_finalCompCFam
          (weakBreakpointFamily nba) nba _ (w n) dec σs 0 hrel

/-- A slice of length at most two with an empty second entry has at most one
    nonempty entry. -/
lemma filter_nonempty_length_le_one_of_second_empty (ps : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h2 : ps.length ≤ 2)
    (hempty : ∀ (h1 : 1 < ps.length), ¬ (ps[1]'h1).s.Nonempty) :
    (ps.filter (·.s.Nonempty)).length ≤ 1 := by
  cases ps with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => by_cases ha : a.s.Nonempty <;> simp [ha]
    | cons b rest =>
      have hlen : rest.length = 0 := by
        have := h2
        simp only [List.length_cons] at this
        omega
      have hrest : rest = [] := List.length_eq_zero_iff.mp hlen
      rw [hrest] at *
      have hb : ¬ b.s.Nonempty := hempty (by simp)
      rw [List.filter_cons, List.filter_cons]
      simp only [hb, decide_false, Bool.false_eq_true, ite_false, List.filter_nil]
      split <;> simp

/-- Outside a breakpoint tuple `0`'s relocated pre-slice is its stepped
    pre-slice with wrong states removed. -/
lemma weak_reloc_zero_toPreSlice_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice
      = (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (weakBreakpointFamily nba) nba x 0, e.r⟩ :
            PreEntry Q)) := by
  rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
      = (acceptingBreakpointRelocateStore (acceptingStates nba)
          (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
          (s.WiFam (weakBreakpointFamily nba) nba x 0)
          (s.SnewFam (weakBreakpointFamily nba) nba x 0)
          (s.stepStoreFam (weakBreakpointFamily nba) nba x)
          (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
          (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
          (by exact weak_Snew_zero_disjoint nba s x)).1 from rfl]
  rw [acceptingBreakpointRelocateStore_fst_of_nonempty
    (A := acceptingStates nba)
    (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
    (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
    (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
    (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
    (freshRank := s.stepPool + 0)
    (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
    (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
    (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt]
  exact toPreSlice_removeWrong (by omega) _ _

/-- At a breakpoint tuple `0`'s relocated pre-slice is its stepped pre-slice
    with wrong states removed and one incoming set appended. -/
lemma weak_reloc_zero_toPreSlice_of_empty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice
      = (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (weakBreakpointFamily nba) nba x 0, e.r⟩ :
            PreEntry Q))
        ++ [(⟨s.SnewFam (weakBreakpointFamily nba) nba x 0
              ∪ (s.stepStoreFam (weakBreakpointFamily nba) nba x
                ∩ acceptingStates nba),
              s.stepPool + 0⟩ : PreEntry Q)] := by
  rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
      = (acceptingBreakpointRelocateStore (acceptingStates nba)
          (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
          (s.WiFam (weakBreakpointFamily nba) nba x 0)
          (s.SnewFam (weakBreakpointFamily nba) nba x 0)
          (s.stepStoreFam (weakBreakpointFamily nba) nba x)
          (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
          (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
          (by exact weak_Snew_zero_disjoint nba s x)).1 from rfl]
  rw [acceptingBreakpointRelocateStore_fst_of_empty
    (A := acceptingStates nba)
    (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
    (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
    (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
    (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
    (freshRank := s.stepPool + 0)
    (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
    (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
    (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt]
  rw [toPreSlice_standardRelocate]

/-- The rejecting right child of tuple `0` lies in its wrong set. -/
lemma weak_rightChild_subset_WiFam_zero (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (j : Fin (s.comps 0).arity) :
    (s.comps 0).rightChild nba j x ⊆ s.WiFam (weakBreakpointFamily nba) nba x 0 := by
  intro q hq
  rw [weak_WiFam_zero]
  refine ⟨?_, ?_⟩
  · rw [weak_step_zero_Qt]
    have hred : q ∈ (s.comps 0).reducedSucc nba j x := hq.1
    have hunion : q ∈ ⋃ k, (s.comps 0).reducedSucc nba k x := Set.mem_iUnion.mpr ⟨j, hred⟩
    rw [MComponent.reducedSucc_union_eq_image] at hunion
    exact hunion
  · exact fun hqA => hq.2 (acceptingStates_subset_accept nba hqA)

/-- The second mapped step entry of tuple `0` is empty when its arity is at
    most one. -/
lemma weak_step_zero_second_mapped_empty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (h1 : (s.comps 0).arity ≤ 1) :
    ∀ (hlen : 1 < ((s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (weakBreakpointFamily nba) nba x 0, e.r⟩ :
        PreEntry Q))).length),
      ¬ (((s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (weakBreakpointFamily nba) nba x 0, e.r⟩ :
          PreEntry Q)))[1]'hlen).s.Nonempty := by
  intro hlen hne
  have hlenStep : 1 < (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length := by
    simpa using hlen
  have hstepLen : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length
      = (s.comps 0).arity * 2 := by
    simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf,
      weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule, MComponent.step]
  have har : (s.comps 0).arity = 1 := by omega
  have harpos : 0 < (s.comps 0).arity := by omega
  let j : Fin (s.comps 0).arity := ⟨0, harpos⟩
  have hgetStep : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[1]'hlenStep =
      (⟨(s.comps 0).rightChild nba j x, ((s.comps 0).rank j).val⟩ : PreEntry Q) := by
    have h := step_entry_odd nba (s.comps 0) x (s.offset 0) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 0) j
    simpa only [RawState.stepCompFam, RawState.stepCompOf, weakBreakpointFamily_rule_zero,
      acceptingBreakpointComponentRule, j, Nat.zero_mul, Nat.zero_add] using h
  have hmapget : ((s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (weakBreakpointFamily nba) nba x 0, e.r⟩ :
        PreEntry Q)))[1]'hlen
      = (⟨(s.comps 0).rightChild nba j x
            \ s.WiFam (weakBreakpointFamily nba) nba x 0, ((s.comps 0).rank j).val⟩ :
          PreEntry Q) := by
    rw [List.getElem_map, hgetStep]
  rw [hmapget] at hne
  obtain ⟨q, hq⟩ := hne
  exact hq.2 (weak_rightChild_subset_WiFam_zero nba s x j hq.1)

/-- At a breakpoint all mapped stepped entries of tuple `0` are empty. -/
lemma weak_reloc_zero_filter_empty_of_step_empty
    (nba : NA.Buchi Q Symbol) (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅) :
    (((s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (weakBreakpointFamily nba) nba x 0, e.r⟩ :
        PreEntry Q))).filter (·.s.Nonempty)) = [] := by
  classical
  rw [List.filter_eq_nil_iff]
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hset0 : e0.s = ∅ := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he0
    have hk' : k < (s.stepCompFam (weakBreakpointFamily nba) nba x 0).arity := by
      simpa [MComponent.toPreSlice_length] using hk
    rw [toPreSlice_getElem]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hmem : q ∈ (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt :=
      Set.mem_iUnion.mpr ⟨⟨k, hk'⟩, hq⟩
    rw [hQt] at hmem
    exact hmem
  simp [hset0]

/-- Tuple `0`'s pruned slice has length at most one when its arity is at most
    one. -/
lemma weak_prune_zero_length_le_one [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h1 : (s.comps 0).arity ≤ 1) :
    (s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice.length ≤ 1 := by
  by_cases hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅
  · rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      weak_reloc_zero_toPreSlice_of_empty nba s x hQt, List.filter_append,
      weak_reloc_zero_filter_empty_of_step_empty nba s x hQt, List.nil_append]
    rw [List.filter_cons, List.filter_nil]
    split <;> simp
  · rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      weak_reloc_zero_toPreSlice_of_nonempty nba s x hQt]
    apply filter_nonempty_length_le_one_of_second_empty
    · have hstepLen : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length
          = (s.comps 0).arity * 2 := by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf,
          weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule, MComponent.step]
      simp only [List.length_map, hstepLen]
      omega
    · intro hlen
      exact weak_step_zero_second_mapped_empty nba s x h1 hlen

/-- One weak-family transition keeps tuple `0`'s arity at most one. -/
lemma weak_finalStep_zero_arity_le_one [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h1 : (s.comps 0).arity ≤ 1) :
    ((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).arity ≤ 1 := by
  change (s.finalCompCFam (weakBreakpointFamily nba) nba x dec σs 0).arity ≤ 1
  exact le_trans
    (finalCompCFam_arity_le_prune (weakBreakpointFamily nba) nba s x dec σs 0)
    (weak_prune_zero_length_le_one nba s x dec h1)

/-- Tuple `0` keeps arity at most one throughout the weak run. -/
lemma weak_run_zero_arity_le_one [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity ≤ 1 := by
  intro n
  induction n with
  | zero => simp [RawState.initFam]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact weak_finalStep_zero_arity_le_one nba _ (w n) dec σs ih

/-- A run that starts in the accepting states and stays there is tracked by
    tuple `0` at every step. -/
lemma weak_run_zero_mem_of_hA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).Qt := by
  intro n
  induction n with
  | zero =>
    simp [RawState.initFam, MComponent.Qt, weakBreakpointSetup_prt_zero, hstart, hA 0]
  | succ n ih =>
    rw [RawState.runFam_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact weak_step_to_reloc_zero_of_mem_accept nba _ (w n) (hA (n + 1)) (by
      rw [weak_step_zero_Qt]
      exact LTS.mem_setImage.mpr ⟨u n, ih, hrun n⟩)

/-- Run tracking from an arbitrary raw state that already contains the run's
    first state in tuple `0`: a run staying in the accepting states remains in
    tuple `0` at every step. -/
lemma weakRunZeroMemFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q (weakBreakpointSetup nba))
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).Qt := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [RawState.runFam_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact weak_step_to_reloc_zero_of_mem_accept nba _ (w n) (hA (n + 1)) (by
      rw [weak_step_zero_Qt]
      exact LTS.mem_setImage.mpr ⟨u n, ih, hrun n⟩)

/-- Tuple `0`'s arity is exactly one along a tracked accepting run from an
    arbitrary raw start whose tuple `0` has arity at most one. -/
lemma weakRunZeroArityOneFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q (weakBreakpointSetup nba))
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (n : ℕ) :
    ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).arity = 1 := by
  have hmem := weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun
  have hle : ∀ n, ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).arity
      ≤ 1 := by
    intro n
    induction n with
    | zero => simpa using h0le
    | succ n ih =>
      rw [RawState.runFam_succ]
      exact weak_finalStep_zero_arity_le_one nba _ (w n) dec σs ih
  have hpos : 0 < ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).arity :=
    MComponent.arity_pos_of_Qt_nonempty
      (c := ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0))
      ⟨u n, hmem n⟩
  exact le_antisymm (hle n) hpos


/-- Under a valid SCC assignment, an accepting state tracked by the weak family
    and not in the buffer is tracked by the breakpoint tuple: tuple `1` only
    holds rejecting states. -/
lemma weakMemCompZeroOfMemTrackedOfMemA (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba))
    (h1 : (s.comps 1).Qt ⊆ rejectingStates nba)
    {q : Q} (hqA : q ∈ acceptingStates nba)
    (htr : q ∈ s.Tracked) (hstore : q ∉ s.store) :
    q ∈ (s.comps 0).Qt := by
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨i, hi⟩
  · exact absurd hst hstore
  · have hi' : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have := i.isLt
      change (i : ℕ) < 2 at this
      omega
    rcases hi' with h0 | h1'
    · have hieq : i = 0 := Fin.ext (by simpa using h0)
      subst hieq
      exact hi
    · have hieq : i = 1 := Fin.ext (by simpa using h1')
      subst hieq
      exact absurd (h1 hi) (Set.disjoint_left.mp (weakNBA_disjoint nba) hqA)

/-- Run-level form of the SCC-assignment principle: an accepting run state
    tracked by the weak run and outside the buffer is in tuple `0`. -/
lemma weakRunMemCompZeroOfMemA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (n : ℕ)
    (hA : u n ∈ acceptingStates nba)
    (htr : u n ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).Tracked)
    (hstore : u n ∉ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).store) :
    u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).Qt :=
  weakMemCompZeroOfMemTrackedOfMemA nba _ (weak_run_Qt_subset nba dec σs w n).2 hA htr hstore


/-- Under the SCC-assignment invariants (every run state tracked, no accepting
    state in the buffer), a run that stays in the accepting states from `N` is
    tracked by the breakpoint tuple from `N` on. -/
lemma weakRunZeroMemOfTrackedAndStoreFree [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (N : ℕ)
    (hA : ∀ n ≥ N, u n ∈ acceptingStates nba)
    (htracked : ∀ n ≥ N, u n ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).Tracked)
    (hstore : ∀ n ≥ N, u n ∉ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).store) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).Qt := by
  intro n hn
  exact weakRunMemCompZeroOfMemA nba dec σs w n (hA n hn) (htracked n hn) (hstore n hn)

/-- Outside a breakpoint, tuple `0`'s first relocated entry is the accepting
    left child with the fresh rank. -/
lemma weak_reloc_zero_entry_zero_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (h1 : (s.comps 0).arity = 1)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅)
    (hlen : 0 < (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[0]'hlen
      = (⟨(s.comps 0).leftChild nba ⟨0, by omega⟩ x
            \ s.WiFam (weakBreakpointFamily nba) nba x 0,
          s.poolSize + (s.offset 0) + 0⟩ : PreEntry Q) := by
  have hsome : (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[0]? =
      some (⟨(s.comps 0).leftChild nba ⟨0, by omega⟩ x
            \ s.WiFam (weakBreakpointFamily nba) nba x 0,
          s.poolSize + (s.offset 0) + 0⟩ : PreEntry Q) := by
    rw [weak_reloc_zero_toPreSlice_of_nonempty nba s x hQt, List.getElem?_map]
    have hstepLen : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length = 2 := by
      simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf,
        weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule, MComponent.step]
      omega
    have hsomeStep : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[0]? =
        some (⟨(s.comps 0).leftChild nba ⟨0, by omega⟩ x,
          s.poolSize + (s.offset 0) + 0⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (by
        simpa only [RawState.stepCompFam, RawState.stepCompOf, weakBreakpointFamily_rule_zero,
          acceptingBreakpointComponentRule, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] using
          step_entry_even nba (s.comps 0) x (s.offset 0) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 0)
            ⟨0, by omega⟩)
    rw [hsomeStep]
    rfl
  exact (List.getElem?_eq_some_iff.mp hsome).choose_spec

/-- Outside a breakpoint, tuple `0`'s second relocated entry is the rejecting
    right child with its parent rank. -/
lemma weak_reloc_zero_entry_one_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (h1 : (s.comps 0).arity = 1)
    (hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅)
    (hlen : 1 < (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[1]'hlen
      = (⟨(s.comps 0).rightChild nba ⟨0, by omega⟩ x
            \ s.WiFam (weakBreakpointFamily nba) nba x 0,
          ((s.comps 0).rank ⟨0, by omega⟩).val⟩ : PreEntry Q) := by
  have hsome : (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[1]? =
      some (⟨(s.comps 0).rightChild nba ⟨0, by omega⟩ x
            \ s.WiFam (weakBreakpointFamily nba) nba x 0,
          ((s.comps 0).rank ⟨0, by omega⟩).val⟩ : PreEntry Q) := by
    rw [weak_reloc_zero_toPreSlice_of_nonempty nba s x hQt, List.getElem?_map]
    have hsomeStep : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice[1]? =
        some (⟨(s.comps 0).rightChild nba ⟨0, by omega⟩ x,
          ((s.comps 0).rank ⟨0, by omega⟩).val⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem (by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf,
          weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule, MComponent.step]
        omega)]
      exact congrArg some (by
        simpa only [RawState.stepCompFam, RawState.stepCompOf, weakBreakpointFamily_rule_zero,
          acceptingBreakpointComponentRule, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] using
          step_entry_odd nba (s.comps 0) x (s.offset 0) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 0)
            ⟨0, by omega⟩)
    rw [hsomeStep]
    rfl
  exact (List.getElem?_eq_some_iff.mp hsome).choose_spec

/-- A two-entry slice whose first entry is nonempty and whose second entry is
    empty with the smaller rank prunes to the singleton carrying the first set
    and the (consolidated) second rank. -/
lemma prunePairSlice (e0 e1 : PreEntry Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0 : e0.s.Nonempty) (h1 : ¬ e1.s.Nonempty) (hr : e1.r ≤ e0.r) :
    (prune [e0, e1]).slice = [(⟨e0.s, e1.r⟩ : PreEntry Q)] := by
  simp only [prune, pruneWalk, h0, h1, ↓reduceIte]
  have hmin : List.minD e0.r [e0.r, e1.r] = e1.r := by
    simp only [List.minD, List.foldl_cons, List.foldl_nil]
    by_cases h : e0.r ≤ e1.r
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
  rw [hmin]
  simp

/-- Outside a breakpoint, the arity-one relocated step prunes to a single
    survivor whose rank is the current tuple rank. -/
lemma weakStepZeroPruneSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h1 : (s.comps 0).arity = 1)
    {q q' : Q} (hq : q ∈ (s.comps 0).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ acceptingStates nba) :
    ∃ e : PreEntry Q,
      (s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice = [e] ∧
      e.s.Nonempty ∧ e.r = ((s.comps 0).rank ⟨0, by omega⟩).val := by
  let j : Fin (s.comps 0).arity := ⟨0, by omega⟩
  have hq'step : q' ∈ (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt := by
    rw [weak_step_zero_Qt]
    exact LTS.mem_setImage.mpr ⟨q, Set.mem_iUnion.mpr ⟨j, hq⟩, htr⟩
  have hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hq'step⟩
  let ps := (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice
  let e0 : PreEntry Q :=
    ⟨(s.comps 0).leftChild nba j x \ s.WiFam (weakBreakpointFamily nba) nba x 0,
      s.poolSize + (s.offset 0) + 0⟩
  let e1 : PreEntry Q :=
    ⟨(s.comps 0).rightChild nba j x \ s.WiFam (weakBreakpointFamily nba) nba x 0,
      ((s.comps 0).rank j).val⟩
  have hpslen : ps.length = 2 := by
    have hpre := weak_reloc_zero_toPreSlice_of_nonempty nba s x hQt
    have hstepLen : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length = 2 := by
      simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf,
        weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule, MComponent.step]
      omega
    rw [show ps = _ from hpre, List.length_map, hstepLen]
  have hlen0 : 0 < ps.length := by omega
  have hlen1 : 1 < ps.length := by omega
  have hentry0 : ps[0]'hlen0 = e0 := by
    simpa only [ps, j, e0] using weak_reloc_zero_entry_zero_of_nonempty nba s x h1 hQt hlen0
  have hentry1 : ps[1]'hlen1 = e1 := by
    simpa only [ps, j, e1] using weak_reloc_zero_entry_one_of_nonempty nba s x h1 hQt hlen1
  have h0ne : e0.s.Nonempty := by
    refine ⟨q', ?_, ?_⟩
    · refine ⟨?_, acceptingStates_subset_accept nba hqA⟩
      rw [MComponent.reducedSucc]
      refine ⟨LTS.mem_setImage.mpr ⟨q, hq, htr⟩, ?_⟩
      rw [MComponent.leftUnion_zero _ (by omega), LTS.setImage_empty]
      simp
    · rw [weak_WiFam_zero]
      exact fun hq0 => hq0.2 hqA
  have h1empty : ¬ e1.s.Nonempty := by
    intro hne
    obtain ⟨q'', hq''⟩ := hne
    exact hq''.2 (weak_rightChild_subset_WiFam_zero nba s x j hq''.1)
  have hrank : e1.r ≤ e0.r := by
    simp only [e0, e1]
    have := j.isLt
    omega
  have hpsEq : ps = [e0, e1] := by
    apply List.ext_getElem
    · simp [hpslen]
    · intro k _ hk2
      have hk : k = 0 ∨ k = 1 := by
        simp only [List.length_cons, List.length_nil] at hk2
        omega
      rcases hk with rfl | rfl
      · simpa using hentry0
      · simpa using hentry1
  have hslice : (s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice
      = [(⟨e0.s, e1.r⟩ : PreEntry Q)] := by
    change (prune ps).slice = [(⟨e0.s, e1.r⟩ : PreEntry Q)]
    rw [hpsEq]
    exact prunePairSlice e0 e1 h0ne h1empty hrank
  exact ⟨⟨e0.s, e1.r⟩, hslice, h0ne, by simp only [e1, j]⟩

lemma weak_step_zero_prune_head_of_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h1 : (s.comps 0).arity = 1)
    (hr0 : ((s.comps 0).rank ⟨0, by omega⟩).val = 0)
    {q q' : Q} (hq : q ∈ (s.comps 0).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ acceptingStates nba) :
    ∃ h0 : 0 < (s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice.length,
      ((s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice[0]'h0).s.Nonempty ∧
      ((s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice[0]'h0).r = 0 := by
  let j : Fin (s.comps 0).arity := ⟨0, by omega⟩
  have hq'step : q' ∈ (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt := by
    rw [weak_step_zero_Qt]
    exact LTS.mem_setImage.mpr ⟨q, Set.mem_iUnion.mpr ⟨j, hq⟩, htr⟩
  have hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hq'step⟩
  let ps := (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice
  have hpslen : ps.length = 2 := by
    have hpre := weak_reloc_zero_toPreSlice_of_nonempty nba s x hQt
    have hstepLen : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice.length = 2 := by
      simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf,
        weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule, MComponent.step]
      omega
    rw [show ps = _ from hpre, List.length_map, hstepLen]
  have hlen0 : 0 < ps.length := by omega
  have hlen1 : 1 < ps.length := by omega
  have hentry0 : ps[0]'hlen0 =
      (⟨(s.comps 0).leftChild nba j x
          \ s.WiFam (weakBreakpointFamily nba) nba x 0,
        s.poolSize + (s.offset 0) + 0⟩ : PreEntry Q) := by
    simpa only [ps, j] using weak_reloc_zero_entry_zero_of_nonempty nba s x h1 hQt hlen0
  have hentry1 : ps[1]'hlen1 =
      (⟨(s.comps 0).rightChild nba j x
          \ s.WiFam (weakBreakpointFamily nba) nba x 0,
        ((s.comps 0).rank j).val⟩ : PreEntry Q) := by
    simpa only [ps, j] using weak_reloc_zero_entry_one_of_nonempty nba s x h1 hQt hlen1
  have h0neNat : (ps[0]'hlen0).s.Nonempty := by
    rw [hentry0]
    refine ⟨q', ?_, ?_⟩
    · refine ⟨?_, acceptingStates_subset_accept nba hqA⟩
      rw [MComponent.reducedSucc]
      refine ⟨LTS.mem_setImage.mpr ⟨q, hq, htr⟩, ?_⟩
      rw [MComponent.leftUnion_zero _ (by omega), LTS.setImage_empty]
      simp
    · rw [weak_WiFam_zero]
      exact fun hq0 => hq0.2 hqA
  have h1emptyNat : ¬ (ps[1]'hlen1).s.Nonempty := by
    rw [hentry1]
    intro hne
    obtain ⟨q'', hq''⟩ := hne
    exact hq''.2 (weak_rightChild_subset_WiFam_zero nba s x j hq''.1)
  have h1rNat : (ps[1]'hlen1).r = 0 := by
    rw [hentry1]
    exact hr0
  have h0ne : (ps.get ⟨0, by omega⟩).s.Nonempty := by
    simpa [List.get_eq_getElem] using h0neNat
  have h1empty : ¬ (ps.get ⟨1, by omega⟩).s.Nonempty := by
    simpa [List.get_eq_getElem] using h1emptyNat
  have h1r : (ps.get ⟨1, by omega⟩).r = 0 := by
    simpa [List.get_eq_getElem] using h1rNat
  obtain ⟨h0, hs, hr⟩ := prune_slice_head_get_two ps (by omega) h0ne h1empty h1r
    (toPreSlice_pairwise_disjoint _)
  have h0' : 0 < (s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice.length := by
    simpa only [ps, RawState.pruneCompFam] using h0
  have hs' : ((s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice[0]'h0').s
      = (ps[0]'hlen0).s := by
    simpa only [ps, RawState.pruneCompFam, List.get_eq_getElem] using hs
  have hr' : ((s.pruneCompFam (weakBreakpointFamily nba) nba x dec 0).slice[0]'h0').r = 0 := by
    simpa only [ps, RawState.pruneCompFam, List.get_eq_getElem] using hr
  exact ⟨h0', by rw [hs']; exact h0neNat, hr'⟩

lemma weak_finalStep_zero_head_of_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h1 : (s.comps 0).arity = 1)
    (hr0 : ((s.comps 0).rank ⟨0, by omega⟩).val = 0)
    {q q' : Q} (hq : q ∈ (s.comps 0).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ acceptingStates nba) :
    ∃ har : 0 < ((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).arity,
      (((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).sets ⟨0, har⟩).Nonempty ∧
      (((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).rank
        ⟨0, har⟩).val = 0 := by
  obtain ⟨h0, hne, hr⟩ :=
    weak_step_zero_prune_head_of_accept nba s x dec h1 hr0 hq htr hqA
  obtain ⟨har, hne', hr'⟩ :=
    finalCompCFam_head (weakBreakpointFamily nba) nba s x dec σs 0 (h0 := h0) hne hr
  refine ⟨har, ?_, ?_⟩
  · change ((s.finalCompCFam (weakBreakpointFamily nba) nba x dec σs 0).sets ⟨0, har⟩).Nonempty
    exact hne'
  · change (((s.finalCompCFam (weakBreakpointFamily nba) nba x dec σs 0).rank ⟨0, har⟩).val = 0)
    exact hr'

/-- Outside a breakpoint, the arity-one final step's first rank is the globally
    reranked current tuple rank `rankShift (allRanksFam) r`. -/
lemma weakFinalStepZeroHeadRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba))
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h1 : (s.comps 0).arity = 1)
    {q q' : Q} (hq : q ∈ (s.comps 0).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ acceptingStates nba) :
    ∃ har : 0 < ((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).arity,
      (((s.finalStepFam (weakBreakpointFamily nba) nba x dec σs).comps 0).rank
        ⟨0, har⟩).val
        = rankShift (s.allRanksFam (weakBreakpointFamily nba) nba x dec σs)
            (((s.comps 0).rank ⟨0, by omega⟩).val) := by
  let p := weakBreakpointFamily nba
  obtain ⟨e, hsl, hne, hr⟩ := weakStepZeroPruneSlice nba s x dec h1 hq htr hqA
  have h0 : 0 < (s.pruneCompFam p nba x dec 0).slice.length := by
    rw [hsl]
    simp
  have hms : s.mergedFam p nba x dec σs 0 = [e] := by
    rw [RawState.mergedPosFam s p nba x dec σs 0 h0]
    rw [mergeSlice_transport hsl]
    exact mergeSliceSingleton e _
  have hlen : 0 < (s.mergedFam p nba x dec σs 0).length := by
    rw [hms]
    simp
  have har : 0 < ((s.finalStepFam p nba x dec σs).comps 0).arity := by
    change 0 < (s.mergedFam p nba x dec σs 0).length
    exact hlen
  refine ⟨har, ?_⟩
  have hval : (((s.finalStepFam p nba x dec σs).comps 0).rank ⟨0, har⟩).val
      = rankShift (s.allRanksFam p nba x dec σs) e.r := by
    change ((s.finalCompCFam p nba x dec σs 0).rank ⟨0, har⟩).val
      = rankShift (s.allRanksFam p nba x dec σs) e.r
    simp only [RawState.finalCompCFam, RawState.finalCompCOf, RawState.allRanksFam,
      RawState.allRanksOf]
    simp [hms]
  rw [hval, hr]

/-- An arity-one component's union is its first set. -/
lemma weak_mem_sets_zero_of_arity_one {poolSize : ℕ} (c : MComponent Q poolSize)
    (h1 : c.arity = 1) {q : Q} (hq : q ∈ c.Qt) :
    q ∈ c.sets ⟨0, by omega⟩ := by
  rw [MComponent.Qt] at hq
  simp only [Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
  simpa [hj0] using hj

/-- On an accepting-run path tuple `0`'s first rank is `0` at every step. -/
lemma weak_run_zero_rank_zero_of_hA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, ∃ har : 0 < ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity,
      (((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0).rank ⟨0, har⟩).val = 0 := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [RawState.initFam], ?_⟩
    simp [RawState.initFam]
  | succ n ih =>
    have hmem := weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun n
    have hle := weak_run_zero_arity_le_one nba dec σs w n
    have hpos : 0 < ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0).arity :=
      MComponent.arity_pos_of_Qt_nonempty
        (c := ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
          (RawState.initFam (weakBreakpointFamily nba).store nba
            (weakBreakpointSetup nba)) w n).comps 0))
        ⟨u n, hmem⟩
    have h1 : ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0).arity = 1 :=
      le_antisymm hle hpos
    obtain ⟨har_old, hr_old⟩ := ih
    have hq := weak_mem_sets_zero_of_arity_one _ h1 hmem
    obtain ⟨har_new, _hne_new, hr_new⟩ :=
      weak_finalStep_zero_head_of_accept nba _ (w n) dec σs h1 hr_old hq
        (hrun n) (hA (n + 1))
    rw [RawState.runFam_succ]
    exact ⟨har_new, hr_new⟩

lemma weak_green_zero_of_hA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (n : ℕ)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    0 ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).greenFam (weakBreakpointFamily nba) nba (w n) dec) := by
  have hmem := weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun n
  have hle := weak_run_zero_arity_le_one nba dec σs w n
  have hpos : 0 < ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity :=
    MComponent.arity_pos_of_Qt_nonempty
      (c := ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0)) ⟨u n, hmem⟩
  have h1 : ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity = 1 :=
    le_antisymm hle hpos
  obtain ⟨_har, hr0⟩ := weak_run_zero_rank_zero_of_hA nba dec σs w hA hstart hrun n
  have hq := weak_mem_sets_zero_of_arity_one _ h1 hmem
  obtain ⟨h0, hne, hr⟩ :=
    weak_step_zero_prune_head_of_accept nba _ (w n) dec h1 hr0 hq (hrun n) (hA (n + 1))
  obtain ⟨q, hqmem⟩ := hne
  have hqreloc := RawState.pruneCompFam_entry_mem_reloc (weakBreakpointFamily nba) nba
    (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n) (w n) dec 0 (List.getElem_mem h0) hqmem
  have hqA : q ∈ acceptingStates nba := weak_reloc_zero_Qt_subset nba _ (w n) hqreloc
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  change 0 ∈ ((acceptingBreakpointComponentRule (acceptingStates nba)).signals nba
    ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).pruneCompFam
        (weakBreakpointFamily nba) nba (w n) dec 0)).1
  simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨_, List.getElem_mem h0, hr, q, hqmem, acceptingStates_subset_accept nba hqA⟩

/-- The faithful priority is constantly `2` along an accepting-run path. -/
lemma weak_prio_two_of_hA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (n : ℕ)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).prioFamFaithful
        (weakBreakpointFamily nba) nba (w n) dec = 2 :=
  RawState.prioFamFaithful_eq_two_of_green_zero _ _ _ _ _
    (weak_green_zero_of_hA nba dec σs w n hA hstart hrun)

/-- An accepting run that stays in the accepting states throughout is accepted
    by the weak-family DPA. -/
theorem weakAccepts_of_accepting_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (weakBreakpointFamily nba) nba dec σs) w := by
  have hprio : ∀ n,
      (pluginDPAFamFaithful (weakBreakpointFamily nba) nba dec σs).prioSeq w n = 2 := by
    intro n
    rw [pluginDPAFamFaithful_prioSeq]
    exact weak_prio_two_of_hA nba dec σs w n hA hstart hrun
  refine ⟨2, ⟨1, by omega⟩, Filter.Frequently.of_forall hprio, ?_⟩
  intro p hp hf
  rw [Filter.frequently_atTop] at hf
  obtain ⟨n, _hn, hpn⟩ := hf 0
  rw [hprio n] at hpn
  omega

/-- Tuple `1`'s stepped union is the successor image of its tracked set. -/
lemma weak_step_one_Qt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt
      = nba.setImage (s.comps 1).Qt x := by
  rw [RawState.stepCompFam, RawState.stepCompOf]
  change (MComponent.step nba (s.comps 1) x (s.offset 1) s.stepPool _).Qt
    = nba.setImage (s.comps 1).Qt x
  rw [MComponent.step_Qt]

/-- Tuple `1`'s exact relocated union. -/
lemma weak_reloc_one_Qt_eq (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) :
    (s.relocCompFam (weakBreakpointFamily nba) nba x 1).Qt
      = ((s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt
          \ s.WiFam (weakBreakpointFamily nba) nba x 1)
        ∪ s.SnewFam (weakBreakpointFamily nba) nba x 1 := by
  rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 1)
      = standardRelocate (s.stepCompFam (weakBreakpointFamily nba) nba x 1)
          (s.WiFam (weakBreakpointFamily nba) nba x 1)
          (s.SnewFam (weakBreakpointFamily nba) nba x 1)
          (s.stepPool + 1) (s.stepPool + (weakBreakpointSetup nba).m)
          (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
          (by
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
              ∩ (weakBreakpointSetup nba).prt 1) \
                (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt) at hq
            simp only [Set.mem_sdiff] at hq
            exact hq.2 hq') from rfl]
  rw [standardRelocate_Qt]

/-- A rejecting stepped state survives tuple `1`'s relocation. -/
lemma weak_step_to_reloc_one_of_mem_reject (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) {q : Q}
    (hqR : q ∈ rejectingStates nba)
    (hq : q ∈ (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt) :
    q ∈ (s.relocCompFam (weakBreakpointFamily nba) nba x 1).Qt := by
  rw [weak_reloc_one_Qt_eq]
  refine Or.inl ⟨hq, ?_⟩
  intro hqW
  rw [weak_WiFam_one] at hqW
  exact hqW.2 hqR

/-- A run that starts in the rejecting states and stays there is tracked by
    tuple `1` at every step. -/
lemma weak_run_one_mem_of_hR [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hR : ∀ n, u n ∈ rejectingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 1).Qt := by
  intro n
  induction n with
  | zero =>
    simp [RawState.initFam, MComponent.Qt, weakBreakpointSetup_prt_one, hstart, hR 0]
  | succ n ih =>
    rw [RawState.runFam_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact weak_step_to_reloc_one_of_mem_reject nba _ (w n) (hR (n + 1)) (by
      rw [weak_step_one_Qt]
      exact LTS.mem_setImage.mpr ⟨u n, ih, hrun n⟩)

/-- A standard stepped component's ranks stay below `poolSize + off + arity`. -/
lemma MComponent.step_rank_lt (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin (c.step nba x off poolSize' h).arity) :
    ((c.step nba x off poolSize' h).rank j).val < poolSize + off + c.arity := by
  change (c.stepRank off poolSize' h j).val < poolSize + off + c.arity
  by_cases hj : (c.stepSplit j).2.val = 0
  · rw [MComponent.stepRank_left _ _ _ _ hj]
    change poolSize + off + ((c.stepSplit j).1 : ℕ) < poolSize + off + c.arity
    have := (c.stepSplit j).1.isLt
    omega
  · rw [MComponent.stepRank_right _ _ _ _ hj]
    change ((c.rank (c.stepSplit j).1).val) < poolSize + off + c.arity
    have := (c.rank (c.stepSplit j).1).isLt
    omega

/-- Tuple `0`'s stepped ranks stay below the step pool. -/
lemma weak_step_zero_rank_lt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (j : Fin (s.stepCompFam (weakBreakpointFamily nba) nba x 0).arity) :
    ((s.stepCompFam (weakBreakpointFamily nba) nba x 0).rank j).val < s.stepPool := by
  change ((MComponent.step nba (s.comps 0) x (s.offset 0) s.stepPool _).rank j).val
    < s.stepPool
  exact (MComponent.step_rank_lt nba (s.comps 0) x (s.offset 0) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 0) j).trans_le
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 0)

/-- Tuple `1`'s stepped ranks stay below the step pool. -/
lemma weak_step_one_rank_lt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (j : Fin (s.stepCompFam (weakBreakpointFamily nba) nba x 1).arity) :
    ((s.stepCompFam (weakBreakpointFamily nba) nba x 1).rank j).val < s.stepPool := by
  change ((MComponent.step nba (s.comps 1) x (s.offset 1) s.stepPool _).rank j).val
    < s.stepPool
  exact (MComponent.step_rank_lt nba (s.comps 1) x (s.offset 1) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 1) j).trans_le
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound 1)

/-- Standard relocation ranks stay below `B` when old ranks and the fresh rank
    do. -/
lemma standardRelocate_rank_lt (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' B : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (hfreshB : freshRank < B) (hold : ∀ j, (c.rank j).val < B) :
    ∀ j : Fin (c.arity + 1),
      ((standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).rank j).val < B := by
  intro j
  cases j using Fin.lastCases with
  | last =>
    rw [standardRelocate_rank_last]
    exact hfreshB
  | cast j' =>
    rw [standardRelocate_rank_castSucc]
    exact hold j'

/-- Tuple `1`'s relocated ranks are below `stepPool + σ.m`. -/
lemma weak_reloc_one_rank_lt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (j : Fin (s.relocCompFam (weakBreakpointFamily nba) nba x 1).arity) :
    ((s.relocCompFam (weakBreakpointFamily nba) nba x 1).rank j).val
      < s.stepPool + (weakBreakpointSetup nba).m :=
  standardRelocate_rank_lt (s.stepCompFam (weakBreakpointFamily nba) nba x 1)
    (s.WiFam (weakBreakpointFamily nba) nba x 1)
    (s.SnewFam (weakBreakpointFamily nba) nba x 1)
    (s.stepPool + 1) (s.stepPool + (weakBreakpointSetup nba).m)
    (s.stepPool + (weakBreakpointSetup nba).m)
    (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
    (by
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      change q ∈ ((s.WallFam (weakBreakpointFamily nba) nba x
        ∩ (weakBreakpointSetup nba).prt 1) \
          (s.stepCompFam (weakBreakpointFamily nba) nba x 1).Qt) at hq
      simp only [Set.mem_sdiff] at hq
      exact hq.2 hq')
    (by rw [weakBreakpointSetup_m]; omega)
    (fun j' => by
      have := weak_step_one_rank_lt nba s x j'
      omega)
    j

/-- Removing wrong states preserves a rank bound. -/
lemma removeWrong_rank_lt {poolSize' : ℕ} (c : MComponent Q poolSize)
    (hle : poolSize ≤ poolSize') (wrong : Set Q) (B : ℕ)
    (hold : ∀ j, (c.rank j).val < B) :
    ∀ j : Fin (MComponent.removeWrong hle c wrong).arity,
      ((MComponent.removeWrong hle c wrong).rank j).val < B := by
  intro j
  change (c.rank j).val < B
  exact hold j

/-- Tuple `0`'s relocated ranks are below `stepPool + σ.m`. -/
lemma weak_reloc_zero_rank_lt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol)
    (j : Fin (s.relocCompFam (weakBreakpointFamily nba) nba x 0).arity) :
    ((s.relocCompFam (weakBreakpointFamily nba) nba x 0).rank j).val
      < s.stepPool + (weakBreakpointSetup nba).m := by
  by_cases hQt : (s.stepCompFam (weakBreakpointFamily nba) nba x 0).Qt = ∅
  · revert j
    rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
        = (acceptingBreakpointRelocateStore (acceptingStates nba)
            (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
            (s.WiFam (weakBreakpointFamily nba) nba x 0)
            (s.SnewFam (weakBreakpointFamily nba) nba x 0)
            (s.stepStoreFam (weakBreakpointFamily nba) nba x)
            (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
            (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
            (by exact weak_Snew_zero_disjoint nba s x)).1 from rfl]
    rw [acceptingBreakpointRelocateStore_fst_of_empty
      (A := acceptingStates nba)
      (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
      (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
      (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
      (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
      (freshRank := s.stepPool + 0)
      (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
      (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
      (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt]
    intro j
    exact standardRelocate_rank_lt _ _ _ _ _ _
      (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
      (by rw [hQt]; exact Set.disjoint_empty _)
      (by rw [weakBreakpointSetup_m]; omega)
      (fun j' => by
        have := weak_step_zero_rank_lt nba s x j'
        omega) j
  · revert j
    rw [show (s.relocCompFam (weakBreakpointFamily nba) nba x 0)
        = (acceptingBreakpointRelocateStore (acceptingStates nba)
            (s.stepCompFam (weakBreakpointFamily nba) nba x 0)
            (s.WiFam (weakBreakpointFamily nba) nba x 0)
            (s.SnewFam (weakBreakpointFamily nba) nba x 0)
            (s.stepStoreFam (weakBreakpointFamily nba) nba x)
            (s.stepPool + 0) (s.stepPool + (weakBreakpointSetup nba).m)
            (by rw [weakBreakpointSetup_m]; omega) (by omega) (by omega)
            (by exact weak_Snew_zero_disjoint nba s x)).1 from rfl]
    rw [acceptingBreakpointRelocateStore_fst_of_nonempty
      (A := acceptingStates nba)
      (c := s.stepCompFam (weakBreakpointFamily nba) nba x 0)
      (wrong := s.WiFam (weakBreakpointFamily nba) nba x 0)
      (incoming := s.SnewFam (weakBreakpointFamily nba) nba x 0)
      (store := s.stepStoreFam (weakBreakpointFamily nba) nba x)
      (freshRank := s.stepPool + 0)
      (poolSize' := s.stepPool + (weakBreakpointSetup nba).m)
      (hfresh := by rw [weakBreakpointSetup_m]; omega) (hle := by omega)
      (hpoolFresh := by omega) (hin := weak_Snew_zero_disjoint nba s x) hQt]
    intro j
    exact removeWrong_rank_lt _ _ _ _
      (fun j' => by
        have := weak_step_zero_rank_lt nba s x j'
        omega) j

/-- Every weak-family relocated rank is below `stepPool + σ.m`. -/
lemma weak_reloc_any_rank_lt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) (i : Fin 2)
    (j : Fin (s.relocCompFam (weakBreakpointFamily nba) nba x i).arity) :
    ((s.relocCompFam (weakBreakpointFamily nba) nba x i).rank j).val
      < s.stepPool + (weakBreakpointSetup nba).m := by
  rcases (show i = 0 ∨ i = 1 by
    have := i.isLt
    omega) with rfl | rfl
  · exact weak_reloc_zero_rank_lt nba s x j
  · exact weak_reloc_one_rank_lt nba s x j

/-- Every rank in a weak-family relocated pre-slice is below
    `stepPool + σ.m`. -/
lemma weak_reloc_preSlice_rank_lt (nba : NA.Buchi Q Symbol)
    (s : RawState Q (weakBreakpointSetup nba)) (x : Symbol) (i : Fin 2)
    {r : ℕ} (hr : r ∈ (s.relocCompFam (weakBreakpointFamily nba) nba x i).toPreSlice.map
      (·.r)) :
    r < s.stepPool + (weakBreakpointSetup nba).m := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
  have hk' : k < (s.relocCompFam (weakBreakpointFamily nba) nba x i).arity := by
    have hlen := MComponent.toPreSlice_length (s.relocCompFam (weakBreakpointFamily nba) nba x i)
    omega
  have hlt : e.r < s.stepPool + (weakBreakpointSetup nba).m := by
    rw [← hek, toPreSlice_getElem]
    simpa only using weak_reloc_any_rank_lt nba s x i ⟨k, hk'⟩
  simpa [← her] using hlt

end LeanNbadet.Determinize
