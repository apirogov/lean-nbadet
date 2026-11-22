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

end LeanNbadet.Determinize
