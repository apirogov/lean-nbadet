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

end LeanNbadet.Determinize
