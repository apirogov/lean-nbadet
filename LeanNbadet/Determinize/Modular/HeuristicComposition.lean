/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.DeterministicSCC

/-!
# Thesis heuristic family over the extended setup

This file defines the concrete per-SCC heuristic family used by the modular
composition proof.  Every non-rejecting SCC is assigned to a ranked tuple of
`extSetup`; rejecting SCCs are the only states in the ranked buffer.  The
component rule of an active tuple is chosen per SCC:

* deterministic SCC: `deterministicComponentRule`;
* accepting, non-deterministic SCC: `acceptingBreakpointComponentRule`;
* the rejecting buffer tuple: `standardComponentRule`.

The background store is the thesis all-state background store.  No correctness
claim is made in this file; it is the construction interface for the
thesis-faithful composition proof.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The per-SCC heuristic family over `extSetup`: deterministic rule on
deterministic SCCs, breakpoint rule on the other accepting SCCs, standard rule
on the rejecting buffer, and the thesis background store. -/
noncomputable def heuristicFamily [Fintype Q] (nba : NA.Buchi Q Symbol) :
    PluginFamily Q Symbol (extSetup nba) := by
  classical
  exact
    { component := ⟨fun j =>
        if j = extBufferIndex nba then standardComponentRule
        else if DeterministicOnIn nba ((extSetup nba).prt j) then
          deterministicComponentRule
        else acceptingBreakpointComponentRule (acceptingStates nba)⟩
      store := backgroundStoreRule (Set.univ : Set Q) }

@[simp] lemma heuristicFamily_store [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (heuristicFamily nba).store = backgroundStoreRule (Set.univ : Set Q) := rfl

/-- The rejecting buffer tuple uses the standard rule. -/
lemma heuristicFamily_ruleOf_buffer [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (heuristicFamily nba).component.ruleOf (extBufferIndex nba) = standardComponentRule := by
  classical
  unfold heuristicFamily
  dsimp only
  exact ite_eq_left rfl

/-- A deterministic active SCC uses the deterministic rule. -/
lemma heuristicFamily_ruleOf_active_of_det [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : DeterministicOnIn nba ((extSetup nba).prt j)) :
    (heuristicFamily nba).component.ruleOf j = deterministicComponentRule := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  exact ite_eq_left hd

/-- A non-deterministic active SCC uses the accepting breakpoint rule. -/
lemma heuristicFamily_ruleOf_active_of_not_det [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : ¬ DeterministicOnIn nba ((extSetup nba).prt j)) :
    (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule (acceptingStates nba) := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  exact ite_eq_right hd

/-- Every tuple rule of the heuristic family is standard, deterministic, or
the accepting breakpoint rule. -/
lemma heuristicFamily_ruleOf_cases [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) :
    (heuristicFamily nba).component.ruleOf j = standardComponentRule ∨
      (heuristicFamily nba).component.ruleOf j = deterministicComponentRule ∨
      (heuristicFamily nba).component.ruleOf j
        = acceptingBreakpointComponentRule (acceptingStates nba) := by
  classical
  by_cases hi : j = extBufferIndex nba
  · exact Or.inl (by simpa [hi] using heuristicFamily_ruleOf_buffer nba)
  · by_cases hd : DeterministicOnIn nba ((extSetup nba).prt j)
    · exact Or.inr (Or.inl (heuristicFamily_ruleOf_active_of_det nba j hi hd))
    · exact Or.inr (Or.inr (heuristicFamily_ruleOf_active_of_not_det nba j hi hd))

end LeanNbadet.Determinize
