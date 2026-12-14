/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.SccSetup
public import LeanNbadet.Determinize.Modular.DeterministicSCC
public import LeanNbadet.Determinize.Modular.PluginFamily

/-!
# Canonical per-SCC heuristic family: definitions

This module contains only the canonical family definitions and their immediate
rule-dispatch lemmas.  The generic language proof is in
`HeuristicComposition/Generic/*`; the concrete executable bridge is in
`LeanNbadetExec/HeuristicComposition/Executable.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The per-SCC heuristic family over `extSetup`, following the thesis SCC
heuristics: the buffer (rejecting SCCs) uses the standard rule, deterministic
SCCs use the deterministic rule, all-accepting SCCs (every state accepting) use
the accepting breakpoint rule, and mixed SCCs use the standard rule.  The
accepting-SCC heuristic in `optimizations.tex` is explicitly restricted to SCCs
with no rejecting runs, i.e. to SCCs where every state can be assumed
accepting. -/
noncomputable def heuristicFamily [Fintype Q] (nba : NA.Buchi Q Symbol) :
    PluginFamily Q Symbol (extSetup nba) := by
  classical
  exact
    { component := ⟨fun j =>
        if j = extBufferIndex nba then standardComponentRule
        else if DeterministicOnIn nba ((extSetup nba).prt j) then
          deterministicComponentRule
        else if (extSetup nba).prt j ⊆ nba.accept then
          acceptingBreakpointComponentRule ((extSetup nba).prt j)
        else standardComponentRule⟩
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

/-- A non-deterministic, all-accepting active SCC uses the accepting breakpoint
rule. -/
lemma heuristicFamily_ruleOf_active_of_not_det [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : ¬ DeterministicOnIn nba ((extSetup nba).prt j))
    (hacc : (extSetup nba).prt j ⊆ nba.accept) :
    (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j) := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  rw [ite_eq_right hd]
  exact ite_eq_left hacc

/-- A non-deterministic, mixed active SCC uses the standard rule. -/
lemma heuristicFamily_ruleOf_active_of_not_det_of_not_acc [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : ¬ DeterministicOnIn nba ((extSetup nba).prt j))
    (hacc : ¬ (extSetup nba).prt j ⊆ nba.accept) :
    (heuristicFamily nba).component.ruleOf j = standardComponentRule := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  rw [ite_eq_right hd]
  exact ite_eq_right hacc

/-- Every tuple rule of the heuristic family is standard, deterministic, or the
accepting breakpoint rule on an all-accepting responsibility set. -/
lemma heuristicFamily_ruleOf_cases [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) :
    (heuristicFamily nba).component.ruleOf j = standardComponentRule ∨
      ((heuristicFamily nba).component.ruleOf j = deterministicComponentRule ∧
        DeterministicOnIn nba ((extSetup nba).prt j)) ∨
      ((heuristicFamily nba).component.ruleOf j
          = acceptingBreakpointComponentRule ((extSetup nba).prt j) ∧
        (extSetup nba).prt j ⊆ nba.accept) := by
  classical
  by_cases hi : j = extBufferIndex nba
  · exact Or.inl (by simpa [hi] using heuristicFamily_ruleOf_buffer nba)
  · by_cases hd : DeterministicOnIn nba ((extSetup nba).prt j)
    · exact Or.inr (Or.inl ⟨heuristicFamily_ruleOf_active_of_det nba j hi hd, hd⟩)
    · by_cases hacc : (extSetup nba).prt j ⊆ nba.accept
      · exact Or.inr (Or.inr ⟨
          heuristicFamily_ruleOf_active_of_not_det nba j hi hd hacc, hacc⟩)
      · exact Or.inl (heuristicFamily_ruleOf_active_of_not_det_of_not_acc nba j hi hd hacc)

end LeanNbadet.Determinize
