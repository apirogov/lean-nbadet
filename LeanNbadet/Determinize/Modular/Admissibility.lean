/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.DeterministicSCC

/-!
# Admissible per-tuple heuristic families

This module is the abstract counterpart of the executable admissibility
interface.  An admissible family is an SCC-preserving plugin family with the
thesis background store and a per-tuple dispatch that uses only the three sound
rules:

* standard, available on every responsibility;
* deterministic, only on a responsibility that is deterministic on its inside
  successors;
* accepting breakpoint, only on an all-accepting responsibility.

The legacy breakpoint rule is deliberately excluded.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Admissibility of an abstract per-tuple heuristic family. -/
def AdmissibleFamily (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop :=
  p.store = backgroundStoreRule (Set.univ : Set Q) ∧
    ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        (p.component.ruleOf i = deterministicComponentRule ∧
          DeterministicOnIn nba (σ.prt i)) ∨
        (p.component.ruleOf i = acceptingBreakpointComponentRule (σ.prt i) ∧
          σ.prt i ⊆ nba.accept)

namespace AdmissibleFamily

variable {nba : NA.Buchi Q Symbol} {σ : ModularSetup Q}
  {p : PluginFamily Q Symbol σ}

/-- The admissible family uses the thesis background store. -/
lemma store (h : AdmissibleFamily nba σ p) :
    p.store = backgroundStoreRule (Set.univ : Set Q) := h.1

/-- Per-tuple rule dispatch of an admissible family. -/
lemma ruleCases (h : AdmissibleFamily nba σ p) (i : Fin σ.m) :
    p.component.ruleOf i = standardComponentRule ∨
      (p.component.ruleOf i = deterministicComponentRule ∧
        DeterministicOnIn nba (σ.prt i)) ∨
      (p.component.ruleOf i = acceptingBreakpointComponentRule (σ.prt i) ∧
        σ.prt i ⊆ nba.accept) := h.2 i

end AdmissibleFamily

/-- SCC preservation gives full responsibility coverage. -/
lemma exists_mem_prt_of_scc (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (hSCC : SCCPreserving nba σ) (q : Q) :
    ∃ i : Fin σ.m, q ∈ σ.prt i := by
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact ⟨i, hi q rfl⟩

end LeanNbadet.Determinize
