/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.HeuristicFamilyDefs
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.DetTransfer
public import LeanNbadet.Determinize.Modular.Admissibility

/-!
# Concrete admissibility of the canonical heuristic family

The thesis per-SCC heuristic family over `extSetup` satisfies the
obligations-based `AdmissibleFamily` interface.  This connects the setup-generic
refactor to the existing concrete language theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The canonical per-SCC heuristic family is admissible. -/
lemma heuristicFamily_admissible [Fintype Q] (nba : NA.Buchi Q Symbol) :
    AdmissibleFamily nba (extSetup nba) (heuristicFamily nba) :=
  GenericHeuristic.admissibleFamilyOfCases nba (extSetup nba) (heuristicFamily nba)
    (extSetup_sccPreserving nba)
    ⟨heuristicFamily_ruleOf_cases nba⟩
    (heuristicFamily_store nba)
end LeanNbadet.Determinize
