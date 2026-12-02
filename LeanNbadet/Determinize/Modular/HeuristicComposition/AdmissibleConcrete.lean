/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.HeuristicFamilyDefs
public import LeanNbadet.Determinize.Modular.Admissibility

/-!
# Concrete admissibility of the canonical heuristic family

The thesis per-SCC heuristic family over `extSetup` satisfies the generic
`AdmissibleFamily` interface.  This connects the setup-generic refactor to the
existing concrete language theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The canonical per-SCC heuristic family is admissible. -/
lemma heuristicFamily_admissible [Fintype Q] (nba : NA.Buchi Q Symbol) :
    AdmissibleFamily nba (extSetup nba) (heuristicFamily nba) := by
  constructor
  · exact heuristicFamily_store nba
  · intro i
    by_cases hi : i = extBufferIndex nba
    · left
      simpa [hi] using heuristicFamily_ruleOf_buffer nba
    · by_cases hd : DeterministicOnIn nba ((extSetup nba).prt i)
      · right
        left
        exact ⟨heuristicFamily_ruleOf_active_of_det nba i hi hd, hd⟩
      · by_cases hacc : (extSetup nba).prt i ⊆ nba.accept
        · right
          right
          exact ⟨heuristicFamily_ruleOf_active_of_not_det nba i hi hd hacc, hacc⟩
        · left
          exact heuristicFamily_ruleOf_active_of_not_det_of_not_acc nba i hi hd hacc

end LeanNbadet.Determinize
