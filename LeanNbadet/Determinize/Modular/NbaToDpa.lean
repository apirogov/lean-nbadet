/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Executable

/-!
# Consumer-facing NBA → DPA entry point

`nbaToDpa` is the canonical, totalized per-SCC heuristic determinization.  It
uses `totalizeStart`, the extended SCC setup, and the canonical admissible
heuristic dispatch, so consumers do not need to provide SCC preservation,
start-nonempty, totality, or admissibility hypotheses.

The language theorem `nbaToDpa_language` is the friendly alias of
`executableHeuristic_language_total_any`.  Custom setups and dispatches are
available through `executableHeuristic_language_generic`; they still require
explicit SCC-preservation and admissibility proofs.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- Canonical executable NBA → DPA construction, with the extended SCC setup
and canonical heuristic dispatch, totalized over `Option Q`. -/
noncomputable def nbaToDpa [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σsE : EMergeStrategy (Option Q)) :=
  familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
    (totalizedStartE nba) (heuristicKinds (totalizeStart nba))
    (totalizedSucc nba) (totalizedAcceptE nba) σsE

/-- **NBA → DPA language equivalence.**  For every finite NBA, the canonical
`nbaToDpa` construction accepts exactly the NBA's words, for any compatible
merge strategy.  No start-nonempty or totality hypothesis is required. -/
theorem nbaToDpa_language [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σsE : EMergeStrategy (Option Q)) (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpa nba σsE) w ↔ ωAcceptor.Accepts nba w :=
  executableHeuristic_language_total_any nba σsE σsAbs hσ w

/-- Identity merge specialization of `nbaToDpa_language`. -/
theorem nbaToDpa_identity [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpa nba (identityEMergeStrategy (Q := Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpa_language nba _ _ Packaging.strategyCorr_identity w

/-- Safra merge specialization of `nbaToDpa_language`. -/
theorem nbaToDpa_safra [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpa nba (safraEMergeStrategy (Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpa_language nba _ _ Packaging.strategyCorr_safra w

/-- Max-collapse merge specialization of `nbaToDpa_language`. -/
theorem nbaToDpa_maxCollapse [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpa nba (maxCollapseEMergeStrategy (Q := Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpa_language nba _ _ Packaging.strategyCorr_maxCollapse w

end LeanNbadet.Determinize
