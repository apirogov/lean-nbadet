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

/-- Set-level CSLib `ωAcceptor.language` form of `nbaToDpa_language`. -/
theorem nbaToDpa_language_eq [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σsE : EMergeStrategy (Option Q)) (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) :
    ωAcceptor.language (nbaToDpa nba σsE) = ωAcceptor.language nba := by
  ext w
  exact nbaToDpa_language nba σsE σsAbs hσ w

/-- The two optional thesis heuristics.  Disabling one falls back to the
standard Muller–Schupp rule on that responsibility. -/
structure HeuristicOptions where
  /-- Use the accepting-breakpoint optimization on all-accepting SCCs. -/
  useBreakpointOptimization : Bool
  /-- Use the no-split deterministic-SCC optimization. -/
  useDeterministicSCCOptimization : Bool

/-- Both thesis heuristics enabled (the canonical behavior). -/
def defaultHeuristicOptions : HeuristicOptions where
  useBreakpointOptimization := true
  useDeterministicSCCOptimization := true

/-- The canonical dispatch with optional heuristics.  The buffer always uses
the standard rule. -/
noncomputable def heuristicKindsWith [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) :
    Fin (extSetupE nba).m → RuleKind := by
  classical
  exact fun j =>
    if (j : ℕ) = (heuristicBufferE nba).val then .standardRule
    else if opts.useDeterministicSCCOptimization &&
        DeterministicOnIn nba ((extSetupE nba).toSetup.prt j) then
      .deterministicRule
    else if opts.useBreakpointOptimization &&
        (extSetupE nba).toSetup.prt j ⊆ nba.accept then
      .acceptingBreakpointRule
    else .standardRule

/-- Optional dispatch remains admissible: disabled heuristics fall back to the
standard rule, which is always permitted. -/
lemma heuristicKindsWith_admissible [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) :
    AdmissibleKinds nba (extSetupE nba) (heuristicKindsWith nba opts) := by
  classical
  rcases opts with ⟨hbp, hdet⟩
  intro i
  unfold heuristicKindsWith
  by_cases hb : (i : ℕ) = (heuristicBufferE nba).val
  · simp [hb]
  · by_cases hd : DeterministicOnIn nba ((extSetupE nba).toSetup.prt i)
    · have hd' : DeterministicOnIn nba (↑((extSetupE nba).prtE i) : Set Q) := by
        simpa [SetupE.toSetup_prt] using hd
      cases hdet <;> cases hbp <;>
        by_cases ha : (extSetupE nba).toSetup.prt i ⊆ nba.accept <;>
        have ha' := ha <;>
        simp [SetupE.toSetup_prt] at ha' <;>
        simp_all
    · have hd' : ¬ DeterministicOnIn nba (↑((extSetupE nba).prtE i) : Set Q) := by
        simpa [SetupE.toSetup_prt] using hd
      cases hdet <;> cases hbp <;>
        by_cases ha : (extSetupE nba).toSetup.prt i ⊆ nba.accept <;>
        have ha' := ha <;>
        simp [SetupE.toSetup_prt] at ha' <;>
        simp_all

/-- The optional dispatch and canonical setup are jointly admissible. -/
lemma extSetup_options_admissible [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) :
    AdmissibleSCCDispatch nba (extSetupE nba) (heuristicKindsWith nba opts) := by
  constructor
  · rw [extSetupE_toSetup]
    exact extSetup_sccPreserving nba
  · exact heuristicKindsWith_admissible nba opts

/-- Canonical executable construction with optional heuristic dispatch. -/
noncomputable def nbaToDpaWithOptions [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions)
    (σsE : EMergeStrategy (Option Q)) :=
  familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
    (totalizedStartE nba) (heuristicKindsWith (totalizeStart nba) opts)
    (totalizedSucc nba) (totalizedAcceptE nba) σsE

/-- **Language equivalence for every heuristic toggle combination.**  Turning
on or off the breakpoint/deterministic-SCC optimizations changes only the
implementation, never the accepted language. -/
theorem nbaToDpaWithOptions_language [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions)
    (σsE : EMergeStrategy (Option Q)) (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpaWithOptions nba opts σsE) w ↔
      ωAcceptor.Accepts nba w := by
  exact executableHeuristic_language_generic_total_any nba
    (extSetupE (totalizeStart nba)) (heuristicKindsWith (totalizeStart nba) opts)
    (extSetup_options_admissible (totalizeStart nba) opts) σsE σsAbs hσ w

end LeanNbadet.Determinize
