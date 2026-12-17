/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.HeuristicComposition.Executable
public import LeanNbadetExec.MergeChoice

/-!
# Consumer-facing NBA → DPA entry point

`nbaToDpaWithMerge` and `nbaToDpaWithOptionsAndMerge` are the canonical
object-argument entry points: consumers pass a `MergeChoice` value
(`.identity`, `.safra`, or `.maxCollapse`) and the construction supplies the
executable strategy plus its abstract correspondence internally.

`nbaToDpa` is the underlying generic totalized executable modular
determinization.  It uses `totalizeStart`, the extended SCC setup, and the
executable modular DPA `MacroStateE.mDPAE`, so consumers do not need to provide
SCC preservation, start-nonempty, or totality hypotheses.  Its theorem
`nbaToDpa_language` remains the custom-strategy route for any executable/abstract
strategy pair with a `StrategyCorr` proof.

The generic language theorems are direct specializations of the refined
executable modular theorem `mDPAE_language`, which in turn is derived from the
abstract modular theorem `modular_language_of_nonempty_total` by
priority-sequence congruence.  Thus the executable entry point reuses the
abstract correctness engine rather than a separate one.

Custom setups and rule dispatches remain available through
`executableHeuristic_language_generic`; they still require explicit
SCC-preservation and admissibility proofs.  `nbaToDpaWithOptions` and
`nbaToDpaWithOptionsAndMerge` keep the per-tuple heuristic dispatch for users
who want the breakpoint and deterministic-SCC optimizations.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- Canonical executable NBA → DPA construction: the executable modular DPA
over the totalized extended SCC setup. -/
noncomputable def nbaToDpa [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σsE : EMergeStrategy (Option Q)) :
    DPA (MacroStateE (Option Q) (extSetupE (totalizeStart nba))) Symbol :=
  MacroStateE.mDPAE (totalizedStartE nba) (totalizedSucc nba) (totalizedAcceptE nba)
    σsE (extSetupE (totalizeStart nba))

/-- **NBA → DPA language equivalence.**  For every finite NBA, the canonical
`nbaToDpa` construction accepts exactly the NBA's words, for any compatible
merge strategy.  No start-nonempty or totality hypothesis is required. -/
theorem nbaToDpa_language [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σsE : EMergeStrategy (Option Q)) (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpa nba σsE) w ↔ ωAcceptor.Accepts nba w := by
  have hmod := mDPAE_language (Q := Option Q)
    (σ := extSetupE (totalizeStart nba))
    (nba := totalizeStart nba)
    (startE := totalizedStartE nba)
    (totalizedStartE_coe nba) (totalizedSucc nba) (totalizedSucc_mem nba)
    (totalizedAcceptE nba) (totalizedAcceptE_coe nba) σsE σsAbs hσ
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)
    (by rw [extSetupE_toSetup]; exact extSetup_sccPreserving (totalizeStart nba)) w
  exact hmod.trans (totalizeStart_accepts_iff nba w)

/-- Canonical executable NBA → DPA construction selected by a predefined
    certified `MergeChoice` object. -/
noncomputable def nbaToDpaWithMerge [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (merge : MergeChoice) :
    DPA (MacroStateE (Option Q) (extSetupE (totalizeStart nba))) Symbol :=
  nbaToDpa nba (merge.toStrategy (Option Q))

/-- **Object-selected NBA → DPA language equivalence.**  For every finite NBA
and predefined certified `MergeChoice` object, `nbaToDpaWithMerge` accepts
exactly the NBA's words. -/
theorem nbaToDpaWithMerge_language [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (merge : MergeChoice) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpaWithMerge nba merge) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpa_language nba (merge.toStrategy (Option Q))
    (merge.toAbstract (Option Q)) (merge.strategyCorr (Option Q)) w

/-- Set-level CSLib `ωAcceptor.language` form of
    `nbaToDpaWithMerge_language`. -/
theorem nbaToDpaWithMerge_language_eq [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (merge : MergeChoice) :
    ωAcceptor.language (nbaToDpaWithMerge nba merge) =
      ωAcceptor.language nba := by
  ext w
  exact nbaToDpaWithMerge_language nba merge w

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

/-- Set-level language equality for `nbaToDpa` under the identity merge. -/
theorem nbaToDpa_language_eq_identity [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    ωAcceptor.language
        (nbaToDpa nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ Packaging.strategyCorr_identity

/-- Set-level language equality for `nbaToDpa` under Safra merge. -/
theorem nbaToDpa_language_eq_safra [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    ωAcceptor.language (nbaToDpa nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ Packaging.strategyCorr_safra

/-- Set-level language equality for `nbaToDpa` under max-collapse merge. -/
theorem nbaToDpa_language_eq_maxCollapse [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    ωAcceptor.language
        (nbaToDpa nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ Packaging.strategyCorr_maxCollapse

/-- The two optional thesis heuristics.  Disabling one falls back to the
standard Muller–Schupp rule on that responsibility. -/
structure HeuristicOptions where
  /-- Use the accepting-breakpoint optimization on all-accepting SCCs. -/
  useBreakpointOptimization : Bool
  /-- Use the no-split deterministic-SCC optimization. -/
  useDeterministicSCCOptimization : Bool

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

/-- Set-level CSLib `ωAcceptor.language` form of
    `nbaToDpaWithOptions_language`. -/
theorem nbaToDpaWithOptions_language_eq [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions)
    (σsE : EMergeStrategy (Option Q)) (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) :
    ωAcceptor.language (nbaToDpaWithOptions nba opts σsE) =
      ωAcceptor.language nba := by
  ext w
  exact nbaToDpaWithOptions_language nba opts σsE σsAbs hσ w

/-- Canonical executable construction with optional heuristic dispatch,
    selected by a predefined certified `MergeChoice` object. -/
noncomputable def nbaToDpaWithOptionsAndMerge [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) (merge : MergeChoice) :=
  nbaToDpaWithOptions nba opts (merge.toStrategy (Option Q))

/-- **Object-selected language equivalence for every heuristic toggle
    combination.** -/
theorem nbaToDpaWithOptionsAndMerge_language [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) (merge : MergeChoice)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (nbaToDpaWithOptionsAndMerge nba opts merge) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpaWithOptions_language nba opts (merge.toStrategy (Option Q))
    (merge.toAbstract (Option Q)) (merge.strategyCorr (Option Q)) w

/-- Set-level CSLib `ωAcceptor.language` form of
    `nbaToDpaWithOptionsAndMerge_language`. -/
theorem nbaToDpaWithOptionsAndMerge_language_eq [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) (merge : MergeChoice) :
    ωAcceptor.language (nbaToDpaWithOptionsAndMerge nba opts merge) =
      ωAcceptor.language nba :=
  nbaToDpaWithOptions_language_eq nba opts _ _
    (merge.strategyCorr (Option Q))

/-- Identity-merge specialization of `nbaToDpaWithOptions_language`. -/
theorem nbaToDpaWithOptions_identity [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptions nba opts
          (identityEMergeStrategy (Q := Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpaWithOptions_language nba opts _ _ Packaging.strategyCorr_identity w

/-- Safra-merge specialization of `nbaToDpaWithOptions_language`. -/
theorem nbaToDpaWithOptions_safra [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptions nba opts (safraEMergeStrategy (Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpaWithOptions_language nba opts _ _ Packaging.strategyCorr_safra w

/-- Max-collapse specialization of `nbaToDpaWithOptions_language`. -/
theorem nbaToDpaWithOptions_maxCollapse [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptions nba opts
          (maxCollapseEMergeStrategy (Q := Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  nbaToDpaWithOptions_language nba opts _ _
    Packaging.strategyCorr_maxCollapse w

/-- Set-level language equality for `nbaToDpaWithOptions` under identity
    merge. -/
theorem nbaToDpaWithOptions_language_eq_identity [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) :
    ωAcceptor.language
        (nbaToDpaWithOptions nba opts
          (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpaWithOptions_language_eq nba opts _ _
    Packaging.strategyCorr_identity

/-- Set-level language equality for `nbaToDpaWithOptions` under Safra merge. -/
theorem nbaToDpaWithOptions_language_eq_safra [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) :
    ωAcceptor.language
        (nbaToDpaWithOptions nba opts (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpaWithOptions_language_eq nba opts _ _
    Packaging.strategyCorr_safra

/-- Set-level language equality for `nbaToDpaWithOptions` under max-collapse
    merge. -/
theorem nbaToDpaWithOptions_language_eq_maxCollapse [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (opts : HeuristicOptions) :
    ωAcceptor.language
        (nbaToDpaWithOptions nba opts
          (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpaWithOptions_language_eq nba opts _ _
    Packaging.strategyCorr_maxCollapse

end LeanNbadet.Determinize
