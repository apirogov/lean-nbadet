/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Soundness.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Soundness.Analysis

/-!
# Generic heuristic soundness

Public aggregator for the setup-generic heuristic soundness development:
`Soundness/Core.lean` (interface, rule cases, relocation/tracking basics) and
`Soundness/Analysis.lean` (dense ranks, run monotonicity, breakpoint analysis,
and the final `heuristicDPAFam_language_of_analyses`).
-/
