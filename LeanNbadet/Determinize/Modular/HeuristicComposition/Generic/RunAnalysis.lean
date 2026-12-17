/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RunAnalysis.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RunAnalysis.Sigma
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RunAnalysis.Soundness

/-!
# Generic heuristic run analysis

Public aggregator for the run-analysis split: `Core` (profile stabilization
and never-red core), `Sigma` (sigma configuration and global never-red), and
`Soundness` (pool bounds and the soundness analysis).
-/
