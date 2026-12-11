/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Engine.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Engine.Sigma
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Engine.Soundness

/-!
# Generic heuristic engine

Public aggregator for the engine split: `Core` (profile stabilization and
never-red core), `Sigma` (sigma configuration and global never-red), and
`Soundness` (pool bounds and the soundness analysis).
-/
