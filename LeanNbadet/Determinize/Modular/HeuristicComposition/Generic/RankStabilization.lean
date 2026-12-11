/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RankStabilization.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RankStabilization.Stabilization
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RankStabilization.Step34

/-!
# Generic rank stabilization

Public aggregator: `Core` (ψ setup and profile domination), `Stabilization`
(left-child seams, one-step monotonicity, profile stabilization), and `Step34`
(survivor ranks, pool Step 3/4, frozen-count stabilization).
-/
