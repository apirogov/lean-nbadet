/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicSoundness.Core
public import LeanNbadet.Determinize.Modular.HeuristicSoundness.Correspondence

/-!
# Soundness of the deterministic and breakpoint component heuristics

Public aggregator for the executable rule kinds and `FamStateE` definitions
(`HeuristicSoundness/Core.lean`) and the executable strategy/run correspondence
(`HeuristicSoundness/Correspondence.lean`).  The abstract per-rule soundness
lives in the `HeuristicComposition` chain.
-/
