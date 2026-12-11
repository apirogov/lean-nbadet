/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.GoodPieces
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Completeness

/-!
# Generic family composition

Public aggregator for the family proof decomposition: `Core` (relocation,
good-set basics, left no-entry), `GoodPieces` (right core, good predecessor,
unmarked bound, good pieces), and `Completeness` (zero-red and unconditional
completeness).
-/
