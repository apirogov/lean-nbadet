/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.GoodSets
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.RunEntries
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.SlotRanks
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.SourceFacts

/-!
# Generic heuristic family: good sets and run stabilization

Public aggregator for the generic heuristic family `Core` layer, split by
ownership:

- `Core/SourceFacts`: source/rank counts, green-rank and run-stabilization transfer, DAG
  definitions;
- `Core/GoodSets`: good-left/good-set selection and slot basics;
- `Core/SlotRanks`: slot, merge-rank, `Snew`, and right-child relations;
- `Core/RunEntries`: run entries, child-slot geometry, left no-entry, and
  relocation-entry successors.
-/
