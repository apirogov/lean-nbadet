/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition.Core
public import LeanNbadet.Determinize.Modular.Transition.GlobalRankFacts
public import LeanNbadet.Determinize.Modular.Transition.PreSlice
public import LeanNbadet.Determinize.Modular.Transition.SingleBridge

/-!
# Modular transition layer (thesis `optimizations.tex` §1)

Public aggregator for the modular transition layer, split by topic:

- `Transition/PreSlice`: pre-slice representation, global rank shift, and
  rank/set provenance through prune/merge;
- `Transition/Core`: the modular transition, events, dominating rank, and
  priority;
- `Transition/SingleBridge`: trailing-empty pruning and the one-tuple modular/
  base correspondence;
- `Transition/GlobalRankFacts`: dense global rank order and density facts.

The state types and `step`/`relocate` live in `Modular/State.lean`.
-/
