/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness.PoolBounds
public import LeanNbadet.Determinize.Modular.Correctness.PriorityFacts
public import LeanNbadet.Determinize.Modular.Correctness.SingleBridge
public import LeanNbadet.Determinize.Modular.Correctness.RunTransferContracts

/-!
# Shared modular correctness facts and the single-tuple bridge

Public aggregator for the shared modular correctness layer, split by ownership:

- `Correctness/PriorityFacts`: priority/parity facts and the base dominating
  rank sentinel bound;
- `Correctness/PoolBounds`: pool cardinality and dominating-rank run bounds;
- `Correctness/RunTransferContracts`: the `SoundnessCondition`/`CompletenessCondition`
  transfer conditions and their uniform rank bound;
- `Correctness/SingleBridge`: the one-tuple run/priority correspondence with
  the executable base construction.

The general modular language theorem and its direct analysis live in
`Modular/DirectProof.lean` and `Modular/ModularCorrectness.lean`.
-/
