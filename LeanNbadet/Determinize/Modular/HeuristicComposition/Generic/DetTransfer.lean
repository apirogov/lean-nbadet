/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.DetTransfer.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.DetTransfer.Transfer

/-!
# Generic deterministic-tuple transfer

Public aggregator for `DetTransfer/Core.lean` (rank bounds, nonemptiness,
right-core) and `DetTransfer/Transfer.lean` (final run stabilization, completeness, and
the family language theorem).
-/
