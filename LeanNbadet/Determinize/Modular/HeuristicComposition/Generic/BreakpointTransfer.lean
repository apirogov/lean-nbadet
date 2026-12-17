/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.BreakpointTransfer.Core
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.BreakpointTransfer.Transfer

/-!
# Generic breakpoint transfer

Public aggregator for the breakpoint transfer proof:
`Core.lean` (relocation geometry, good-set analysis, right-core, good-pred)
and `Transfer.lean` (marked edges, unmarked-run stabilization, final transfer).
-/
