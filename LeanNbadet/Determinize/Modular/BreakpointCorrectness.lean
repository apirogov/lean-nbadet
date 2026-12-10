/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Soundness
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Assembly

/-!
# Correctness of the accepting-SCC breakpoint family

Public aggregator for the breakpoint correctness proof, split into
`BreakpointCorrectness/Infrastructure.lean` (relocation and tracked-set
invariants), `Soundness.lean` (reachability and accepting-breakpoint
soundness), and `Assembly.lean` (merge, priorities, and the DPA language
theorem).
-/
