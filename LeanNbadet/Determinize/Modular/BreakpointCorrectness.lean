/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Assembly

/-!
# Correctness of the accepting-SCC breakpoint family

Public aggregator for breakpoint-specific infrastructure:
`BreakpointCorrectness/Infrastructure.lean` contains relocation and tracked-set
invariants, while `BreakpointCorrectness/Assembly.lean` contains merge/rank,
prune-walk, and priority-parity lemmas.  The generic soundness-condition and
completeness-condition transfer hooks live under `HeuristicComposition/Generic`; the
admissible-family language capstone is in `Modular/AdmissibleLanguage.lean`.
-/
