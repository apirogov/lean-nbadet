/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Invariants
public import LeanNbadet.Determinize.Prune.Preservation
public import LeanNbadet.Determinize.Prune.Survivors
public import LeanNbadet.Determinize.Prune.Order

/-!
# Prune facts (aggregator)

This module is an aggregator: the content lives in `Prune/Invariants`,
`Prune/Preservation`, `Prune/Survivors`, and `Prune/Order`.
The module name is kept stable for the importers (`ComponentOf`, `Exec`,
`MacroStateSequence`, ...).

Thesis: `prune`, its signals and geometry (det:402–429).
-/

@[expose] public section
