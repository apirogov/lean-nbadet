/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Normalize.Defs
public import LeanNbadet.Determinize.Normalize.Ranks
public import LeanNbadet.Determinize.Normalize.TreeInvariants

/-!
# `normalize` (aggregator)

This module is an aggregator: the content lives in `Normalize/Defs`,
`Normalize/Ranks` and `Normalize/TreeInvariants`.  The module name is kept
stable for the importers (`PruneFacts`, `Exec`, `MacroStateSequence`, ...).

Thesis: `normalize` (det:434–443).
-/

@[expose] public section
