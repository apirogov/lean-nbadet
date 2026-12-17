/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Profile.Kcut
public import LeanNbadet.Determinize.Correctness.Profile.Order
public import LeanNbadet.Determinize.Correctness.Profile.Monotone
public import LeanNbadet.Determinize.Correctness.Profile.Measure
public import LeanNbadet.Determinize.Correctness.Profile.Boundaries

/-!
# Profile theory (aggregator)

This module is an aggregator: the content lives in `Profile/Kcut`,
`Profile/Order`, `Profile/Monotone`, `Profile/Measure`, and
`Profile/Boundaries`.  The module name is kept stable for the importers
(`MacroStateSequence`, `Soundness`, `Completeness`).

Thesis: rank profiles and cut boundaries (det:1348–1506).
-/

@[expose] public section
