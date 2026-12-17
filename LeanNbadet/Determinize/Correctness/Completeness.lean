/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.EventualLowerBound
public import LeanNbadet.Determinize.Correctness.Completeness.SliceSources
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# completeness (aggregator)

This module is an aggregator: the content lives in
`Completeness/EventualLowerBound`, `Completeness/SliceSources` (shared
rank/prune source and run-segment facts), and `Completeness/Main` (the capstones and the
finite-state size bound).  The module name is kept stable for `LeanNbadet`.

Thesis: completeness, `lem:dpa_to_nba` (det:1916); det:1536–1953.
-/

@[expose] public section
