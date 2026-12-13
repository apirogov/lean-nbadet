/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E0
public import LeanNbadet.Determinize.Correctness.Completeness.E1
public import LeanNbadet.Determinize.Correctness.Completeness.E2
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# completeness (aggregator)

This module is an aggregator: the content lives in `Completeness/E0` … `E2`
(the shared regime layer) and `Completeness/Main` (the capstones and the
finite-state size bound).  The module name is kept stable for `LeanNbadet`.

Thesis: completeness, `lem:dpa_to_nba` (det:1916); E0–E2 cover det:1536–1953.
-/

@[expose] public section
