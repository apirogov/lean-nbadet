/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E0
public import LeanNbadet.Determinize.Correctness.Completeness.E1
public import LeanNbadet.Determinize.Correctness.Completeness.E2
public import LeanNbadet.Determinize.Correctness.Completeness.E2σ
public import LeanNbadet.Determinize.Correctness.Completeness.E2Transition
public import LeanNbadet.Determinize.Correctness.Completeness.E3
public import LeanNbadet.Determinize.Correctness.Completeness.E3σ
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# completeness (aggregator)

This module is an aggregator: the content lives in `Completeness/E0` … `E2`,
the primary σ-general `Completeness/E2σ`/`E3σ` layer, the identity-merge
compatibility layer `Completeness/E3`, and `Completeness/Main`.  The module
name is kept stable for `LeanNbadet`.

Thesis: completeness, `lem:dpa_to_nba` (det:1916); E0–E3 cover det:1536–1953.
-/

@[expose] public section
