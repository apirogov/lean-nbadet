/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.Soundness.BoundedMinimum

/-!
# Soundness (aggregator)

This module is an aggregator: the content lives in `Soundness/Basic`
(accepting-run extraction and the σ-general macro-state sequence) and
`Soundness/BoundedMinimum` (the smallest infinitely-often dominating rank).
The base soundness theorem itself is derived from the modular single-tuple
construction.  The module name is kept stable for importers.

Thesis: soundness, `lem:nba_to_dpa` (det:1424); the seam steps are det:1454–1536.
-/

@[expose] public section
