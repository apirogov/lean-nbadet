/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound

/-!
# Soundness (aggregator)

This module is an aggregator: the content lives in `Soundness/Basic`,
`Soundness/ProfileMono` and `Soundness/RoomBound` (the base soundness engine
itself is derived from the modular single-tuple construction).  The module name
is kept stable for importers.

Thesis: soundness, `lem:nba_to_dpa` (det:1424); the seam steps are det:1454–1536.
-/

@[expose] public section
