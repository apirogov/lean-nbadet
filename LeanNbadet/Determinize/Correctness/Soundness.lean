/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Determinize.Correctness.Soundness.KNeverRedPieces
public import LeanNbadet.Determinize.Correctness.Soundness.KNeverRed
public import LeanNbadet.Determinize.Correctness.Soundness.Main

/-!
# Soundness (aggregator)

This module is an aggregator: the content lives in `Soundness/Basic`,
`Soundness/ProfileMono`, `Soundness/RoomBound`, `Soundness/KNeverRedPieces`,
`Soundness/KNeverRed` and `Soundness/Main`.  The module name is kept stable
for the importers (`Packaging`, `Completeness`).

Thesis: soundness, `lem:nba_to_dpa` (det:1424); the seam steps are det:1454–1536.
-/

@[expose] public section
