import LeanNbadet.Determinize.Correctness.Soundness.Basic
import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono
import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
import LeanNbadet.Determinize.Correctness.Soundness.KNeverRedPieces
import LeanNbadet.Determinize.Correctness.Soundness.KNeverRed
import LeanNbadet.Determinize.Correctness.Soundness.Main

/-!
# Soundness (aggregator)

This module is an aggregator: the content lives in `Soundness/Basic`,
`Soundness/ProfileMono`, `Soundness/RoomBound`, `Soundness/KNeverRedPieces`,
`Soundness/KNeverRed` and `Soundness/Main`.  The module name is kept stable
for the importers (`Packaging`, `Completeness`).

Thesis: soundness, `lem:nba_to_dpa` (det:1424); the seam steps are det:1454–1536.
-/
