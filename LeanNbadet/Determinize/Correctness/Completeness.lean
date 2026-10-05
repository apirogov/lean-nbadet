import LeanNbadet.Determinize.Correctness.Completeness.E0
import LeanNbadet.Determinize.Correctness.Completeness.E1
import LeanNbadet.Determinize.Correctness.Completeness.E2
import LeanNbadet.Determinize.Correctness.Completeness.E2σ
import LeanNbadet.Determinize.Correctness.Completeness.E2Transition
import LeanNbadet.Determinize.Correctness.Completeness.E3
import LeanNbadet.Determinize.Correctness.Completeness.E3σ
import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# completeness (aggregator)

This module is an aggregator: the content lives in `Completeness/E0` … `E3`,
the σ-general `Completeness/E2σ` layer, and `Completeness/Main`.  The module
name is kept stable for `LeanNbadet`.

Thesis: completeness, `lem:dpa_to_nba` (det:1916); E0–E3 cover det:1536–1953.
-/
