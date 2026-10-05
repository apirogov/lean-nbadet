import LeanNbadet.Determinize.Correctness.Profile.Kcut
import LeanNbadet.Determinize.Correctness.Profile.Order
import LeanNbadet.Determinize.Correctness.Profile.Monotone
import LeanNbadet.Determinize.Correctness.Profile.Measure
import LeanNbadet.Determinize.Correctness.Profile.Boundaries
import LeanNbadet.Determinize.Correctness.Profile.Level

/-!
# Profile theory (aggregator)

This module is an aggregator: the content lives in `Profile/Kcut`,
`Profile/Order`, `Profile/Monotone`, `Profile/Measure`, `Profile/Boundaries`
and `Profile/Level`.  The module name is kept stable for the importers
(`RankTree`, `Hpsi`, `StepCtx`, `Soundness`).

Thesis: rank profiles and cut boundaries (det:1348–1506).
-/
