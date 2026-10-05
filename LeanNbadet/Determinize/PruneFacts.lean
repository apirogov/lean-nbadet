import LeanNbadet.Determinize.Prune.Invariants
import LeanNbadet.Determinize.Prune.Preservation
import LeanNbadet.Determinize.Prune.Survivors
import LeanNbadet.Determinize.Prune.Order
import LeanNbadet.Determinize.Prune.Absorption

/-!
# Prune facts (aggregator)

This module is an aggregator: the content lives in `Prune/Invariants`,
`Prune/Preservation`, `Prune/Survivors`, `Prune/Order` and `Prune/Absorption`.
The module name is kept stable for the importers (`ComponentOf`, `Exec`,
`Hpsi`, `StepCtx`, ...).

Thesis: `prune`, its signals and geometry (det:402–429).
-/
