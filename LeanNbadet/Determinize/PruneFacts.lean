module

public import LeanNbadet.Determinize.Prune.Invariants
public import LeanNbadet.Determinize.Prune.Preservation
public import LeanNbadet.Determinize.Prune.Survivors
public import LeanNbadet.Determinize.Prune.Order
public import LeanNbadet.Determinize.Prune.Absorption

@[expose] public section

/-!
# Prune facts (aggregator)

This module is an aggregator: the content lives in `Prune/Invariants`,
`Prune/Preservation`, `Prune/Survivors`, `Prune/Order` and `Prune/Absorption`.
The module name is kept stable for the importers (`ComponentOf`, `Exec`,
`Hpsi`, `StepCtx`, ...).

Thesis: `prune`, its signals and geometry (det:402–429).
-/
