/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RankEmbedding
public import LeanNbadet.Determinize.PruneZero
import LeanNbadet.Determinize.Modular.RankPrune
import LeanNbadet.Determinize.Modular.State
public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Exec
public import LeanNbadet.Determinize.Modular.ExecGate
public import LeanNbadet.Determinize.Modular.Plugin
public import LeanNbadet.Determinize.Modular.PluginCore
public import LeanNbadet.Determinize.Modular.PluginChecks
public import LeanNbadet.Determinize.Modular.ExtBits
public import LeanNbadet.Determinize.Modular.ZeroRedBuffer
public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Admissibility
public import LeanNbadet.Determinize.Modular.PluginRegression
public import LeanNbadet.Determinize.Modular.DeterministicSCC
public import LeanNbadet.Determinize.Modular.HeuristicSoundness
public import LeanNbadet.Determinize.Modular.BreakpointSoundProbe
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness
public import LeanNbadet.Determinize.Modular.DeterministicCorrectness
public import LeanNbadet.Determinize.Modular.HeuristicFamily
public import LeanNbadet.Determinize.Modular.WeakBreakpoint
public import LeanNbadet.Determinize.Modular.FamilyRegime
public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.HeuristicComposition
public import LeanNbadet.Determinize.Modular.HeuristicBreakpointTransfer
public import LeanNbadet.Determinize.Modular.HeuristicDetTransfer
public import LeanNbadet.Determinize.Modular.AdmissibleLanguage
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Executable
public import LeanNbadet.Determinize.Modular.HeuristicComposition.AdmissibleConcrete
public import LeanNbadet.Determinize.Modular.HeuristicComposition.AdmissibleDet
public import LeanNbadet.Determinize.Modular.RankZero
public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.Settled
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.Lineage
public import LeanNbadet.Determinize.Modular.RankProfile
public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.ProfileMono
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Determinize.Modular.GlobalProfileMono
public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Determinize.Modular.BufferDag
public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Modular.LineageStep
public import LeanNbadet.Determinize.Modular.RightNoEntry
public import LeanNbadet.Determinize.Modular.LeftNoEntry
public import LeanNbadet.Determinize.Modular.GoodPred
public import LeanNbadet.Determinize.Modular.UnmarkedBound
public import LeanNbadet.Determinize.Modular.Regime
public import LeanNbadet.Determinize.Modular.Transfer
public import LeanNbadet.Determinize.Modular.TailTransfer
public import LeanNbadet.Determinize.Modular.Language
public import LeanNbadet.Determinize.Modular.EngineFrom
public import LeanNbadet.Determinize.Modular.EventFrom
public import LeanNbadet.Determinize.Modular.Regression
public import LeanNbadet.Determinize.Modular.PoolFrom

/-!
# The modular (optimizing) construction (thesis `optimizations.tex` §1)

This directory is separate from the completed basic construction
(`Determinize/*`); it only *imports* the basic pipeline and the shared
`Component` type (`Determinize/Component.lean`) and adds the multi-tuple
framework.  Contents:

- `Modular/State`: `MComponent`, `ModularSetup`, `MacroState`, `Relocate`,
  `StepState`, the modular `step` and `relocate` (opt:145–234).
- `Modular/Transition`: per-tuple `prune`/`merge`, the global order-preserving
  rerank, the global signals `G`/`R`/`k` and priority `mPrio`, the modular
  transition with all invariants (opt:236–251), and the `MacroState.single`
  bridge back to the basic pipeline (M3c).
- `Modular/RankZero`: rank-`0` red elimination through `step`/`relocate`
  (`mPruneOf_zero_not_red_of_settled`), the `r = 0` core of obligation #3.
- `Modular/Settled`: the `SettledAt` condition, `hzero_red_of_eventually_settled`
  and its closed-tuple discharge.
- `Modular/Lineage`: the tracked-set advance identity (`finalComp_Qt_eq`) and
  its consequences, the infrastructure for the Layer-3 lineage argument.
- `Modular/Dpa`: the initial macro-state, the modular run and the DPA
  packaging (M4, opt:205–207).
- `Modular/PoolFrom`: the faithful thesis Steps 1–4 on the accepting run's
  terminal-tuple profile, the derived eventual pool bound, and the
  unconditional general-`m` language theorem
  (`modular_language_unconditional`, `modular_language_scc`).
-/

@[expose] public section
