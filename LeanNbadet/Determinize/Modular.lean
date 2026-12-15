/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RankEmbedding
import LeanNbadet.Determinize.Modular.RankPrune
import LeanNbadet.Determinize.Modular.State
public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Plugin
public import LeanNbadet.Determinize.Modular.PluginCore
public import LeanNbadet.Determinize.Modular.SccSetup
public import LeanNbadet.Determinize.Modular.SingleBridge
public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Admissibility
public import LeanNbadet.Determinize.Modular.DeterministicSCC
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness
public import LeanNbadet.Determinize.Modular.DeterministicCorrectness
public import LeanNbadet.Determinize.Modular.HeuristicFamily
public import LeanNbadet.Determinize.Modular.FamilyRegime
public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.AdmissibleLanguage
public import LeanNbadet.Determinize.Modular.HeuristicComposition.AdmissibleConcrete
public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.EmptyStore
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.Lineage
public import LeanNbadet.Determinize.Modular.RankProfile
public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.ProfileMono
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Determinize.Modular.BufferDag
public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Modular.LineageStep
public import LeanNbadet.Determinize.Modular.RightNoEntry
public import LeanNbadet.Determinize.Modular.LeftNoEntry
public import LeanNbadet.Determinize.Modular.GoodPred
public import LeanNbadet.Determinize.Modular.UnmarkedBound
public import LeanNbadet.Determinize.Modular.ModularLanguage

/-!
# The modular (optimizing) construction (thesis `optimizations.tex` §1)

This directory contains the optimizing construction and its proof chain.  It
imports the completed basic construction and correctness development, the
plugin/heuristic layer, and the executable modular refinement.  The aggregator
imports every modular module; `THESIS_MAP.md` gives the full ownership map.
Selected contents:

- `Modular/State`: `MComponent`, `ModularSetup`, `MacroState`, `Relocate`,
  `StepState`, the modular `step` and `relocate` (opt:145–234).
- `Modular/Transition`: per-tuple `prune`/`merge`, the global order-preserving
  rerank, the global signals `G`/`R`/`k` and priority `mPrio`, the modular
  transition with all invariants (opt:236–251), and the `MacroState.single`
  bridge back to the basic pipeline (M3c).
- `Modular/Lineage`: the tracked-set advance identity (`finalComp_Qt_eq`) and
  its consequences, the infrastructure for the Layer-3 lineage argument.
- `Modular/Dpa`: the initial macro-state, the modular run and the DPA
  packaging (opt:205–207).
- `Modular/TailEngine`, `Modular/ProfileFrom`, `Modular/ProfileMonoKNeverRed`,
  `Modular/EngineFrom`, `Modular/Language`, `Modular/EventFrom`,
  `Modular/Regime`, `Modular/Transfer`, `Modular/TailTransfer`, and
  `Modular/PoolFrom`: the direct thesis analysis (profile stabilization,
  never-red finiteness, tail soundness/completeness, checkpoint-König
  transfer) proving the modular language theorem without the generic engine.
- `Modular/ProfileMonoReloc` and `Modular/TerminalRegime`: shared profile
  infrastructure used by the direct proof and the generic heuristic engine.
- `Modular/ModularLanguage`: the public modular language capstones
  (`modular_language_of_nonempty_total`, `modular_language_scc` from the
  direct `Modular/PoolFrom`, and `mDPA_single_language` from the empty store).
- `Modular/EmptyStore`: the no-buffer/base empty-store admissibility instance
  (`baseFamily_admissible`, `modular_language_of_base`).
-/

@[expose] public section
