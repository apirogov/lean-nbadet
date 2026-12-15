# LeanNbadet — current architecture and remaining work

## Status (Dec 15 2026)

- **55,504 lines across 123 abstract library modules** in `LeanNbadet/`.
- **4,469 lines across 10 modules** in the executable companion `LeanNbadetExec/`.
- **7 test modules, 1,410 lines**, in the separate `LeanNbadetTests/` library.
- `scripts/check-quality.sh` is green: 0 errors, 0 warnings, 0 sorries, no
  project-specific axioms, no `native_decide`, and no `maxHeartbeats`
  overrides.
- The gate also runs `lake test`, `runLinter`, `lint-style`, `mk_all --check`,
  the transitive `Cslib.Init` check, and `lake shake` with the public API
  preserved.
- All capstones in [`THESIS_MAP.md`](./THESIS_MAP.md) are kernel-checked and
  depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The unification work is complete.  There is no second base/modular correctness
engine, no independent executable correctness proof, and no remaining
sigma-specific completeness branch.

## Current architecture

The **direct thesis proof** of the modular language theorem
(`Modular/TailEngine` → `Modular/PoolFrom`) is the single correctness engine.
The base and executable constructions are specializations of it; the
store-parametric plugin family and `HeuristicComposition/Generic` serve only
the per-SCC heuristics:

```
MacroState / ModularSetup / MergeStrategy
        |
        v
Direct thesis analysis        -- TailEngine, ProfileFrom, ProfileMonoKNeverRed,
        |                        EngineFrom, Language, EventFrom, Regime,
        |                        Transfer, TailTransfer, PoolFrom
        v
modular_language_of_nonempty_total
        |
        +-- one-tuple bridge -> SingleBridge
        |                         -> determinizeG_accepts(_iff_any)
        |                         -> base completeness capstones
        +-- executable Module  -> mDPAE_language
                                   -> nbaToDpa_language (consumer)

RuleDefs / ComponentRule / StoreRule
        |
        v
AdmissibleFamily              -- FamilyFacts + RuleObligations + two-hook RuleAnalysis
        |                        (hooks: tailSound, tailComplete per tuple)
        v
HeuristicComposition/Generic  -- per-tuple hooks (deterministic / breakpoint)
        |                        + family-level analysis for standard-rule tuples
        +-- heuristicDPAFam_language(_total_any)
        +-- executableHeuristic_language_generic(_total_any)
        |                         -> nbaToDpaWithOptions_language
```

The main layers are:

```
LeanNbadet/                   abstract library
  Automata/                   DPA model, acceptance, omega-language bridge
  Prelim/                     König, reduced split trees
  Determinize/
    Data* Pipeline MergeTheory Normalize* PruneFacts Prune/*
    MergeTransport ComponentOf RankShift StateCount
                              shared ranked-slice kernel
    Correctness/              profile/rank-tree theory, E0/E1/E2/Main
                              completeness, packaging, executable base
    Exec/                     Finset mirror of the base pipeline/strategies
    Modular/                  setups, relocation, transition, SCCs,
                              store/rule interfaces, admissibility,
                              the direct thesis chain, the heuristic
                              hook engine, public modular capstones
LeanNbadetExec/               executable companion
  Exec, ExecState, ExecGate   Finset family mirror and executable gate
  Rule, HeuristicSoundness*   rule-kind interpreter and correspondence
  HeuristicComposition/       executable heuristic capstones
  NbaToDpa, ZeroRedBuffer     consumer surface and concrete counterexample
LeanNbadetTests/              demos, sanity checks, regression probes
```

`Modular/PoolFrom.lean` (with `TailEngine`, `ProfileFrom`,
`ProfileMonoKNeverRed`, `EngineFrom`, `Language`, `EventFrom`, `Regime`,
`Transfer`, `TailTransfer`) is the direct thesis proof of the modular language
theorem.  `Modular/HeuristicComposition/Generic/` is the family-level engine
for the per-tuple heuristic hooks.  `Modular/ModularLanguage.lean` is a capstone
interface, not a proof engine.  The executable path reuses the abstract
theorems through priority-sequence congruence (`dpa_accepts_congr_prioSeq`),
not through a second language proof.

**Reachability of the generic chain.**  A closure sweep from the preserved
capstones (`heuristicDPAFam_language[_of_admissible]`,
`executableHeuristic_language_generic[_total_any]`, `nbaToDpa_language`,
`nbaToDpaWithOptions_language`, the three merge-strategy instances, the direct
modular theorem, the completeness capstones and the test fixtures) shows that
every remaining declaration of `HeuristicComposition/Generic/` is reachable:
the hook assembly `heuristicDPAFam_language_of_analyses` is small, the
deterministic and breakpoint transfers (`Generic/DetTransfer/*`,
`Generic/BreakpointTransfer/*`, `Generic/ChildSlot.lean`) are the optimized
hooks, and the family-level profile/rank-stabilization/soundness/composition
modules remain required because the canonical family uses
`standardComponentRule` on the buffer and mixed SCCs.  Those modules are the
family-level counterpart of the direct chain; the modular theorem itself no
longer depends on them.

**Abstract/concrete separation.**  `LeanNbadet` is the abstract library and
does not import `LeanNbadetExec`.  The companion depends only on the abstract
library and holds the executable mirror, its correspondence proofs, and the
`nbaToDpa` consumer API.  The refinement relation is `mDPAE_language` (the
executable `mDPAE` against the abstract family DPA for every compatible
executable strategy); `nbaToDpa_language` is the packaged version, and the
finite-DPA size bound remains with the abstract base completeness theorem in
`Correctness/Completeness/Main.lean`.

The current public consumer surface is `LeanNbadetExec/NbaToDpa.lean`:
`nbaToDpa`, `nbaToDpa_language`, `nbaToDpa_language_eq`, the three strategy
specializations, and `nbaToDpaWithOptions`.  Custom setups remain available
through `executableHeuristic_language_generic` with explicit
`SCCPreserving`/`AdmissibleFamily` proofs.

## What changed in the unification

- The former parallel base, sigma, and modular recognition engines were
  removed; the base construction is the single-tuple specialization of the
  modular theorem, and the modular theorem is the rejecting-store instance of
  the heuristic engine.
- The former separate base soundness engine and the sigma-general completeness
  interval layer were removed.  The completeness capstones are now derived
  from the direct modular theorem (`determinizeG_accepts_iff_any`); the shared
  rank/prune and run-segment helpers live in `Correctness/Completeness/E0.lean`
  and `E2.lean`.
- The old arbitrary-start/pool/profile modules were removed after their shared
  facts moved into the generic engine or into the small supporting modules
  (`ProfileMonoReloc`, `FamilyProfile`, `FamilyRegime`).
- After the direct modular proof landed, the modular-specialization
  compatibility layer was deleted (19 modules and ~600 unreachable
  declarations): `Modular/PluginFinal`, `StoreFacts`, `RejectingTracking`,
  `RejectingBridge`, `EmptyStore`, `Modular/HeuristicFamily`,
  `Correctness/Completeness/E1`, `Correctness/RankTree`,
  `Correctness/Soundness/ProfileMono`, `Correctness/StepCtx{,/*}`,
  `Modular/RankEmbedding`, `RankPrune`, `TerminalRegime`, `Transport`,
  `ProfileTransport`, plus the empty shells `Modular/ProfileMono`,
  `Modular/RankProfile` and `BreakpointCorrectness/Soundness`.  The generic
  chain itself has no unreachable module or prunable declaration left.
- The executable family mirror is bridged to the abstract engine for arbitrary
  setups, rule dispatches, and compatible merge strategies.
- The executable mirror (`mDPAE`, the rule-kind interpreter, the correspondence
  proofs, and `nbaToDpa`) moved to the `LeanNbadetExec` companion library.
  `LeanNbadet` no longer imports it; the refinement relation `mDPAE_language`
  connects the two layers.

## Remaining work

### WP-UPSTREAM — CSLib contribution (active)

U1–U8 are done: the build is warning-free under the strict CSLib lints, the
root aggregator is complete, every library module reaches `Cslib.Init`, the
public-API-preserving `lake shake` check is clean, and the test driver is kept
outside the shipped library (U8).

U9 is the only remaining upstream task:

- decide the final namespace/module names (`LeanNbadet.*` → `Cslib.*` or a
  dedicated CSLib subtree) with the CSLib maintainers;
- freeze the public surface and split the work into reviewable PRs (the
  abstract `LeanNbadet` surface is independent of the `LeanNbadetExec`
  companion, so they can be reviewed separately);
- write a short porting note covering the abstract, modular, executable, and
  consumer APIs;
- re-run the complete quality gate after the move.

This is a naming/packaging decision, not a correctness obligation.  The
public-API-preserving shake mode is intentional: the aggregator modules are the
intended surface, so the stricter `--add-public` flattening is not adopted.

### Optional further cleanup

- **Large modules.**  The largest remaining files are
  `Modular/ProfileMonoReloc.lean` (2,708 lines), `Generic/Composition/Core.lean`
  (2,309), `Modular/Transition.lean` (1,971), and
  `Generic/Soundness/Analysis.lean` (1,685).  Splitting them is a reviewability
  improvement, not a proof obligation.
- **Per-rule transfer duplication.**  The child-slot unification is complete.
  The remaining deterministic/breakpoint tail engines
  are kept separate: a uniform `RuleTailSpec` was investigated and rejected
  because the rule-specific green/rank conclusions are not derivable from one
  shared interface.  Do not force that abstraction again.
- **Standard-rule hook and the generic core.**  The generic profile /
  rank-stabilization / composition modules cannot be dropped while the
  canonical heuristic family keeps `standardComponentRule` on the buffer and
  mixed SCCs: the standard-rule `RuleAnalysis` hooks
  (`heuristicSoundAnalysisOfStandard`, `heuristicTailCompleteTransferFam`) are
  proved by that family-level analysis.  Replacing them by the direct
  `MacroState` results would require the background-store family run to
  coincide with the rejecting-buffer `mRun`, which it does not (the background
  store keeps deferred states until a breakpoint release).  Treat this as a
  mathematical constraint, not a missing cleanup.
- **Local presentation debt.**  The remaining file-scoped
  `Classical.propDecidable` attributes and `haveI`/`unusedArguments`
  suppressions are documented in `DEVIATIONS.md`; they are presentation
  exceptions, not soundness assumptions.
- **Further demos or optimizer features** are out of scope for the theorem.
- **Re-adding a generic modular specialization** (rejecting/empty-store
  admissibility instances or a generic-engine proof of the modular theorem)
  duplicates the direct chain; the reachability sweep above is the reference
  for what the heuristic capstones actually require.

## Guardrails

- No `sorry`, custom axioms, `native_decide`, heartbeat overrides, or
  `lake clean`.
- No semantic change without a proof obligation and a regression capstone.
- No new parallel base/modular/executable correctness engine.
- Build after every `.lean` edit; run `scripts/check-quality.sh` at milestones
  and before every commit.
- The public capstones and the executable consumer path remain regression
  gates.

## Non-goals

- A smaller line count for its own sake.
- Reintroducing the refuted unranked rejecting buffer or the removed legacy
  breakpoint machine.
- Namespace rebranding before the CSLib maintainer discussion.
- Optimizer features outside the deterministic-SCC and accepting-breakpoint
  rules.
