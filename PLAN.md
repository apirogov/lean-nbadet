# LeanNbadet — current architecture and remaining work

## Status (Dec 16 2026)

- **55,564 lines across 123 abstract library modules** in `LeanNbadet/`.
- **5,414 lines across 14 modules** in the executable companion `LeanNbadetExec/`.
- **10 test modules, 3,408 lines**, in the separate `LeanNbadetTests/` library.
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

### WP-CONCRETE — Computable concrete driver and stronger tests (done)

**Status (Dec 16 2026).**  C1–C5 are complete:

- C1: `LeanNbadetExec/Concrete/Input.lean` provides `ConcreteNBA`,
  `MergeChoice`, `ConstructionParams`, the induced `SetupE`, the computable
  `build`, and the certified wrappers (`build_language`,
  `build_language_of_exact`, `build_toNBA_language`).
- C2: `LeanNbadetExec/Concrete/Materialize.lean` provides the generic fueled
  explorer `materialize` returning `MaterializeResult.ok` or explicit
  `fuelExhausted` (structural recursion, no `Fintype S`, no `partial`), along
  with the explicit `FiniteAlphabet` enumeration; `View.lean` adds
  `FamStateE.view`/`render`.
- C3: `LeanNbadetExec/Concrete/Certified.lean` proves
  `materialize_ok_valid`, `DpaTable.Valid.closed`, run/priority
  correspondence, row closure/completeness/soundness, indexed `toDPA`, and the
  language theorems `toDPA_language`, `materialize_language`, and
  `ConstructionParams.materialize_build_language`.
- C4: `LeanNbadetTests/ConcreteDriver.lean` exercises all three merge choices
  and rule kinds, exact small materialized rows, fuel exhaustion, invalid
  rows/configurations, certified materialized language theorems, and a small
  ported fixture.  `StrategySanity.lean` is now data-driven over `MergeChoice`,
  removes `DeterministicDPA`/`FiniteLanguageDPA`, and shares witness transfer;
  the canonical dispatch-selection capstones in `DispatchCoverage.lean` are
  unchanged.
- C5: README and this work package document the workflow, fuel behavior, and
  limitations; the full gate is green.

**Precise limitations.**  The computable driver has no HOA parser, no
computable SCC discovery (the exact SCC map is user supplied), no a priori
state bound/termination proof (success is conditional on reaching closure;
insufficient fuel returns `fuelExhausted`), and the certified language wrappers
for the explicit driver assume a nonempty start set and total transition
relation.  Sink totalization and empty-start handling are not folded into the
computable driver; the canonical noncomputable `nbaToDpa` /
`nbaToDpaWithOptions` wrappers remain the arbitrary-NBA consumer entry points.
Large HOA fixtures are not subject to full-table kernel `decide` proofs; exact
small materialized-table checks live in `ConcreteDriver.lean`.

**Goal.**  Add a convenient computable path from explicit finite NBA data and a
user-supplied SCC/responsibility mapping to the *complete reachable DPA table*.
This is the practical explicit-setup counterpart of the proof-level canonical
`nbaToDpa` wrappers.  It must not require HOA parsing, computable SCC discovery,
`partial`/`unsafe` definitions, or a second correctness proof.

The intended input is a `ConcreteNBA` with finite successor/start/accept tables
and a `ConstructionParams` value containing an exact SCC map, a map from SCCs to
responsibility tuples, one `RuleKind` per tuple, and an identity/Safra/
max-collapse merge choice.  The setup is computed by
`prtE i = {q | tupleOfScc (sccOf q) = i}`; pairwise disjointness is proved once
by construction.  Use `familyDPAEFaithfulStrategy` as the single construction
engine for standard and optimized configurations.

Work in the following order, with a green build at each step and a commit at
each completed milestone:

1. **C1 — Concrete input and construction API (done).**
   - Add a small `LeanNbadetExec/Concrete/` subtree (or equally small equivalent)
     for `ConcreteNBA`, `MergeChoice`, `ConstructionParams`, the induced `SetupE`,
     executable strategy selection, and the computable `build` function.
   - Keep the abstract `NA.Buchi` representation and the correspondence
     hypotheses (`hstart`, `hδ`, `hF`) available for certification.
   - Add a certified wrapper/theorem that composes this construction with
     `executableHeuristic_language_generic`, given `SCCPreserving` and
     `AdmissibleKinds` (plus nonempty/total hypotheses).  Computation must not
     depend on those proofs.
   - Initially document the nonempty/total boundary clearly.  If computable
     sink totalization and empty-start handling are added, do so only after the
     explicit total/nonempty path is green, and preserve the supplied mapping
     by assigning the fresh rejecting sink to a standard-rule responsibility.

2. **C2 — Fueled reachable-state materialization (done).**
   - Implement a generic explorer for any computable `A : DPA S X` with
     `[DecidableEq S]`, finite decidable `X`, and no `Fintype S` assumption.
   - `materialize A fuel` returns either a complete `DpaTable S X` or an explicit
     `fuelExhausted` error.  It must never return a silently truncated table.
     Structural recursion on fuel is required; do not use `partial` or `unsafe`.
   - The table stores the initial state index, all discovered macro-states (so
     their Finset/List data remains inspectable), and every
     `(source, letter, target, priority)` row using numeric state indices.
     Success requires a no-new-state fixed point and full enumeration of every
     letter from every reachable state.
   - Provide readable output for concrete `FamStateE` states (a small view or
     rendering function is preferable to a fragile global `Repr` instance).
     JSON is optional; HOA input/output is explicitly out of scope.

3. **C3 — Certified finite presentation (done).**
   - Prove that successful materialization includes the initial state, has no
     duplicate states, has valid source/target indices, is closed under every
     letter, and agrees with `A.tr`/`A.prio` on every row.
   - Assemble a successful table into an indexed `DPA (Fin stateCount) X` and
     prove its language equal to the original macro-state DPA by the run/index
     correspondence.  Compose this with C1 so the *returned finite table* is
     certified, not just the underlying transition function.
   - Do not prove a priori termination or a new state bound in this work
     package.  The success theorem is conditional on closure being reached;
     insufficient fuel remains an explicit error.

4. **C4 — End-to-end tests and test simplification (done).**
   - Add concrete driver regressions covering all three merge choices and all
     three rule kinds, successful closed-table materialization, exact small
     transition/priority rows, invalid indices/configurations where applicable,
     and fuel exhaustion.
   - Migrate suitable ported fixtures to actual construction + materialization.
     Use small examples for kernel `decide` table checks; do not introduce
     `native_decide` for large tables.
   - Refactor `StrategySanity.lean` to make strategy/dispatch coverage
     data-driven, remove the tautological per-fixture `DeterministicDPA` field,
     and replace the indirect `FiniteLanguageDPA` witness by checks on the
     actual materialized finite DPA where practical.  Share accept/reject
     witness transfer rather than repeating it per configuration.  Keep custom
     words that enter meaningful SCC branches.
   - Preserve the canonical, noncomputable dispatch-selection capstones
     `dispatch_breakpointRule_selected`,
     `dispatch_deterministicRule_selected`,
     `dispatch_rejectingBuffer_standard`, and `dispatch_noOptimization_fallback`.
     Explicit-setup driver tests do **not** replace those proofs.  Avoid a broad
     rewrite of the canonical SCC/index proof layer in this work package.
   - Keep `ExecDemo`/`ModularDemo` as documentation demos; exact executable
     assertions belong in the regression modules.

5. **C5 — Documentation and final gate (done).**
   - Document the typed input/configuration/materialization workflow in
     `README.md`, including the fuel behavior and the distinction between the
     computable explicit-setup driver and noncomputable canonical wrappers.
   - Update this work package with completed items and any precise remaining
     limitation.  Run `scripts/check-quality.sh` after every milestone and
     before the final commit.

**Acceptance criteria.**  A user can supply finite NBA tables, an SCC map,
responsibility assignment, rule kinds, and a merge choice; compute the DPA; and
materialize every reachable state and every transition/priority row.  Successful
materialization has a kernel-checked closed-table specification and an indexed
DPA language theorem.  All existing public capstones remain available, the full
quality gate is green, and no canonical SCC computation or new determinization
correctness engine is introduced.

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
- **Further optimizer features** are out of scope for the theorem; the concrete
  executable driver and its regressions are tracked separately in WP-CONCRETE.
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
