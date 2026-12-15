# LeanNbadet — current architecture and remaining work

## Status (Dec 14 2026)

- **71,567 lines across 135 abstract library modules** in `LeanNbadet/`.
- **4,707 lines across 10 modules** in the executable companion `LeanNbadetExec/`.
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

The base, modular, and heuristic constructions are instances of one
store-parametric plugin family:

```
RuleDefs / StoreRule
        |
        v
StoreFacts / FamilyFacts        -- init tracking, step tracking, reachability
        |
        v
AdmissibleFamily                -- store facts + per-rule obligations + analyses
        |
        v
HeuristicComposition/Generic    -- ONE proof engine
        |
        +-- rejecting store  -> modular_language_of_nonempty_total
        |                          -> SingleBridge -> determinizeG
        +-- background store -> heuristicDPAFam_language(_total_any)
        +-- empty store      -> baseFamily -> modular_language_of_base
        |                          -> mDPA_single_language / SingleBridge
        |
        v
LeanNbadetExec (companion) -> mDPAE / executableHeuristic -> nbaToDpa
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
                              the generic engine, public modular capstones,
                              EmptyStore (no-buffer base instance)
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
theorem.  `Modular/HeuristicComposition/Generic/` is the separate engine for
the optimizing heuristic hooks.  `Modular/ModularLanguage.lean` is a capstone
interface, not a proof engine.  The executable path reuses the abstract
theorems through priority-sequence congruence (`dpa_accepts_congr_prioSeq`),
not through a second language proof.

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
  interval layer were removed.  The completeness chain is now
  `E0 -> E1 -> E2 -> Main`.
- The old arbitrary-start/pool/profile modules were removed after their shared
  facts moved into the generic engine or into the small supporting modules
  (`ProfileMonoReloc`, `TerminalRegime`, `FamilyProfile`, `FamilyRegime`).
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
  `Modular/ProfileMonoReloc.lean` (4,318 lines), `Modular/Transition.lean`
  (2,384), `Generic/Composition/Core.lean` (2,283), and
  `Generic/Soundness/Analysis.lean` (1,815).  Splitting them is a reviewability
  improvement, not a proof obligation.
- **Per-rule transfer duplication.**  The child-slot unification is complete.
  The remaining deterministic/breakpoint tail engines
  are kept separate: a uniform `RuleTailSpec` was investigated and rejected
  because the rule-specific green/rank conclusions are not derivable from one
  shared interface.  Do not force that abstraction again.
- **Local presentation debt.**  The remaining file-scoped
  `Classical.propDecidable` attributes and `haveI`/`unusedArguments`
  suppressions are documented in `DEVIATIONS.md`; they are presentation
  exceptions, not soundness assumptions.
- **Further demos or optimizer features** are out of scope for the theorem.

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
