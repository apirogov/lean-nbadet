# LeanNbadet — roadmap

This file records **remaining work and constraints on future changes**.  Current
functionality is documented in `README.md`; the current proof and module
architecture is in `THESIS_MAP.md`.  Completed implementation plans and
contributor workflow rules do not belong here.

## Baseline

As of December 17, 2026, the full `scripts/check-quality.sh` gate is green.
The abstract library, executable companion, concrete driver, and regression
suite described in `README.md` are all built and tested.

## Active: CSLib contribution packaging

The remaining upstream work is a naming and review-packaging task, not a
correctness obligation:

1. Decide the final namespace and module layout with CSLib maintainers
   (`LeanNbadet.*`, `Cslib.*`, or a dedicated subtree).
2. Freeze the intended public surface and divide it into reviewable changes.
   The abstract library can be reviewed independently of `LeanNbadetExec`.
3. Write a short porting note covering the abstract, modular, executable, and
   concrete-driver APIs.
4. Run the complete quality gate after the move.

The public-API-preserving import minimization mode is intentional.  The root
aggregators are part of the supported surface; flattening every public import
with `--add-public` is not currently desired.

### Integration-preparation decisions

These decisions govern the contribution package and are standing constraints
for the move into a CSLib fork:

- **Repository hygiene.**  The archived `wip/` proof material and the unused
  standalone `LeanNbadet/Prelim/ReducedSplitTree.lean` definition have been
  removed; git history preserves them.  Do not reintroduce archived or dead
  proof material.  The local harness (`.opencode/` and `opencode.jsonc`) is
  intentionally retained in this repository; contribution proceeds by moving
  code into a CSLib fork, not by upstreaming this repository wholesale.
- **Supported/internal API split.**  `README.md` presents the supported
  consumer interfaces, while low-level refinement, correspondence, and
  explicit-setup theorem forms remain available as internal/building-block
  APIs.  Keep public capstone names stable and add clearer wrappers additively
  when an existing name is not the right surface.
- **Public `dec`-hiding wrappers.**  Abstract and executable public theorem
  entry points such as `pluginDPAFamFaithful`, `heuristicDPAFam_language`, and
  `executableHeuristic_language*` use `ambientDec` and do not require callers
  to pass a set-nonemptiness decision procedure.  Explicit-`dec` forms remain
  available under `*WithDec`/`*_withDec` names for refinement and internal
  proofs; do not rewrite the pipeline proofs to eliminate the parameter.
- **Simple named-strategy access.**  Identity, Safra, and max-collapse named
  specializations are the primary easy-to-use surface for canonical
  `nbaToDpa`, `nbaToDpaWithOptions`, heuristic, modular, and base language
  results.  Users should not have to supply both an executable and abstract
  strategy plus `StrategyCorr` just to select one of the three standard merge
  strategies.  The generic refinement API and `StrategyCorr` remain preserved.
- **Concrete computation/certification dependency split.**  The computable
  concrete input/build path (`LeanNbadetExec/Concrete/Input.lean`) depends only
  on computable executable-family definitions, not on the abstract heuristic
  proof or canonical setup layers.  Abstract strategy correspondence and
  concrete language-certification theorems live in the certification module
  (`LeanNbadetExec/Concrete/Language.lean`) and keep their public names.
- **Production/regression boundary.**  Reusable production definitions and
  canonical SCC setup stay in the shipped libraries; concrete fixture checks
  and counterexample regression material live under `LeanNbadetTests`.  The
  refuted unranked rejecting-buffer counterexample remains checked in
  `LeanNbadetTests/ZeroRedBufferRegression.lean`, while the reusable rank-`0`
  red analysis stays in `LeanNbadetExec/ZeroRedBuffer.lean`.  The concrete
  multi-SCC executable-gate fixtures live in
  `LeanNbadetTests/ExecGateRegression.lean`, with the canonical SCC setup and
  comparison theorems staying production code in `LeanNbadetExec/ExecGate.lean`.
- **No wholesale engine unification as preparation.**  This preparation
  package does not attempt direct-modular/full-heuristic engine unification,
  DPA/Muller/Rabin unification, `FiniteAlphabet`/`Fintype` unification,
  Safra-tree/merge unification, or a König adapter.  Those changes were judged
  unsuitable for the integration-preparation scope; they should be separate
  proposals if ever revisited.

## Possible executable follow-ups

These are useful extensions, not prerequisites for the current concrete driver:

- **Computable partial-NBA packaging.**  Add sink totalization and empty-start
  handling to `LeanNbadetExec/Concrete`, with explicit responsibility assignment
  for the fresh rejecting sink and language-preservation proofs.
- **SCC-map validation or discovery.**  Validate a supplied exact SCC map by
  finite reachability, or add a computable SCC algorithm with a correspondence
  proof.  This would remove a proof burden from concrete users; it is separate
  from determinization correctness.
- **Exploration bounds.**  Prove a finite bound suitable for the family-state
  representation if automatic fuel selection becomes desirable.  Successful
  materialization is already certified without such a bound.

Each item should be a separate work package with its own regression capstones.

## Design constraints for future changes

### Correctness ownership

- `modular_language_of_nonempty_total` and its direct thesis proof chain own
  modular correctness.  The base construction is the one-tuple specialization.
- Executable correctness must continue to use refinement and priority-sequence
  correspondence.  Do not add a second base, modular, or executable language
  proof.
- `HeuristicComposition/Generic` serves the per-tuple heuristic family.  The
  deterministic and accepting-breakpoint rules have genuinely different tail
  obligations; do not force them into a uniform `RuleTailSpec` abstraction.
- Standard-rule tuples in the canonical heuristic family still require the
  family-level profile/rank-stabilization/composition analysis.  The background
  store's behavior is not interchangeable with the direct modular buffer run.

### Construction variants

- Keep `sccSetup` and `extSetup` ranked.  The literal unranked rejecting buffer
  is refuted by the checked counterexample and must not be reintroduced
  as the canonical construction.
- New component rules should use the obligations-based admissibility interface
  rather than changing the language theorem for each rule.
- Preserve the three merge strategies behind `MergeStrategy`/`EMergeStrategy`;
  strategy-specific code belongs in their implementations and correspondence
  proofs.

### Concrete execution

- Keep the computable explicit-setup driver independent of the noncomputable
  canonical SCC wrappers and abstract heuristic proof layers.
- `materialize` must remain structurally fueled and must never return a partial
  table as a successful result.  A priori termination is optional; the success
  specification is not.
- Exact SCC preservation and rule admissibility are proof obligations for
  certified concrete constructions, even though computation does not use those
  proofs.
- Exact finite-table checks belong on small examples.  Larger fixtures should
  use language theorems and targeted transition checks rather than expensive
  whole-table kernel evaluation.

### Presentation exceptions

- Keep local lint and classical-decidability exceptions documented in
  `THESIS_MAP.md` §6.2.

## Current non-goals

- HOA parsing or a command-line file format.
- Optimizer features beyond the deterministic-SCC and accepting-breakpoint
  rules.
- Proving the thesis's sharper `O(n!²)` state bound as part of CSLib packaging.
- Namespace rebranding before discussion with CSLib maintainers.
- Reducing line count at the expense of thesis fidelity or reviewability.
