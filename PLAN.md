# LeanNbadet — roadmap

This file records **remaining work and constraints on future changes**.  Current
functionality is documented in `README.md`; the current proof and module
architecture is in `THESIS_MAP.md`.  Completed implementation plans and
contributor workflow rules do not belong here.

## Baseline

As of December 16, 2026, the full `scripts/check-quality.sh` gate is green.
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
  is refuted by `LeanNbadetExec/ZeroRedBuffer.lean` and must not be reintroduced
  as the canonical construction.
- New component rules should use the obligations-based admissibility interface
  rather than changing the language theorem for each rule.
- Preserve the three merge strategies behind `MergeStrategy`/`EMergeStrategy`;
  strategy-specific code belongs in their implementations and correspondence
  proofs.

### Concrete execution

- Keep the computable explicit-setup driver independent of the noncomputable
  canonical SCC wrappers.
- `materialize` must remain structurally fueled and must never return a partial
  table as a successful result.  A priori termination is optional; the success
  specification is not.
- Exact SCC preservation and rule admissibility are proof obligations for
  certified concrete constructions, even though computation does not use those
  proofs.
- Exact finite-table checks belong on small examples.  Larger fixtures should
  use language theorems and targeted transition checks rather than expensive
  whole-table kernel evaluation.

## Optional reviewability work

- Split large modules when it improves review without disturbing the proof
  architecture.  The largest files currently include `Modular/TailEngine.lean`
  (about 3,000 lines), `Modular/ProfileMonoReloc.lean` (about 2,700),
  `Generic/Composition/Core.lean` (about 2,300), and `Modular/Transition.lean`
  (about 2,000).
- Clarify the ownership of `Modular/Correctness.lean`, which currently combines
  priority facts, pool bounds, tail contracts, and the single-tuple bridge.
- Consider a more descriptive name for
  `LeanNbadetExec/HeuristicSoundness`: it owns executable rule-kind data and
  correspondence, while abstract heuristic soundness lives in
  `HeuristicComposition/Generic`.
- Keep local lint and classical-decidability exceptions documented in
  `THESIS_MAP.md` §6.3.

## Current non-goals

- HOA parsing or a command-line file format.
- Optimizer features beyond the deterministic-SCC and accepting-breakpoint
  rules.
- Proving the thesis's sharper `O(n!²)` state bound as part of CSLib packaging.
- Namespace rebranding before discussion with CSLib maintainers.
- Reducing line count at the expense of thesis fidelity or reviewability.
