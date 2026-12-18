# LeanNbadet — roadmap

This file records **remaining work and constraints on future changes**.  Current
functionality is documented in `README.md`; the current proof and module
architecture is in `THESIS_MAP.md`.  Completed implementation plans and
contributor workflow rules do not belong here.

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
- **Exploration bounds.**  For any DPA with `[Fintype S]`, prove that
  `materialize` succeeds with `O(Fintype.card S)` fuel: exploration processes
  each state at most once.  The remaining work is to provide a finite/bounded
  view of `FamStateE` or a base-specific bounded view using
  `determinizeE_run_length_le` and `card_validState_le`; the existing
  `exists_finite_dpa_card` bound does not directly apply to the family-state
  representation used by `ConstructionParams.build`.

Each item should be a separate work package with its own regression theorems.

## Design constraints for future changes

### Correctness ownership

- `modular_language_of_nonempty_total` and its direct thesis proof chain own
  modular correctness.  The base construction is the one-tuple specialization.
- Executable correctness must continue to use refinement and priority-sequence
  correspondence.  Do not add a second base, modular, or executable language
  proof.
- `HeuristicComposition/Generic` serves the per-tuple heuristic family.  The
  deterministic and accepting-breakpoint rules have different correctness
  obligations; do not force them into a single proof interface.
- Standard-rule tuples in the canonical heuristic family still require the
  family-level profile/rank-stabilization/composition analysis.  The background
  store's behavior is not interchangeable with the direct modular buffer run.

### Construction variants

- Use the ranked `sccSetup` and `extSetup` as the canonical SCC setups.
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

## Current non-goals

- HOA parsing or a command-line file format.
- Optimizer features beyond the deterministic-SCC and accepting-breakpoint
  rules.
- Proving the thesis's sharper `O(n!²)` state bound as part of CSLib packaging.
- Namespace rebranding before discussion with CSLib maintainers.
- Reducing line count at the expense of thesis fidelity or reviewability.
