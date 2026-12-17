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

## Terminology migration backlog

The remaining naming work is mostly **mechanical**, not mathematical.  Reference
counts below are approximate footprints in `LeanNbadet` and `LeanNbadetExec`;
they are triage inputs, not reasons to defer cleanup.  Final target names should
be checked against the thesis and the declaration's actual role before renaming
an entire family.

Effort labels: **S** = a few files/one small commit, **M** = several files/one
focused commit, **L** = multiple mechanical commits split by module or name
family.  No item requires a new correctness engine.

| Priority | Current names | Proposed direction | Footprint / effort |
|---|---|---|---|
| 1 | `Lineage*` | `RunTracking*` | 6 references in 5 files; **S**, direct mechanical rename |
| 1 | `Engine*` | `ProfileStabilization*` for profile engines, `RunAnalysis*` for general run engines | 23 references in 13 files; **S–M**, small per-directory commits |
| 1 | `Regime*` | `RunAnalysis*` (or a more precise stabilized-run name where appropriate) | 95 references in 26 files; **M**, mechanical but cross-module |
| 1 | `mhpsiR`, `mhpsiF`, `mhpsiFOr` | `mergedRightChildSlot`, a role-specific `mergedRightChild…`, and `mergedRightChildSlotOrDefault` (confirm exact roles) | 52, 347, and 108 references respectively; **L**, large but mechanical, split by module |
| 1 | `mlpsiR`, `mlpsiF` | `mergedLeftChildSlot` and a role-specific `mergedLeftChild…` (confirm exact roles) | 24 and 120 references; **M–L**, split by module |
| 2 | `TailSound`, `TailComplete`, `TailContracts` | `SoundnessCondition`, `CompletenessCondition`, `RunTransferContracts`; apply corresponding `…Fam`/heuristic suffixes | 48, 63, and 3 references; **M**, one family per commit |
| 2 | `ProfileFrom` | `ProfileConstruction` | 116 references in 10 files; **M**, mechanical |
| 2 | `mK` | `dominantRank` | 485 references in 30 files; **L**, large but mechanical, split by module |
| 2 | `mPruneOf` | `pruneTuple` | 859 references in 24 files; **L**, largest shorthand family, split by module |
| 3 | `mState` | `runState` or `runMacroState`, selected by definition | 246 references in 13 files; **L**, mechanical |
| 3 | `mR` | `runMacroState` (avoid collision with the `mState` target) | 21 references in 2 files; **S** |
| 3 | `mGoodLeft` | `goodLeftBoundary` | 22 references in 4 files; **S–M** |
| 3 | `mSlot` | `rankSlot` | 6 references in 5 files; **S** |
| 3 | `macroStateSeqσ` | `macroStateSequence` | 32 references in 4 files; **M** |
| 3 | `PoolFrom` | `ModularCorrectness` | 4 references in 3 files; **S** |
| 3 | `EngineFrom` | `RunAnalysisConstruction` | 10 references in 6 files; **S** |
| 3 | `EventFrom` | `EventAnalysis` | 2 references in 2 files; **S** |
| 3 | `TailTransfer` | `RunTransfer` | 2 references in 2 files; **S** |

`GoodPieces` is intentionally retained because it is thesis-grounded
(`lem:goodpieces` and `def:dpanbadefs`).  Already completed module renames are
not part of this backlog.

Execution rules for this backlog:

- Work one name family or module directory at a time; use separate green commits
  for independent families so the changes remain reviewable.
- Update all references, generated aggregators, comments, `README.md`, and
  `THESIS_MAP.md`.  Do not leave opaque aliases merely to avoid a rename.
- Preserve theorem statements and behavior.  If a target name is not clearly
  more accurate, document the declaration and choose a better one rather than
  doing a cosmetic rename for its own sake.
- Run the complete quality gate after every family.  Mechanical reference count
  is not an excuse to skip a family; semantic inappropriateness is the only
  reason to stop and reconsider it.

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

- Use the ranked `sccSetup` and `extSetup`.  The literal unranked rejecting
  buffer is unsound in this model, as checked by
  `LeanNbadetTests/ZeroRedBufferRegression.lean`; do not substitute it for the
  ranked setup.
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
