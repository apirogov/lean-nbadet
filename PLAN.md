# LeanNbadet — Clean architecture roadmap

## Objective

Produce a clean, reviewable formalization of:

- the base NBA → DPA construction;
- the modular construction, with the identity, Safra, and max-collapse merge
  strategies;
- the two tuple-level optimizations: the deterministic-SCC rule and the
  accepting-breakpoint rule (with the sound ranked rejecting-buffer setup);
- both an abstract language theorem and a computable executable path for a
  concrete NBA.

The intended outcome is not the smallest possible line count. It is the
smallest architecture that states each definition and proves each general fact
once. The current 101k-line development is a source of definitions, proofs, and
counterexamples, not an API that must be preserved.

## Baseline diagnosis

Current baseline: **101,334 library lines, 141 modules, 3,272 declarations**.
The build and quality gate are green, but the architecture still carries several
parallel versions of the same mathematics:

- base, σ, modular, and heuristic-family variants of the same profile analysis;
- plugin, family, and executable encodings of the same transition interpreter;
- repeated transport/normalize/merge plumbing inside high-level proof modules;
- very large statements that repeatedly pass the same implicit run and
  decidability arguments;
- executable mirrors introduced after abstract proofs, forcing a second bridge
  and proof layer.

The previous module splits improved reviewability but did not reduce this
duplication. The next pass must therefore be semantic, not another file split.

The sound ranked constructions remain canonical. The refuted unranked rejecting
buffer and the legacy empty-store/legacy breakpoint machines are not carried
forward.

## Target public surface

Keep the public surface small and explicit. Exact names can change during the
CSLib discussion; the semantics should not.

1. **Abstract construction**
   - a noncomputable DPA from a finite NBA, with a language-equality theorem;
   - arbitrary NBA support through `totalizeStart`, not exposed start-nonempty
     or totality hypotheses;
   - a merge-strategy parameter, with identity, Safra, and max-collapse
     instances.
2. **Modular construction**
   - a DPA parameterized by an SCC-preserving setup and an admissible per-tuple
     rule dispatch;
   - a canonical SCC setup and a canonical dispatch using the standard,
     deterministic-SCC, and accepting-breakpoint rules;
   - a language-equality theorem obtained from one shared analysis engine.
3. **Executable construction**
   - a computable DPA using a single `Finset` mirror of the same transition;
   - the same merge-strategy parameter and the same rule dispatch;
   - a language-equality theorem obtained through one abstract/executable
     correspondence, not through a second correctness proof.
4. **Concrete execution**
   - a small thesis-example NBA with kernel-checked expected transitions,
     priorities, runs, and reachable-state values;
   - `#eval` output only where kernel reduction is practical; heavyweight demos
     remain clearly marked as demos, not regression tests.

No public theorem should require consumers to supply SCC preservation,
admissibility, start nonemptiness, or totality proofs for the canonical path.
Custom setups remain available through explicit proof parameters.

## Target module architecture

Module boundaries should follow semantic ownership, not proof chronology.

```
LeanNbadet/
  Automata/Dpa.lean             -- DPA and DBA calibration
  Prelim/                       -- König, reduced split tree
  Determinize/
    Data.lean                   -- PreEntry/PreSlice, RankTuple, component views
    RankTree.lean               -- rank tree, profiles, and rank-profile facts
    Prune.lean                  -- prune invariants, order, absorption
    Merge.lean                  -- MergeSpec and merge facts
    Strategies.lean             -- identity, Safra, max-collapse + StrategyCorr
    Pipeline.lean               -- step/prune/merge/normalize
    Rule.lean                   -- per-tuple component and store rules
    Transition.lean             -- ONE transition interpreter, all views
    Regime.lean                 -- shared run/step/regime context bundles
    Analysis/                   -- ONE generic proof engine
      Profile.lean
      Stabilization.lean
      Signals.lean
      NeverRed.lean
      Completeness.lean
    Base/                       -- single-tuple specialization
    Modular/                    -- SCC setup, dispatch, modular specialization
    Exec/                       -- ONE Finset mirror and its correspondence
    NbaToDpa.lean               -- public entry points and language theorems
```

The critical design constraint is that `Transition.lean`, `Regime.lean`, and
`Analysis/` are shared by base, modular, and executable code. A new proof family
is not allowed to recreate those layers.

## Ordered work plan

The order is chosen to avoid proving things twice. Do not complete a new base
proof and then generalize it; establish the shared semantic form first and
specialize it immediately.

### Phase 0 — Freeze the baseline and write the kill list

- Record the current green build, module count, line count, and capstone
  statements.
- Inventory every current declaration by semantic owner: shared kernel, base,
  modular, heuristic, executable, or obsolete.
- Identify the exact public theorems that must survive as regression gates:
  base language equality, three merge strategies, modular language equality,
  deterministic and accepting-breakpoint instances, and concrete execution.
- Choose a clean worktree/branch for migration. Do not delete old modules from
  the main tree before their replacements prove the same statements.

**Exit:** a module-by-module migration map and a list of obsolete code. No
large edits yet.

### Phase 1 — Fix target semantics with a thin vertical slice

- Write the target public definitions and theorem statements first.
- Implement the thinnest end-to-end slice: one NBA, one merge strategy, one
  standard-rule modular setup, and one concrete executable run.
- Use existing capstones temporarily only as migration evidence, not as a new
  permanent wrapper layer.

This catches semantic/API mistakes before any large proof migration. It also
prevents polishing an API that will be discarded.

**Exit:** the intended public statements typecheck, and the slice runs on a
concrete NBA. The old capstones still guard the main tree.

### Phase 2 — Build the shared semantic kernel and context bundles

- Consolidate `PreEntry`, `PreSlice`, `RankTuple`, `Component`, `MComponent`,
  reduced successors, rank trees, and profiles.
- Move generic transport/normalize/merge plumbing out of high-level proof
  modules into `Data`, `RankTree`, `Prune`, and `Merge`.
- Introduce compact `Regime`/step/run context records so lemmas stop carrying
  the same long implicit run, offset, and hypothesis lists.

This is deliberately before the analysis engine: without stable types and
context bundles, the generic analysis would have to be rewritten again.

**Savings:** removes duplicate plumbing and shortens almost every later
statement. This is one of the highest-leverage cleanups, not cosmetic golf.

**Exit:** one canonical definition for each concept; no `m*`/`Fam`/base clone
of the same data type or transport lemma.

### Phase 3 — Implement one transition interpreter

- Parameterize one interpreter by the per-tuple component rule and store rule.
- Define standard, deterministic-SCC, and accepting-breakpoint rules once,
  including their signals and relocation/store behavior.
- Derive the abstract macro-state view, the family view, and the executable
  `FamStateE` view from this interpreter. Do not maintain independent
  `PluginCore`, `PluginFamily`, `PluginFinal`, and `FamStateE` semantics.
- Encode rule admissibility explicitly. Do not expose an unrestricted
  `acceptingBreakpointFamily` whose correctness depends on hidden `m = 1`
  hypotheses.

**Savings:** eliminates the repeated interpreter and its correspondence
bridges, and prevents every later proof from being duplicated by representation.

**Exit:** one transition definition used by abstract and executable paths;
base, modular, and executable transition lemmas agree by construction.

### Phase 4 — Build the generic analysis engine once

Prove the following for an arbitrary start state and a shared regime context:

- profile monotonicity and stabilization;
- signal correspondence and rank bounds;
- rank-`k` never-red / zero-red analysis;
- run-DAG coverage, good predecessors, unmarked bounds, and accepting-run
  transfer;
- `TailSound`/`TailComplete` and the final soundness/completeness assembly.

Do not create separate `mInit`, arbitrary-start, and heuristic-family proof
families. Where a rule changes the mathematics, isolate the obligation in a
small rule-specific interface rather than cloning the engine.

This is the hardest and largest saving. It must follow Phases 2–3; otherwise
the generic engine is built on unstable definitions.

**Savings:** eliminates the repeated base/σ/modular/heuristic analysis and most
of the 15–30k duplicate proof mass.

**Exit:** base and modular language theorems are short specializations of the
same engine, with no duplicate arbitrary-start or family engines.

### Phase 5 — Assemble the base construction

- Specialize the shared engine to the single-tuple, univ-responsibility,
  standard-rule setup.
- Assemble soundness and completeness, then the language-equality theorem.
- Supply identity, Safra, and max-collapse through one `StrategyCorr`
  interface; do not maintain three independent correctness chains.
- Keep the finite-DPA, priority, and size bounds as thin consequences of the
  same construction.

**Exit:** the base theorem and all three merge strategies are proved by
specialization, not by a second proof engine.

### Phase 6 — Add the modular construction and the two optimizations

- Add SCC-preserving setups and the canonical SCC/ext setups.
- Instantiate the shared engine for the standard rule first, then the
  deterministic-SCC rule, then accepting-breakpoint. Prove only the
  rule-specific obligations for each optimization.
- Derive the canonical dispatch and its admissibility internally. Keep custom
  dispatches available through explicit admissibility proofs.
- Keep the ranked rejecting-buffer setup; do not reintroduce the refuted
  unranked buffer or the legacy empty-store machines.

**Exit:** modular language equality for the standard construction and both
optimizations, with no second modular proof engine.

### Phase 7 — Finish the executable mirror and concrete regressions

- Complete the single `Finset` mirror and its correspondence with the abstract
  interpreter. The mirror should already have been shaped by Phase 3, so this
  phase adds bridges, not another semantics.
- Prove executable language equality through the abstract/executable
  correspondence.
- Add concrete NBA execution checks for all three merge strategies and both
  optimizations, using kernel-checked values where practical.
- Keep heavy demos outside the library and clearly distinguished from actual
  regression tests.

**Exit:** one executable path, with no independent plugin/family correctness
proof, and concrete `#eval`/`decide` regressions for the public examples.

### Phase 8 — Delete, consolidate, and prepare the CSLib discussion

- Delete superseded modules and compatibility wrappers rather than preserving
  every old public name.
- Rebuild the root aggregator and module map from the new semantic boundaries.
- Run the complete gate: build, tests, linters, style, `mk_all`, init imports,
  and `shake`.
- Verify zero sorries, zero warnings, zero custom axioms, zero `native_decide`,
  and zero `maxHeartbeats` overrides.
- Write the final theorem inventory and a concise porting note: abstract API,
  modular API, executable API, and proof-size/coverage comparison.
- Only then decide CSLib namespace/module names and PR boundaries.

## Biggest savings versus optional polish

### Do these because they change the architecture

1. Shared generic analysis engine (largest proof saving).
2. One transition interpreter shared by abstract and executable views.
3. Shared data/kernel and context bundles, which shrink every later statement.
4. One executable correspondence rather than independent executable correctness.
5. Deleting old compatibility layers after the replacements are proved.

### Leave these for later; they do not change the result

- The 33 file-scoped `Classical.propDecidable` scoping pass. It does not
  materially improve build time and is not evidence of bad proof factoring.
- `haveILetI` and `unusedArguments` suppression golf.
- Further aggregator/file splits with no semantic deduplication.
- Namespace rebranding and exact CSLib module names.
- Comment/docstring polish and line-count golf.
- Additional optimizer features outside the requested two rules.
- More demos or larger example suites beyond the core regression examples.
- Performance micro-tuning after the zero-heartbeat-override baseline.

## Guardrails

- No `sorry`, custom axioms, or `native_decide` in the clean result.
- No semantic change without a proof obligation and a regression capstone.
- No unrestricted accepting-breakpoint construction; admissibility is explicit.
- No new `m*`/`Fam`/base clone of a shared definition or analysis lemma.
- No preserving obsolete APIs just to avoid deleting them.
- Build after every `.lean` edit; run `scripts/check-quality.sh` at each phase
  boundary and before every commit.
- The old base and modular language theorems remain regression gates until the
  replacements are proved and the old modules are removed.

## Size and effort expectations

A clean result should plausibly be **25–45k lines**, with wide uncertainty
until the shared engine is complete. A 10k result would require a substantially
different level of metaprogramming and is not justified by the current proof.
The goal is intrinsic complexity, not a line-count target: if the generic
engine still requires 40k lines, that is acceptable; if it recreates the old
100k architecture, it is not.

The first two proof-heavy milestones that determine the real size are:

1. the shared semantic kernel and interpreter (Phases 2–3);
2. the generic analysis engine (Phase 4).

Do not spend time on optional polish before those are known to work.
