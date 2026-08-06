# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"*.

## Status

**Soundness in progress — R0–R5 of the tree-model refactor done, R7–R10
remaining.** Builds clean against `leanprover/lean4:v4.31.0-rc2` on top of
[`leanprover/cslib`](https://github.com/leanprover/cslib) and `mathlib4`.

The pipeline (`step → prune → merge → normalize`), macro-state data
structures, and the profile/order theory are proven and sorry-free.
**However, the top-level `soundness` theorem is currently a `True`
placeholder.** The cross-step monotonicity lemma (`hmono`) was **false in
the original flat model** (the formalization's `normalize` sorted the
tuple, misreading `det:434–443` — the thesis keeps the tuple order and only
reranks, preserving the rank tree). This collapsed profiles to singletons
and broke the thesis's "longer profile = better" monotonicity argument.
The fix (R0–R10, in progress) switches to a tree-preserving `normalize'`.

**1 sorry remains** in `Examples.lean` (`thesisPruned_eq_expected`, blocked
by `Set = α → Prop` computability).

See **[`PLAN.md`](./PLAN.md)** for the single source of truth: the
diagnosis, phased roadmap (R0–R10), inventory of what stays vs. what's
obsolete, design decisions, Lean lessons, and open risks.

## Build

```bash
cd lean-nbadet
lake build                                        # full library
lake build LeanNbadet.Determinize.Correctness.Soundness  # soundness module
```

First build fetches `cslib` (pinned git dep) and reuses the mathlib cache.
The dependency footprint is large (mathlib); subsequent builds are fast.
Workflow rules in [`AGENTS.md`](./AGENTS.md) (mandatory build-after-every-edit).

## Layout

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dep (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root
├── AGENTS.md              # build workflow rules for AI assistants
├── PLAN.md                # single source of truth: diagnosis, roadmap, inventory
├── README.md              # this file (thin entry point)
└── LeanNbadet/
    ├── Basic.lean
    ├── Automata/Dpa.lean              # transition-based DPA + DBA→DPA bridge
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees, shape invariants
    │   └── Konig.lean                 # König's lemma (proved, reusable)
    └── Determinize/
        ├── MacroState.lean            # Component + MacroState (opt:160-168, det:194-211)
        ├── Pipeline.lean              # step/prune/merge/normalize, normalize', msComponentTransition'
        ├── Examples.lean             # thesis running example (1 sorry: Set computability)
        └── Correctness/
            └── Soundness.lean          # lem:nba_to_dpa (det:1423-1537) — R0–R5 done, R7–R10 remaining
```
