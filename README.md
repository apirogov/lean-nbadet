# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi Automata"*.

## Status

**In progress — soundness BLOCKED on a model refactor.** Builds clean against
`leanprover/lean4:v4.31.0-rc2` on top of [`leanprover/cslib`](https://github.com/leanprover/cslib)
and `mathlib4`.

The pipeline (`step → prune → merge → normalize`), macro-state data structures,
and the profile/order theory (`profile_monotone`, `profileLEk_of_profileLT`,
`rp_idx`, `profile_stabilizes`, `soundness_conclusion`) are proven and sorry-free.
**However, the top-level `soundness` theorem is currently a `True` placeholder.**
The cross-step monotonicity lemma (`hmono`) is **false in the current (flat)
model**: the formalization's `normalize` sorts the tuple, which misreads
`det:434–443` (the thesis keeps the tuple order and only reranks, preserving the
rank tree). This collapses profiles to singletons and breaks the thesis's
"longer profile = better" monotonicity argument.

See [`REFACTOR_PLAN.md`](./REFACTOR_PLAN.md) for the phased roadmap (R0–R10) to
switch to a tree-preserving `normalize'`, and [`HONEST_PLAN.md`](./HONEST_PLAN.md)
for the full diagnosis.

**1 sorry remains** in `Examples.lean` (`thesisPruned_eq_expected`, blocked by
`Set = α → Prop` computability).

See **[`MASTER_PLAN.md`](./MASTER_PLAN.md)** for the full roadmap, scope,
module layout, design decisions, and the Lean-for-Haskellers reading guide.

## Build

```bash
cd lean-nbadet
lake build                                        # full library
lake build LeanNbadet.Determinize.Correctness.Soundness  # soundness module
```

First build fetches `cslib` (pinned git dep) and reuses the mathlib cache.
The dependency footprint is large (mathlib); subsequent builds are fast.

## Layout

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dependency (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root (re-exports modules)
├── AGENTS.md              # build workflow rules for AI assistants
├── MASTER_PLAN.md         # full roadmap, phased plan, design decisions
├── DECISIONS.md           # design rationale, Lean lessons, session logs
└── LeanNbadet/
    ├── Basic.lean         # placeholder
    ├── Automata/
    │   └── Dpa.lean       # transition-based DPA definition + DBA→DPA bridge
    ├── Prelim/
    │   ├── ReducedSplitTree.lean  # reduced split-trees, shape invariants
    │   └── Konig.lean              # König's lemma (proved, reusable)
    └── Determinize/
        ├── MacroState.lean         # Component + MacroState (opt:160-168, det:194-211)
        ├── Pipeline.lean            # step/prune/merge/normalize, msComponentTransition
        ├── Examples.lean           # thesis running example, expected-result theorems
        └── Correctness/
            └── Soundness.lean      # lem:nba_to_dpa (det:1423-1537) — BLOCKED on normalize refactor (see REFACTOR_PLAN.md)
```

