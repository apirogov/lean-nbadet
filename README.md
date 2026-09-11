# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

## Status (Sep 11 2026)

Builds clean against `leanprover/lean4:v4.31.0-rc2` on top of
[`leanprover/cslib`](https://github.com/leanprover/cslib) and `mathlib4`:
**0 errors, 0 sorries, no axioms** (also no `native_decide`/unsafe/axiom
shortcuts anywhere; the pre-commit hook guards the sorry count at 0).

**Proven:**

- The pipeline (`step → prune → merge → normalize`), macro-state data
  structures, the reduced split-tree/rank-tree theory, and the profile
  (k-cut) order theory — all sorry-free.
- **`soundness`** (`Correctness/Soundness.lean`): if the NBA accepts `w`,
  then the smallest priority occurring infinitely often along the
  macro-state run is even (`lem:nba_to_dpa`, det:1423–1537). The full
  four-step argument is formalized: profile k-cut monotonicity (`hmono`),
  k-cut stabilization, kcutLast ≥ k, and k-never-red (the `h_kill_red`
  apparatus), ending with the priority bridge. The theorem takes the
  dominating rank `k` with five hypotheses; `hk_const` (`domRank`
  stabilizes to `k`) and `hk_pos` (`1 ≤ k`) currently model the thesis's
  det:1441 choice of `k` as the stabilized dominating rank (1-based
  convention) — see PLAN.md for the discharge plan.
- `Examples.lean`: four `decide`-proven example theorems against the
  hand-computed prune of the thesis's running example.

**Known gaps (not formalized):**

- **Completeness** (`lem:dpa_to_nba`, det:1916): the reverse direction
  (DPA accepts ⟹ NBA accepts) via run-DAG + König — not started.
- **Automaton-level packaging**: no `determinize : NBA → DPA` constructor
  appears yet at the automaton level; `soundness` is about the
  macro-state *run's* priority sequence of a word, not about a DPA object.
- **Merge degrees of freedom**: the thesis's general `merge`
  (det:1092–1255) may collapse groups of adjacent non-empty sets in
  several legitimate ways; we fix the identity merge (the basic
  Muller–Schupp construction). The optimization chapter's merge variants
  are out of scope for now.
- **Hypotheses discharge** for `soundness`'s free parameters (produce the
  stabilized dominating rank `k` from the run and derive the five
  properties — the thesis's step-0).

See **[`PLAN.md`](./PLAN.md)** for the status log and the next-step
roadmap (WP-C packaging, WP-D hypotheses discharge, WP-E completeness,
WP-B general merge).

## Build

```bash
cd lean-nbadet
lake build                                        # full library
lake build LeanNbadet.Determinize.Correctness.Soundness  # soundness module
```

First build fetches `cslib` (pinned git dep) and reuses the mathlib cache.
Workflow rules in [`AGENTS.md`](./AGENTS.md) (mandatory build-after-every-edit).

## Layout

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dep (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root
├── AGENTS.md              # build workflow rules for AI assistants
├── PLAN.md                # status log + roadmap
├── README.md              # this file (thin entry point)
└── LeanNbadet/
    ├── Basic.lean
    ├── Automata/Dpa.lean              # transition-based DPA + DBA→DPA bridge
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees, shape invariants
    │   └── Konig.lean                 # König's lemma (proved, reusable)
    └── Determinize/
        ├── MacroState.lean            # Component + MacroState (opt:160-168, det:194-211)
        ├── Pipeline.lean              # step/prune/merge/normalize + prune/normalize facts
        ├── Examples.lean             # thesis running example (4 decide-proved theorems)
        └── Correctness/
            ├── ProfileTheory.lean     # k-cut, profileLT/LEk/Eqk order theory
            ├── RankTree.lean          # rank-tree parent/chain/profile theory
            ├── Hpsi.lean              # macroTransition + the ψ parent-map
            └── Soundness.lean          # lem:nba_to_dpa (det:1423-1537) — COMPLETE
```
