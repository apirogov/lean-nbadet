# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

## Status (Oct 1 2026)

Builds clean against `leanprover/lean4:v4.31.0-rc2` on top of
[`leanprover/cslib`](https://github.com/leanprover/cslib) and `mathlib4`:
**0 errors, 0 sorries, no project-specific axioms** (the pre-commit hook
guards the sorry count at 0).  The main theorems depend only on the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the
one exception is the demo theorem `ex_reach_card` in `Exec.lean`, which
uses `native_decide` (the compiler-trusted `Lean.ofReduceBool`) because
the kernel `decide` is stuck on `Finset` (Quot) computation.

**Proven:**

- The pipeline (`step → prune → merge → normalize`), the macro-state data
  structures, the reduced split-tree/rank-tree theory, and the profile
  (k-cut) order theory — all sorry-free.
- **`nba_to_dpaσ`** (`Correctness/Soundness.lean`, det:1423–1537): if the
  NBA accepts `w`, the smallest priority occurring infinitely often along
  the macro-state run is even.  Stated over an ARBITRARY
  `σs : MergeStrategy Q`; the dominating rank `k` is extracted internally
  (`exists_domRank_kσ`) and the room bounds are derived via the regime
  kill (thesis step 3) — no free parameters.
- **`determinizeE_complete`** (`Correctness/Completeness.lean`,
  `lem:dpa_to_nba`, det:1916): if the determinized DPA accepts `w`, then
  the NBA accepts `w`.  Route: E0 witness extraction
  (`exists_rank_witness`) → `regime_of_witness` (the `green_lt_poolSize` +
  `arity_succ_gt_of` bridge) → the run-DAG (`E1`) → `goodpieces` (`E2`:
  `left_no_entry`/`right_no_entry`, `unmarked_length_bound`,
  `good_reach`) → the checkpoint DAG + König finale (`E3`,
  `exists_accepting_run`).
- **`determinizeE_accepts_iff`** (`Correctness/Completeness.lean`): the
  automaton-level correctness of the executable construction
  `determinizeE : NBA → DPA` —
  `L(determinizeE nba) = L(nba)` (with `determinizeE_accepts` from
  `Correctness/Packaging.lean` for the (⟸) half).
- The executable refinement (`Exec.lean`): a `Finset`-based mirror of the
  whole pipeline, proven to compute the abstract construction
  (`transition_bridge`), with a machine-checked run of the thesis's
  running example (`ex_step`, `ex_prune`, `ex_transition`, `ex_run`) and
  `determinizeE` packaged at the automaton level.
- Merge strategies: identity (Muller–Schupp), maximal collapse, and the
  Safra emulation (`safraStrategy`) all instantiate the `MergeStrategy`
  interface and plug into the σ-general soundness suite by type.  The
  identity and Safra strategies have computable mirrors with proven
  `StrategyCorr` (`strategyCorr_identity`, `strategyCorr_safra`), hence
  language-level theorems (`determinizeE_accepts`, `determinizeSafra_accepts`);
  max-collapse is computable (`maxCollapseEMergeStrategy`) but its
  `StrategyCorr` is still open.

**Known gaps (optional, not needed for the theorem):**

- **Hygiene (WP-R):** the 1515-line `k_never_redσ` proof still contains two
  un-extracted internal blocks (7)/(8); pure refactoring, no statement
  changes.
- **Exec mirror generality:** the executable mirror is generic over merge
  strategies (`EMergeSpec`/`EMergeStrategy`, `determinizeG`,
  `determinizeG_spec`), and the language theorem `determinizeG_accepts`
  holds for any pair satisfying `StrategyCorr` (identity and Safra
  discharged: `strategyCorr_identity`, `strategyCorr_safra`).  The one
  remaining concrete instance is max-collapse: it needs `StrategyCorr
  maxCollapseEMergeStrategy (maxCollapseStrategy Q)` — the executable greedy
  vs the abstract `maxCollapseSpec` (coarsest-partition uniqueness).
- **`Examples.lean` abstract bridge:** `prune` is `noncomputable`
  (`Set.Nonempty` needs classical choice), so `thesisPruned =
  expectedPruned` is not a `decide` theorem — the computable `Exec.lean`
  mirror is the machine-checked oracle instead (the abstract equality is
  verified by the hand-trace in the module).
- **Differential testing** against an external reference implementation is
  optional; the thesis example remains the primary check.

See **[`PLAN.md`](./PLAN.md)** for the compact living status, the
remaining work packages (WP-R proof extraction, the max-collapse/Safra
`StrategyCorr` instances, optional differential testing) and the hygiene
backlog.

## Build

```bash
cd lean-nbadet
lake build                         # full library (root imports every module)
lake build LeanNbadet.Determinize.Correctness.Completeness  # completeness half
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
        ├── Pipeline.lean              # step/prune + PreSlice/PreEntry, reducedSucc
        ├── MergeTheory.lean           # MergeSpec/mergedEntry/mergeSlice + strategies
        ├── Normalize.lean             # tree-preserving normalize + dense-rank theory
        ├── PruneFacts.lean            # prune survival/absorption/order, seam floors
        ├── ComponentOf.lean           # preSliceToComponent/transSliceM/priorities
        ├── Exec.lean                  # Finset mirror + bridges + determinizeE/G
        ├── Examples.lean              # thesis running example (abstract world)
        └── Correctness/
            ├── ProfileTheory.lean     # k-cut, profileLT/LEk/Eqk order theory
            ├── RankTree.lean          # rank-tree parent/chain/profile theory
            ├── Hpsi.lean              # macroTransition + the ψ parent-map
            ├── StepCtx.lean           # the SlotMap bundle + B/C seam blocks
            ├── Soundness.lean         # nba_to_dpaσ (det:1423-1537) — COMPLETE
            ├── Packaging.lean         # run correspondence + determinizeE/G_accepts
            └── Completeness.lean      # dpa_to_nba (det:1536-1953) + the iff
```
