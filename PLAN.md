# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's
PhD thesis *"Determinization and Ambiguity of Classical and Probabilistic
Büchi Automata"* (RWTH Aachen, 2020).  This file is the current status +
road map; the dated audit, extraction and hygiene logs that used to live here
are preserved in git history.  Workflow rules are in `AGENTS.md`.

---

## Current state

`lake build` (root target) is green: **954 jobs, 0 errors, 0 sorries,
0 warnings, 0 `maxHeartbeats`**.  Every theorem — deliverable, example and
demo — is checked by the kernel with only the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); the project has **zero
`native_decide`**.  The pre-commit hook blocks any `sorry` (baseline 0).
All files are under the 2000-line cap (largest: `Soundness/KNeverRed` 1724,
`Exec` 1795).

**The thesis statement is proven, for all merge strategies.**  Soundness
`nba_to_dpaσ` holds for an arbitrary `MergeStrategy`; completeness
`determinizeG_complete` for any compatible `StrategyCorr` pair; the concrete
identity (Muller–Schupp), Safra and max-collapse strategies all have
executable DPAs with language-equality theorems.  `exists_finite_dpa_all`
gives the unconditional finite-state form for every NBA (non-total via
`totalize`, empty start via the one-state empty DPA).  Explicit bounds
(WP-SIZE) are proven: priorities `≤ 4|Q|+3`, and a size-bounded DPA on
`(|Q|²+1)^{|Q|}` states — same `2^{O(n log n)}` class as the thesis's
optimal `O(n!²)`, weaker in the polynomial factor and documented as such
(citing `thm:det_correctness`).

---

## Deliverables (theorem inventory)

| Result | Where |
|---|---|
| σ-general soundness `nba_to_dpaσ` (arbitrary `MergeStrategy`) | `Correctness/Soundness/Main.lean` |
| completeness `determinizeE_complete` (`lem:dpa_to_nba`), iff `determinizeE_accepts_iff` | `Correctness/Completeness/Main.lean` |
| generic soundness/language/completeness `determinizeG_*` (any `StrategyCorr`) | `Correctness/Packaging.lean`, `Completeness/Main.lean` |
| identity / Safra / max-collapse `StrategyCorr` + accepts + language + complete | `Packaging.lean`, `Completeness/Main.lean` |
| executable DPA `determinizeE`, generic `determinizeG` + spec | `Exec.lean` |
| finite output DPA `determinizeEFin` + `exists_finite_dpa` | `Packaging.lean`, `Completeness/Main.lean` |
| non-total / empty-start / unconditional `exists_finite_dpa_all` | `Completeness/Main.lean` |
| priority range `≤ 4|Q|+3` (`determinizeE_prioSeq_le`) | `Completeness/Main.lean`, `ComponentOf.lean` |
| size-bounded DPA `determinizeVFin`, `exists_finite_dpa_card` (`(|Q|²+1)^{|Q|}`) | `StateCount.lean`, `Completeness/Main.lean` |
| σ-general chain E0–E3 | `Completeness/{E0,E1,E2σ,E3σ}.lean` |
| calibration: DBA ⊂ DPA (`dba_to_dpa_language`) | `Automata/Dpa.lean` |
| thesis `fig:concreteex`: successors, full determinization tables/runs, language instantiations | `Examples.lean` (`ex_successor_*`, `e2e_*`, `e2e_language_*`) |
| thesis trace bridges `thesisPruned_eq_expected`, `thesisNormalized_eq_expected` | `Examples.lean` |

---

## Open items

**None active.  The following are declined (recorded, no action planned).**

1. **WP-CERT — differential testing.**  An external reference implementation
   (e.g. a C++ transcription of det:389–429/1139–1155/434–443) as a second
   oracle is out of scope.  Validation is the machine-checked thesis trace
   and the end-to-end DPA tables in `Examples.lean`.

2. **Deduplication refactors (nine, all dedup-only — no statement is
   affected):**
   - Safra `lt_k_single`/`eq_k_right` helpers shared with `safraSpec`;
   - priority-bound lemmas via the equality lemmas, and `transition_bridge`
     as the identity case of `transition_bridge_gen`;
   - `chain_split_of_bounded_candidate` derived from `chain_split_head_le`;
   - one RC-survivor-count composition helper (≈7 sites);
   - `merged_normalize_rank_le_of_group_le` (dual of the `_ge` form);
   - `macroTransition_rank_eq_normalize_getElem` (5–6 sites);
   - `nextComp_rank_kSlot_eq_k` extraction;
   - maxCollapse third `hsucc` block;
   - König `extendable_exists`/`extendable_step` shared skeleton.
   Rationale: pure refactoring with cross-module reach; statement stability
   is worth more than the line savings.

**Accepted exceptions (no action):**

- A few declarations above the 120-line review band were reviewed and
  accepted as coherent units (full list in git history);
  `maxHeartbeats` is not used as a fix anywhere.
- `Examples.lean`'s abstract `prune` is `noncomputable`; its trace equality
  is nonetheless machine-checked through `prune_bridge` +
  `pruneE_thesis` (`thesisPruned_eq_expected`).

---

## Module layout

```
lean-nbadet/
├── lakefile.toml          # project + pinned cslib git dep
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root (imports the aggregators)
├── AGENTS.md              # build workflow rules (build after every edit)
├── PLAN.md                # THIS FILE (status + open items)
├── README.md              # entry point
└── LeanNbadet/
    ├── Automata/Dpa.lean              # DPA (min-even) + DBA→DPA calibration
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees (documented oracle)
    │   └── Konig.lean                 # König's lemma
    └── Determinize/
        ├── MacroState.lean            # Component + derived notions
        ├── Pipeline.lean              # PreSlice / step / prune / reducedSucc
        ├── MergeTheory.lean           # MergeSpec / mergeSlice / strategies
        ├── Normalize.lean             # aggregator → Normalize/{Defs,Ranks,TreeInvariants}
        ├── PruneFacts.lean            # aggregator → Prune/{Invariants,Preservation,Survivors,Order,Absorption}
        ├── ComponentOf.lean           # component view, transSliceM, priority bound
        ├── StateCount.lean            # valid-slice counting ((|Q|²+1)^{|Q|})
        ├── Exec.lean                  # Finset mirror, bridges, strategies, determinizeE/G
        ├── Examples.lean              # thesis trace + fig:concreteex/e2e machine checks
        └── Correctness/
            ├── ProfileTheory.lean     # aggregator → Profile/{Kcut,Order,Monotone,Measure,Boundaries,Level}
            ├── RankTree.lean          # rank-tree parent/chain/profile theory
            ├── Hpsi.lean              # macroTransition + ψ family
            ├── StepCtx.lean           # aggregator → StepCtx/{Seam,BoundaryFacts,RightChild,LeftChild}
            ├── Soundness.lean         # aggregator → Soundness/{Basic,ProfileMono,RoomBound,KNeverRedPieces,KNeverRed,Main}
            ├── Packaging.lean         # run correspondence + language theorems
            └── Completeness.lean      # aggregator → Completeness/{E0,E1,E2,E2Transition,E3,E2σ,E3σ,Main}
```

Aggregators re-export their submodules (a `## Contents` header, no
declarations of their own); the root imports the aggregators, so every
submodule is covered by the root build.

Build: `lake build` (root).  The pre-commit hook runs the full build and
blocks on errors or any `sorry`.
