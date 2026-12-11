# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).  This file is the current status + road map.
Workflow rules are in `AGENTS.md`; the deviation register in `DEVIATIONS.md`;
architectural findings in `AUDIT.md`.

---

## Current state

The root target builds all **141 library modules** and is green:
**0 errors, 0 warnings, 0 sorries** (toolchain `v4.35.0-rc3`).  Every theorem
is kernel-checked with only the three standard axioms; the project has **zero
`native_decide`**.  The pinned gate `scripts/check-quality.sh` enforces
`runLinter` cleanliness, CSLib text style, root-import completeness
(`mk_all --check`), transitive `Cslib.Init` imports, and minimized imports
(`lake shake`); `scripts/install-hooks.sh` installs the tracked pre-commit hook,
which runs the gate for `.lean` changes.

The formalization covers:

- the base thesis statement for all merge strategies: soundness `nba_to_dpaσ`,
  completeness `determinizeG_complete`, the identity (Muller–Schupp), Safra and
  max-collapse strategies with executable DPAs and language-equality theorems,
  `exists_finite_dpa_all`, priority bound `≤ 4|Q|+3`, and size bound
  `(|Q|²+1)^{|Q|}`;
- the modular (optimizing) general-`m` language theorem
  `modular_language_of_nonempty_total` (nonempty start, total transition) and
  its SCC instance `modular_language_scc`, plus the `m = 1` regression gate
  `mDPA_single_language`;
- the setup-generic heuristic family theorem
  `heuristicDPAFam_language_of_admissible` and its canonical/executable
  corollaries, with `nbaToDpa` / `nbaToDpa_language` as the consumer entry
  point;
- the ranked-rejecting-buffer construction (`extSetup`) as the sound
  heuristic; the literal unranked rejecting buffer is refuted by
  `ZeroRedBuffer.lean`.

The canonical `sccSetup`/`modular_language_scc` is a sound ranked construction,
**not** the thesis-literal unranked heuristic (see `DEVIATIONS.md`).

---

## Deliverables (theorem inventory)

| Result | Where |
|---|---|
| σ-general soundness `nba_to_dpaσ` (arbitrary `MergeStrategy`) | `Correctness/Soundness/Main.lean` |
| completeness `determinizeE_complete` (`lem:dpa_to_nba`), iff `determinizeE_accepts_iff` | `Correctness/Completeness/Main.lean` |
| generic soundness/language/completeness `determinizeG_*` (any `StrategyCorr`) | `Correctness/Packaging.lean`, `Completeness/Main.lean` |
| identity / Safra / max-collapse `StrategyCorr` + accepts + language + complete | `Packaging.lean`, `Completeness/Main.lean` |
| executable DPA `determinizeE`, generic `determinizeG` + spec | `Exec.lean` |
| finite output DPA `determinizeVFin` + `exists_finite_dpa` | `Completeness/Main.lean` |
| non-total / empty-start / unconditional `exists_finite_dpa_all` | `Completeness/Main.lean` |
| priority range `≤ 4|Q|+3` (`determinizeE_prioSeq_le`) | `Completeness/Main.lean`, `ComponentOf.lean` |
| size-bounded DPA `determinizeVFin`, `exists_finite_dpa_card` (`(|Q|²+1)^{|Q|}`) | `StateCount.lean`, `Completeness/Main.lean` |
| σ-general chain E0–E3 | `Completeness/{E0,E1,E2σ,E3σ}.lean` |
| modular general-`m` language theorem `modular_language_of_nonempty_total` | `Modular/PoolFrom.lean` |
| modular SCC-partition instance `modular_language_scc` | `Modular/PoolFrom.lean` |
| modular eventual pool bound from the run profile | `Modular/PoolFrom.lean` |
| modular single-tuple regression gate `mDPA_single_language` | `Modular/Correctness.lean` |
| setup-generic heuristic language theorem `heuristicDPAFam_language_of_admissible` | `Modular/AdmissibleLanguage.lean` |
| canonical per-SCC heuristic language theorem `heuristicDPAFam_language` | `Modular/AdmissibleLanguage.lean` |
| empty-start-safe heuristic language theorem `heuristicDPAFam_language_total_any` | `Modular/AdmissibleLanguage.lean` |
| executable generic heuristic capstones `executableHeuristic_language_generic(_total_any)` | `Modular/HeuristicComposition/Executable.lean` |
| consumer-facing canonical entry point `nbaToDpa`, `nbaToDpa_language`, `_identity`, `_safra`, `_maxCollapse` | `Modular/NbaToDpa.lean` |
| CSLib language-level form `nbaToDpa_language_eq` and optimization toggles `nbaToDpaWithOptions` | `Modular/NbaToDpa.lean` |
| thesis running example through the modular DPA for identity/Safra/max-collapse (`thesisExample_language_*`, `thesisExample_language_eq_base_*`) | `LeanNbadetTests/Sanity.lean` |
| alternate setup sanity `gate_language_single_eq_scc` | `LeanNbadetTests/Sanity.lean` |
| same-language / different-SCC sanity `allWords_modular_language_eq`, `empty_modular_language_eq` | `LeanNbadetTests/Sanity.lean` |
| calibration: DBA ⊂ DPA (`dba_to_dpa_language`) | `Automata/Dpa.lean` |
| thesis `fig:concreteex`: successors, full determinization tables/runs, language instantiations | `Examples.lean` (`ex_successor_*`, `e2e_*`, `e2e_language_*`) |
| thesis trace bridges `thesisPruned_eq_expected`, `thesisNormalized_eq_expected` | `Examples.lean` |

---

## Open items

The immediate goal is a tree that is clean enough for a serious CSLib
discussion.  Finish mechanical, obviously beneficial work first; keep semantic
choices and upstream integration as explicit discussion questions.  Completed
items are removed rather than retained as checklist history; `AUDIT.md` keeps
the supporting evidence.

### 1. Architecture cleanup — evidence in `AUDIT.md`

- **P3 — classical-choice scoping.**  All `maxHeartbeats` overrides are gone.
  33 file-scoped `attribute [local instance] Classical.propDecidable`
  declarations (115 uses including those) remain; where possible, scope them
  to the individual declarations that need them.  See `AUDIT.md` §7.

### 2. Questions for the CSLib discussion

These should not be settled unilaterally during mechanical cleanup:

- **Scope and API/branding (U9).**  Namespace/module move `LeanNbadet.*` →
  `Cslib.*`, public-surface decisions, reviewable PR boundaries, and porting
  notes.  The stricter CSLib shake invocation (`--add-public` without
  `--keep-public`) proposes flattening aggregators into direct imports; that is
  not adopted because the aggregators are the intended public surface.
- **Breakpoint construction typing (P0).**  `acceptingBreakpointFamily` /
  `breakpointWithStandardFamily` carry `m = 1` / univ-responsibility /
  all-accepting requirements only in theorem hypotheses, not their types.
  Decide whether to enforce these restrictions in the types or generalize the
  construction.  See `AUDIT.md` §3.5 and remediation P0-4.
- **Thesis mapping.**  The canonical ranked `sccSetup` / `extSetup`
  constructions are sound replacements for the refuted unranked buffer; agree
  on how prominently to expose them versus the base construction.

### Optimization coverage — not formalized

Formalized in the modular construction: `relocate` with background store and
wall `W₀`; ranked rejecting buffer; deterministic-SCC no-split rule;
accepting-breakpoint rule with stepped release; arbitrary SCC-preserving tuple
partitions and per-tuple rule dispatch; compatible merge strategies (identity,
Safra, max-collapse); consumer toggles `HeuristicOptions`.

**Not formalized** (optional optimizer features from `optimizations.tex`):
language-inclusion pruning, smart successor selection, powerset/topological
reduction, Mealy minimization, and edge redirection.  These are separate
optimizer passes, not correctness obligations of the modular construction.

**Extension candidates that fit the current rule framework:**

- **smart successor selection** — a new `ComponentRule.step` variant, once a
  soundness/rank-transfer theorem is added to the admissible-rule catalogue;
- **edge redirection** — a new `relocate`/`step` rule variant, with the same
  requirement.

The other three are preprocessing, state-space reduction, or postprocessing
passes and do not fit as per-tuple `ComponentRule`s.

---

## Module layout

```
lean-nbadet/
├── lakefile.toml          # project + pinned cslib git dep
├── lean-toolchain         # leanprover/lean4:v4.35.0-rc3
├── LeanNbadet.lean        # library root (imports the aggregators)
├── AGENTS.md              # build workflow rules (build after every edit)
├── AUDIT.md               # architecture + thesis-conformance audit
├── PLAN.md                # THIS FILE (status + open items)
├── README.md              # entry point
├── scripts/
│   ├── check-quality.sh             # pinned build + CSLib gate
│   └── check-init-imports.py        # transitive `Cslib.Init` check
├── LeanNbadetTests/                 # demos + regression/sanity checks
├── wip/legacy-heuristic/            # archived concrete proof chain (not built)
└── LeanNbadet/
    ├── Automata/Dpa.lean              # DPA (min-even) + DBA→DPA calibration
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # raw reduced split-tree + left-path hinge
    │   └── Konig.lean                 # König's lemma
    └── Determinize/
        ├── Component.lean             # ranked slices (shared basic type)
        ├── RankTuple.lean             # shared tuple + leftUnion/reducedSucc core
        ├── Modular/                   # optimizing construction (opt:145–252)
        │   ├── State.lean             # macro-states, relocate, step
        │   ├── Transition.lean        # prune/merge/rerank/signals/bridge
        │   ├── Admissibility.lean     # admissible dispatch + shared tracking API
        │   ├── AdmissibleLanguage.lean # abstract + canonical language theorems
        │   ├── HeuristicSoundness.lean # aggregator for Core + Correspondence
        │   ├── HeuristicSoundness/
        │   │   ├── Core.lean          # rule kinds, FamStateE, mirror definitions
        │   │   └── Correspondence.lean # executable strategy/run correspondence
        │   ├── BreakpointCorrectness.lean # aggregator for the breakpoint proof
        │   ├── BreakpointCorrectness/
        │   │   ├── Infrastructure.lean # relocation/tracking invariants
        │   │   ├── Soundness.lean     # reachability + breakpoint soundness
        │   │   └── Assembly.lean      # merge/priority/DPA language theorem
        │   ├── HeuristicComposition/
        │   │   ├── HeuristicFamilyDefs.lean # canonical extSetup/heuristicFamily
        │   │   ├── AdmissibleConcrete.lean  # canonical admissibility instance
        │   │   ├── AdmissibleDet.lean       # generic deterministic rank chain
        │   │   ├── Executable.lean          # executable language capstones
        │   │   └── Generic/                 # setup-generic proof chain
        │   │       ├── BreakpointTransfer.lean # aggregator
        │   │       ├── BreakpointTransfer/{Core,Regime}.lean
        │   │       ├── Composition.lean     # aggregator
        │   │       ├── Composition/{Core,GoodPieces,Completeness}.lean
        │   │       ├── DetTransfer.lean     # aggregator
        │   │       ├── DetTransfer/{Core,Transfer}.lean
        │   │       ├── Engine.lean          # aggregator
        │   │       ├── Engine/{Core,Sigma,Soundness}.lean
        │   │       ├── ProfileMono.lean     # aggregator
        │   │       ├── ProfileMono/{Core,Mhpsi,Regime}.lean
        │   │       ├── RankStabilization.lean # aggregator
        │   │       ├── RankStabilization/{Core,Stabilization,Step34}.lean
        │   │       ├── Soundness.lean       # aggregator
        │   │       └── Soundness/{Core,Analysis}.lean
        │   └── Dpa.lean               # modular DPA packaging (M4)
        ├── Pipeline.lean              # PreSlice / step / prune / reducedSucc
        ├── MergeTheory.lean           # MergeSpec / mergeSlice / strategies
        ├── Normalize.lean             # aggregator → Normalize/{Defs,Ranks,TreeInvariants}
        ├── PruneFacts.lean            # aggregator → Prune/{Invariants,Preservation,Survivors,Order,Absorption}
        ├── PruneZero.lean             # zeroBit interface used by ExtBits
        ├── ComponentOf.lean           # component view, transSliceM, priority bound
        ├── StateCount.lean            # valid-slice counting ((|Q|²+1)^{|Q|})
        ├── Exec.lean                  # public aggregator for Exec/{Core,Strategies}
        ├── Exec/
        │   ├── Core.lean              # Finset mirror, bridges, DPA assembly, determinizeE
        │   └── Strategies.lean        # merge strategies, max-collapse, Safra, determinizeG
        ├── Examples.lean              # thesis trace + fig:concreteex/e2e machine checks
        └── Correctness/
            ├── ProfileTheory.lean     # aggregator → Profile/{Kcut,Order,Monotone,Measure,Boundaries}
            ├── RankTreeCore.lean      # canonical RankTuple rank-tree API
            ├── RankTree.lean          # Component compatibility view
            ├── Hpsi.lean              # macroTransition + ψ family
            ├── StepCtx.lean           # aggregator → StepCtx/{Seam,BoundaryFacts,RightChild,LeftChild}
            ├── Soundness.lean         # aggregator → Soundness/{Basic,ProfileMono,RoomBound,KNeverRedPieces,KNeverRed,Main}
            ├── ExecCorr.lean          # setup + StrategyCorr + pipeline correspondence
            ├── Packaging.lean         # run correspondence + language theorems
            └── Completeness.lean      # aggregator → Completeness/{E0,E1,E2,E2σ,E3,E3σ,Main}
```

Aggregators re-export their submodules (a module header, no declarations
of their own); the root imports every module, so the whole library is covered
by the root build.

Build: `lake build` (root), then `scripts/check-quality.sh`.  The pre-commit
hook runs the full gate and blocks on errors, warnings, `sorry`, linter
findings, style findings, stale root imports, or a missing `Cslib.Init` edge.

The historical engineering log from the development of the modular and
heuristic chains is in [`wip/PLAN_HISTORY.md`](./wip/PLAN_HISTORY.md) for
provenance; it is historical and may cite archived modules or superseded plans.

---

## Lean gotchas & techniques (living reference)

Keep this current as new ones are found.  (Workflow rules — build after every
`.lean` edit, never `lake clean`, quality gate — live in `AGENTS.md`, not here.)

* **Dependent-index `rw` "motive is not type correct":** rewriting a term like
  `mergeNormSlice c' x σ'` to `mergeNormSlice c x σ` *under* `List.get`/`getElem`
  fails because the index type depends on the list.  Fix: `getElem_congr_coll h`
  transports the element across a list equality `h` without `rw`.  The same
  failure occurs when the index's *bound proof* depends on the list being
  rewritten (e.g. `rw [happ]` where `hjlt : i < (normalize (ps ++ [e])).length`);
  again use `getElem_congr_coll happ` then `List.getElem_append_left`.
* **`rw` on `.sets`/`.rank` at a `Fin T.arity` index does not match** the
  `@[simp]` lemmas stated at `Fin (normalize ps).length` (syntactically
  different, though defeq).  Use `change` to unfold `.sets i` to its getElem form
  (the `…_sets` lemma is `rfl`), or `getElem_congr_coll`.
* **`show` must not change the goal** (linter `tactic.show`): `show` is for
  readability only; use `change` to move to a definitionally-equal goal.
* **`Fin` / `.arity` dependent-index opacity:** never state an index as
  `Fin T.arity` and then `rw` on it.  State it as `Fin (normalize ps).length`
  and transfer **by value**: pass `hidx : (idx : ℕ) = (j : ℕ)` and use
  `Fin.ext hidx`, instead of baking a `Fin.cast (by … hdecomp …)` into the
  statement (a cast proof that references a hypothesis blocks `subst`).
* **`hcomp … (h.symm ▸ σ.relabel ρ hmono)` in a statement → `whnf` timeout:**
  pass `σ'` explicitly with an `hσ'` hypothesis; do not transport inside the
  statement.  **Corollary (`rw` on a `▸`-containing spec times out):** rewriting
  `settledSpecGeneral …` (which internally is `(mPruneOf_slice_general_relabel …
  ▸ σs.choose …).restrictPrefix … .unrelabel …`) via `rw [hsg]` whnf's the `▸`
  transport and times out — even though the *defeq* `settledSpecGeneral =
  σr'.unrelabel` is `rfl`-fast.  Fix: **don't `rw`;** use `σr'.unrelabel`
  uniformly in the proof body and let `exact`/`trans` bridge
  `settledSpecGeneral ≡ σr'.unrelabel` by defeq.  Also `set σg := (… ▸ …)` whnf's
  the `▸` (use `let` or explicit terms).
* **`simp` on `i < … + 1`** rewrites it to `i ≤ …` and stalls; finish with
  `omega`.
* **Parse error `l[i](proof)`:** the side condition goes inside as `l[i]'proof`.
* **`PreEntry` has no `@[ext]`:** use a local `preEntry_ext` (`cases; simp_all`).
* **`Fin.cast` source inference:** ascribe the cast's equality explicitly
  (e.g. `Fin.cast hlenT'`) to stop inconsistent cast-source inference.
* **Raw vs normalized `RankTuple` builder:** state profile lemmas at the raw
  `preSliceToRankTuple (normalize ps) h1 h2 h3` level with *explicit* side
  conditions (avoids `.arity` opacity), then bridge to the
  `preSliceToRankTupleNormalize` wrapper via
  `preSliceToRankTupleNormalize_eq_raw` / `preSliceToRankTuple_proof_irrel` —
  the side-condition proofs are interchangeable by proof irrelevance.
* **Side-condition extraction:** `preSliceToRankTupleNormalize` derives its three
  normalized side conditions from a single disjointness hypothesis `hdj`; these
  are the named lemmas `normalize_pairwise_disjoint_of` / `normalize_rank_ne_of`
  / `normalize_rank_lt_of`, so callers supply only `hdj`.  Reuse them; do not
  re-inline the lambda proofs.
* **`RankTuple` equality without dependent elimination:** use `Fin.heq_fun_iff`
  (via `RankTuple.eq_snoc_of_fields`) to turn value-level `arity`/`sets`/`rank`
  data into a `RankTuple` equality.
* **`rfl`-based `sets` reduction:** `toRankTupleLocal.sets ⟨a.val, _⟩` reduces
  by `rfl` (`finalComp_toRankTupleLocal_sets_apply`).
* **`RankTuple.parent` / `walkUp` / `rankProfile` depend only on ranks and
  position indices, never on `sets`** (`if ∃ j, i < j ∧ rank j < rank i ∧ …`).
  So a merged group's *set* growth is irrelevant to profile invariance; only
  rank preservation matters.
* **`maxHeartbeats` bumps are a symptom, not a fix.**  A `dec` / ambient-
  `Classical.propDecidable` mismatch causes profile-mono blowups; use
  `ambientDec` (`Modular/ProfileMono.lean`) and restructure the proof rather
  than raising the limit.
