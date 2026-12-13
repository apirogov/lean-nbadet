# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

## Status (Dec 9 2026)

Builds clean against `leanprover/lean4:v4.35.0-rc3` on top of
[`leanprover/cslib`](https://github.com/leanprover/cslib) and `mathlib4`:
**0 errors, 0 warnings, 0 sorries, no project-specific axioms, zero
`native_decide`**.  The pinned gate (`scripts/check-quality.sh`) also runs the
strict CSLib environment linters (`runLinter`), text-style linting, the test
driver (`lake test`), root-import completeness (`mk_all --check`), the
transitive `Cslib.Init` check, and public-API-preserving import minimization
(`lake shake`).  Every
theorem, including the merge-strategy and end-to-end example checks, is
kernel-checked and depends only on the three standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Proven:**

- The pipeline (`step → prune → merge → normalize`), the macro-state data
  structures, the reduced split-tree/rank-tree theory, and the profile
  (k-cut) order theory — all sorry-free.
- **`nba_to_dpaσ`** (`Correctness/Soundness/Main.lean`, det:1423–1537): if the
  NBA accepts `w`, the smallest priority occurring infinitely often along
  the macro-state run is even.  Stated over an ARBITRARY
  `σs : MergeStrategy Q`; the dominating rank `k` is extracted internally
  (`exists_domRank_kσ`) and the room bounds are derived via the regime
  kill (thesis step 3) — no free parameters.
- **`determinizeE_complete`** (`Correctness/Completeness/Main.lean`,
  `lem:dpa_to_nba`, det:1916): if the determinized DPA accepts `w`, then
  the NBA accepts `w`.  Route: E0 witness extraction
  (`exists_rank_witness`) → `regime_of_witness` (the `green_lt_poolSize` +
  `arity_succ_gt_of` bridge) → the run-DAG (`E1`) → `goodpieces` (`E2`:
  `left_no_entry`/`right_no_entry`, `unmarked_length_bound`,
  `good_reach`) → the checkpoint DAG + König finale (`E3`,
  `exists_accepting_run`).
- **`determinizeE_accepts_iff`** (`Correctness/Completeness/Main.lean`): the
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
  interface and plug into the σ-general soundness suite by type.  All three
  have computable executable mirrors with proven `StrategyCorr`
  (`strategyCorr_identity`, `strategyCorr_safra`,
  `strategyCorr_maxCollapse`), hence language-level theorems in both
  directions (`determinizeE_accepts`/`determinizeE_accepts_iff`,
  `determinizeSafra_accepts`/`determinizeSafra_complete`,
  `determinizeMaxCollapse_accepts`/`determinizeMaxCollapse_complete`).
- **Both directions, every NBA:** `determinizeG_complete` holds for any
  `StrategyCorr` pair, and **`exists_finite_dpa_all`** gives the
  unconditional thesis statement — *every* NBA (total or not, empty start or
  not) has an equivalent DPA over a genuinely finite state type.  Non-total
  NBAs go through the `totalize` sink wrapper, empty start through the
  one-state empty DPA; the run bound (`determinizeE_run_length_le`), the
  bounded-slice `Fintype`, the finite-state DPA `determinizeVFin`, and the
  language-level equalities (`determinizeE_language`, `determinizeG_language`,
  ...) are all landed.
- **The modular (optimizing) general-`m` language theorem**
  (`Modular/PoolFrom.lean`): `modular_language_of_nonempty_total` proves
  `L(mDPA nba σ σs) = L(nba)` for every finite total NBA, every
  `MergeStrategy`, and every `SCCPreserving` tuple setup; the canonical
  one-tuple-per-SCC specialization is `modular_language_scc` (`sccSetup`).
  `sccSetup` is a sound ranked variant, not the thesis's literal unranked
  rejecting-buffer construction (that literal construction is refuted by
  `ZeroRedBuffer`); the canonical sound heuristic construction is the ranked
  `extSetup` / `heuristicFamily`.  The
  soundness half runs the thesis's faithful Steps 1–4 on the accepting run's
  terminal-tuple profile; the Step-3 eventual pool comparison is **derived**
  from the stabilized profile (not assumed).  No bottom-SCC, settledness,
  fresh-set or prune-activity hypothesis is used.  The `m = 1` regression gate
  `mDPA_single_language` is unconditional.
- **The thesis-faithful per-SCC heuristic family**
  (`Modular/AdmissibleLanguage.lean`): the setup-generic theorem
  `heuristicDPAFam_language_of_admissible` proves language equivalence for
  every `SCCPreserving` setup and every admissible per-tuple dispatch, with the
  canonical `heuristicFamily` theorem `heuristicDPAFam_language` and its
  empty-start-safe `totalizeStart` form as corollaries.  The family uses the
  ranked rejecting buffer, the all-accepting breakpoint rule, and the
  deterministic-SCC rule.  The deterministic transfer uses the thesis's
  fixed-tracked-set/König argument; fresh green ranks are handled by
  frozen-rank counting, and rank-zero red finiteness is derived from red/green
  disjointness, so no settledness hypothesis remains.  The proof chain lives
  in `Modular/HeuristicComposition/Generic/`; the canonical family definitions
  are in `HeuristicComposition/HeuristicFamilyDefs.lean`.
- **Executable heuristic family** (`Modular/HeuristicSoundness.lean`,
  `Modular/HeuristicComposition/Executable.lean`): the executable modular DPA
  is bridged to the abstract heuristic family for arbitrary executable setups,
  per-tuple rule dispatches, abstract plugin families, and compatible merge
  strategies.  The corrected accepting-breakpoint rule uses the thesis
  background store and relocation wall `W₀`.  The executable capstones
  `executableHeuristic_language_generic` and
  `executableHeuristic_language_generic_total_any` prove language equality for
  every admissible executable setup and compatible merge strategy, the latter
  without start-nonempty or totality assumptions.  Concrete identity, Safra,
  and max-collapse totalized corollaries are included.
- **Consumer-facing canonical entry point** (`Modular/NbaToDpa.lean`):
  `nbaToDpa` is the executable modular DPA `MacroStateE.mDPAE` over
  `totalizeStart` and `extSetupE`, so no plumbing hypotheses are needed for the
  canonical path.  `nbaToDpa_language`, `_identity`, `_safra`, and
  `_maxCollapse` are direct specializations of the refined executable modular
  theorem `mDPAE_language`, whose only correctness engine is the abstract
  modular theorem `modular_language_of_nonempty_total`.  Custom setups and rule
  dispatches remain available through `executableHeuristic_language_generic`,
  with explicit SCC-preservation and admissibility proofs.  `nbaToDpa_language_eq`
  states the same result at the CSLib `ωAcceptor.language` level, and
  `nbaToDpaWithOptions` lets users toggle breakpoint and deterministic-SCC
  optimizations while preserving admissibility and the language theorem.
- **Concrete modular sanity checks** (`LeanNbadetTests/Sanity.lean`): the thesis
  running example is run through the executable tuple-per-SCC modular DPA for
  identity, Safra, and max-collapse, and proved language-equivalent to both the
  NBA and the base `determinizeG`; the two-SCC gate NBA is checked with both
  the single-tuple and tuple-per-SCC component choices; and one-SCC versus
  two-SCC NBAs with the same all-words or empty language are proved to yield
  language-equivalent modular DPAs.  `LeanNbadetTests/ModularDemo.lean`
  evaluates the corresponding modular priorities and transitions.

**Optional items (not needed for the theorem):**

- **Explicit size bounds (done):** priorities are bounded by `4|Q|+3`
  (`determinizeE_prioSeq_le`) and `exists_finite_dpa_card` packages the
  size-bounded DPA on a state type of at most `(|Q|²+1)^{|Q|}` states.  This
  has the same `2^{O(n log n)}` exponent class as the thesis's optimal
  `O(n!²)` but a larger polynomial factor; the source says so and cites
  `thm:det_correctness` (`StateCount.lean`, `Completeness/Main.lean`).  The
  thesis's `fig:concreteex` merge-strategy comparison (Muller–Schupp, Safra,
  maximal collapse on one NBA transition) is machine-checked in
  `Examples.lean`, together with an end-to-end determinization test
  (`e2e_*`) that checks the complete reachable state set, transition/priority
  table and assembled DPA run for all three strategies.  The semantic side is
  kernel-certified by instantiating the general language theorem
  (`e2e_language_identity`/`_safra`/`_maxCollapse`), and the table/run checks
  are also kernel `decide` (canonical `(set, rank)` pair form); there is now
  zero `native_decide` in the project — the former `ex_reach_card` demo is
  the kernel-checked `ex_reach_two`.
- **Structure/hygiene:** the former >2k-line files were split into aggregators
  over per-topic subtrees.  Several proof modules remain large (largest:
  `Modular/ProfileMonoReloc.lean`, 5654 lines); the remaining duplication and
  split plan is tracked in [`AUDIT.md`](./AUDIT.md).
- **`Examples.lean` abstract bridge (closed):** `prune` is `noncomputable`
  (`Set.Nonempty` needs classical choice), but `thesisPruned =
  expectedPruned` and `thesisNormalized = expectedNormalized` are
  machine-checked, via `prune_bridge` plus the executable `pruneE_thesis`
  computation.

See **[`PLAN.md`](./PLAN.md)** for the current status and the deliverables
inventory.

## Build

```bash
cd lean-nbadet
lake build                         # full library (root imports every module)
lake build LeanNbadet.Determinize.Correctness.Completeness  # completeness half
scripts/check-quality.sh           # build + tests + strict CSLib gates
scripts/install-hooks.sh           # install the tracked pre-commit gate
```

First build fetches `cslib` (pinned git dep) and reuses the mathlib cache.
The quality gate also runs `lake test` and the public-API-preserving
`lake shake --keep-public --keep-implied --keep-prefix LeanNbadet`.  CI runs
the same gate (`.github/workflows/lean_action_ci.yml`).  Workflow rules in
[`AGENTS.md`](./AGENTS.md) (mandatory build-after-every-edit).

## Layout

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dep (pinned)
├── lean-toolchain         # leanprover/lean4:v4.35.0-rc3
├── LeanNbadet.lean        # library root
├── AGENTS.md              # build workflow rules for AI assistants
├── AUDIT.md               # architecture + thesis-conformance audit
├── PLAN.md                # status, deliverables, publication checklist
├── README.md              # this file (thin entry point)
├── scripts/
│   ├── check-quality.sh             # pinned build + CSLib gate
│   └── check-init-imports.py        # transitive `Cslib.Init` check
├── LeanNbadetTests/                 # executable demos + regression/sanity checks
├── wip/legacy-heuristic/            # archived concrete proof chain (not built)
└── LeanNbadet/
    ├── Automata/Dpa.lean              # transition-based DPA + DBA→DPA bridge
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # raw reduced split-tree + left-path hinge
    │   └── Konig.lean                 # König's lemma (proved, reusable)
    └── Determinize/
        ├── Data.lean                  # shared data aggregator
        ├── Data/RankTuple.lean        # shared tuple + leftUnion/reducedSucc core
        ├── Data/Component.lean        # ranked slices (det:194-211)
        ├── RankShift.lean             # dense rank shift + list-filter primitives
        ├── MergeTransport.lean        # generic merge/normalize/relabel facts
        ├── Data/MComponent.lean       # empty-tolerant modular component
        ├── Modular/                   # optimizing construction (opt:145-252)
        │   ├── Ambient.lean           # canonical ambient decidability
        │   ├── AnalysisDefs.lean      # TailSound/TailComplete contracts
        │   ├── FamilyBounds.lean      # family arity/pool/rank bounds
        │   ├── Setup.lean             # ModularSetup parameters
        │   ├── RegimeDefs.lean        # shared regime conditions
        │   ├── Relocate.lean          # relocation sets + StepState
        │   ├── State.lean             # MacroState/relocate/step
        │   ├── Transition.lean        # prune/merge/rerank/signals/mPrio
        │   ├── Transport.lean          # merge/normalize/relabel transport
        │   ├── ProfileTransport.lean  # hcomp/profile correspondence
        │   ├── RuleDefs.lean          # abstract component/store rule interfaces
        │   ├── Rule.lean              # per-tuple rule kinds and family
        │   ├── SingleBridge.lean      # single-tuple modular/base regression bridge
        │   ├── Admissibility.lean     # admissible dispatch + shared tracking API
        │   ├── AdmissibleLanguage.lean # abstract + canonical language theorems
        │   ├── ExecState.lean          # executable family state/transition
        │   ├── HeuristicSoundness.lean # aggregator for Core + Correspondence
        │   ├── HeuristicSoundness/
        │   │   ├── Core.lean          # rule kinds, FamStateE, mirror definitions
        │   │   └── Correspondence.lean # executable strategy/run correspondence
        │   ├── BreakpointCorrectness.lean # aggregator for the breakpoint proof
        │   ├── BreakpointCorrectness/
        │   │   ├── Infrastructure.lean # relocation/tracking invariants
        │   │   ├── Soundness.lean     # reachability + breakpoint soundness
        │   │   └── Assembly.lean      # merge/priority/DPA language theorem
        │   └── HeuristicComposition/
        │       ├── HeuristicFamilyDefs.lean # canonical extSetup/heuristicFamily
        │       ├── AdmissibleConcrete.lean  # canonical admissibility instance
        │       ├── Executable.lean          # executable language capstones
        │       └── Generic/                 # setup-generic proof chain
        │           ├── BreakpointTransfer.lean # aggregator
        │           ├── BreakpointTransfer/{Core,Regime}.lean
        │           ├── Composition.lean     # aggregator
        │           ├── Composition/{Core,GoodPieces,Completeness}.lean
        │           ├── DetTransfer.lean     # aggregator
        │           ├── DetTransfer/{Core,Transfer}.lean
        │           ├── Engine.lean          # aggregator
        │           ├── Engine/{Core,Sigma,Soundness}.lean
        │           ├── ProfileMono.lean     # aggregator
        │           ├── ProfileMono/{Core,Mhpsi,Regime}.lean
        │           ├── RankStabilization.lean # aggregator
        │           ├── RankStabilization/{Core,Stabilization,Step34}.lean
        │           ├── Soundness.lean       # aggregator
        │           └── Soundness/{Core,Analysis}.lean
        ├── Pipeline.lean              # step/prune + PreSlice/PreEntry, reducedSucc
        ├── MergeTheory.lean           # MergeSpec/mergedEntry/mergeSlice + strategies
        ├── Normalize.lean             # aggregator → Normalize/{Defs, Ranks, TreeInvariants}
        ├── PruneFacts.lean            # aggregator → Prune/{Invariants, Preservation,
        │                              #              Survivors, Order, Absorption}
        ├── ComponentOf.lean           # preSliceToComponent/transSliceM/priorities
        ├── StateCount.lean            # valid-slice counting ((|Q|²+1)^{|Q|})
        ├── Exec.lean                  # public aggregator for Exec/{Core,Strategies}
        ├── Exec/
        │   ├── Core.lean              # Finset mirror + bridges + determinizeE
        │   └── Strategies.lean        # merge strategies + generic determinizeG
        ├── Examples.lean              # thesis running example (abstract world)
        └── Correctness/
            ├── ProfileTheory.lean     # aggregator → Profile/{Kcut, Order, Monotone,
            │                          #              Measure, Boundaries}
            ├── RankTreeCore.lean      # canonical RankTuple rank-tree API
            ├── RankTree.lean          # Component compatibility view
            ├── Hpsi.lean              # macroTransition + the ψ parent-map
            ├── StepCtx.lean           # aggregator → StepCtx/{Seam, BoundaryFacts,
            │                          #              RightChild, LeftChild}
            ├── Soundness.lean         # aggregator → Soundness/{Basic, ProfileMono,
            │                          #   RoomBound, KNeverRedPieces, KNeverRed, Main}
            │                          #   nba_to_dpaσ (det:1423-1537) — COMPLETE
            ├── ExecCorr.lean          # setup + StrategyCorr + pipeline correspondence
            ├── Packaging.lean         # soundness capstones + determinizeE/G_accepts
            ├── Completeness/ArityBridge.lean # shared σ arity bridge
            └── Completeness.lean      # aggregator → Completeness/{E0, E1, E2,
                                       #   E3, E2σ, E3σ, Main}
                                       #   dpa_to_nba (det:1536-1953) + the iff
```
