# LeanNbadet

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi automata → deterministic parity automata) and its
optimizations, following Anton Pirogov's PhD thesis
*"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).

**Start here:** [`THESIS_MAP.md`](./THESIS_MAP.md) maps the thesis construction
(ranked slices, modular SCC tuples/relocation/store, both heuristics,
executable refinement, merge strategies) to the Lean modules and capstone
theorems.  This README is the build/status entry point; [`PLAN.md`](./PLAN.md)
is the current architecture/remaining-work note.

## Status (Dec 14 2026)

**71,567 lines across 135 abstract library modules**, plus a **4,707-line,
10-module `LeanNbadetExec` companion** and 7 test modules outside the library.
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
- **Base soundness** (`Modular/SingleBridge.lean`, det:1423–1537, and
  `Modular/EmptyStore.lean`): `determinizeG_accepts` and
  `determinizeG_accepts_iff_any` prove that the executable base DPA is
  language-correct.  The no-buffer construction is the empty-store instance of
  the same obligations interface: `baseFamily_admissible` discharges
  `AdmissibleFamily` for the standard-rule family, `modular_language_of_base`
  runs it through the generic engine, and `mDPA_single_language` is derived
  from that instance.  There is no separate base soundness engine; the
  priority-sequence bridge `mDPA_single_prioSeq_eq_determinizeG_any` supplies
  the correspondence.
- **`determinizeE_complete`** (`Correctness/Completeness/Main.lean`,
  `lem:dpa_to_nba`, det:1916): if the determinized DPA accepts `w`, then
  the NBA accepts `w`.  Route: E0 witness extraction
  (`exists_rank_witness`) → the run-DAG (`successor_coverage`, `E1`) →
  the interval/good-piece argument (`E2`: `kSlot_exists`, `mGoodReach`,
  `mLeftNoEntry`/`mRightCore`, `mUnmarkedLengthBound`) → the
  checkpoint DAG and König finale in
  `Correctness/Completeness/Main.lean`.
- **`determinizeE_accepts_iff`** (`Correctness/Completeness/Main.lean`): the
  automaton-level correctness of the executable construction
  `determinizeE : NBA → DPA` —
  `L(determinizeE nba) = L(nba)` (`determinizeE_accepts` is in
  `Modular/SingleBridge.lean`).
- The executable refinement (`Exec.lean`): a `Finset`-based mirror of the
  whole pipeline, proven to compute the abstract construction
  (`transition_bridge`), with a machine-checked run of the thesis's
  running example (`ex_step`, `ex_prune`, `ex_transition`, `ex_run`) and
  `determinizeE` packaged at the automaton level.
- Merge strategies: identity (Muller–Schupp), maximal collapse, and the
  Safra emulation (`safraStrategy`) all instantiate the `MergeStrategy`
  interface and plug into the generic language theorem by type.  All three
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
  (`Modular/PoolFrom.lean`, exposed by `Modular/ModularLanguage.lean`):
  `modular_language_of_nonempty_total` proves
  `L(mDPA nba σ σs) = L(nba)` for every finite total NBA, every
  `MergeStrategy`, and every `SCCPreserving` tuple setup; the canonical
  one-tuple-per-SCC specialization is `modular_language_scc` (`sccSetup`).
  The proof is direct and thesis-faithful: `TailEngine`/`ProfileFrom`/
  `ProfileMonoKNeverRed`/`EngineFrom`/`Language`/`EventFrom`/`Regime`/
  `Transfer`/`TailTransfer` supply profile stabilization, never-red
  finiteness, the tail contracts, and the checkpoint-König completeness
  transfer.  `sccSetup` is a sound ranked variant, not the thesis's literal
  unranked rejecting-buffer construction (that literal construction is
  refuted by `ZeroRedBuffer`); the canonical sound heuristic construction is
  the ranked `extSetup` / `heuristicFamily`.  The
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
- **Executable heuristic family** (`LeanNbadetExec/HeuristicSoundness.lean`,
  `LeanNbadetExec/HeuristicComposition/Executable.lean`): the executable modular DPA
  is bridged to the abstract heuristic family for arbitrary executable setups,
  per-tuple rule dispatches, abstract plugin families, and compatible merge
  strategies.  The corrected accepting-breakpoint rule uses the thesis
  background store and relocation wall `W₀`.  The executable capstones
  `executableHeuristic_language_generic` and
  `executableHeuristic_language_generic_total_any` prove language equality for
  every admissible executable setup and compatible merge strategy, the latter
  without start-nonempty or totality assumptions.  Concrete identity, Safra,
  and max-collapse totalized corollaries are included.
- **Consumer-facing canonical entry point** (`LeanNbadetExec/NbaToDpa.lean`):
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

**Additional results and hygiene:**

- **Explicit size bounds (done):** priorities are bounded by `4|Q|+3`
  (`determinizeE_prioSeq_le`) and `exists_finite_dpa_card` packages the
  size-bounded DPA on a state type of at most `(|Q|²+1)^{|Q|}` states.  This
  has the same `2^{O(n log n)}` exponent class as the thesis's optimal
  `O(n!²)` but a larger polynomial factor; the source says so and cites
  `thm:det_correctness` (`StateCount.lean`,
  `Correctness/Completeness/Main.lean`).  The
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
  `Modular/ProfileMonoReloc.lean`, 4613 lines); the optional split targets are
  listed in [`PLAN.md`](./PLAN.md).
- **`Examples.lean` abstract bridge (closed):** `prune` is `noncomputable`
  (`Set.Nonempty` needs classical choice), but `thesisPruned =
  expectedPruned` and `thesisNormalized = expectedNormalized` are
  machine-checked, via `prune_bridge` plus the executable `pruneE_thesis`
  computation.

See **[`PLAN.md`](./PLAN.md)** for the current architecture, the CSLib
integration checklist, and the optional cleanup list.

## Build

```bash
cd lean-nbadet
lake build                         # abstract library + executable companion
lake build LeanNbadetExec          # executable companion only
lake build LeanNbadet.Determinize.Correctness.Completeness  # completeness half
scripts/check-quality.sh           # build + tests + strict CSLib gates
scripts/install-hooks.sh           # install the tracked pre-commit gate
```

First build fetches `cslib` (pinned git dep) and reuses the mathlib cache.
The quality gate also runs `lake test` and the public-API-preserving
`lake shake --keep-public --keep-implied --keep-prefix LeanNbadet LeanNbadetExec`.
CI runs
the same gate (`.github/workflows/lean_action_ci.yml`).  Workflow rules in
[`AGENTS.md`](./AGENTS.md) (mandatory build-after-every-edit).

## Layout

```
lean-nbadet/
├── lakefile.toml, lean-toolchain     # pinned build (cslib + mathlib)
├── LeanNbadet.lean                   # root aggregator (imports every module)
├── THESIS_MAP.md                     # thesis → module/capstone map (start here)
├── AGENTS.md                         # build workflow rules for assistants
├── PLAN.md                           # roadmap and architecture notes
├── DEVIATIONS.md, DEPS.md            # design deviations and dependency pins
├── scripts/                          # quality gate + init-import check
├── LeanNbadetExec.lean               # executable companion root
├── LeanNbadetExec/                   # executable mirror (companion library)
│   ├── Exec, ExecState, ExecGate     # Finset mirror, executable gate
│   ├── Rule, HeuristicSoundness*     # rule kinds, run/priority correspondence
│   ├── HeuristicComposition/         # executable heuristic capstones
│   ├── NbaToDpa                      # consumer entry point
│   └── ZeroRedBuffer                 # concrete counterexample
├── LeanNbadetTests/                  # executable demos + sanity/regression
└── LeanNbadet/                       # abstract library (no companion imports)
    ├── Automata/                     # DPA model and acceptance
    ├── Prelim/                       # König, reduced split trees
    └── Determinize/
        ├── Data*, Pipeline, MergeTheory, Normalize*, Prune*, RankShift,
        │   MergeTransport, ComponentOf, StateCount
        │                               # shared kernel: ranked slices, step/
        │                               # prune/merge/normalize, transport,
        │                               # counting
        ├── Correctness/                # base specialization: profile and
        │                               # rank-tree theory, soundness,
        │                               # completeness, packaging, executable
        │                               # correspondence
        ├── Exec/                       # executable base mirror + strategies
        └── Modular/                    # abstract modular construction
            ├── Setup, State, Relocate, Transition, Dpa, Scc, SccSetup
            ├── Plugin*, Admissibility, AdmissibleLanguage
            ├── Deterministic*, BreakpointCorrectness*, HeuristicFamily*
            ├── HeuristicComposition/   # generic engine
            ├── EmptyStore, TotalizeStart
            └── ModularLanguage         # modular language capstones
```

**Abstract/concrete separation.**  `LeanNbadet/` is the abstract library: the
store-parametric plugin family, the obligations-based admissibility interface,
the generic language engine, the base/modular language theorems, and the
finite-DPA size bound.  `LeanNbadetExec/` is the companion executable mirror:
the `Finset`/`List` family DPA, the rule-kind interpreter, and the `nbaToDpa`
consumer API.  The companion imports the abstract library; nothing in the
abstract library imports the companion, so the abstract theorem surface can be
reviewed and upstreamed independently.  The refinement relation between the
two layers is `mDPAE_language` (executable `mDPAE` versus the abstract family
DPA, for every compatible executable strategy), with `nbaToDpa_language` as its
packaged consumer form.

The full layer-by-layer ownership table is in
[`THESIS_MAP.md`](./THESIS_MAP.md#8-module-ownership-map).
