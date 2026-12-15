# Thesis map: construction → Lean formalization

This is the high-level guide from the thesis construction to the Lean
development.  It names the modules that own each idea, the capstone theorems,
and the thesis sections they correspond to.  [`README.md`](./README.md) is the
entry point; [`PLAN.md`](./PLAN.md) records the current architecture and the
remaining CSLib integration work.

Notation for thesis references: `det:NNN` is a line in
`determinization.tex`, `opt:NNN` a line in `optimizations.tex`.  The main
thesis statement is `thm:det_correctness` (`det:1308–1313`); the modular
correctness theorem is the unlabelled theorem at `opt:273–276`.

## Reading order

1. Shared kernel: `Determinize/Data`, `Pipeline`, `MergeTheory`, `Normalize`,
   `PruneFacts`, `MergeTransport`, `ComponentOf`, `StateCount`.
2. Base correctness: `Correctness/Profile*`, `RankTree*`, `Hpsi`,
   `Correctness/Soundness`, `Correctness/Completeness` (both directions are
   derived from the modular single-tuple construction).
3. Modular construction: `Modular/Setup`, `State`, `Relocate`, `Transition`,
   `Scc*`, `Dpa`, the direct thesis chain `TailEngine` → `PoolFrom`, then the
   rule/plugin layer and `HeuristicComposition/Generic`.
4. Heuristics: `DeterministicSCC`, `DeterministicCorrectness`,
   `BreakpointCorrectness`, `HeuristicFamilyDefs`.
5. Executable path: the base mirror `Exec/*` and `Correctness/ExecCorr` in
   the abstract library, and the companion `LeanNbadetExec/` (`Exec`,
   `HeuristicSoundness*`, `LeanNbadetExec/HeuristicComposition/Executable`,
   `NbaToDpa`).

---

## 1. Base NBA → DPA

### 1.1 Ranked slices, Safra trees, and the transition

The thesis represents a macro-state as a **ranked slice**: a tuple of disjoint
non-empty sets with an injective rank assignment, which encodes a Safra-style
rank tree (`det:194–211`, `det:494–516`).  The formalization keeps the ranks in
a shared finite pool, so the same data type serves the base and modular
constructions (`Data/RankTuple.lean`, `Data/Component.lean`, `Data/MComponent.lean`).

| Idea (thesis) | Lean module | What it provides |
|---|---|---|
| Ranked slice / rank tree (`det:194–211`) | `Data/Component.lean`, `Data/RankTuple.lean` | `Component`, `RankTuple`, rank-tree accessors |
| Empty-tolerant modular component (`opt:160–168`) | `Data/MComponent.lean` | `MComponent` with empty sets/tuples |
| `step`: reduced successors (`det:389–400`) | `Pipeline.lean` | `leftChild`/`rightChild`, `step`, fresh-rank discipline |
| `prune`: empty-set absorption, `G`/`R`/`k` (`det:402–429`) | `Pipeline.lean`, `PruneFacts.lean` | `pruneWalk`, `prune`, signals, priority parity |
| `merge` (`det:1092–1255`) | `MergeTheory.lean` | `MergeSpec`, `mergedEntry`, `mergeSlice`, strategies |
| `normalize`: dense rerank (`det:434–443`) | `Normalize.lean` | tree-preserving dense rerank |
| Slice → component glue (`det:445`) | `ComponentOf.lean` | `preSliceToComponent`, `transSliceM`, priority bounds |
| Transport through merge/normalize | `MergeTransport.lean` | generic relabel/merge/normalize facts |
| Dense rank arithmetic | `RankShift.lean` | `rankShift`, filter/cardinality primitives |

The priority encoding is the thesis `2k`/`2k-1` translated to 0-based ranks:
green rank `k` emits `2k+2`, red rank `k` emits `2k+1` (`opt:240–244`).  When
no rank is active (`A = ∅`) the thesis uses the sentinel `|Q|+1`; the Lean
model uses a strictly larger sentinel so that no default transition can be the
parity witness (see §7).

The thesis assigns left children the same fresh rank and lets `normalize`
separate them; the formalization instead assigns **pairwise distinct** fresh
ranks immediately (`det:1406–1416`).  This is equivalent for the final slices
and makes the rank tree available at every intermediate pre-slice, which is
what the profile proofs need.

### 1.2 Merge strategies

`MergeTheory.lean` states the general merge as a `MergeSpec`: a monotone
grouping of adjacent positions subject to the thesis constraints
(`det:1139–1151`):

* (C1) a position with rank `< k` is alone in its group;
* (C2) a position with rank `= k` is the rightmost member of its group.

The `MergeStrategy` parameter then chooses one such spec per transition.
Identity (Muller–Schupp), Safra emulation, and maximal collapse are all
instances, and each has an executable mirror with a proved `StrategyCorr`
(`Exec/Strategies.lean`, `Correctness/ExecCorr.lean`).  The strategy parameter
is threaded through every language theorem, so correctness is proved once for
all strategies rather than once per strategy.

### 1.3 Correctness of the base construction

The base construction is a specialization of the modular one: the one-tuple
setup with full responsibility (hence no state ever lands in the store).  This
is deliberate — the unification removed a second soundness engine.

**Soundness (NBA accepts ⟹ DPA accepts).**

| Ingredient | Module | Role |
|---|---|---|
| Run tracking, macro-state sequence | `Correctness/Soundness/Basic.lean`, `Correctness/Hpsi.lean` | accepting-run extraction `acceptingRun`, the σ-general `macroStateSeqσ`; shared helpers only |
| Single-tuple bridge | `Modular/SingleBridge.lean`, `Modular/Correctness.lean` | identify the modular single-tuple priority sequence with `determinizeG` |

The capstone is `determinizeG_accepts` (`Modular/SingleBridge.lean`), obtained
from `modular_language_of_nonempty_total` at `ModularSetup.single`.  The
classical base soundness proof (`Correctness/Soundness/ProfileMono`,
`Correctness/StepCtx/*`, `Correctness/RankTree`) was retired when the direct
modular chain replaced it; `Correctness/Soundness/Basic`,
`Correctness/Soundness/RoomBound` and `Correctness/Hpsi` keep only the shared
helpers (`acceptingRun`, `macroStateSeqσ`, `exists_smallest_io_of_bounded`,
`MacroStateAt`/`macroTransition`) that the direct chain and the generic engine
still import.  The thesis statement is `lem:nba_to_dpa` (`det:1423–1537`).

**Completeness (DPA accepts ⟹ NBA accepts).**

| Stage | Module | Role |
|---|---|---|
| E0: witness extraction | `Correctness/Completeness/E0.lean` | the canonical pipeline sequence and the rank-witness regime |
| E2: shared rank/prune facts | `Correctness/Completeness/E2.lean` | rank/prune/source lemmas and run segments shared by the direct modular chain and the generic engine |
| Finale + capstones | `Correctness/Completeness/Main.lean` | `determinizeG_complete` / `determinizeE_complete` via the single-tuple modular theorem, finite-state packaging, size bounds |

The former separate run-DAG/interval completeness engine (`E1` and the bulk of
`E0`/`E2`) was retired: the completeness half is the identity-strategy
instance of the direct modular theorem (`determinizeG_accepts_iff_any`).

These give the thesis `lem:dpa_to_nba` (`det:1916`).  The combination with
soundness gives `determinizeE_accepts_iff` and the automaton-level
`determinizeE_language` / `determinizeG_language`
(`Correctness/Completeness/Main.lean`), i.e. `thm:det_correctness`
(`det:1308–1313`) without the size clause.

**Finite state space.**  `StateCount.lean` counts bounded valid slices;
`determinizeVFin` puts the construction on that finite subtype.  The capstones
are `exists_finite_dpa` (total, nonempty start), `exists_finite_dpa_all`
(every NBA, via totalization and the empty-start case), and
`exists_finite_dpa_card` (the explicit `(|Q|²+1)^{|Q|}` bound).  The bound is
weaker than the thesis's optimal `O(n!²)` but has the same `2^{O(n log n)}`
class; the gap and its cause are stated in
`Correctness/Completeness/Main.lean`.

---

## 2. Modular construction

### 2.1 Responsibilities, tuples, relocation, and the store

The thesis partitions the NBA states into responsibilities `prt i`, one per
tuple, and adds a buffer for states that no tuple owns (`opt:145–168`).  A
transition runs `step` on every tuple, then **relocates** states that were
reached in the wrong tuple: `W₀` collects buffer successors that belong to a
responsibility, `Wᵢ` collects tuple states that left their responsibility, and
the new buffer is `B°` (`opt:216–234`, especially `opt:222–224`).  This is the
only genuinely new operation of the modular construction.

| Idea | Lean module | What it provides |
|---|---|---|
| Responsibility table, tuple count | `Modular/Setup.lean` | `ModularSetup`, `prt`, disjointness |
| Macro-state, buffer, rank pool | `Modular/State.lean` | `MacroState`, `MComponent`, `Qs` invariants |
| `step` on tuples + buffer image | `Modular/State.lean` | `mStep`, dense fresh-rank offsets |
| Relocation sets and `StepState` | `Modular/Relocate.lean` | `U`, `W₀`, `Wᵢ`, `Wall`, `Bcircle`, `Snew` |
| `relocate` | `Modular/State.lean` | `MacroState.relocate`, tuple identity `(Q ∪ W) ∩ prt i` |
| Per-tuple prune/merge/rerank | `Modular/Transition.lean` | `mTransition`, `mPrio`, global `G`/`R`/`k` |
| Packaged DPA | `Modular/Dpa.lean` | `mInit`, `mRun`, `mDPA`, run/priority lemmas |
| SCC frame | `Modular/Scc.lean` | `NbaSCC`, `SCCPreserving` |
| Canonical setups | `Modular/SccSetup.lean` | `sccSetup`, `extSetup`, active/rejecting SCC data |

The modular DPA `mDPA` is the macro-state view used by the packaging: tuple
data plus a buffer, with no separate store.  The abstract modular theorem is
proved directly at that view (`Modular/PoolFrom.lean`); the plugin/store view
is used by the per-tuple heuristic family and its admissibility interface.

### 2.2 One shared analysis engine

The base, modular, and heuristic constructions are instances of one
**store-parametric plugin family**; after the direct modular proof, the
plugin/store analysis is exercised only by the heuristics:

| Layer | Module | Responsibility |
|---|---|---|
| Component and store rule interfaces | `Modular/RuleDefs.lean`, `Modular/Plugin.lean` | what a managed tuple rule / unmanaged store rule may do |
| Generic plugin core | `Modular/PluginCore.lean` | `RawState`, step, relocation, store update, run |
| Shared completeness helpers | `Correctness/Completeness/E0.lean`, `E2.lean` | rank/prune/source lemmas and run segments used by the direct chain and the generic engine |
| Per-tuple dispatch | `LeanNbadetExec/Rule.lean`, `Modular/PluginFamily.lean` | `RuleKind`, `kindFamily`, family transition |
| Admissibility | `Modular/Admissibility.lean` | which rule may be used on which responsibility |
| Direct thesis analysis | `Modular/TailEngine.lean`, `ProfileFrom`, `ProfileMonoKNeverRed`, `EngineFrom`, `Language`, `EventFrom`, `Regime`, `Transfer`, `TailTransfer`, `PoolFrom` | profile stabilization, never-red finiteness, `TailSound`/`TailComplete`, checkpoint-König transfer, `modular_language_of_nonempty_total` |
| Per-tuple rule hooks (optimized rules) | `Modular/HeuristicComposition/Generic/DetTransfer/*` (deterministic), `BreakpointTransfer/*` (accepting breakpoint), `ChildSlot.lean` | the `RuleAnalysis` hook proofs for the two optimizing rules |
| Generic family analysis (heuristics only) | `Modular/HeuristicComposition/Generic/{ProfileMono,RankStabilization,Engine,Composition,Soundness}/*` | family-level profile monotonicity, rank stabilization, soundness analysis, good-pieces composition; needed by the canonical family's standard-rule tuples (buffer and mixed SCCs) |
| Hook assembly | `Modular/HeuristicComposition/Generic/DetTransfer/Transfer.lean` (`heuristicDPAFam_language_of_analyses`) | combines the per-tuple hooks into the family language theorem |
| Abstract heuristic language theorem | `Modular/AdmissibleLanguage.lean`, `Modular/Admissibility.lean` | `RuleObligations`/`RuleAnalysis`/`AdmissibleFamily`, `heuristicDPAFam_language_of_admissible` |
| Public modular capstones | `Modular/ModularLanguage.lean`, `Modular/PoolFrom.lean`, `Modular/SingleBridge.lean` | `modular_language_of_nonempty_total`, `modular_language_scc`, `determinizeG_accepts`, `mDPA_single_language` |

`HeuristicData` bundles the setup, its plugin family (per-tuple rules and
store), the SCC-preservation proof, and the family facts (initial tracking,
step tracking, reachability, and store equations).  `AdmissibleFamily` adds
the obligations-based admissibility interface: per-tuple `RuleObligations` plus
the two-hook `RuleAnalysis` (`tailSound`, `tailComplete`).

After the direct proof landed, a reachability sweep from the preserved
capstones (`heuristicDPAFam_language[_of_admissible]`,
`executableHeuristic_language_generic[_total_any]`, `nbaToDpa_language`,
`nbaToDpaWithOptions_language`, the three merge-strategy instances, the direct
modular theorem, `determinizeG_language`/`exists_finite_dpa_card`, and the
test fixtures) found that the modular-specialization compatibility layer no
longer contributes to any capstone: `PluginFinal`, `StoreFacts`,
`RejectingTracking`, `RejectingBridge`, `EmptyStore`, `Modular/HeuristicFamily`,
the retired base-soundness cluster (`Correctness/Completeness/E1`,
`Correctness/RankTree`, `Correctness/Soundness/ProfileMono`,
`Correctness/StepCtx/*`) and unused profile/relabel support (`RankEmbedding`,
`RankPrune`, `TerminalRegime`, `Transport`, `ProfileTransport`) and the empty
aggregator shells `Modular/ProfileMono`, `Modular/RankProfile`,
`BreakpointCorrectness/Soundness` were removed, together with ~600 unreachable
declarations.  Within `HeuristicComposition/Generic/` every remaining line is
reachable: the assembly `heuristicDPAFam_language_of_analyses` is small, the
deterministic and breakpoint transfers are the optimized hooks, and the
family-level profile/rank-stabilization/composition analysis is still required
by the canonical family's standard-rule tuples (buffer and mixed SCCs).

The modular theorem is the unlabelled thesis theorem at `opt:273–276`:
for any SCC-preserving partitioning, the construction is language-equivalent.
The Lean statement also assumes a nonempty start and total transitions; these
hypotheses are removed in the executable consumer entry point (§4).  The base
construction is the one-tuple specialization of this theorem, so its old
independent soundness/completeness engines are no longer needed.

---

## 3. The two heuristics

Both heuristics are **per-tuple rules** in the same family.  Admissibility is
the guard that prevents unsound use: a deterministic rule is allowed only on a
responsibility that is deterministic on its inside successors, and an
accepting-breakpoint rule only on an all-accepting responsibility.

### 3.1 Deterministic SCCs (`opt:548–617`)

| Idea | Lean module |
|---|---|
| No-split geometry: a tracked set only shrinks | `Modular/DeterministicSCC.lean` |
| Deterministic rule and its acceptance signal | `LeanNbadetExec/Rule.lean`, `Modular/DeterministicCorrectness.lean` |
| Transfer inside the generic engine | `HeuristicComposition/Generic/DetTransfer` |
| Canonical use in `heuristicFamily` | `HeuristicComposition/HeuristicFamilyDefs.lean` |

The proof follows the thesis fixed-tracked-set/König argument: while the
tracked set is nonempty, some run stays in the deterministic SCC; if accepting
states appear in it infinitely often, one of the finitely many tracked runs is
accepting.  Fresh green ranks are handled by frozen-rank counting; rank-zero
red finiteness follows from red/green disjointness rather than a settledness
hypothesis.

### 3.2 Accepting SCCs and the breakpoint rule (`opt:447–547`)

| Idea | Lean module |
|---|---|
| Breakpoint rule, background store, relocation wall `W₀` | `LeanNbadetExec/Rule.lean`, `Modular/Plugin.lean`, `Modular/BreakpointCorrectness/Infrastructure.lean` |
| Reachability/tracking and breakpoint soundness | `Modular/BreakpointCorrectness/Soundness.lean` |
| Merge, priority, and DPA language assembly | `Modular/BreakpointCorrectness/Assembly.lean` |
| Transfer inside the generic engine | `HeuristicComposition/Generic/BreakpointTransfer` |

The accepted-run argument needs the breakpoint rule with the background store
and the relocation wall `W₀`: at a breakpoint the stored states in the tuple's
responsibility are released, and states outside it stay in the background.
The Lean rule makes this store discipline explicit and proves the relocation
wall correct, which is what lets the generic store-parametric engine handle
the heuristic without a separate soundness proof.

**Deviation.**  The thesis also discusses an unranked rejecting buffer
(`opt:431–446`).  In the 0-based rank model that literal construction is
refuted by `LeanNbadetExec/ZeroRedBuffer.lean`.  The canonical setup is therefore the
ranked `sccSetup`/`extSetup`; this is a sound ranked variant, not the literal
unranked construction.  The counterexample is kept as a machine-checked
warning, and `modular_language_scc` is stated for the ranked variant.

### 3.3 Putting the heuristics together

`HeuristicComposition/HeuristicFamilyDefs.lean` defines the canonical
`heuristicFamily`: the buffer uses the standard rule, deterministic SCCs use
the deterministic rule, all-accepting SCCs use the accepting-breakpoint rule,
and mixed SCCs use the standard rule.  `AdmissibleConcrete.lean` supplies its
admissibility instance.  The abstract capstones are:

* `heuristicDPAFam_language_of_admissible` (`Modular/AdmissibleLanguage.lean`),
  for an arbitrary SCC-preserving setup and admissible dispatch;
* `heuristicDPAFam_language` and `heuristicDPAFam_language_total_any`
  (`Modular/AdmissibleLanguage.lean`), the canonical and empty-start-safe
  corollaries.

The admissibility interface (`Modular/Admissibility.lean`) is obligations-based:
`RuleAnalysis` carries only the two per-tuple hooks `tailSound` and
`tailComplete`, and the generic engine derives the language theorem from them.
The concreteness lives in the rule-specific hook proofs: deterministic
(`Generic/DetTransfer/*`) and accepting breakpoint
(`Generic/BreakpointTransfer/*`) are the optimized hooks; the standard-rule
hook needs the family-level profile/rank-stabilization/composition modules
because the canonical family keeps `standardComponentRule` on the buffer and
on mixed SCCs.

---

## 4. Executable refinement

The abstract construction works over `Set Q` and a classical `MergeStrategy`,
so it cannot be evaluated.  The executable layer is a `Finset` mirror with
proved correspondences, not a second correctness proof.

| Idea | Lean module | What it provides |
|---|---|---|
| Base executable mirror | `Exec/Core.lean` | `ESlice`, `EComponent`, `determinizeE`, bridges |
| Executable strategies | `Exec/Strategies.lean` | `EMergeStrategy`, `determinizeG`, `StrategyCorr` witnesses |
| Abstract ↔ executable correspondence | `Correctness/ExecCorr.lean` | start slice, macro-state and priority correspondence |
| Executable modular DPA | `LeanNbadetExec/Exec.lean` | `SetupE`, `MacroStateE`, `mDPAE`, `mDPAE_language` |
| Executable family state | `LeanNbadetExec/HeuristicSoundness/Core.lean` | `FamStateE`, rule kinds, mirror definitions |
| Executable family correspondence | `LeanNbadetExec/HeuristicSoundness/Correspondence.lean` | run/strategy correspondence |
| Executable heuristic capstones | `LeanNbadetExec/HeuristicComposition/Executable.lean` | `executableHeuristic_language_generic[_total_any]` |
| Concrete gates | `LeanNbadetExec/ExecGate.lean` | executable SCC setup and regression checks |
| Consumer entry point | `LeanNbadetExec/NbaToDpa.lean` | `nbaToDpa`, `nbaToDpa_language`, options |
| Start totalization | `Modular/TotalizeStart.lean` | `Option Q` sink, nonempty start |

The executable modular theorem `mDPAE_language` is proved by priority-sequence
congruence with the abstract `mDPA` plus the abstract modular theorem; it does
not reprove the language argument.  The same pattern gives
`executableHeuristic_language_generic`, and its totalized form
`executableHeuristic_language_generic_total_any` handles every NBA.

`LeanNbadetExec/NbaToDpa.lean` is the intended consumer surface:

* `nbaToDpa`: executable modular DPA over `totalizeStart` and `extSetupE`;
* `nbaToDpa_language`: language equivalence for any compatible merge strategy,
  with no start-nonempty or totality hypothesis;
* `nbaToDpa_identity`, `nbaToDpa_safra`, `nbaToDpa_maxCollapse`: concrete
  strategies;
* `nbaToDpa_language_eq`: the same result at the CSLib `ωAcceptor.language`
  level;
* `nbaToDpaWithOptions`: the same construction with the breakpoint and
  deterministic-SCC optimizations toggled, still language-correct by
  `nbaToDpaWithOptions_language`.

The canonical `nbaToDpa` path has one correctness engine below it:
`modular_language_of_nonempty_total`.  The options path uses the same abstract
engine through `executableHeuristic_language_generic_total_any`.

---

## 5. The merge-strategy parameter

`MergeStrategy` is a parameter of every construction and every language
theorem.  Its specification is `MergeSpec` in `MergeTheory.lean`, with the two
thesis constraints recalled in §1.2.  The instances are:

| Strategy | Abstract | Executable | Correspondence |
|---|---|---|---|
| Identity / Muller–Schupp | `identityMergeStrategy` | `identityEMergeStrategy` | `strategyCorr_identity` |
| Safra emulation (`det:1273–1281`) | `safraStrategy` | `safraEMergeStrategy` | `strategyCorr_safra` |
| Maximal collapse (`det:1262–1265`) | `maxCollapseStrategy` | `maxCollapseEMergeStrategy` | `strategyCorr_maxCollapse` |

`StrategyCorr` (`Correctness/ExecCorr.lean`) says the executable and abstract
strategies choose the same merge on every transition.  This is the only
strategy-specific obligation.  Once it is supplied, the generic theorems
`determinizeG_language`, `mDPAE_language`,
`modular_language_of_nonempty_total`, and `nbaToDpa_language` apply unchanged.
The parameter is what lets the development compare Safra and maximal collapse
without duplicating the correctness proof; the thesis's `fig:concreteex`
comparison is checked in `Examples.lean`.

---

## 6. Capstone index

| Theorem | Module | Thesis | Hypotheses / meaning |
|---|---|---|---|
| `determinizeG_language` | `Correctness/Completeness/Main.lean` | `thm:det_correctness` (`det:1308–1313`) | finite total NBA, nonempty start, compatible strategy |
| `determinizeE_language` | same | same | identity strategy specialization |
| `exists_finite_dpa` | same | `thm:det_correctness` | finite total NBA, nonempty start; finite state type |
| `exists_finite_dpa_all` | same | same | every NBA (totalization + empty start) |
| `exists_finite_dpa_card` | same | same, size clause | explicit `(|Q|²+1)^{|Q|}` bound |
| `modular_language_of_nonempty_total` | `Modular/PoolFrom.lean` | `opt:273–276` | finite total NBA, nonempty start, `SCCPreserving` setup, any merge strategy |
| `mDPA_single_language` | `Modular/ModularLanguage.lean` | base regression gate | one-tuple setup, identity merge |
| `heuristicDPAFam_language_of_admissible` | `Modular/AdmissibleLanguage.lean` | `opt:416–617` | setup + admissible dispatch + family facts |
| `heuristicDPAFam_language_total_any` | same | same | canonical family, every NBA |
| `mDPAE_language` | `LeanNbadetExec/Exec.lean` | executable modular construction | compatible executable strategy |
| `executableHeuristic_language_generic` | `LeanNbadetExec/HeuristicComposition/Executable.lean` | executable heuristics | admissible executable dispatch |
| `executableHeuristic_language_generic_total_any` | same | same | every NBA, every admissible setup |
| `nbaToDpa_language` | `LeanNbadetExec/NbaToDpa.lean` | consumer entry point | every finite NBA, compatible strategy |
| `nbaToDpaWithOptions_language` | same | `opt:447–617` | every toggle combination |

`determinizeE_complete`/`determinizeG_complete` are the completeness halves
(`lem:dpa_to_nba`).  `determinizeE_accepts` is the soundness half
(`lem:nba_to_dpa`), derived from the modular single-tuple construction, and
`determinizeE_accepts_iff` combines the two.

---

## 7. Formalization choices and deviations

These are the places where the Lean development deliberately differs from the
literal thesis text.  They are documented here so a reader does not mistake
them for gaps.

1. **0-based ranks.**  Thesis rank `r` is stored as `r-1`; the priority is
   `2k+2` (green) / `2k+1` (red) instead of `2k` / `2k-1`.
2. **Sentinel for `A = ∅`.**  The thesis uses `|Q|+1`; the Lean model uses a
   larger sentinel and an odd priority above every genuine one, so a
   no-active-rank transition can never be the parity witness.  See the
   `prune` documentation in `Pipeline.lean`.
3. **Distinct fresh ranks.**  Left children get pairwise distinct fresh ranks
   (`det:1406–1416`) instead of one shared rank plus `normalize`; this is
   equivalent on final slices and keeps rank profiles defined on intermediate
   pre-slices.
4. **Ranked SCC setup.**  The literal unranked rejecting buffer of
   `opt:431–446` is unsound in the 0-based model (`LeanNbadetExec/ZeroRedBuffer.lean`).
   `sccSetup`/`extSetup` are the sound ranked variants; `modular_language_scc`
   refers to `sccSetup`, not to the refuted construction.
5. **Size bound.**  The delivered bound is `(|Q|²+1)^{|Q|}`, same
   `2^{O(n log n)}` class as the thesis's optimal `O(n!²)` but with a larger
   polynomial factor.  The thesis's exact bound needs the ranked-slices ↔
   ranked-Safra-trees bijection and Schewe's count; this is not formalized.
6. **Totalization.**  `totalizeStart` sends non-total transitions to a
   non-accepting `Option Q` sink; the empty-start NBA is handled by a
   one-state empty DPA.  This is why the consumer theorem needs no hypotheses.

There are no `sorry`s, custom axioms, `native_decide`, or heartbeat overrides
in the library.

---

## 8. Module ownership map

| Layer | Modules | Owns |
|---|---|---|
| Shared kernel | `Automata/*`, `Prelim/*`, `Determinize/Data*`, `RankShift`, `Pipeline`, `MergeTheory`, `Normalize*`, `PruneFacts`, `Prune/*`, `MergeTransport`, `ComponentOf`, `StateCount`, `Modular/TimeShift` | data types, step/prune/merge/normalize, transport, counting, finite filter shifts |
| Base specialization | `Correctness/ProfileTheory`, `Correctness/Profile/*`, `Correctness/RankTreeCore`, `Correctness/Hpsi`, `Correctness/Soundness*`, `Correctness/Completeness/{E0,E2,Main}`, `Correctness/Packaging`, `Correctness/ExecCorr`, `Modular/SingleBridge` | profile infrastructure, shared run-tracking/bounded-minimum/rank-prune helpers, the single-tuple derivation of the base capstones, executable correspondence |
| Abstract modular | `Modular/Setup`, `State`, `Relocate`, `Transition`, `Dpa`, `Scc`, `SccSetup`, `RegimeDefs`, `FamilyProfile`, `FamilyRegime`, `FamilyBounds`, `AnalysisDefs`, `ProfileMonoReloc`, `Lineage*`, `RunDag`, `BufferDag`, `GoodSet`, `GoodPred`, `LeftNoEntry`, `RightNoEntry`, `UnmarkedBound`, `TailEngine`, `ProfileFrom`, `ProfileMonoKNeverRed`, `EngineFrom`, `Language`, `EventFrom`, `Regime`, `Transfer`, `TailTransfer`, `PoolFrom`, `ModularLanguage` | macro-states, relocation, SCC responsibilities, shared profile infrastructure, the direct thesis correctness chain, public modular capstones |
| Plugin/store layer | `Modular/Plugin*`, `RuleDefs`, `Admissibility`, `AdmissibleLanguage`, `HeuristicFamilyDefs` | rule interfaces, dispatch, obligations-based admissibility |
| Heuristics | `Modular/DeterministicSCC`, `DeterministicCorrectness`, `BreakpointCorrectness*`, `HeuristicComposition/Generic/*`, `HeuristicComposition/AdmissibleConcrete` | deterministic-SCC and accepting-breakpoint rules, their per-tuple hooks and the family-level analysis |
| Executable refinement | `Exec*`, `LeanNbadetExec/Exec`, `LeanNbadetExec/ExecGate`, `LeanNbadetExec/HeuristicSoundness*`, `LeanNbadetExec/HeuristicComposition/Executable`, `LeanNbadetExec/NbaToDpa`, `Modular/TotalizeStart` | `Finset` mirrors, correspondence, executable capstones, consumer API |
| Tests | `LeanNbadetTests/*` | running example, strategy demos, sanity/regression checks |

### Current module notes

The module map above is the current ownership boundary.  The following are
optional reviewability improvements, not correctness obligations:

* `LeanNbadetExec/HeuristicSoundness` owns the executable rule-kind data and
  correspondence, not the abstract soundness proof (which is in
  `HeuristicComposition/Generic`).  A name such as `ExecutableFamily` would
  describe it better.
* `Modular/Correctness.lean` is a grab bag: priority/parity facts, pool
  bounds, the `TailSound`/`TailComplete` contracts, and the single-tuple
  bridge.  Splitting it would clarify ownership, but it is heavily imported
  and not required for the theorem.
* `LeanNbadetExec/ExecGate.lean` is the executable gate used by the test
  suite.  It lives in the companion so the abstract library stays free of
  `Finset`-level regression fixtures.
* The generic child-slot geometry lives in
  `HeuristicComposition/Generic/ChildSlot.lean`; the deterministic and
  breakpoint tail engines remain rule-specific on purpose.
* `Prelim/ReducedSplitTree.lean` is a small standalone conceptual formalization
  of the reduced split tree (thesis prelim); it is not imported by the proof
  chain and is retained as documentation of the prelim argument.
