# Thesis map: construction → Lean formalization

This guide maps the thesis construction to the **current** Lean modules and
main theorems.  For usage, start with `README.md`; for remaining work, see
`PLAN.md`.  Section 6 records deviations from the thesis and implementation
choices.

Thesis references use `det:NNN` for lines in `determinization.tex` and `opt:NNN`
for lines in `optimizations.tex`.  The main determinization statement is
`thm:det_correctness` (`det:1308–1313`); the modular correctness theorem is the
unlabelled theorem at `opt:273–276`.

`Automata/` and `Prelim/` are relative to `LeanNbadet/`.  Paths such as `Data/`,
`Correctness/`, `Exec/`, and `Modular/` are relative to
`LeanNbadet/Determinize/`; `LeanNbadetExec/` paths are relative to the repository
root.

## Reading order

1. **Ranked-slice kernel:** `Data`, `Pipeline`, `MergeTheory`, `Normalize`,
   `PruneFacts`, `MergeTransport`, `ComponentOf`, and `StateCount`.
2. **Base interface:** `Correctness/ExecCorr`, `Modular/SingleBridge`, and
   `Correctness/Completeness/Main`.
3. **Modular construction:** `Modular/Setup`, `Modular/State`,
   `Modular/Relocate`, `Modular/Transition`, `Modular/Dpa`, `Modular/Scc`, and
   the direct proof chain ending in `Modular/ModularCorrectness`.
4. **Heuristics:** `Modular/DeterministicSCC`, `Modular/Plugin`,
   `Modular/Admissibility`, `Modular/AdmissibleLanguage`, and
   `Modular/HeuristicComposition/Generic`.
5. **Executable interfaces:** `Exec`, `LeanNbadetExec`, and
   `LeanNbadetExec/Concrete`.

## 1. Base NBA → DPA construction

### 1.1 Ranked slices and the transition

A macro-state is a **ranked slice**: disjoint sets with injective ranks into a
shared finite pool.  It represents a Safra-style rank tree (`det:194–211`,
`det:494–516`).  The modular component generalizes this representation by
allowing empty sets and tuples (`opt:160–168`).

| Thesis idea | Lean modules | Current role |
|---|---|---|
| Ranked slice / rank tree (`det:194–211`) | `Data/Component.lean`, `Data/RankTuple.lean` | `Component`, `RankTuple`, rank-tree operations |
| Empty-tolerant modular component (`opt:160–168`) | `Data/MComponent.lean` | `MComponent` |
| Reduced-successor `step` (`det:389–400`) | `Pipeline.lean` | left/right children, fresh-rank allocation |
| `prune`, green/red events, dominating rank (`det:402–429`) | `Pipeline.lean`, `PruneFacts.lean`, `Prune/*` | prune walk, signals, priority parity |
| `merge` (`det:1092–1255`) | `MergeTheory.lean` | `MergeSpec`, `mergeSlice`, merge laws |
| Dense `normalize` (`det:434–443`) | `Normalize.lean`, `Normalize/*` | tree-preserving dense reranking |
| Slice/component conversion (`det:445`) | `ComponentOf.lean` | abstract pre-slice/component conversion and priority bounds |
| Merge/normalize transport | `MergeTransport.lean`, `RankShift.lean` | relabelling and dense-rank arithmetic |

Priorities use 0-based internal ranks: green rank `k` emits `2k+2`, red rank `k`
emits `2k+1`.  Empty-event sentinels are above every genuine rank and emit an
odd priority.  Section 6 explains these representation choices.

### 1.2 Merge strategies

`MergeTheory.lean` defines a `MergeSpec` as a monotone grouping of adjacent
positions satisfying (`det:1139–1151`):

- **C1:** a position of rank `< k` is alone in its group;
- **C2:** a position of rank `= k` is rightmost in its group.

A `MergeStrategy` chooses a specification for each transition.  The same
parameter occurs in the abstract construction, executable construction, and
language theorems.

| Strategy | Abstract | Executable | Correspondence |
|---|---|---|---|
| Identity / Muller–Schupp | `identityMergeStrategy` | `identityEMergeStrategy` | `Packaging.strategyCorr_identity` |
| Safra emulation (`det:1273–1281`) | `safraStrategy` | `safraEMergeStrategy` | `Packaging.strategyCorr_safra` |
| Maximal collapse (`det:1262–1265`) | `maxCollapseStrategy` | `maxCollapseEMergeStrategy` | `Packaging.strategyCorr_maxCollapse` |

`StrategyCorr` is defined in `Correctness/ExecCorr.lean`.  It is the only
strategy-specific refinement obligation.

`LeanNbadetExec/MergeChoice.lean` provides the shared public `MergeChoice`
object.  Its values `MergeChoice.identity`, `MergeChoice.safra`, and
`MergeChoice.maxCollapse` are predefined certified choices, not theorem-name
families: `toStrategy` selects the executable strategy, `toAbstract` selects the
abstract strategy, and `strategyCorr` proves their compatibility.  A custom
`EMergeStrategy`/`MergeStrategy` pair with an explicit `StrategyCorr` proof
remains the generic custom-strategy route.

### 1.3 Base correctness and finiteness

The base construction is the modular construction at `ModularSetup.single`.
`Modular/SingleBridge.lean` and `Modular/Correctness/SingleBridge.lean` identify
the modular single-tuple priority sequence with `determinizeG`; the abstract
modular theorem then supplies both language directions.

| Current module | Role |
|---|---|
| `Modular/SingleBridge.lean` | `determinizeG_accepts`, `determinizeG_accepts_iff_any`, base/modular bridge |
| `Correctness/Completeness/Main.lean` | `determinizeG_complete`, `determinizeE_complete`, language equalities, finite-DPA packaging |
| `Correctness/Soundness/Basic.lean`, `Correctness/MacroStateSequence.lean` | shared run-tracking and macro-state helpers |
| `Correctness/Completeness/EventualLowerBound.lean`, `Correctness/Completeness/SliceSources.lean` | shared rank/prune/source and run-segment facts |

The principal base results are:

- `determinizeG_language` and `determinizeE_language`;
- `determinizeE_accepts_iff`, combining `lem:nba_to_dpa` and `lem:dpa_to_nba`;
- `exists_finite_dpa` for total NBAs with nonempty starts;
- `exists_finite_dpa_all` for arbitrary NBAs;
- `exists_finite_dpa_card`, with the explicit `(|Q|²+1)^{|Q|}` bound.

`StateCount.lean` counts bounded valid slices and `determinizeVFin` restricts the
construction to that finite subtype.  The formalized bound belongs to the same
`2^{O(n log n)}` class as the thesis's `O(n!²)` bound, but is weaker by an
exponential factor, not merely a polynomial one.

## 2. Modular construction

### 2.1 Responsibilities, relocation, and buffer

Each responsibility `prt i` belongs to one tuple; states outside all
responsibilities form the buffer (`opt:145–168`).  After stepping, relocation
moves states back to their owning responsibilities.  `W₀` collects buffer
successors belonging to responsibilities, `Wᵢ` collects states leaving tuple
`i`, and the buffer update uses `B°` (`opt:216–234`).

| Idea | Lean module | Current role |
|---|---|---|
| Responsibility table | `Modular/Setup.lean` | `ModularSetup`, `prt`, disjointness |
| Macro-state and buffer | `Modular/State.lean` | `MacroState`, tuple/buffer invariants |
| Tuple step and buffer image | `Modular/State.lean` | `mStep`, dense rank offsets |
| Relocation sets | `Modular/Relocate.lean` | `U`, `W0`, `Wi`, `Wall`, `Bcircle`, `Snew`, `StepState` |
| Relocation | `Modular/State.lean` | `MacroState.relocate` |
| Prune, merge, global events | `Modular/Transition/*` | `mTransition`, `mPrio`, global `G`/`R`/`k` |
| DPA packaging | `Modular/Dpa.lean` | `mInit`, `mRun`, `mDPA` |
| SCC frame | `Modular/Scc.lean` | `NbaSCC`, `SCCPreserving` |
| Canonical ranked setups | `Modular/SccSetup.lean` | `sccSetup`, `extSetup`, active/rejecting SCC data |

### 2.2 Direct modular correctness

The direct thesis chain proves `modular_language_of_nonempty_total` for every
finite total NBA with nonempty start, every SCC-preserving setup, and every
merge strategy (`opt:273–276`).

| Proof layer | Modules |
|---|---|
| Shared profile and family infrastructure | `RunStabilizationDefs`, `FamilyProfile`, `FamilySettling`, `FamilyBounds`, `AnalysisDefs`, `ProfileMonoReloc/*` |
| Run and buffer analysis | `RunTracking*`, `RunDag`, `BufferDag`, `GoodSet`, `GoodPred`, `LeftNoEntry`, `RightNoEntry`, `UnmarkedBound` |
| Shared priority, pool, and transfer conditions | `Modular/Correctness/*` |
| Direct proof analysis and stabilization | `DirectProof/*`, `ProfileConstruction`, `ProfileMonoKNeverRed`, `RunAnalysisConstruction` |
| Language/event transfer | `Language`, `EventAnalysis`, `RunStabilization`, `Transfer`, `RunTransfer` |
| Main results | `ModularCorrectness`, `ModularLanguage`, `SingleBridge` |

`ModularCorrectness.lean` contains `modular_language_of_nonempty_total` and
`modular_language_scc`.  `Modular/ModularLanguage.lean` exposes the one-tuple
regression `mDPA_single_language`.  The executable modular theorem is a refinement of this
result, not another language proof.

## 3. The two heuristics

Heuristic rules operate per tuple.  Admissibility prevents their use outside
the hypotheses required by their correctness arguments:

- `deterministicRule` requires `DeterministicOnIn` on the responsibility;
- `acceptingBreakpointRule` requires an all-accepting responsibility;
- `standardRule` is unrestricted.

### 3.1 Deterministic SCCs (`opt:548–617`)

| Idea | Lean modules |
|---|---|
| Deterministic successor geometry and shrinking tracked sets | `Modular/DeterministicSCC.lean` |
| No-split component rule and acceptance signal | `Modular/Plugin.lean`, `Modular/DeterministicCorrectness.lean` |
| Completeness-condition transfer | `Modular/HeuristicComposition/Generic/DetTransfer/*` |
| Soundness-condition analysis | `Modular/HeuristicComposition/Generic/Soundness/Analysis.lean` |

The proof uses the fixed-tracked-set/König argument.  Frozen-rank counting
handles fresh green ranks, and red/green disjointness bounds rank-zero red
events.  The generic hooks are `heuristicDetSoundnessConditionFamOfSettles` and
`heuristicDetCompletenessConditionTransferFam`.

### 3.2 Accepting-breakpoint rule (`opt:447–547`)

| Idea | Lean modules |
|---|---|
| Breakpoint rule and background store | `Modular/Plugin.lean` |
| Relocation wall, tracking, and infrastructure | `Modular/BreakpointCorrectness/Infrastructure.lean` |
| Merge/rank monotonicity, prune, and priority plumbing | `Modular/BreakpointCorrectness/Assembly.lean` |
| Completeness-condition transfer | `Modular/HeuristicComposition/Generic/BreakpointTransfer/*` |
| Soundness-condition analysis | `Modular/HeuristicComposition/Generic/Soundness/Analysis.lean` |

At a breakpoint, stored states in the responsibility are released while states
outside it remain in the background.  The rule and its store relocation are
explicit in both the abstract and executable layers.  The generic hooks are
`heuristicBreakpointSoundnessConditionFamOfSettlesAcc` and
`heuristicBreakpointCompletenessConditionTransferFam`.

### 3.3 Canonical family and admissibility

`Modular/HeuristicComposition/HeuristicFamilyDefs.lean` defines `heuristicFamily` over
`extSetup`:

- the rejecting buffer uses the standard rule;
- deterministic responsibilities use the deterministic rule;
- nondeterministic all-accepting responsibilities use the breakpoint rule;
- other responsibilities use the standard rule.

`Modular/HeuristicComposition/AdmissibleConcrete.lean` proves
`heuristicFamily_admissible`.  `Modular/Admissibility.lean` defines:

- `FamilyFacts`: tracking, reachability, and store equations;
- `RuleObligations`: structural facts required from a component rule;
- `RuleAnalysis`: the per-rule `soundnessCondition` and `completenessCondition` hooks;
- `AdmissibleFamily`: the bundled interface used by the language theorem.

`GenericHeuristic.HeuristicData` packages the setup, family, SCC preservation,
obligations, and facts for the generic analysis.  Standard-rule tuples use the
family-level analysis under `Modular/HeuristicComposition/Generic/{ProfileMono,
RankStabilization,RunAnalysis,Composition,Soundness}`.  Optimized rules use their
respective transfer directories and the shared
`Modular/HeuristicComposition/Generic/ChildSlot.lean` geometry.

The main results are:

- `heuristicDPAFam_language_of_admissible` for any admissible family;
- `heuristicDPAFam_language` for the canonical family;
- `heuristicDPAFam_language_total_any` after `totalizeStart`.

The canonical setups are `sccSetup` and `extSetup`, which keep responsibilities
in ranked tuples.  This is a representation choice, not a second construction:
`sccSetup` uses one ranked tuple per SCC, while `extSetup` places rejecting SCCs
in a final ranked tuple.

## 4. Executable construction and refinement

The abstract `Set`-based construction is noncomputable.  Executable versions
use finite tables and prove correspondence with the abstract construction.

| Layer | Modules | Current role |
|---|---|---|
| Base executable pipeline | `Exec/Core.lean`, `Exec/Strategies.lean` | `ESlice`, `determinizeE`, `determinizeG`, executable strategies |
| Base correspondence | `Correctness/ExecCorr.lean` | transition/run/priority bridges and `StrategyCorr` |
| Modular executable DPA | `LeanNbadetExec/Exec.lean` | `SetupE`, `MacroStateE`, `mDPAE`, `mDPAE_language` |
| Executable SCC gate | `LeanNbadetExec/ExecGate.lean` | `sccSetupE`, named/generic `mDPAE_language_sccE`, base/modular comparison |
| Executable family | `LeanNbadetExec/Rule.lean`, `LeanNbadetExec/ExecState.lean`, `LeanNbadetExec/ExecutableFamily/*` | `RuleKind`, `FamStateE`, rule dispatch, run correspondence |
| Executable heuristic theorem | `LeanNbadetExec/HeuristicComposition/Executable.lean` | `executableHeuristic_language_generic[_total_any]` |
| Totalization | `Modular/TotalizeStart.lean` | `totalizeStart`, rejecting sink, arbitrary-start packaging |
| Shared merge choice | `LeanNbadetExec/MergeChoice.lean` | `MergeChoice`, predefined certified objects, executable/abstract selection and `strategyCorr` |
| Canonical consumer API | `LeanNbadetExec/NbaToDpa.lean` | `nbaToDpaWithMerge`, `nbaToDpaWithOptionsAndMerge`, generic `nbaToDpa`/`nbaToDpaWithOptions`, language theorems |
| Concrete input/configuration | `LeanNbadetExec/Concrete/Input.lean` | `ConcreteNBA`, `ConstructionParams`, computable `build` and totalization parameter extensions |
| SCC validation and discovery | `LeanNbadetExec/Concrete/SCC.lean` | finite reachability, `Except`-based SCC-map validation, naive SCC discovery |
| Concrete certification | `LeanNbadetExec/Concrete/Language.lean`, `LeanNbadetExec/Concrete/Totalize.lean`, `LeanNbadetExec/Concrete/TotalizeReuse.lean` | exact-SCC certification, totalized concrete language theorems |
| Reachable-table generation | `LeanNbadetExec/Concrete/Materialize.lean`, `LeanNbadetExec/Concrete/View.lean` | fueled `materialize`, readable family-state views |
| Automatic exploration bounds | `LeanNbadetExec/Concrete/Auto.lean`, `LeanNbadetExec/Concrete/Certified.lean` | bounded finite `FamStateE` code, `materializeAuto`, finite-state fuel bound |
| Checked end-to-end API | `LeanNbadetExec/Concrete/HighLevel.lean` | configuration validation, automatic SCC discovery, checked build/materialization |
| Certified finite output | `LeanNbadetExec/Concrete/Certified.lean` | table validity, indexed DPA, output-language theorems |

### 4.1 Canonical proof-level interface

`nbaToDpaWithMerge nba merge` uses `totalizeStart` and `extSetupE`, selecting
the executable strategy with `merge.toStrategy` and certifying with
`merge.toAbstract` and `merge.strategyCorr`.
`nbaToDpaWithOptionsAndMerge nba opts merge` adds the breakpoint and
deterministic-SCC toggles for the same `MergeChoice` object.  Their pointwise
and set-level language theorems,
`nbaToDpaWithMerge_language`/`nbaToDpaWithMerge_language_eq` and
`nbaToDpaWithOptionsAndMerge_language`/`nbaToDpaWithOptionsAndMerge_language_eq`,
apply to arbitrary finite NBAs, including partial transitions and empty starts.
The three standard choices `.identity`, `.safra`, and `.maxCollapse` are
predefined certified objects, not theorem-name families; legacy named
corollaries remain for compatibility.  The generic `nbaToDpa`/`nbaToDpa_language`
and `nbaToDpaWithOptions`/`nbaToDpaWithOptions_language` interfaces remain
available for custom `EMergeStrategy`/`MergeStrategy` pairs with an explicit
`StrategyCorr` proof.

The canonical SCC setup and its finite tables use classical quotient/enumeration
machinery.  In particular, `sccSetupE`, `extSetupE`, `heuristicKindsWith`,
`nbaToDpa`, `nbaToDpaWithMerge`, `nbaToDpaWithOptions`, and
`nbaToDpaWithOptionsAndMerge` are **noncomputable**.  They provide DPA
values and correctness theorems, but are not interfaces for `#eval` or compiled
table generation.  The `Concrete` explicit-setup path below is the interface
designed for computation.

### 4.2 Computable explicit-setup interface

`ConstructionParams.build` computes `familyDPAEFaithfulStrategy` from:

- a `ConcreteNBA` successor/start/accept table and its `toNBA` view;
- a user-supplied SCC map and SCC-to-responsibility map;
- one `RuleKind` per responsibility;
- a `MergeChoice` object (`.identity`, `.safra`, or `.maxCollapse`).

`Concrete/Input.lean` uses the shared `LeanNbadetExec/MergeChoice.lean` object
and depends only on the computable executable-family definitions; concrete
language certification lives in `Concrete/Language.lean`,
`Concrete/Totalize.lean`, and `Concrete/TotalizeReuse.lean`.  The advanced
certification wrappers retain their explicit hypotheses:

- `build_language` takes table correspondence proofs (`hstart`, `hδ`, `hF`),
  `SCCPreserving`, `AdmissibleKinds`, a nonempty start, and total transitions;
- `build_language_of_exact` uses `ExactSCCMap` and
  `exactSCCMap_sccPreserving` to obtain the SCC-preservation hypothesis;
- `build_toNBA_language` certifies directly against the table's own `toNBA`
  view, avoiding separate table-correspondence arguments;
- `build_totalize_language` and `build_totalizeReuse_language` lift exact maps
  and admissible rules to totalized state spaces using `totalizeStart`
  correctness; the latter reuses a standard-rule responsibility for the fresh
  rejecting sink.

Computable SCC validation and naive discovery live in `Concrete/SCC.lean`:
`validateSCCMap` checks the exact mutual-reachability fibers and returns
`Except`, while `discoverSCCMap` groups mutual-reachability classes; their
bridge theorems target `NbaSCC` via `Quiver.Path`.  The checked end-to-end API
in `Concrete/HighLevel.lean` validates SCC exactness and rule admissibility via
`Except ConcreteConfigError`, applies totalization, constructs the DPA, and
materializes it automatically.  `ConcreteNBA.checkAndMaterialize` uses
`discoverSCCMap` when no explicit map is supplied; explicit `SCCPreserving` and
`AdmissibleKinds` interfaces remain available for advanced use.

`materialize A fuel` requires `[DecidableEq S]` and `[FiniteAlphabet X]`, not
`Fintype S`.  `FiniteAlphabet` supplies an explicit list and completeness proof;
instances currently exist for `Bool`, `Unit`, `Fin n`, and `Option α`.  A new
alphabet type needs its own instance—there is no generic `Fintype` instance.

Materialization returns `.ok table` only after processing every discovered state
under every enumerated letter, and returns `.fuelExhausted` otherwise.  The
root-namespace theorem `materialize_ok_valid` proves `DpaTable.Valid` for a
successful result.  `DpaTable.toDPA` additionally requires `[DecidableEq X]`
and a validity proof, and assembles `DPA (Fin table.states.length) X`.
For an arbitrary DPA with `[Fintype S]`, `materialize_fintype_succeeds` proves
that fuel `Fintype.card S` suffices; `materializeAutoFinite` is the
no-manual-fuel wrapper.  For concrete family states,
`FamStateE.boundedCode` injects the reachable bounded code into a finite type,
yielding the explicit automatic fuel used by `ConstructionParams.materializeAuto`
and the success theorem `ConstructionParams.materializeAuto_ok`.

The output certifications are:

- `DpaTable.toDPA_run` and `toDPA_prioSeq`: exact run/priority correspondence;
- `DpaTable.toDPA_language`: indexed-DPA language equals source-DPA language;
- `DpaTable.materialize_language`: the same result for successful exploration;
- `ConstructionParams.materialize_build_language`: the returned finite table
  recognizes the input NBA language;
- `ConstructionParams.checkAndMaterialize_language`: the checked high-level
  output table recognizes the input NBA language.

Explicitly fueled `materialize` remains safe under any fuel: insufficient fuel
produces `.fuelExhausted`, never a truncated DPA.  The automatic wrappers use
proved finite-state bounds rather than an arbitrary constant.

## 5. Main theorem index

| Theorem | Module | Meaning |
|---|---|---|
| `determinizeG_language` | `Correctness/Completeness/Main.lean` | Base language equality for a compatible merge strategy |
| `determinizeE_language` | same | Identity-strategy specialization |
| `exists_finite_dpa_all` | same | Equivalent finite DPA for every NBA |
| `exists_finite_dpa_card` | same | Explicit `(\|Q\|²+1)^{\|Q\|}` bound |
| `modular_language_of_nonempty_total` | `Modular/ModularCorrectness.lean` | Modular correctness for every SCC-preserving setup |
| `modular_language_scc` | same | Canonical `sccSetup` specialization |
| `mDPA_single_language` | `Modular/ModularLanguage.lean` | One-tuple modular regression |
| `heuristicDPAFam_language_of_admissible` | `Modular/AdmissibleLanguage.lean` | Language correctness for any admissible heuristic family |
| `heuristicDPAFam_language` | same | Canonical `extSetup`/`heuristicFamily` correctness |
| `heuristicDPAFam_language_total_any` | same | Canonical family after totalization |
| `mDPAE_language` | `LeanNbadetExec/Exec.lean` | Executable modular refinement |
| `mDPAE_language_sccE` | `LeanNbadetExec/ExecGate.lean` | Executable `sccSetupE` specialization |
| `mDPAE_language_eq_determinizeG` | same | Modular/base executable language comparison |
| `executableHeuristic_language_generic` | `LeanNbadetExec/HeuristicComposition/Executable.lean` | Executable admissible-family correctness |
| `executableHeuristic_language_generic_total_any` | same | Totalized executable heuristic correctness |
| `nbaToDpaWithMerge_language` | `LeanNbadetExec/NbaToDpa.lean` | Canonical `MergeChoice`-object correctness for every finite NBA |
| `nbaToDpaWithMerge_language_eq` | same | Set-level language equality for `nbaToDpaWithMerge` |
| `nbaToDpaWithOptionsAndMerge_language` | same | Object-selected correctness for every heuristic-toggle combination |
| `nbaToDpaWithOptionsAndMerge_language_eq` | same | Set-level language equality for `nbaToDpaWithOptionsAndMerge` |
| `nbaToDpa_language` | same | Generic custom-strategy consumer correctness for every finite NBA |
| `nbaToDpaWithOptions_language` | same | Generic custom-strategy correctness for every heuristic-toggle combination |
| `ConstructionParams.build_language` | `LeanNbadetExec/Concrete/Language.lean` | Certified explicit-setup concrete construction |
| `ConstructionParams.build_language_of_exact` | same | Concrete correctness from an exact SCC map |
| `ConstructionParams.build_toNBA_language` | same | Concrete correctness against `ConcreteNBA.toNBA` |
| `ConstructionParams.build_totalize_language` | `LeanNbadetExec/Concrete/Totalize.lean` | Totalized concrete correctness for partial/empty inputs |
| `ConstructionParams.build_totalizeReuse_language` | `LeanNbadetExec/Concrete/TotalizeReuse.lean` | Fixed-tuple totalized concrete correctness |
| `ConcreteNBA.validateSCCMap_ok_exact` | `LeanNbadetExec/Concrete/SCC.lean` | Validated SCC labels are exact for `NbaSCC` |
| `ConcreteNBA.discoverSCCMap_exact` | same | Discovered SCC labels are exact for `NbaSCC` |
| `materialize_fintype_succeeds` | `LeanNbadetExec/Concrete/Certified.lean` | Fuel `\|S\|` suffices for finite-state DPAs |
| `ConstructionParams.materializeAuto_ok` | `LeanNbadetExec/Concrete/Auto.lean` | Automatic concrete materialization always succeeds |
| `materialize_ok_valid` | `LeanNbadetExec/Concrete/Certified.lean` | Successful exploration yields a complete, sound, closed table |
| `DpaTable.toDPA_language` | same | Indexed table DPA preserves the source-DPA language |
| `DpaTable.materialize_language` | same | Successful materialization preserves the source-DPA language |
| `ConstructionParams.materialize_build_language` | same | Materialized concrete output preserves the input-NBA language |
| `ConstructionParams.checkAndMaterialize_language` | `LeanNbadetExec/Concrete/HighLevel.lean` | Checked end-to-end concrete output preserves the input-NBA language |

The canonical executable strategy interface is object-based: pass a
`MergeChoice` value to `nbaToDpaWithMerge` or
`nbaToDpaWithOptionsAndMerge`.  The values `.identity`, `.safra`, and
`.maxCollapse` are predefined certified objects, not theorem-name families; the
generic `nbaToDpa`/`nbaToDpa_language` and
`nbaToDpaWithOptions`/`nbaToDpaWithOptions_language` theorems remain the route
for custom `EMergeStrategy`/`MergeStrategy` pairs with `StrategyCorr`.  Legacy
named specializations (`*_identity`, `*_safra`, `*_maxCollapse`) remain for
compatibility.  Public abstract and executable family entry points use
`ambientDec`; explicit decision-procedure refinement forms remain under
`*_withDec` names and `pluginDPAFamFaithfulWithDec`.

## 6. Formalization deviations and implementation choices

This section records choices that change the thesis's representation, strengthen
or weaken a theorem hypothesis, handle a degenerate case, or package the
construction for Lean and executable use.  It intentionally does not repeat the
construction itself.  In addition to `det:` and `opt:`, `prelim:NNN` refers to a
line in `preliminaries.tex`.

### 6.1 Representation and construction differences

- **Shared macro-state representation.**  One generalized component type covers
  the base and modular constructions: ranks are injective into a shared pool.
  The base construction's bijection, root, and density properties are proved,
  but are required only by lemmas that use them; they are not fields of the
  generalized component type.  Rank trees may be forests, and `normalize` is a
  tree-preserving dense rerank rather than a flat sort.

- **0-based positions, ranks, and priorities.**  Thesis rank `r` is stored as
  `r-1`.  Green rank `k` emits `2k+2` and red rank `k` emits `2k+1`, preserving
  the thesis's red-below-green order at every rank (`det:196–197`,
  `det:428–429`).  The encoding is uniform across the base, modular, plugin,
  and executable layers.

- **Empty-event sentinels.**  The thesis uses `k = |Q|+1` when no rank is green
  or red (`det:426–429`).  The base pipeline uses `domRank = 2|Q|+1`; the modular
  transition uses `s.stepPool + σ.m + 1`; run-transfer arguments use
  `rankBound Q σ = 2|Q|+1 + 3(σ.m+1)(|Q|+1) + 1`.  Each sentinel is above every
  genuine event rank and emits an odd priority, so a default transition cannot
  be the parity witness.

- **Dense fresh-rank packing.**  The thesis allows any fresh rank above the
  existing pool.  Lean instead packs fresh ranks densely: tuple `i`'s children
  start at `poolSize + Σ_{j<i} arityⱼ` (`MacroState.offset`, `MComponent.step`).
  This keeps the rank blocks disjoint and compact without changing their order.
- **Distinct left-child ranks.**  Left children receive pairwise-distinct fresh
  ranks immediately, rather than sharing a fresh rank and being separated later
  by `normalize`.  The thesis permits this equivalent formulation
  (`det:1406–1416`); it keeps rank profiles defined on intermediate pre-slices.

- **Noncomputable specifications.**  `parent`, `leftBound`, `subtree`, and
  `idxOf` use classical choice as mathematical specifications.  Executable
  mirrors instead operate on normalized dense ranks.

- **Partial NBAs and empty starts.**  Base theorems expose `htrans`/`htotal`;
  `htrans_of_total` discharges the transition hypothesis for total NBAs.
  `totalize` and `totalizeStart` add a rejecting sink, and the empty-start case
  has a one-state odd-priority DPA.  Consequently `nbaToDpa` and
  `exists_finite_dpa_all` need no totality or nonempty-start hypothesis.  The
  computable concrete driver packages the same totalization for arbitrary
  finite tables (assigning the fresh rejecting sink to a standard-rule
  responsibility) and exposes the high-level checked entry points; the original
  total/nonempty proof-carrying wrappers remain available.

- **State bound.**  `StateCount.lean` proves `(|Q|²+1)^{|Q|}`, packaged by
  `exists_finite_dpa_card`.  This belongs to the same `2^{O(n log n)}` class as
  the thesis's optimal `O(n!²)` bound but is weaker by an exponential factor.
  The sharper bound would require the ranked-slices/ranked-Safra-trees bijection
  and Schewe's counting argument (`det:1308–1313`).

- **Ranked rejecting buffer.**  The thesis discusses an unranked buffer at
  `opt:431–446`.  The canonical Lean setup uses ranked tuples instead:
  `extSetup` assigns all rejecting SCCs to one final ranked tuple.  The direct
  modular construction treats it as a ranked buffer; the heuristic family uses
  the standard rule there and the background store for breakpoint relocation.
  `sccSetup` is the one-ranked-tuple-per-SCC variant referenced by
  `modular_language_scc`.

- **Obligations-based admissibility.**  `RuleObligations` records structural
  facts such as step image, store relocation, rank origin, and prune signals.
  `RuleAnalysis` records per-rule soundness-condition and completeness-condition
  transfer; `AdmissibleFamily` bundles these with `FamilyFacts`.
  `AdmissibleRuleCases` constructs the concrete three-rule instance but is not
  the language theorem's hypothesis.  Canonical admissibility is proved by
  `heuristicFamily_admissible` in
  `Modular/HeuristicComposition/AdmissibleConcrete.lean`.

- **Breakpoint and deterministic rules.**  `RuleKind` contains exactly
  `standardRule`, `deterministicRule`, and `acceptingBreakpointRule`.  The
  accepting rule uses acceptance-aware green signals, the stepped background
  store, and relocation wall `W₀` (`opt:447–547`).  The deterministic rule skips
  the left/right split, inherits ranks, and marks ranks green when their set
  contains an accepting state (`opt:548–617`).  Their soundness and
  completeness analyses remain separate because their obligations differ.

- **Universal `SCCPreserving`.**  The predicate quantifies over all SCCs,
  including unreachable ones.  This is stronger than the obligation for a single
  accepting run and keeps setups independent of a chosen run.

- **Packaging additions.**  `totalize`/`totalizeStart`, the empty-start DPA,
  `exists_finite_dpa_all`, and `determinizeE_run_length_le` (run-slice length at
  most `|Q|`) are corollaries not stated explicitly in the thesis.
  `LeanNbadetExec/Concrete` adds explicit-setup computation, computable SCC
  validation/discovery, totalization for arbitrary finite inputs, bounded
  automatic materialization, checked end-to-end configuration errors, and
  certified finite-table output.  Public family theorems hide the
  set-nonemptiness decision procedure with `ambientDec`; canonical executable
  entry points take the shared `MergeChoice` object whose predefined
  `.identity`, `.safra`, and `.maxCollapse` values are certified strategies,
  while legacy named corollaries remain for compatibility.  Explicit-`dec`
  refinement forms use `*_withDec` and `pluginDPAFamFaithfulWithDec`.

- **Thesis figure caption.**  For the running example, the formal green set also
  contains fresh rank `7`, although the informal caption says `G = {2,6}`.
  This follows the formal definition at `det:421–422`; the dominating rank is
  unaffected.  `Examples.lean` documents the computation.

- **Module and declaration names.**  `Correctness/MacroStateSequence.lean`
  describes the ranked-slice macro-state
  sequence at `det:1428–1448`.  `Completeness/EventualLowerBound.lean`,
  `Completeness/SliceSources.lean`, `Soundness/BoundedMinimum.lean`, and
  `Modular/DirectProof.lean` contain the direct modular analysis for
  `opt:273–276`.  `GoodPieces` is thesis-grounded, matching the good set of
  `def:dpanbadefs` and `lem:goodpieces` (`det:1691–1874`).  The child-slot
  declarations `mergedRightChildSlot`, `mergedRightChildFinalCompSlot`,
  `mergedRightChildSlotOrDefault`, `mergedLeftChildSlot`, and
  `mergedLeftChildFinalCompSlot` (and their `heuristic*` versions) name the
  merge-spec groups containing the surviving weakened right- and left-child
  entries.  `SoundnessCondition`/`CompletenessCondition` (and their family
  versions) name the eventual soundness and completeness transfer conditions
  after a fixed start time.

## 7. Module ownership map

| Layer | Current modules | Ownership |
|---|---|---|
| Shared kernel | `Automata/*`, `Prelim/Konig.lean`, `Data*`, `Pipeline`, `MergeTheory`, `Normalize*`, `Prune*`, `MergeTransport`, `ComponentOf`, `RankShift`, `StateCount` | automata, König lemma, ranked slices, pipeline, transport, finite counting |
| Base specialization | `Correctness/*`, `Exec/*`, `Modular/SingleBridge` | base correspondence, language packaging, finite-DPA results |
| Abstract modular | `Modular/Setup` through `ModularCorrectness`, excluding the heuristic subtrees | modular states, relocation, direct correctness |
| Plugin and heuristic layer | `Modular/Plugin*`, `Modular/RuleDefs`, `Modular/Admissibility`, `Modular/AdmissibleLanguage`, `Modular/Deterministic*`, `Modular/BreakpointCorrectness*`, `Modular/HeuristicComposition/*` | rules, stores, admissibility, heuristic analysis |
| Executable companion | `LeanNbadetExec/*` | shared `MergeChoice` object, executable modular/family mirrors, and canonical consumer theorems |
| Concrete driver | `LeanNbadetExec/Concrete/*` | computable input, SCC validation/discovery, totalization, bounded exploration, checked end-to-end construction, certified finite output |
| Regressions and demos | `LeanNbadetTests/*` | worked examples, fixture checks, API/strategy regressions, and canonical dispatch and materialization regressions |
