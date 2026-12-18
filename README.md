# LeanNbadet

LeanNbadet is a Lean 4 formalization of determinization for nondeterministic
Büchi automata (NBA), producing deterministic parity automata (DPA).  It follows
Anton Pirogov's PhD thesis, including the modular SCC construction, alternative
merge strategies, and the deterministic-SCC and accepting-breakpoint
optimizations.

The central guarantee is **language preservation**: the constructed DPA accepts
exactly the ω-language of the input NBA.

## Supported public API

For consumers, these are the intended entry points.  The other declarations are
proof internals or advanced refinement interfaces, not the supported consumer
API.

### Choosing a merge strategy

For the canonical executable entry points, select a merge strategy by passing a
`MergeChoice` object:

- `.identity` (`MergeChoice.identity`) — identity (Muller–Schupp) merge;
- `.safra` (`MergeChoice.safra`) — Safra-emulation merge;
- `.maxCollapse` (`MergeChoice.maxCollapse`) — coarsest max-collapse merge.

These are predefined certified strategy objects, not theorem-name families.
Each `MergeChoice` supplies an executable strategy (`toStrategy`), an abstract
strategy (`toAbstract`), and the compatibility proof (`strategyCorr`), so one
object-parameterized theorem covers all three choices.  The older named
`*_identity`, `*_safra`, and `*_maxCollapse` corollaries remain available for
compatibility, but new code should pass the strategy object.

Custom strategies remain supported through the generic `EMergeStrategy`/
`MergeStrategy` pair with a `StrategyCorr` proof: use `nbaToDpa` with
`nbaToDpa_language`, or `nbaToDpaWithOptions` with
`nbaToDpaWithOptions_language`.

### Abstract theorems for ω-automata

| Result | What it gives you | Main requirements |
|---|---|---|
| `DPA` and `dpa_accepts_congr_prioSeq` | A transition-priority DPA model with min-even acceptance, plus acceptance invariance under equal priority sequences | No NBA hypotheses |
| `determinizeG_language` | The base NBA→DPA construction recognizes exactly the NBA language | Finite total NBA, nonempty start; explicit `StrategyCorr` compatibility (named variants remain for compatibility) |
| `modular_language_of_nonempty_total` | Language preservation for the modular construction with ranked responsibilities and any merge strategy | Finite total NBA, nonempty start, `SCCPreserving` setup |
| `modular_language_scc` | The canonical `sccSetup` specialization of modular correctness | Same modular hypotheses, with the canonical setup supplied |
| `heuristicDPAFam_language_of_admissible` | Language preservation for a custom per-tuple heuristic family | `SCCPreserving`, `AdmissibleFamily`, finite total NBA, nonempty start |
| `heuristicDPAFam_language_total_any` | The canonical heuristic construction for arbitrary finite NBAs, including partial transitions and empty starts | None beyond a finite NBA; totalization is built in |
| `exists_finite_dpa_all` | An equivalent DPA over a genuinely finite state type for every NBA | No totality or nonempty-start requirement |
| `exists_finite_dpa_card` | The explicit `(\|Q\|²+1)^{\|Q\|}` finite-state bound | Finite total NBA, nonempty start |

Public wrappers use `ambientDec`; callers do not need to provide a
set-nonemptiness decision procedure.

### Executable entry points

| Entry point | What it computes | Computability and certification |
|---|---|---|
| `nbaToDpaWithMerge nba merge` | The canonical modular DPA for any finite NBA, selected by a `MergeChoice` object | **Noncomputable** canonical SCC setup; use for proof-level DPA values and theorems, not `#eval`; `nbaToDpaWithMerge_language` and `nbaToDpaWithMerge_language_eq` certify correctness |
| `nbaToDpaWithOptionsAndMerge nba opts merge` | The same construction with optional deterministic-SCC and accepting-breakpoint heuristics, selected by a `MergeChoice` object | Noncomputable; `HeuristicOptions` controls each heuristic; `nbaToDpaWithOptionsAndMerge_language` and `nbaToDpaWithOptionsAndMerge_language_eq` certify correctness |
| `ConcreteNBA.checkAndMaterialize nba kind merge` | End-to-end concrete pipeline using computable SCC discovery, validation, totalization, DPA construction, and automatic materialization | Computable; returns `Except ConcreteConfigError` with `invalidSCCMap`, `inadmissibleRule`, or `fuelExhausted`; `ConstructionParams.checkAndMaterialize_language` certifies successful tables |
| `ConstructionParams.checkAndMaterialize nba params` | The same end-to-end checked pipeline for an explicitly supplied SCC map, tuple assignment, rule kinds, and merge choice | Computable; validates the supplied exact SCC map and rule admissibility before building; `checkAndMaterialize_language` certifies the returned table |
| `ConstructionParams.build` | An executable DPA from `ConcreteNBA`, an SCC map, responsibility assignment, rule kinds, and a merge choice | Computable; certification is available through `build_language`, `build_language_of_exact`, or `build_toNBA_language` |
| `ConcreteNBA.validateSCCMap` / `discoverSCCMap` | Validate a supplied SCC map by finite mutual reachability, or discover SCC classes naively | Computable; errors are returned via `Except`; `validateSCCMap_ok_exact` and `discoverSCCMap_exact` bridge to `NbaSCC` |
| `ConstructionParams.totalize` / `totalizeReuse` | Extend an explicit configuration to arbitrary partial/empty concrete NBAs, assigning the fresh rejecting sink to a standard-rule responsibility | Computable; `build_totalize_language` and `build_totalizeReuse_language` certify language preservation using `totalizeStart` |
| `ConstructionParams.materializeAuto` | The complete reachable table of a concrete build using the proved automatic fuel bound | Computable, no user fuel; `materializeAuto_ok` proves success |
| `materialize` | The complete reachable transition/priority table of a computable DPA, or `fuelExhausted` | Computable and structurally fueled; requires `DecidableEq S` and `FiniteAlphabet X`; `materialize_fintype_succeeds` proves fuel `|S|` suffices for finite `S` |
| `DpaTable.toDPA` | A finite DPA indexed by `Fin table.states.length` | Requires a valid table and `DecidableEq X`; `materialize_language` certifies it |
| `ConstructionParams.materialize_build_language` | End-to-end proof that the returned finite table recognizes the input NBA language | Requires successful materialization plus the construction's SCC/admissibility and table-correspondence hypotheses |

The generic `nbaToDpa`/`nbaToDpa_language` and
`nbaToDpaWithOptions`/`nbaToDpaWithOptions_language` interfaces remain available
for custom executable/abstract strategy pairs with a `StrategyCorr` proof.  The
compatibility corollaries `nbaToDpa_identity`, `nbaToDpa_safra`,
`nbaToDpa_maxCollapse`, `nbaToDpaWithOptions_identity`,
`nbaToDpaWithOptions_safra`, and `nbaToDpaWithOptions_maxCollapse` are retained
alongside the object-based entry points.

The checked concrete pipeline accepts arbitrary finite start/accept/successor
tables, including missing transitions and empty starts, via totalization.  It
validates SCC exactness and rule admissibility and reports failures with
`Except`; the proof-carrying `build_language*` wrappers remain available for
advanced users who want the raw non-totalized construction or explicit setup
obligations.

### Advanced and refinement APIs

`*_withDec`, `StrategyCorr`, `SetupE`, `MacroStateE`, `FamStateE`,
`familyDPAEFaithfulStrategy`, `MergeStrategy`, `EMergeStrategy`,
`MergeChoice`, and the proof-analysis modules are available for building new
constructions and refinements.  They are not necessary for the ordinary
workflows above.

The exact theorem statements and their thesis references are indexed in
[`THESIS_MAP.md`](./THESIS_MAP.md).

## Build and test

```bash
lake build
lake test
scripts/check-quality.sh
```

The default build covers both `LeanNbadet` and `LeanNbadetExec`.  The quality
script additionally checks the strict CSLib linters, text style, root
aggregators, transitive `Cslib.Init` imports, and unused imports.  It also runs
a comment/string-aware workaround audit (`scripts/check-workarounds.py`, with a
synthetic self-test) that rejects actual `sorry`/`admit`, custom axioms,
`native_decide`, heartbeat overrides, linter suppressions, and `partial`/
`unsafe` shortcuts, plus an axiom audit (`scripts/check-axioms.py`) requiring
the main theorems to use only `propext`, `Classical.choice`, and `Quot.sound`.

The library builds with **0 errors, 0 warnings, and 0 sorries**, without
`native_decide`, custom project axioms, heartbeat overrides, or linter
suppressions.  Explanatory comments and docstrings may mention those terms.

## Concrete quick start

The following input is a two-state NBA over a one-letter alphabet.  The
high-level entry point discovers its SCCs, validates the configuration, applies
totalization if needed, constructs the DPA, and materializes the complete
reachable table with the proved automatic fuel bound.

```lean
import LeanNbadetExec.Concrete.HighLevel

open LeanNbadet.Determinize

/-- A total NBA whose runs alternate between states 0 and 1. -/
def input : ConcreteNBA (Fin 2) Unit where
  start := {0}
  accept := {0}
  succ q _ := if q = 0 then {1} else {0}

def rows :=
  match input.checkAndMaterialize .standardRule .safra with
  | .ok table => table.rows
  | .error _ => []

#eval rows
```

For this input, evaluation produces the transitions `0 → 1` with priority `3`
and `1 → 0` with priority `2`.

To supply an explicit SCC map and per-responsibility rules, use
`ConstructionParams.checkAndMaterialize`; it validates the map and rule
admissibility and reports `.invalidSCCMap` or `.inadmissibleRule` via `Except`.
The lower-level construction and fueled exploration remain available
separately:

```lean
params.build input  -- compute the DPA transition and priority functions
materialize A fuel  -- explore all reachable states, given enough fuel
materializeAuto A   -- use the automatic bounded fuel for concrete builds
```

A successful materialization result (from `materialize` or the automatic
wrapper) contains:

- `table.states`: all discovered macro-states;
- `table.startIndex`: the initial state's index;
- `table.rows`: every `(source, letter, target, priority)` transition.

If the explicitly supplied fuel is insufficient, `materialize` returns
`.fuelExhausted`; a truncated DPA is never returned.  The automatic wrapper has
a proved finite-state bound, and `materialize_fintype_succeeds` proves that any
DPA with `[Fintype S]` succeeds with fuel `|S|`.  Exploration requires an
explicit `FiniteAlphabet` enumeration for the letter type.  Instances are
provided for `Bool`, `Unit`, `Fin n`, and `Option α`; other alphabet types need
an enumeration and completeness proof.  `FamStateE.view` and `FamStateE.render`
in `LeanNbadetExec/Concrete/View.lean` provide readable state output.

### What is certified

For a successful materialization:

- `materialize_ok_valid` proves that the table is duplicate-free, closed,
  complete for every enumerated letter, and sound for the source DPA;
- `DpaTable.toDPA` assembles it into a DPA indexed by
  `Fin table.states.length`;
- `DpaTable.materialize_language` proves that this indexed DPA has the source
  DPA's language;
- `ConstructionParams.materialize_build_language` composes that result with the
  concrete NBA correctness theorem;
- `ConstructionParams.checkAndMaterialize_language` certifies the complete
  checked high-level pipeline for arbitrary finite NBAs.

The shared `MergeChoice` object lives in `LeanNbadetExec/MergeChoice.lean`.
The computable input/build definitions in
`LeanNbadetExec/Concrete/Input.lean` depend only on the computable
executable-family layer and that shared object.  SCC validation/discovery lives
in `LeanNbadetExec/Concrete/SCC.lean`, totalization certification in
`LeanNbadetExec/Concrete/Totalize.lean` and
`LeanNbadetExec/Concrete/TotalizeReuse.lean`, automatic fuel and the bounded
`FamStateE` view in `LeanNbadetExec/Concrete/Auto.lean`, and the checked
end-to-end entry points in `LeanNbadetExec/Concrete/HighLevel.lean`.

The proof-carrying `build_language`, `build_language_of_exact`, and
`build_toNBA_language` interfaces retain their explicit `SCCPreserving`,
`ExactSCCMap`, and `AdmissibleKinds` obligations for advanced use.  The checked
pipeline folds totalization, SCC validation/discovery, and rule-admissibility
checking into `Except` results while reusing the same language-preservation
proofs.

## Architecture

- **`LeanNbadet/Determinize/`** — ranked slices, merge strategies, the abstract
  modular construction, the direct modular correctness proof, and the base
  one-tuple specialization.
- **`LeanNbadet/Determinize/Exec/`** — the computable base pipeline and its
  correspondence to the abstract pipeline.
- **`LeanNbadetExec/`** — executable modular/family constructions, the shared
  `MergeChoice` object, canonical consumer theorems, and the concrete
  construction/materialization driver.
- **`LeanNbadetTests/`** — worked examples, executable demonstrations, and
  regression checks.

Nothing in the abstract library imports `LeanNbadetExec`.  Executable language
correctness is obtained by refinement and priority-sequence correspondence, not
by a second determinization proof.  The heuristic family has its own
rule-specific analysis behind `AdmissibleFamily`; standard-rule tuples use the
family-level analysis described in `THESIS_MAP.md`.

## Regression coverage

- `LeanNbadetTests/ConcreteDriver.lean`: exact finite tables, every merge choice
  and rule kind, fuel exhaustion, SCC-map validation/discovery (including
  invalid maps), partial/empty NBA totalization, automatic exploration, checked
  high-level `Except` errors and end-to-end output, and certified output.
- `LeanNbadetTests/StrategySanity.lean`: four `nbautils` NBA fixtures across
  merge strategies and canonical dispatch options.
- `LeanNbadetTests/DispatchCoverage.lean`: explicit proof that canonical
  dispatch selects breakpoint, deterministic, and standard rules on suitable
  multi-state SCCs, plus optimization-disabled controls.
- `LeanNbadetTests/ApiRegression.lean`: dec-free wrappers, all three canonical
  `MergeChoice` objects through the object-argument entry points, the generic
  custom-strategy route, and legacy named-strategy API checks across abstract,
  executable, and canonical entry points.
- `LeanNbadetTests/ExecGateRegression.lean`: concrete multi-SCC gate checks
  across the three merge strategies.
- `LeanNbadetTests/ExecDemo.lean` and `ModularDemo.lean`: small executable
  demonstrations.

## Documentation guide

- [`THESIS_MAP.md`](./THESIS_MAP.md): thesis concepts, current modules,
  main theorems, and the register of deviations and implementation choices.
- [`PLAN.md`](./PLAN.md): remaining work and design constraints for future
  changes.
- [`AGENTS.md`](./AGENTS.md): build, proof, quality, dependency, and
  documentation workflow for contributors and coding agents.
