# LeanNbadet

LeanNbadet is a Lean 4 formalization of determinization for nondeterministic
Büchi automata (NBA), producing deterministic parity automata (DPA).  It follows
Anton Pirogov's PhD thesis, including the modular SCC construction, alternative
merge strategies, and the deterministic-SCC and accepting-breakpoint
optimizations.

The central guarantee is **language preservation**: the constructed DPA accepts
exactly the ω-language of the input NBA.

## What is included

| Area | Result |
|---|---|
| Base construction | Ranked-slice pipeline `step → prune → merge → normalize`, with base language correctness derived from the one-tuple modular construction |
| Modular construction | Language correctness for finite total NBAs with nonempty starts, any SCC-preserving setup, and any merge strategy |
| Merge strategies | Identity/Muller–Schupp, Safra emulation, and maximal collapse, each with an executable counterpart |
| Heuristics | Deterministic-SCC and accepting-breakpoint rules under an explicit admissibility interface |
| Arbitrary NBAs | Canonical totalized constructions and an unconditional equivalent finite-DPA existence theorem |
| State bound | An explicit `(\|Q\|²+1)^{\|Q\|}` bound, hence `2^{O(n log n)}` states |
| Concrete execution | A computable explicit-setup driver that can enumerate the complete reachable DPA transition/priority table |

The exact theorem statements and their thesis references are indexed in
[`THESIS_MAP.md`](./THESIS_MAP.md).

## Choosing an interface

There are three layers, intended for different uses:

| Interface | Purpose | Computability |
|---|---|---|
| `LeanNbadet` | Abstract mathematical constructions and correctness theorems | Uses `Set` and classical choice; not intended for evaluation |
| `nbaToDpa`, `nbaToDpaWithOptions` | Canonical construction with automatic SCC setup and language theorems for arbitrary finite NBAs | Proof-oriented: the canonical SCC setup is noncomputable |
| `LeanNbadetExec/Concrete` | Running a concrete NBA with a supplied SCC mapping and construction parameters | Computable; produces an explicit finite table when exploration reaches closure |

The concrete driver is the right choice when the goal is to **run the
construction and inspect the resulting DPA**.  The canonical wrappers remain
useful when the goal is a theorem about an arbitrary NBA without supplying SCC
data.

### Merge strategies and public wrappers

Identity, Safra, and max-collapse are the primary named strategy choices.
Use the specialized corollaries when one of those three strategies is needed:
`nbaToDpa_identity`, `nbaToDpa_safra`, and `nbaToDpa_maxCollapse` (plus the
`*_language_eq_*` set-level forms) for the canonical construction;
`nbaToDpaWithOptions_identity`, `nbaToDpaWithOptions_safra`, and
`nbaToDpaWithOptions_maxCollapse` for the optional-heuristic wrapper; and the
corresponding `*_identity`, `*_safra`, and `*_maxCollapse` corollaries for the
abstract heuristic family, modular, and executable heuristic theorems.  These
wrappers select the paired executable/abstract strategy and its
`StrategyCorr` proof internally.  The generic `*_language` theorems taking a
strategy pair and `StrategyCorr` remain available for custom refinement proofs.

Public abstract and executable theorem entry points use `ambientDec` and do
not expose the set-nonemptiness decision argument.  For example,
`heuristicDPAFam_language nba σs w hne htotal` and
`pluginDPAFamFaithful p nba σs` require no `dec` parameter.  The explicit
`*_withDec` theorem variants and `pluginDPAFamFaithfulWithDec` remain available
for refinement-level proofs.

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
the main capstones to use only `propext`, `Classical.choice`, and `Quot.sound`.

The library builds with **0 errors, 0 warnings, and 0 sorries**, without
`native_decide`, custom project axioms, heartbeat overrides, or linter
suppressions.  Explanatory comments and docstrings may mention those terms.

## Concrete quick start

The following input is a two-state NBA over a one-letter alphabet.  The supplied
SCC map puts both states in one SCC and assigns that SCC to responsibility tuple
`0`.

```lean
import LeanNbadetExec.Concrete.Certified

open LeanNbadet.Determinize

/-- A total NBA whose runs alternate between states 0 and 1. -/
def input : ConcreteNBA (Fin 2) Unit where
  start := {0}
  accept := {0}
  succ q _ := if q = 0 then {1} else {0}

/-- One SCC, one responsibility, standard rule, Safra merging. -/
def params : ConstructionParams (Fin 2) Unit 1 where
  sccOf := fun _ => ()
  tupleOfScc := fun _ => 0
  kinds := fun _ => .standardRule
  merge := .safra

/-- The computable DPA before finite-table materialization. -/
def A := params.build input

/-- Rows of the complete reachable DPA, or no rows if fuel is insufficient. -/
def rows :=
  match materialize A 2 with
  | .ok table => table.rows
  | .fuelExhausted => []

#eval rows
```

For this input, evaluation produces the transitions `0 → 1` with priority `3`
and `1 → 0` with priority `2`.

Construction and table materialization are deliberately separate:

```lean
params.build input  -- compute the DPA transition and priority functions
materialize A fuel  -- explore all reachable states, given enough fuel
```

A successful `materialize` result contains:

- `table.states`: all discovered macro-states;
- `table.startIndex`: the initial state's index;
- `table.rows`: every `(source, letter, target, priority)` transition.

If the fuel is insufficient, the result is `.fuelExhausted`; a truncated DPA is
never returned.  Exploration requires an explicit `FiniteAlphabet` enumeration
for the letter type.  Instances are provided for `Bool`, `Unit`, `Fin n`, and
`Option α`; other alphabet types need an enumeration and completeness proof.
`FamStateE.view` and `FamStateE.render` in
`LeanNbadetExec/Concrete/View.lean` provide readable state output.

### What is certified

For a successful materialization:

- `materialize_ok_valid` proves that the table is duplicate-free, closed,
  complete for every enumerated letter, and sound for the source DPA;
- `DpaTable.toDPA` assembles it into a DPA indexed by
  `Fin table.states.length`;
- `DpaTable.materialize_language` proves that this indexed DPA has the source
  DPA's language;
- `ConstructionParams.materialize_build_language` composes that result with the
  concrete NBA correctness theorem.

`ConstructionParams.build` does not check SCC exactness or rule admissibility.
The computable input/build definitions in `LeanNbadetExec/Concrete/Input.lean`
depend only on the computable executable-family layer; strategy
correspondence, SCC-map certification, and concrete language theorems live in
`LeanNbadetExec/Concrete/Language.lean` and are re-exported by
`LeanNbadetExec/Concrete/Certified.lean`.  Certification requires
`SCCPreserving` (or `ExactSCCMap` for `build_language_of_exact`),
`AdmissibleKinds`, a nonempty start set, and total NBA transitions.
`build_language` also takes table-correspondence proofs;
`build_toNBA_language` certifies directly against the table's own `toNBA` view.
Computation itself does not depend on these proofs.

Partial-transition totalization and empty-start handling are available on the
canonical proof-level wrappers, but are not folded into the computable concrete
driver.  Output-language theorems are conditional on successful exploration: no
sufficient-fuel bound or unconditional termination theorem is provided.

## Architecture

- **`LeanNbadet/Determinize/`** — ranked slices, merge strategies, the abstract
  modular construction, the direct modular correctness proof, and the base
  one-tuple specialization.
- **`LeanNbadet/Determinize/Exec/`** — the computable base pipeline and its
  correspondence to the abstract pipeline.
- **`LeanNbadetExec/`** — executable modular/family constructions, canonical
  consumer theorems, and the concrete construction/materialization driver.
- **`LeanNbadetTests/`** — worked examples, executable demonstrations, and
  regression checks.

Nothing in the abstract library imports `LeanNbadetExec`.  Executable language
correctness is obtained by refinement and priority-sequence correspondence, not
by a second determinization proof.  The heuristic family has its own
rule-specific analysis behind `AdmissibleFamily`; standard-rule tuples use the
family-level analysis described in `THESIS_MAP.md`.

## Regression coverage

- `LeanNbadetTests/ConcreteDriver.lean`: exact finite tables, every merge choice
  and rule kind, fuel exhaustion, invalid configurations, and certified output.
- `LeanNbadetTests/StrategySanity.lean`: four `nbautils` NBA fixtures across
  merge strategies and canonical dispatch options.
- `LeanNbadetTests/DispatchCoverage.lean`: explicit proof that canonical
  dispatch selects breakpoint, deterministic, and standard rules on suitable
  multi-state SCCs, plus optimization-disabled controls.
- `LeanNbadetTests/ApiRegression.lean`: dec-free wrapper and named-strategy API
  checks across abstract, executable, and canonical entry points.
- `LeanNbadetTests/ZeroRedBufferRegression.lean`: machine-checked refutation of
  the unranked rejecting-buffer obligation.
- `LeanNbadetTests/ExecGateRegression.lean`: concrete multi-SCC gate checks
  across the three merge strategies.
- `LeanNbadetTests/ExecDemo.lean` and `ModularDemo.lean`: small executable
  demonstrations.

## Dependencies

The Lake files are authoritative:

| Dependency | Current pin | Source of truth |
|---|---|---|
| Lean | `leanprover/lean4:v4.37.0` | `lean-toolchain` |
| CSLib | `v4.37.0` (`563b555c8d96cd552e9943adf7bf560801c12603`) | `lakefile.toml`, `lake-manifest.json` |
| mathlib | `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) | `lake-manifest.json` |

Dependency update and cache discipline is documented in
[`AGENTS.md`](./AGENTS.md).

## Documentation guide

- [`THESIS_MAP.md`](./THESIS_MAP.md): thesis concepts, current modules,
  capstone theorems, and the register of deviations and implementation choices.
- [`PLAN.md`](./PLAN.md): remaining work and design constraints for future
  changes.
- [`AGENTS.md`](./AGENTS.md): build, proof, quality, dependency, and
  documentation workflow for contributors and coding agents.
