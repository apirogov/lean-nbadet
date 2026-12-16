# Design decisions and deviations from the thesis

This file records the project's standing design decisions and the places where
the Lean formalization deliberately differs from Pirogov's thesis.  Lean
sources cite the short tags `D1`, `D4/D11`, `D6`, and so on; those tags are
defined here.

Thesis locations use the project's citation prefixes: `det:NNN` is a line in
`determinization.tex`, `opt:NNN` in `optimizations.tex`, and `prelim:NNN` in
`preliminaries.tex`.  The current module map is in `THESIS_MAP.md`.

## Design decisions (D0–D12)

| # | Decision |
|---|---|
| D0 | cslib is a pinned git dependency at commit `e806c8e639ed114bae022841ee2a3e92c0082dbe` (`lakefile.toml`, `lake-manifest.json`).  `README.md` summarizes the current pins and `AGENTS.md` gives the update procedure. |
| D1 | The DPA uses a **transition-based** priority `prio : state → letter → ℕ`, matching the determinization chapter (`det:445–448`) rather than the state-based definition of the preliminaries. |
| D2 | Acceptance is **min-even**: a run is accepting iff the minimum priority occurring infinitely often is even.  It is stated over unbounded `ℕ`; no boundedness is assumed. |
| D3 | NBA transitions use cslib's relation-based `NA`; no completeness preprocessing is used. |
| D4/D11 | One generalized macro-state type (`Component`, ranks injective into a shared pool) covers both the single-slice construction and the modular one (`opt:160–168`).  The basic construction's extras (rank bijection, `poolSize = arity`, root at the rightmost position) are hypotheses where needed, not type constraints. |
| D5 | The rank tree may be a **forest**: the rightmost position can be a rootless sibling (`parent = none`).  `normalize` is the tree-preserving dense rerank (`det:434–443`), not a flat sort. |
| D6 | `step` gives left children **pairwise-distinct** fresh ranks (`poolSize + n` for position `n`), instead of the thesis's literal all-`n+1`.  The thesis sanctions the equivalence at `det:1406–1416`. |
| D7 | `merge` defaults to the identity (Muller–Schupp); the nondeterministic choice is exposed as a pluggable strategy.  Safra emulation and maximal collapse are the other instances. |
| D8 | Executable `Finset` mirrors live in `Determinize/Exec/` and `LeanNbadetExec/` and are bridged back to the abstract construction.  The `Set` level itself is noncomputable.  `LeanNbadetExec/Concrete/` adds explicit-setup computation and fueled finite-table materialization. |
| D9 | König's lemma is proved from scratch (`Prelim/Konig.lean`). |
| D10 | cslib is used read-only; missing notions are defined in `LeanNbadet`. |
| D12 | Lean-specific choices are explained in the module headers. |

## Deviations, with reasons

- **0-based positions and ranks.**  The thesis numbers ranks from 1
  (`det:196–197`); the formalization stores rank `r` as `r-1` and positions
  from 0.  This avoids off-by-one shifts in every definition.  Consequences are
  documented at each formula that changes shape, especially the priority
  encoding below.

- **0-based priority encoding.**  The thesis formula `2k`/`2k−1`
  (`det:428–429`) is translated to internal 0-based ranks as green `2k+2`,
  red `2k+1`.  Rank `0` therefore emits green priority `2` and red priority
  `1`, preserving the thesis order (red immediately below green at each rank).
  This encoding is used uniformly by the base pipeline, the modular
  transition, the plugin families, and the executable mirror.

- **Sentinel for `A = ∅`.**  When no rank is green or red the thesis uses
  `k = |Q|+1` and an odd default priority (`det:426–429`).
  - The base pipeline uses the sentinel `domRank = 2|Q|+1`, strictly above
    every genuine rank in the 0-based model.
  - The modular transition uses `s.stepPool + σ.m + 1`, strictly above every
    genuine event rank for general tuple count `m`.
  - Tail arguments use the uniform bound
    `rankBound Q σ = 2|Q|+1 + 3(σ.m+1)(|Q|+1) + 1` (see `mK_run_le`).
  In all cases the default priority is odd and cannot be the parity witness;
  the different numeric choices only reflect the different rank pools.

- **Fresh-rank allocation.**  The thesis prescribes only "some fresh rank
  higher than all currently assigned ranks" (`opt:232–233`).  The formalization
  packs the fresh ranks densely: tuple `i`'s left children take the block
  starting at `poolSize + Σ_{j<i} arityⱼ` (`MacroState.offset`,
  `MComponent.step`).  Dense packing makes the blocks disjoint and keeps the
  rank pool compact; any other injective, above-the-pool allocation would be
  equally faithful.

- **Distinct fresh ranks (D6).**  The thesis's literal construction may reuse
  the same fresh rank for several left children; the formalization assigns
  distinct fresh ranks.  The thesis notes the two formulations are equivalent
  (`det:1406–1416`); distinctness makes the rank bookkeeping injective by
  construction.

- **Noncomputable specifications.**  `parent`, `leftBound`, `subtree`, and
  `idxOf` pick witnesses with classical choice; they are specifications, not
  executable code.  The executable mirror works with normalized dense ranks,
  so no executable version of these is needed.

- **Non-total NBAs and empty starts.**  The successor construction can reach a
  level where every set has empty `x`-image; the thesis does not discuss this
  degenerate case.  The base theorems carry `htrans`/`htotal` hypotheses,
  which are theorems for total NBAs (`htrans_of_total`).  The packaging layer
  adds an absorbing non-accepting sink (`totalize`, language-preserving) or
  returns the one-state odd-priority DPA for an empty start.  The consumer
  entry point `nbaToDpa` uses `totalizeStart`, and
  `exists_finite_dpa_all` is unconditional.  The computable concrete driver is
  separate: its certified wrappers currently require a nonempty start and total
  transitions rather than invoking the noncomputable canonical totalization.

- **State bound.**  The formalized bound is `(|Q|²+1)^{|Q|}` instead of the
  thesis's optimal `O(n!²)` (`det:1308–1313`): same `2^{O(n log n)}` class,
  but weaker by an exponential rather than merely polynomial factor.  The
  literal `n!²` would require the ranked-slices
  ↔ ranked-Safra-trees isomorphism and Schewe's counting argument.  The bound
  is stated in `StateCount.lean` and packaged by `exists_finite_dpa_card` in
  `Correctness/Completeness/Main.lean`.

- **Ranked rejecting buffer (thesis deviation).**  The thesis keeps rejecting
  SCCs in an *unranked* buffer (`opt:431–446`).  In the 0-based rank model that
  literal construction is unsound: when the active rank pool becomes empty,
  the fresh rank of a re-imported buffer state is `0`, which can create a
  spurious green/red rank-`0` alternation.  `LeanNbadetExec/ZeroRedBuffer.lean`
  contains a kernel-checked three-state counterexample in which the unranked
  construction accepts a word outside the NBA language.

  The sound formal construction assigns all rejecting SCCs to one final ranked
  tuple (`extSetup`).  The direct modular construction treats it as a ranked
  buffer; the heuristic family applies the standard rule to that tuple and uses
  the background store needed for breakpoint relocation.  This is a
  representation-driven deviation, not a change to the intended accepting
  language.  `sccSetup` is the one-ranked-tuple-per-SCC canonical setup; it is
  a sound ranked variant, not the thesis's literal unranked construction.
  `modular_language_scc` refers to `sccSetup`.

- **Admissibility is obligations-based.**  A deterministic rule is used only
  on a responsibility that is deterministic on its inside successors, and an
  accepting-breakpoint rule only on an all-accepting responsibility.
  `RuleObligations` records the rule-generic structural facts (step image,
  store relocation, rank origin, prune signals) and `RuleAnalysis` records the
  per-rule tail-soundness and completeness-transfer conclusions;
  `AdmissibleFamily` bundles these with the store-parametric `FamilyFacts`
  hook.  The closed `AdmissibleRuleCases` dispatch is used to build the concrete
  three-rule instance, not as the language theorem's hypothesis.  A new rule
  becomes admissible by discharging the obligations, without changing the
  language theorem.  The canonical `heuristicFamily` supplies its admissibility
  instance through `Modular/HeuristicComposition/AdmissibleConcrete.lean`.

- **Breakpoint implementation.**  `RuleKind` has exactly `standardRule`,
  `deterministicRule`, and `acceptingBreakpointRule`.  The accepting rule uses
  the acceptance-aware green signal, the stepped background store, and the
  relocation wall `W₀` (`opt:447–547`).  Counterexamples and soundness probes
  for other formulations live only in `LeanNbadetTests/`, not in the shipped
  library.

- **Deterministic-SCC rule.**  `deterministicComponentRule` skips the
  left/right split, inherits the parent rank, and marks a rank green when its
  set contains an accepting state, matching the thesis recipe
  (`optimizations.tex`, deterministic-SCC paragraph).  The proof uses the
  fixed-tracked-set/König argument; fresh green ranks are handled by
  frozen-rank counting, and rank-zero red finiteness follows from red/green
  disjointness rather than a settledness hypothesis.

- **`SCCPreserving` is stronger than the run-level obligation.**
  `SCCPreserving` quantifies over all SCCs, including unreachable ones.  This
  is a strengthening, not an unsoundness; it keeps the canonical setup
  independent of a particular accepting run.

- **Packaging additions.**  `totalize` / `totalizeStart`, the one-state
  empty-start DPA, `exists_finite_dpa_all`, and the run-slice bound
  `determinizeE_run_length_le` (length at most `|Q|`) are corollaries not
  spelled out in the thesis.  `LeanNbadetExec/Concrete` additionally provides
  explicit-setup computation and certified finite-table materialization.  These
  are documented at their definitions.

- **Thesis figure caption `G = {2,6}`.**  For the running example the formal
  green set also contains the fresh rank 7; this is the thesis's formal
  definition (`det:421–422`) applied literally.  The caption is informal, and
  the dominating rank is unaffected.  Explained in `Examples.lean`.

- **Local presentation exceptions.**  The shipped libraries contain 20
  file-scoped `attribute [local instance] Classical.propDecidable` declarations
  in 19 files, required by `if h : ∃ …` definitions or local proof elaboration;
  they are not global instances.  Eight `linter.style.haveILetI` suppressions
  cover local elaboration cases.  There are no `@[nolint]` annotations or
  `maxHeartbeats` overrides in `LeanNbadet`, `LeanNbadetExec`, or
  `LeanNbadetTests`.
