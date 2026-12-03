# Design decisions and deviations from the thesis

This file records (a) the project's standing design decisions and (b) every
place where the Lean formalization deviates from Pirogov's thesis, with the
reason, phrased for readers who are not Lean experts.

The Lean sources cite short tags such as `D1`, `D4/D11`, `D6`; those are
defined here.  Thesis locations use the project's citation prefixes:
`det:NNN` = `determinization.tex` line NNN, `opt:NNN` = `optimizations.tex`,
`prelim:NNN` = `preliminaries.tex`.

## Design decisions (D0–D12)

| # | Decision |
|---|---|
| D0 | cslib is integrated as a **pinned git dependency** (commit `e806c8e639ed114bae022841ee2a3e92c0082dbe`; the pre-migration tag `87c249d` is recorded in `DEPS.md`). |
| D1 | The DPA has a **transition-based** priority (`prio : state → letter → ℕ`), matching the determinization chapter (det:445–448) rather than the state-based definition of the preliminaries. Rationale below. |
| D2 | Acceptance is **min-even** (prelim:472–478; the `2k`/`2k−1` priority encoding is det:428–429): a run is accepting iff the minimum priority occurring infinitely often is even. Stated over unbounded `ℕ`; no boundedness is assumed. |
| D3 | No NBA completeness preprocessing (cslib's `NA` is relation-based). *Dropped.* |
| D4/D11 | One generalized macro-state type (`Component`, ranks injective into a shared pool) covers both the single-slice construction and the modular one (`opt:160–168`); the basic construction's extras (rank bijection, `poolSize = arity`, root at the rightmost position) are hypotheses where needed, not type constraints. |
| D5 | The rank tree may be a **forest**: the rightmost position can be a rootless sibling (`parent = none`). `normalize` is the tree-preserving dense rerank (det:434–443), not a flat sort. |
| D6 | `step` gives left children **pairwise-distinct** fresh ranks (`poolSize + n` for position `n`), instead of the thesis's literal all-`n+1`. The thesis sanctions the equivalence at det:1406–1416. |
| D7 | `merge` defaults to the identity (Muller–Schupp); the nondeterministic choice is exposed as a pluggable strategy. |
| D8 | An executable `Finset` mirror of the `Set`-level pipeline lives in `Exec.lean` (the `Set` level itself is noncomputable). |
| D9 | König's lemma is proved from scratch (`Prelim/Konig.lean`). |
| D10 | cslib is used read-only; missing notions are defined in `LeanNbadet`. |
| D12 | Lean-specific choices are explained in the module headers. |

## Deviations, with reasons

- **0-based positions and ranks.** The thesis numbers ranks from 1
  (`det:196–197`); the formalization stores rank `r` as `r-1` and positions
  from 0.  This avoids off-by-one shifts in every definition.  Consequences
  are documented at each formula that changes shape (e.g. the priority
  guard below).
- **Transition-based priorities (D1).** The preliminaries define a DPA with a
  state colouring, but the determinization chapter emits exactly one priority
  per macro-state/letter pair (`det:445–448`).  A state-based repainting would
  have to choose arbitrarily among incoming transitions; the edge-based model
  is the construction's natural output.  Acceptance is unchanged.
- **`prune` red-priority guard.** The thesis formula `2k−1` (`det:428–429`)
  assumes `k ≥ 1`.  In the 0-based model `k` can be `0`, where `2*0-1 = 0`
  would be *even*; the formalization uses `2 * max 1 k - 1`, preserving the
  odd parity.  Explained at `Pipeline.prune`.
- **The `A = ∅` sentinel.** When no rank is green or red the thesis uses
  `k = |Q|+1` and an odd default priority (`det:426–429`).  The formalization
  uses the sentinel `domRank = 2|Q|+1` (strictly above every genuine
  dominating rank in the 0-based model) and an odd priority built from the
  largest rank present in the slice; such a transition can never be the
  parity witness.  Explained at `Pipeline.prune`.
- **Generalized macro-states (D4/D11).** The thesis's modular construction
  (`opt:160–168`) uses several tuples with one global rank order; the
  formalization's `Component` is that generalized notion from the start, and
  the basic construction is its single-component instance.  Nothing is
  weakened: the extra properties are stated where used.
- **`relocate`'s empty set and the `A = ∅` sentinel.**  In the modular
  construction `relocate` appends one empty set per tuple (opt:229–230),
  whose rank always lands in `red` (`⋃ᵢ Rᵢ`).  Hence the modular dominating
  rank `min (G ∪ R)` is never the `A = ∅` sentinel: when the basic pipeline on
  the same tuple would have `A = ∅` (no genuine event), the modular
  construction instead takes `k = poolSize + arity` (the appended empty's
  rank) and emits the odd priority `2k−1`.  Both values lie strictly above
  every genuine rank and have odd parity, so they play the same role in the
  acceptance argument; the exact single-tuple bridge
  (`Modular.single_mK`, `Modular.single_mPruneOf_*`) therefore assumes the
  base transition has a genuine event (`domRank < 2|Q|+1`).  Explained at
  `Modular.prune_snoc_empty_domRank`.
- **Fresh-rank allocation.**  The thesis prescribes only "some fresh rank
  higher than all currently assigned ranks" (opt:232–233).  The formalization
  packs the fresh ranks densely: tuple `i`'s left children take the block
  starting at `poolSize + Σ_{j<i} arityⱼ` (`MacroState.offset`,
  `MComponent.step`).  Dense packing makes the blocks obviously disjoint and
  keeps the rank pool compact; any other injective, above-the-pool allocation
  would be equally faithful.
- **Distinct fresh ranks (D6).**  The thesis's literal construction may reuse
  the same fresh rank for several left children; the formalization assigns
  distinct fresh ranks.  The thesis itself notes the two formulations are
  equivalent (det:1406–1416); distinctness makes the rank bookkeeping
  injective by construction.
- **Noncomputable specifications.**  `parent`, `leftBound`, `subtree`,
  `idxOf` (`Component.lean`) pick witnesses with classical choice; they are
  specifications, not executable code.  The executable mirror in `Exec.lean`
  works with the normalized dense ranks, so no executable version of these is
  needed.
- **Nonempty-pruned-slice hypothesis (`htrans`/`htotal`).**  The successor
  construction can reach a level where every set has empty `x`-image; the
  thesis does not discuss this degenerate case.  The base theorems carry
  `htrans` (the pruned slice is nonempty at every step), which is a theorem
  for total NBAs (`htrans_of_total`).  For non-total NBAs the packaging layer
  adds an absorbing non-accepting sink (`totalize`, language-preserving) or
  returns the one-state odd-priority DPA for an empty start; the final
  statements (`exists_finite_dpa_all`) are unconditional.
- **State bound.**  The formalized bound is `(|Q|²+1)^{|Q|}` instead of the
  thesis's optimal `O(n!²)` (`det:1308–1313`): same `2^{O(n log n)}` class,
  larger polynomial factor.  The literal `n!²` would require the ranked-slices
  ↔ ranked-Safra-trees isomorphism and Schewe's counting argument.  Stated at
  `StateCount.lean` and `Completeness/Main.lean`.
- **Packaging additions.**  `determinizeEFin`/`determinizeVFin` use a total
  fallback branch that runs never take (so the state type is finite);
  `exists_finite_dpa_all` and the priority bound `4|Q|+3` are corollaries not
  spelled out in the thesis.  Documented at their definitions.
- **Thesis figure caption `G = {2,6}`.**  For the running example the formal
  green set also contains the fresh rank 7; this is the thesis's formal
  definition (`det:421–422`) applied literally — the caption is informal, and
  the dominating rank is unaffected.  Explained in `Examples.lean`.
- **`prelim:` prefix.**  Used for citations into `preliminaries.tex` (e.g.
  `prelim:601–604` for the state-based parity colouring).
- **Modular `A = ∅` priority deviation (design note, 2026-10-08).**  For the
  single-tuple modular setup the per-step slice agrees with the base pipeline
  (`single_finalComp_toPreSlice_identity`, identity strategy), but the
  *priority values* agree only in the genuine-event regime (`A ≠ ∅`, i.e.
  `pruneA ≠ []`): there `mK = domRank` and `mPrio = priority`.  In the
  `A = ∅` regime the base emits the odd `2·(max img(α̂)+1)+1` while the modular
  transition emits the odd `2·max 1 (poolSize+arity) − 1` (the fresh rank left
  in `red` by `relocate`); both are odd but the values differ.  This is the
  sentinel deviation already recorded for the single bridge; the m=1
  language-equivalence through `determinizeG_language` therefore cannot be
  closed by pointwise priority equality — it needs the sentinel-role argument
  (`A = ∅` transitions never supply the smallest infinitely-occurring rank,
  cf. the base C1 left-visit-growth argument, `Pipeline.prune`'s comment and
  the `hnd` hypotheses of `single_mPrio_even_iff`/`single_mK`).  The
  modular correctness theorems (M5 Layer 3) route around this via the global
  `mK`/`mPrio` acceptance analysis rather than comparison with the base.

- **Modular sentinel for general `m` (design note, 2026-10-11).**  The modular
  global dominating rank `mK` defaults (when the event set is empty) to
  `s.stepPool + σ.m + 1` — the state's step pool plus one fresh rank per tuple
  plus one — which strictly exceeds every genuine event rank (`mEvents_lt`:
  events are `< s.stepPool + σ.m`).  The earlier choice `2|Q|+1` is only above
  all genuine ranks for `m = 1` (there `stepPool + 1 ≤ 2|Q|`); for `m ≥ 2` the
  genuine rank range reaches `stepPool + m = poolSize + totalArity + m`, which
  exceeds `2|Q|+1`.  The tail predicates therefore use the uniform run bound
  `rankBound Q σ = 2|Q|+1+3(σ.m+1)(|Q|+1)+1` (`mK_run_le`) instead of the
  constant `2|Q|+1`, and `TailSound`'s k-conjunct asserts eventual GREENNESS
  (`mK = k → k ∈ mGreen`) rather than never-red, so the soundness transfer
  needs no per-step bound and is correct even when the event set is empty.
  For `m = 1` all previous results (the m=1 language theorem) still hold.

- **Rejecting-SCC buffer must be ranked in the 0-based model (design note,
  2026-11-18).**  The thesis keeps rejecting SCCs in an *unranked* buffer.
  In the 0-based rank model this is unsound: when the active rank pool becomes
  empty, the fresh rank of a re-imported buffer state is `0`, which can create
  a spurious green/red rank-`0` alternation.  `Modular/ZeroRedBuffer.lean`
  contains a kernel-checked 3-state counterexample in which the unranked
  construction accepts a word outside the NBA language.  The sound formal
  construction therefore assigns all rejecting SCCs to **one final ranked
  tuple** (`extSetup`) and uses the base plugin with an empty store; its
  language theorem is `pluginDPA_extSetup_language` /
  `pluginDPA_extSetup_language_total_any`.  This is a representation-driven
  deviation from the thesis's unranked buffer, not a change to its intended
  accepting language.  The conditional theorems
  `modular_language_of_covers` / `pluginDPA_rejecting_language_of_covers`
  document the exact (false in general) `hzero_red` premise of the unranked
  route and are not used by the final construction.

- **Executable heuristic bridge and abstract language theorem are both
  setup-generic (2026-12-02).**  `AdmissibleFamily` and
  `AdmissibleSCCDispatch` define the thesis-sound rule choices.  The abstract
  theorem `heuristicDPAFam_language_of_admissible` covers every SCC-preserving
  setup and admissible family, with the canonical `heuristicFamily` theorem as
  a corollary (`Modular/AdmissibleLanguage.lean`).  On the executable side,
  `executableHeuristic_language_generic` and
  `executableHeuristic_language_generic_total_any` cover every admissible
  executable setup, per-tuple dispatch, and compatible merge strategy, the
  latter without start-nonempty or totality assumptions.

- **Executable heuristic bridge excludes the legacy breakpoint kind
  (2026-12-01).**  `FamStateE.RuleKind` keeps the legacy `.breakpointRule`
  constructor for the regression probes, but the executable correctness
  theorem `executableHeuristic_language` is stated for arbitrary per-tuple
  kinds with the side condition `kinds i ≠ .breakpointRule` (discharged by
  `heuristicKinds_noLegacy` for the actual dispatch).  The legacy rule is
  documented as unsound above and remains interface/regression material only.

- **Breakpoint rule as formalized is unsound (2026-11-19).**
  `Modular/HeuristicSoundness.lean` contains two kernel-checked counterexamples:
  (1) the breakpoint rule marks every surviving pruned rank green even for a
  non-rejecting SCC that is not all-accepting, so a rejecting loop can be
  accepted; (2) with `emptyStoreRule`, the store is released without first
  advancing it by the current letter, skipping a transition.  The current
  `breakpointComponentRule` is therefore interface/regression material only,
  not a sound heuristic.  A sound version needs an acceptance-aware green
  signal and a stepped store release.

- **Breakpoint repair (2026-11-19).**  The core store-aware relocation now
  passes the **stepped store** to `ComponentRule.relocateStore`, fixing the
  unstepped-release counterexample for the current family DPA.
  `soundBreakpointComponentRule` additionally makes the green signal
  acceptance-aware.  The legacy `breakpointComponentRule` remains as the subject
  of the first (wrong-SCC-class) counterexample.  The final per-SCC construction
  `heuristicFamily` uses `acceptingBreakpointComponentRule` only on all-accepting
  SCCs; that case is covered by the unconditional language theorem
  `heuristicDPAFam_language` (`Modular/AdmissibleLanguage.lean`).

- **Breakpoint background store (2026-11-19).**  `emptyStoreRule` erased
  deferred breakpoint states.  `backgroundStoreRule` keeps the stepped store
  and releases it only at a breakpoint.  With this store,
  `Modular/BreakpointSoundProbe.lean` kernel-checks that the previous
  incompleteness witness is accepted, and exhaustive 2–3-state probes find no
  remaining soundness or completeness counterexample on periodic words of
  period ≤ 4.  The abstract all-accepting breakpoint case is now part of the
  full `heuristicDPAFam_language` theorem.

- **Removed non-thesis `buffer_subset` invariant (2026-11-20).**  The Lean
  `MacroState` had an extra field `buffer ⊆ (⋃ prt)ᶜ` that the thesis macrostate
  definition does **not** impose; the thesis only requires buffer/component
  disjointness.  This extra invariant forced the earlier ranked-buffer
  workarounds and blocked the breakpoint background construction.  It has been
  removed: the core now matches the thesis macrostate definition.  The
  breakpoint background store (`backgroundStoreRule`) can therefore retain
  states whose responsibility is the accepting tuple, as in the thesis.
  Consequence: the unranked rejecting-buffer rank-0 issue is separate and still
  requires the ranked one-buffer construction for rejecting SCCs.

- **0-based priority encoding (2026-11-20).**  The theorem's parity formula
  `2k` (green) / `2k-1` (red) assumes 1-based ranks; internal rank `k`
  corresponds to thesis rank `k+1`.  The legacy core formula
  `2*k` / `2*max 1 k - 1` is order-faithful for `k ≥ 1` but not at `k = 0`.
  The heuristic family therefore exposes `prioFamFaithful`, the exact
  translation `2*(k+1)` (green) / `2*(k+1)-1` (red); in particular red at
  rank 0 is priority 1 and dominates green at rank 0 (priority 2).  This is a
  priority-encoding change only: ranks are untouched.  `extSetup` remains the
  separate ranked-buffer construction for rejecting SCCs; it is not needed to
  compensate for rank 0 under the faithful encoding.


- **Deterministic-SCC rule (2026-11-22).**  `deterministicComponentRule` skips
  the left/right split, inherits the parent rank, and marks a rank green when
  its set contains an accepting state, matching the thesis recipe
  (`optimizations.tex`, deterministic-SCC paragraph).  The language theorem
  `deterministicDPA_language_all_accept` is proved without `htotal` on the
  all-accepting single-tuple class; the failure event remains `pr.red`, so the
  rank-0 red/green distinction uses the faithful 1-based encoding.  The
  deterministic tuple is fully composed into `heuristicFamily`; its transfer is
  `heuristicDetTailCompleteTransferFam`, and the family language theorem is
  `heuristicDPAFam_language`.


- **Weak two-tuple scaffold is not the final rejecting composition (2026-11-22).**  `weakBreakpointFamily` uses a standard tuple for the rejecting states (tuple `1`).  This scaffold proves the partition, tracking, arity and accepting-run rank invariants, but it is not claimed as the final composition theorem.  The standard rejecting tuple still contributes structural green/red ranks, and after a breakpoint the accepting tuple's fresh rank can be numerically larger than the rejecting tuple's ranks; the component-level rank-`0` proof does not establish eventual dominance.  The sound rejecting construction is the ranked extended setup (`extSetup`),
  where rejecting states are isolated from active-tuple events.  The final
  per-SCC composition is `heuristicFamily` on that setup, with unconditional
  language theorem `heuristicDPAFam_language`; the weak scaffold remains a
  regression example rather than the capstone.

- **Local linter suppressions (reviewed 2026-12-02).**  `set_option
  linter.style.haveILetI false` appears at 11 sites (`Modular/LeftNoEntry.lean`,
  `Modular/RightNoEntry.lean`, and the generic composition/transfer files).
  Each `haveI` installs an instance that a later `simp`/`exact` consumes
  implicitly; the style linter cannot see that use, so removing the suppressions
  breaks elaboration rather than improving the proof.  The nine
  `@[nolint unusedArguments]` annotations in `Modular/PluginFinal.lean` mark the
  base-plugin correspondence lemmas whose `Fintype Q` argument is required to
  elaborate the prune sentinel inside `mTransition` even though it does not
  occur in the resulting proposition.  Both are local presentation exceptions,
  not soundness assumptions, and the surrounding declarations remain at zero
  warnings under the rest of `mathlibStandardSet`.
