# LeanNbadet architecture and thesis-conformance audit

> **Historical document.**  Module names and line numbers below refer to the
> audited commit.  Several components have since been renamed or removed
> (notably `PoolFrom` → `ModularLanguage` and the deletion of
> `ProfileMonoKNeverRed`).  [`THESIS_MAP.md`](./THESIS_MAP.md) is the current
> construction/module map; this file records the review that led here.

**Commit audited:** `b5a96e7` (clean tree)
**Date:** 2026-12-03
**Last status update:** pre-discussion cleanup: wrapper-theorem chain collapsed
to one interface, dead settledness helpers removed, `Exec` /
`HeuristicSoundness` / `BreakpointCorrectness` split into semantic modules,
shared successor/profile lemmas canonicalized, and weak-breakpoint layering
fixed (green gate; 155 modules, 0 errors/warnings/sorries; single active
branch; legacy executable correspondence is test-only)
**Method:** module-by-module static review, import-graph inspection, duplicate-name
and dead-reference searches, and cross-checks against `DEVIATIONS.md`,
`PLAN.md`, `README.md`, and `DEPS.md`.  No Lean code was changed for this
audit.  Line numbers are from the audited commit.

Severity: **P0** = correctness/API hazard or misleading public claim;
**P1** = major proof-architecture duplication or thesis-conformance issue;
**P2** = dead code, layering, or maintenance problem;
**P3** = documentation/performance debt.

## Remediation status (post-audit)

The audit itself was taken at `b5a96e7`.  Since then:

- `de8bf44` removed the empty `RankBlock` module.
- `9f464c8` added kernel-checked `example … := by decide` assertions to the
  executable demos for step length, prune priority, transition priority, and
  the modular gate/thesis values.  The full `determinizeE` priority and
  reachable-cardinality prints remain `#eval` only because kernel reduction
  exceeds the default heartbeat budget.
- `24fcbbe` corrected the stale README/PLAN/DEVIATIONS/DEPS counts, the cslib
  pin, the σ-E3 status header, the `FamStateE` transition description, the
  removed `buffer_subset` claim, the run-DAG buffer hypothesis, the `opt:NNN`
  placeholders, and the `Exec` demo/header drift.
- `9750df3` renamed the empty-store family DPAs to `legacyFamilyDPAE` /
  `legacyFamilyDPAEFaithful`, and `bea24be` renamed the old breakpoint rule
  constructor to `legacyBreakpointRule`; `7a07913` removed the unused
  `breakpointPluginFamily`.
- `cb68347` removed the orphan `Profile/Level` module; `6d81297` reduced
  `PruneZero` to the externally used `zeroBit` interface; `0d20186` removed the
  unused `Lineage` DAG/carrier API; `31e3665` fixed the `Normalize/Defs` and
  `RankTree`/`RankTreeCore` import layering.
- `5e636ce` migrated every priority producer and its proof chain to the faithful
  0-based encoding: green `2k+2`, red `2k+1`.  The base `prune`, modular
  `mPrio`, plugin `prio`/`prioFam`, executable `FamStateE`, completeness and
  soundness analyses, and all examples/tests now use one encoding.
- `317bca0` added the consumer-facing `nbaToDpa` entry point with friendly
  `nbaToDpa_language`, `_identity`, `_safra`, and `_maxCollapse` aliases; the
  canonical totalized path hides all plumbing hypotheses.  Custom setups still
  require admissibility proofs.
- `29ab08e` added `nbaToDpa_language_eq` for CSLib's `ωAcceptor.language` and
  `nbaToDpaWithOptions` with admissibility-preserving toggles for the breakpoint
  and deterministic-SCC optimizations.
- `1bcd0b8` moved `Sanity`, `Regression`, `PluginRegression`, and
  `BreakpointSoundProbe` to `LeanNbadetTests`; `2f4a108` moved the remaining
  `gate_*` regression block out of `ExecGate`.  The library is now **155
  modules**.
- `31e7706` removed the duplicate `filter_count_mono` lemma and repointed its
  callers to `filter_nonempty_position_mono`.
- `0630bd3` collapsed `RawState.prioFam` into an alias of the faithful
  `prioFamFaithful`; `9f328e8` did the same for `FamStateE.prio`.
- `354b71c` deleted the retired `RankZero`/`Settled` branch and its dead
  correctness wrappers; `3b80130` removed the remaining dead settledness pool
  helpers in `GlobalProfileMono`.  The library is now **155 modules** after
  `820678d` extracted the light `Modular/SccSetup.lean`.
- The dead-lemma sweep removed 299 unreferenced, attribute-free helper lemmas
  (7,828 lines) across the proof modules, including chained cascades.  The
  library is now **91,204 lines, 3,058 declarations**.
- Findings below are therefore a mix of open items and historical evidence;
  each item that has been fixed carries a short status note.

---

## Executive summary

The formalization is sound and the final capstones are kernel-clean, but the
proof development is substantially larger and more duplicated than the public
story suggests.  The highest-value cleanup is not cosmetic: several public
definitions have no matching correctness theorem, and several “final” theorem
families use different semantics from the heuristic capstone.

Highest-priority findings:

1. **P0 — `FamStateE.transition` discards the background store (mitigated).**
   The store-discarding machine is now explicitly legacy:
   `legacyFamilyDPAE`/`legacyFamilyDPAEFaithful` are documented as
   regression-only, and production uses `familyDPAEFaithfulStrategy`, whose
   `transitionStrategy` retains the background store and has the language
   theorem via `transitionStrategy_corr_kindFamily`.  The legacy DPAs and both
   counterexamples moved to `LeanNbadetTests/LegacyBreakpoint.lean` in
   `9726d1f` and were deleted with the legacy machine; the shipped API no longer
   exposes a store-discarding DPA wrapper.
2. **P0 — Two priority encodings coexisted (fixed in `5e636ce`).**
   `pluginDPA`/`pluginDPAFam` used the legacy formula while the heuristic
   capstone used `prioFamFaithful`.  All producers and proofs now use green
   `2k+2`, red `2k+1`.
3. **P0 — The legacy unsound breakpoint rule (mitigated).**
   `breakpointPluginFamily` was removed; the rule is now
   `RuleKind.legacyBreakpointRule`, documented as regression-only, and the
   executable correctness theorem excludes it by the explicit `hnoLegacy`
   side condition.  The sound accepting-breakpoint rule is handled by the
   kind-generic bridge.  The legacy DPAs and counterexamples were removed with the legacy machine;
   the rule kind remains only in the executable mirror and is excluded by
   `hnoLegacy`.
4. **P1 — The arbitrary-start engine was re-proved wholesale (fixed in
   `90e414e`).** `EngineFrom.lean` is now the only never-red engine;
   `ProfileMonoKNeverRed.lean` keeps only the shared pruning utilities, and
   `Language.lean` instantiates the general engine at `mInit`.  `PoolFrom`
   now specializes the shared `ProfileFrom` one-step/stabilization lemmas and
   only supplies the `mK` density witness.
5. **P1 — The σ-general completeness proof was forked (fixed).** `E3σ` no
   longer imports `E3`: the shared segment/leaf lemmas moved to `E2`, and `E3`
   is a 177-line identity-merge layer deriving its finale from
   `exists_accepting_runσ`.  `E2σ` is independent; the base `Main` assembly was
   replaced by the identity specialization
   (`determinizeG_complete` + `determinizeG_identity`), and the separate
   `E2Transition` module was deleted.
6. **P1 — The rank-tree theory exists twice (fixed).**
   `RankTree.lean` was a near-copy of `RankTreeCore.lean` after replacing
   `RankTuple` by `Component`.  It is now a 383-line compatibility view:
   `RankTreeCore`/`RankTuple` is canonical, and the `Component` definitions
   delegate through `walkUp_eq`/`rankProfile_eq`/`rankProfileOf_eq`.
7. **P1 — Rule semantics are implemented four times.**
   `Plugin`/`PluginCore`, `PluginFamily`, `FamStateE`, and the probe modules
   independently encode the same step/prune/relocate/store logic.
8. **P1 — The per-NBA `HeuristicData` fallback (fixed).**
   `HeuristicData` now carries one fixed setup/family/SCC/admissibility bundle
   at the distinguished NBA; `localizedHeuristicData` and its `if`/`Eq.ndrec`
   transport are gone.
9. **P1 — The canonical `sccSetup` theorem is not the thesis’s literal
   unranked rejecting-buffer construction.**  `ZeroRedBuffer.lean` contains a
   kernel-checked counterexample to that literal construction; the sound
   rejecting construction is the ranked `extSetup`.  The docs must not present
   `modular_language_scc` as the thesis-literal heuristic.
10. **P2 — Test/regression/probe modules are shipped in the library and
    re-exported by the public aggregator.**  `Sanity`, `PluginRegression`,
    `Regression`, and `BreakpointSoundProbe` are root-built; the actual test
    driver is mostly unasserted `#eval` prints; some kernel-checked
    `example` assertions were added in `9f464c8`.

---

## 1. Duplication and proof architecture

### 1.1 Arbitrary-start engine duplication (fixed in `90e414e`)

**Resolution.** The arbitrary-`s0` engine is now primary.  Its 26 profile
helpers were extracted from `Language` into the new lower module
`Modular/ProfileFrom.lean`; `EngineFrom` imports that module and the shared
utility core instead of `Language`, so the import cycle disappeared.
`Language` imports `EngineFrom` and obtains `hnred`/`hzero_red` by
instantiating it at `mInit`; the 47 specialized engine declarations in
`ProfileMonoKNeverRed` were deleted (3,121 → 1,000 lines), leaving only the
33 shared micro-lemmas that both engines use.  `PoolFrom` now composes the
shared `ProfileFrom` analysis with the `mK` density witness rather than
repeating the profile proof.  What follows is the historical finding.

`EngineFrom.lean` is a near-wholesale clone of `ProfileMonoKNeverRed.lean`.
Every one of its 23 declaration names also occurs in the latter; the bodies are
the same proofs with `mInit nba σ` replaced by an arbitrary `s0` plus
`hQs`/`hinit`.

- `EngineFrom.lean:36` `mRun_succ_in_step_entry` vs
  `ProfileMonoKNeverRed.lean:185`.
- `EngineFrom.lean:174` `mRun_k_never_red_landing` vs
  `ProfileMonoKNeverRed.lean:841`.
- `EngineFrom.lean:833` `mRun_k_never_red_res` vs
  `ProfileMonoKNeverRed.lean:1769`.
- `EngineFrom.lean:1462` `mRun_k_never_redσ` vs
  `ProfileMonoKNeverRed.lean:2410`.
- `EngineFrom.lean:1524` `mRun_k_never_red_global` vs
  `ProfileMonoKNeverRed.lean:2716`.
- `EngineFrom.lean:1674` `mRun_hnred_of_pack` vs
  `ProfileMonoKNeverRed.lean:2909`.

`EngineFrom` imports `Language`, which already reaches
`ProfileMonoKNeverRed`, so both copies compile in the same closure.

**Historical recommendation (implemented).** Prove the engine once for
arbitrary `s0` with `hQs`/`hinit`; derive the `mInit` versions by
instantiation.  The primary is now `EngineFrom`, and `Language` performs the
`mInit` instantiation.

The same pattern appears one layer up:

- `Language.lean:144–951` used to contain 26 `…From` declarations
  (`profileAtGlobalFrom`, `hmono_step_global_from`, `mRun_step3_4_from`, …);
  they now live in `Modular/ProfileFrom.lean` and are shared below the engine.
  They still partially mirror `TerminalRegime`/`ProfileMonoReloc` results.
- `PoolFrom.lean` used to re-prove the Step 2/3/4 profile analysis a third
  time.  Its one-step theorem now derives the `mK` density witness and invokes
  `ProfileFrom`'s rank-lt/rank-ge seams; stabilization and pool domination are
  assembled from those shared lemmas.

**Recommendation.** Make one arbitrary-start analysis primary, parameterized
by the density/`mK` supplier; make all `mInit` versions one-line
instantiations.  This is the single largest line-count reduction available.

### 1.2 Base/σ completeness fork (fixed)

**Resolution (E3).** `RunSeg`, `RunSegAcc`, and
`k_not_green_of_rightChild_nonempty` moved to `E2`; `E3σ` no longer imports
`E3`; `E3` converts a base `Regime` to the identity-merge `Regimeσ` and derives
`exists_accepting_run` from `exists_accepting_runσ`.  The base
reachability/goodpieces chain was deleted (**1,427 → 177 lines**).
**Resolution (E2Transition/Main).** The shared count lemma moved to `E2`;
`E2σ` no longer imports `E2Transition`; the large `right_core`/`right_no_entry`/
`bad_step` block was deleted.  The base `Main` assembly was then replaced by
`determinizeG_complete` at `identityEMergeStrategy` (via
`determinizeG_identity`), making the remaining `pipeSpec`/arity bridge unused;
`E2Transition` was deleted.  The unused base `BadFrom` / `goodLeft` /
`goodSet` chain was also deleted; `E2` is now the shared prelude plus the
transition regime (**1033 lines**).  The historical finding follows.

`E3σ.lean` used to import `E3.lean`, then re-declare 28 of its 32 declarations
under σ names:

- `E3.lean:44` `Reach` / `E3σ.lean:38` `Reachσ`.
- `E3.lean:536` `left_no_entry` / `E3σ.lean:383` `left_no_entryσ`.
- `E3.lean:1197` `exists_accepting_run` /
  `E3σ.lean:1028` `exists_accepting_runσ`.

Only four E3 declarations are absent from E3σ.  Historically, `E2Transition`/`E2σ` repeated the pattern: `right_core`
(`E2Transition.lean:232`) and `right_no_entry` (`E2Transition.lean:362`) were
reproduced in `E2σ.lean:754/886`; those base copies are now deleted.

`Completeness/Main.lean` then duplicates the final assembly:
`arity_succ_gt_of` (`:40`) vs `arity_succ_gt_ofσ` (`:200`),
`regime_of_witness` (`:106`) vs `regime_of_witnessσ` (`:318`),
`determinizeE_complete` (`:175`) vs `determinizeG_complete` (`:384`).

**Recommendation.** Make the σ versions primary and derive the base path at
`identityMergeStrategy`, as `E0` already does for `exists_rank_witness`.
Delete the duplicate base proof.

### 1.3 Rank-tree duplication (fixed)

**Resolution.** `RankTuple`/`RankTreeCore` is the single canonical rank-tree
theory.  `RankTree.lean` is now a 383-line `Component` compatibility view:
the recursive definitions are kept for downstream defeq, and three
compatibility lemmas (`walkUp_eq`, `rankProfile_eq`, `rankProfileOf_eq`) let
every lemma delegate to its `RankTuple` counterpart.  The historical finding
follows.

The redundant `walkUp_eq_rankTuple`/`rankProfile_eq_rankTuple`/
`rankProfileOf_eq_rankTuple` bridges in `Modular/ProfileMono.lean` were removed
in `f974e16`; consumers now use the canonical `RankTree` compatibility lemmas.

Historically, `RankTreeCore.lean` (1552 lines) and `RankTree.lean` (1452
lines) were near-textual copies after substituting `RankTuple → Component`:

- `parent_right_of`: `RankTreeCore.lean:57` vs `RankTree.lean:70`.
- `rankProfile_prefix_of_mem`: `:407` vs `:308`.
- `profile_monotone`: `:1320` vs `:1222`.

`RankTree.lean` also redefines `walkUp` (`:35` vs `RankTuple.lean:104`),
`rankProfile` (`:52` vs `:119`), `rankProfileOf` (`:56` vs `:123`), and
`rankProfileOf_eq_of_mem` (`:63` vs `:129`).

This already causes proof friction: `Modular/ProfileMono.lean:651` must
rewrite both `LeanNbadet.Determinize.Soundness.walkUp_succ` and
`RankTuple.walkUp_succ`.

`RankTreeCore.lean` also imports `Component` (`:10`) although its declarations
are over `RankTuple`; `Component` occurs only in the import and docstrings.
Its header still says “Depends on: `MacroState`” (`:36`), a nonexistent module.

**Recommendation.** Keep the generic `RankTuple` API; turn `RankTree` into thin
`Component` wrappers or delete it; remove the stale imports/header.

### 1.4 `Hpsi` and `StepCtx` generic/σ duplication (StepCtx fixed; Hpsi partial)

**Resolution (StepCtx).** The five σ step lemmas in `StepCtx/LeftChild` and
`StepCtx/RightChild` were deleted; the generic `MergeSpec` lemmas are primary,
and `Correctness/Soundness/ProfileMono.lean` instantiates them at
`stepMergeSpec`.  `LeftChild.lean` is **1,196 → 605 lines** and
`RightChild.lean` is **444 → 232 lines**.

**Resolution (Hpsi, partial).** `hpsiσ` is now a wrapper around `hpsi` at
`stepMergeSpec`; `hpsiσ_val`, `hpsiσ_trans_lt_k`, `hpsiσ_pos_lt`,
`lt_of_hpsiσ_lt`, `hpsiσ_val_count`, `hpsiσ_rank`, and `hpsiσ_parent` are
derived from their generic counterparts.  The exact rank preservation is
factored as the generic `hpsi_rank_eq`, which also shortens `hpsi_rank`, and
the chain-transport engine is the generic `hpsi_rankProfile_eq`.
`hpsiσ_rankProfile_eq` is now a short specialization of that engine.
`Hpsi.lean` is **1,603 → 1,155 lines**.

The historical finding follows.

`Hpsi.lean` defined generic `hpsi` (`:136`) and σ-specialized `hpsiσ`
(`:176`), then proved the same facts twice:

- `hpsi_val` `:158` vs `hpsiσ_val` `:208`.
- `hpsi_trans_lt_k` `:278` vs `hpsiσ_trans_lt_k` `:543`.
- `hpsi_pos_lt` `:447` vs `hpsiσ_pos_lt` `:639`.
- `hpsi_rank` `:415` vs `hpsiσ_rank` `:746`.
- `hpsi_val_count` `:830` vs `hpsiσ_val_count` `:791`.
- `hpsi_parent` `:1117` vs `hpsiσ_parent` `:871`.

`StepCtx/LeftChild.lean` and `RightChild.lean` repeat the same pattern:
σ versions at `LeftChild:43/550`, generic versions at `291/871`; σ versions at
`RightChild:39/284/349`, generic versions at `157/315/397`.  The signatures
differ only by substituting the step merge spec and `le_rfl`.

**Recommendation.** Define `hpsiσ` as `hpsi` at the step spec and derive its
lemmas by `simpa`; make the generic `MergeSpec` StepCtx lemmas primary.

### 1.5 `ProfileMono` generic/spec duplication (fixed in `5311e71`)

`step_profile_mono_spec` is now the primary form.  Its `hquiet` hypothesis was
made branch-conditional (`k ≤ c.rank p → ∀ v < k, …`), matching its only uses
in the `p ≥ k` branch.  `hmono_stepσ` calls the generic lemma directly,
constructing `hquiet` from `macroStateSeqσ_quiet_of_rank_ge` and the per-position
density from `macroStateSeqσ_rank_density`; `step_profile_monoσ` was deleted.
`TerminalRegime`’s three callers pass `fun _ => hquiet`.
`Soundness/ProfileMono.lean` is **1,749 → 1,359 lines**.

Historical finding: the σ proof had one real consumer (`hmono_stepσ`); a
mechanical specialization was blocked until `hquiet` became conditional.

### 1.6 Plugin rule semantics (largely fixed; optional consolidation)

**Bounded fixes.** `red_corr`/`red_corr_std` now share `red_corr_of_plugin`
(`0c1e10d`); `events_corr`, `mK_corr`, `prioFaithful_corr` share generic
rule-kind forms (`b2c8536`); and `allRanks_corr`/`finalComp_corr` share generic
plugin forms with det/std wrappers (`1e33dc8`).  `green_corr`/`_std` now
delegate to a single constant-kind case split, `green_corr_of_const`
(`9961b0d`).

**Interpreter progress.** `stepComp`/`stepStore` and the store-aware
relocation now have single `ruleOf`/`store`-parameterized cores
(`stepCompOf`, `stepStoreOf`, `relocCompStoreOf`, `relocCompOf`); both
`PluginCore` and `PluginFamily` are thin wrappers (`2ace8d5`, `334bea8`,
`31eb479`).  Their rank-disjointness proofs are shared too
(`stepCompOf_rank_disjoint`, `relocCompOf_rank_disjoint`), and the family
relocation now calls the generic core directly (`relocCompStoreFam_eq` /
`relocCompFam_eq` are the bridge equations).  The signal, merge, rank and
final layers are shared as well: `pruneCompOf`, `greenOf`/`redOf`,
`eventsOf`, `mergedOf` (+ the generic merge-fact lemmas), `allRanksOf`,
`finalCompOf`, `finalCompCOf`, and `finalStepOf` back both plugin and family
wrappers (`4da13c6`, `4202efa`, `f01a404`, `2c184e5`, `bd98a8d`, `729ce9d`,
`8cf9d64`, `7beaa14`, `5ecb929`).  The transition and run recursion cores are
shared as well (`transitionOf`, `runOf`, `9d83908`), and the wrong-set/wall/
fresh-set/store layer now delegates to `WiOf`, `WallOf`, `SnewOf`, and
`relocStoreOf` (`0787f4d`).  The executable family interpreter and its rank
proofs are therefore fully shared (`0b5c551`, `1af8753`), including
`allRanksFam_nodup`.  The per-plugin `Wi` bridge is in place:
`base_Wi_eq` and `rejecting_Wi_eq` connect the concrete plugin wrong-sets to
`Relocate.Wi`, `WiFam_ofPlugin` is definitional, and `wall_eq_of_store` consumes
the bridge explicitly.  A `Wi` unification was attempted three times and
reverted: making `basePlugin`/`rejectingPlugin` and
`allDetPlugin`/`allStdPlugin` reducible, plus `abbrev` cores, failed at
`ofMacroState` projection/definitional equality in the `PluginFinal` bridge
because `simpa` cannot rewrite the *hypotheses* from
`stepCompFam allStdPlugin` to the unfolded `MComponent.step` form.  The chosen
solution is the explicit per-plugin bridge lemmas.  What remains below is
optional interpreter consolidation, not a correctness obligation.

**Remaining (optional consolidation).**  The executable family interpreter
delegates to the generic `ruleOf`/`store` cores, and the rank/signal/final/
transition proofs are shared.  The surviving `…Fam` names and the executable
`FamStateE` surface are compatibility wrappers, not independent rule
implementations.  A future clean-up could make `FamStateE` a thin wrapper over
`MacroStateE` with a rule-kind argument and remove the compatibility names; that
is a code-review improvement, not a correctness obligation.

### 1.7 `PluginFinal` rejecting-plugin clone (fixed, P1)

`PluginFinal.lean` contains a 14-declaration clone of the base-plugin
correspondence for `rejectingPlugin`:

- `rejecting_relocComp_eq_standard` `:54–68`.
- `rejecting_stepComp_eq_mStep` `:70–75`.
- `rejecting_Wi_eq` `:77–86`.
- `rejecting_green_eq/red_eq/events_eq/mK_eq/merged_eq/allRanks_eq/finalComp_eq`
  `:175–254`.
- `rejecting_transition_eq` `:759–773`.
- `rejecting_finalStep_eq_ofMacroState` `:779–834`.
- `rejecting_prio_eq` `:837–843`.

The base counterparts are in `PluginCore.lean:484–813` and
`PluginFinal.lean:559–670`.  Several are direct `exact`/`rfl` wrappers.

**Recommendation.** Derive the rejecting lemmas from
`PluginFamily.ofPlugin`/projection lemmas, or delete the specialization and
use `PluginFamily.ofPlugin basePlugin` with the rejecting store.

### 1.8 Base/modular step duplication (fixed, P1)

**Resolution.** `RankTuple.leftUnion` / `RankTuple.reducedSucc` are the canonical
definitions, and both `MComponent` and `Component` delegate to them.  The
disjointness and union-cardinality proofs (`RankTuple.reducedSucc_disjoint`,
`RankTuple.reducedSucc_union_eq_image`) are now stated and proved once over
`RankTuple`; the `Component` and `MComponent` lemmas are one-line delegations.
The child wrappers and all downstream users share that core.
Historically, `Modular/State.lean:176–403` duplicated the base
`Pipeline.lean:306–540` development:

- `MComponent.leftUnion` (`State:176`) vs `leftUnion` (`Pipeline:306`).
- `MComponent.reducedSucc` (`State:182`) vs `reducedSucc` (`Pipeline:317`).
- `leftChild/rightChild` (`State:332/337`) vs (`Pipeline:473/479`).
- The union proof `State:247–330` repeats the leftmost-witness induction of
  `Pipeline:371–471`.

`MComponent` is only `RankTuple` plus empty-set tolerance
(`State.lean:129–145`), so the mathematics does not need a second type.

**Recommendation.** Define these operations once over `RankTuple`; derive the
`Component` and `MComponent` views.

### 1.9 Other duplicate pairs (status noted)

- `Scc.mRun_tracks` vs `Dpa.mRun_tracks_from`. **Fixed:** the `mInit` tracking
  theorem now instantiates the arbitrary-start `mRun_tracks_from` using the new
  `mInit_Qs` / `mInit_comps_Qt` initial-membership lemmas.
- `RunDag.mem_reducedSucc_of_mem_finalComp` (`RunDag.lean:50–130`) vs
  `BufferDag.mem_reducedSucc_or_buffer_of_mem_finalComp`
  (`BufferDag.lean:31–114`). **Fixed:** the buffer-aware predecessor is primary;
  the empty-buffer form is a short specialization.
- `Lineage` DAG section vs `RunDag` `mDagPieceX`/`BadSeq`. **Fixed:** the unused
  `Lineage` DAG/carrier API was removed in `0d20186`.
- `GlobalProfileMono.profileAtGlobal_stabilizes` and
  `ProfileFrom.profileAtGlobalFrom_stabilizes` repeated the same wrapper proof.
  **Fixed:** the shift/stabilization body is now
  `Soundness.profile_stabilizes_of_eventually` (in
  `Correctness/Profile/Boundaries.lean`); both wrappers call it.  The unused
  modular `TerminalRegime.profileAt_stabilizes` wrapper was deleted (the stale
  `Language` reference had already moved to `ProfileFrom`).
- `Correctness.mRun_poolSize_le` vs `PoolFrom.mRun_poolSize_le_card_from`.
  **Fixed:** the general arbitrary-start lemma moved down into
  `Modular/Correctness.lean`, and `mRun_poolSize_le` now delegates to it;
  `PoolFrom` uses the shared lemma through `open MacroState`.
- `RankZero.stepSplit_zero/one` vs `BreakpointCorrectness.stepSplit_zero/one`.
  **Fixed:** `RankZero` was deleted in `354b71c`.
- `preSliceToRankTuple` vs `preSliceToComponent`. **Fixed:**
  `preSliceToComponent` now delegates to the `RankTuple` builder.
- `filter_nonempty_position_mono` vs `filter_count_mono`. **Fixed:**
  `filter_count_mono` was removed and callers repointed.

### 1.10 Wrapper-theorem chains (fixed)

The heuristic language theorem now has one reusable interface and one final
proof:

- `Generic/Soundness.lean` `heuristicDPAFam_language_of_analyses` (sound
  analysis + complete analysis + transfer);
- `Generic/DetTransfer.lean` `heuristicDPAFam_language` (calls the interface
  with the concrete analyses);
- `AdmissibleLanguage.lean` `heuristicDPAFam_language` (the setup-generic
  admissible specialization).

The pre-discussion cleanup deleted the pass-through wrappers
`_of_complete`, `_of_ruleTransfers`, `_of_settled`, `_of_settled_of_det`, and
`_of_settled_complete`, the one-line `_viaAdmissible` alias, and the unused
settledness helper cluster in `Generic/Composition.lean`.

---

## 2. Module-by-module findings

### Prelim

| Module | Findings |
|---|---|
| `Prelim/Konig.lean` | Fine. Direct `Cslib.Init` import is required by the project init gate. |
| `Prelim/ReducedSplitTree.lean` | **P2 fixed.** The unused normalization-level half (`splitStep`, `reduceLevel`, `dedupLeft`, `dropEmpty`, and the `level_*` invariants) was deleted. The module now keeps only the raw `Reach` tree and the accepting-left-path hinge lemma (**152 lines**). |

### Automata

| Module | Findings |
|---|---|
| `Automata/Dpa.lean` | No architecture issue found. |

### Determinize core

| Module | Findings |
|---|---|
| `Determinize/Data/Component.lean` | **P3 aliases.** `idxOf_unique` (`:59`), `idxOf_eq_some_of_mem` (`:64`), `rankProfileOf_eq_of_mem` (`:69`) are one-line delegations to `RankTuple`; the `Coe` instance at `:55` is marked `noncomputable` although it is just `toRankTuple`. |
| `Determinize/Data/RankTuple.lean` | Owns the generic rank-tree API. Local `Classical.propDecidable` at `:54` is required by `idxOf` (`:84`) and `leftBound` (`:71`). |
| `Determinize/Pipeline.lean` | **P2 duplicated survivor-order API.** `prune_survivor_sets_split` (`:892`), `prune_survivor_index_lt` (`:953`), and helpers (`:838–933`) are superseded by `Prune/Order.lean:301/610` and `Prune/Survivors.lean:529`, but `Prune/Order` imports `Pipeline`, so the newer API cannot be reused downward. Move the shared prune-slot API above the definitions. |
| `Determinize/MergeTheory.lean` | Large but coherent; the earlier `MergeSpec`-instance duplication note was stale (the `RankPrune` section now holds `relabel`/`unrelabel` support). |
| `Determinize/ComponentOf.lean` | **P3 duplication fixed:** `preSliceToComponent` delegates to `preSliceToRankTuple` (see 1.9). The priority docstring now states the actual `k = min (G ∪ R)` / `2|Q|+1` sentinel rule. |
| `Determinize/Exec.lean` | **P1 largely fixed.** The 1,794-line module is now a 20-line public aggregator over `Exec/Core.lean` (1,204 lines: finite-data mirror, bridges, DPA assembly) and `Exec/Strategies.lean` (618 lines: identity/max-collapse/Safra strategies and generic `determinizeG`). The unused 7-edge `exNBA`/`exGraph` pair was already removed; the header points at `LeanNbadetTests/ExecDemo.lean`. |
| `Determinize/StateCount.lean` | Provides the `VState` cardinality bound consumed by `determinizeVFin` in `Completeness/Main.lean`; the earlier `Packaging.determinizeEFin` parallel construction was removed. |
| `Determinize/Examples.lean` | **P2 fixed.** `Examples.exNBA` is now the single shipped example; the unused 7-edge `Exec.exNBA`/`exGraph` definitions were removed. `ExecDemo` uses the canonical example for its DPA demo and keeps the executable trace data (`exδ`/`exInitSlice`) local to the demo. |
| `Determinize/Normalize/` | **P2 fixed.** `Normalize/Defs.lean` imports only `Pipeline`/NA basics; `Ranks.lean` owns the `MergeTheory` dependency. The duplicate filter lemma is gone. |
| `Determinize/Prune/` | Fine. |
| `Determinize/PruneZero.lean` | **Deleted.** `zeroBit` lost its last consumer with the removal of the out-of-scope `ExtBits` lemma. |

### Correctness

| Module | Findings |
|---|---|
| `Correctness/ProfileTheory.lean` and `Profile/*` | **P2 largely fixed.** `Profile/Level.lean` was deleted in `cb68347`. The five `Profile/Monotone` lemmas named in the old audit are used by later declarations in the same file, so they are not dead; the module’s public lemmas are consumed by the profile proofs. |
| `Correctness/RankTreeCore.lean` | **Canonical.** The `RankTuple` rank-tree lemma layer; no `Component` dependency. |
| `Correctness/RankTree.lean` | **Fixed.** **1,453 → 383 lines**; `Component` operations delegate to the canonical `RankTuple` theory. |
| `Correctness/Hpsi.lean` | **P1 fixed.** `hpsiσ` is a wrapper; `hpsiσ_val`, `hpsiσ_trans_lt_k`, `hpsiσ_pos_lt`, `lt_of_hpsiσ_lt`, `hpsiσ_val_count`, `hpsiσ_rank`, and `hpsiσ_parent` delegate to the generic forms. `hpsi_rank_eq` is the exact rank equality and `hpsi_rankProfile_eq` is the generic chain-transport engine; `hpsiσ_rankProfile_eq` specializes it (**1,603 → 1,155 lines**). |
| `Correctness/StepCtx/*` | **P1 fixed.** The σ step lemmas were deleted; the generic `MergeSpec` lemmas are primary (**1,640 → 837 lines**). |
| `Correctness/Soundness/*` | **`ProfileMono` generic/spec fixed in `5311e71`** (1,749 → 1,359 lines); `Main.lean` points at `scripts/check-quality.sh` instead of embedding a build-status claim. |
| `Correctness/Packaging.lean` | **P2 layering inversion fixed.** The setup, generic `StrategyCorr` correspondence, strategy witnesses, and `prioSeq_eq_pipeline` moved to the lower `Correctness/ExecCorr.lean`; `Completeness/E0` imports `ExecCorr`, not `Packaging`.  The parallel finite-DPA construction was also fixed: `exists_finite_dpa` uses the size-bounded `determinizeVFin`, and the weaker `determinizeEFin` family was deleted. |
| `Correctness/Completeness/E0–E3` | **P1 fixed.** `E3σ`/`E2σ` are primary and independent; `E3` is a 177-line identity-merge layer; the base `Main` assembly is the identity specialization of `determinizeG_complete`; `E2Transition` was deleted. |

### Modular core

| Module | Findings |
|---|---|
| `Modular/State.lean` | **P1 fixed.** `RankTuple.leftUnion` / `RankTuple.reducedSucc`, `reducedSucc_disjoint`, and `reducedSucc_union_eq_image` are canonical; both `MComponent` and `Component` delegate to them. The buffer doc states only disjointness, and `RunDag` takes `s.buffer = ∅` explicitly. |
| `Modular/Transition.lean` | **Priority encoding fixed in `5e636ce`:** `mPrio` now uses green `2k+2`, red `2k+1`, matching the rest of the library. |
| `Modular/Scc.lean` | **P1 thesis deviation:** `sccSetup` (`:143`) puts one ranked tuple per SCC; the thesis’s unranked rejecting buffer is unsound in the 0-based model (`ZeroRedBuffer.lean`). `modular_language_scc` (`PoolFrom.lean:808`) is therefore not the literal thesis construction. `opt:NNN` placeholder at `:32`. `SCCPreserving` (`:136`) quantifies over all SCCs, including unreachable ones; likely stronger than needed. |
| `Modular/Dpa.lean` | Packages `mPrio`; inherits the legacy encoding issue. |
| `Modular/RankZero.lean`, `Settled.lean` | **P2 (fixed in `354b71c`).** Deleted; the final proof uses `mRun_hzero_red_auto`. Historical finding: `mComponent_step_zero_not_red`, `mStep_relocatedComp_zero_not_red`, `mStep_rank_zero`, and `settledAt_of_QtClosed` have no external references. `mPruneOf_zero_not_red_of_settled` is only re-exported by `Modular.lean`. The final proof uses `mRun_hzero_red_auto` (`PoolFrom.lean:709–783`). Move the branch to `wip/` or delete it; update `Modular.lean:80–83`, which still advertises it. |
| `Modular/Language.lean` | **P1 fixed in `90e414e`.** The arbitrary-start helpers moved to `ProfileFrom`; the file now instantiates `EngineFrom` at `mInit`. The unused event capstone was removed. |
| `Modular/Correctness.lean` | **P2 fixed in `2d93bfe`.** The dead prefix/two-head wrappers were removed; `single_zero_not_mem_mRed'` is still used by the single-run priority analysis. The retired settlement wrappers were removed with the settledness branch. |
| `Modular/PoolFrom.lean` | **P1 fixed.** The one-step profile argument specializes `ProfileFrom`'s generic seams with an `mK` density witness; stabilization/pool domination assemble those shared lemmas rather than duplicating Step 2/3/4. **P2 fixed:** `modular_language_unconditional` was renamed to `modular_language_of_nonempty_total`, matching its `hne`/`htotal` hypotheses; the unused `modular_language_of_mK` and `modular_language_of_tracked_run_of_mK` capstones were deleted, as was `accepts_mDPA_of_eventual_mK` (in `2d93bfe` and the `_of_mK` cleanup). |
| `Modular/EngineFrom.lean` | **P1 fixed in `90e414e`.** Now the primary arbitrary-start engine; the specialized engine was deleted from `ProfileMonoKNeverRed`, which is reduced to 33 shared utility declarations. |
| `Modular/EventFrom.lean` | **P2 fixed in `2d93bfe`.** The dead `accepts_mDPA_of_event_hits` capstone was removed. |
| `Modular/ProfileMonoReloc.lean`, `TerminalRegime.lean`, `GlobalProfileMono.lean` | **P1 overgrown/duplicated profile analysis** (1.1/1.5). `TerminalRegime.lean:20–24` claims it is a leaf imported only by the barrel; actually imported by `ProfileMonoReloc:10`, `GlobalProfileMono:11`, `GoodSet:11`, `Correctness:14`. `GlobalProfileMono`’s dead settledness pool helpers were removed in `3b80130`. |
| `Modular/RunDag.lean`, `BufferDag.lean`, `Lineage.lean` | **P2 fixed.** The buffer-aware predecessor lemma is primary in `RunDag`; the empty-buffer form is a short specialization, and `BufferDag` builds only the additional cross-tuple/run-level coverage. The unused `Lineage` DAG section was removed earlier. |
| `Modular/RankPrune.lean` | **P2 fixed in `2d93bfe`.** The dead `mPruneOf_green_settled`/`mPruneOf_domRank_settled` bridges and their `Transition` step forms were removed. |
| `BreakpointCorrectness.lean`, `DeterministicCorrectness.lean` | **P1 hidden hypotheses; module split done.** `BreakpointCorrectness` is an aggregator over `Infrastructure` (relocation/tracking), `Soundness` (reach and accepting-breakpoint soundness), and `Assembly` (merge/priority/DPA). Its language theorems still require `σ.m = 1`, `∀ j, prt j = univ`, and often `nba.accept = univ`. The out-of-scope `WeakBreakpoint` scaffold was deleted during the clean-architecture migration. |
| `Modular/ZeroRedBuffer.lean` | **P1 thesis deviation evidence:** kernel-checked counterexample to the unranked rejecting buffer (`:29–64`). Keep, but make sure all docs reference it. |
| `Modular/Regression.lean`, `Sanity.lean` | **P2 test material (fixed).** Moved to `LeanNbadetTests` in `1bcd0b8`. |
| `Modular/RankBlock.lean` | **P2 empty orphan (fixed).** Zero declarations; only imported by `LeanNbadet.lean:88`. The actual `RankBlock` predicate lives in `Plugin.lean:42`. Removed in `de8bf44`. |

### Plugin and heuristic layer

| Module | Findings |
|---|---|
| `Modular/Plugin.lean` | **P0 mitigated.** The unsound rule is now `legacyBreakpointRule`/regression-only; `breakpointPluginFamily` was removed, and `kindFamily`'s legacy branch is excluded by `hnoLegacy` in the executable correctness theorem. Remaining: move the legacy rule and counterexamples to `LeanNbadetTests`. **P2 fixed:** the unused `ComponentRule.step_rank_block` and `relocateStore_rank_block` fields and their dead rank-membership helpers were removed. `relocate`/`relocateStore` are consumed by `PluginFamily`, and `StoreRule.absorb` is used by the rejecting store rule. |
| `Modular/PluginCore.lean` | **P1 fixed.** The family interpreter delegates to generic cores (`pruneCompOf`, `greenOf`/`redOf`, `eventsOf`, `mergedOf`, `allRanksOf`, `finalCompOf`, `finalCompCOf`, `finalStepOf`, `transitionOf`, `runOf`, `WiOf`, `WallOf`, `SnewOf`, `relocStoreOf`), with bridge equations. |
| `Modular/PluginFamily.lean` | **P1 fixed.** The executable interpreter and rank proofs delegate to `PluginCore`; `deterministicPluginFamily` is documented as the deterministic-correctness carrier. The remaining P0 audit item is `acceptingBreakpointFamily`: it releases `store ∩ A` in every emptied tuple, while its language theorem needs `m = 1`, univ responsibilities, and an all-accepting NBA. `breakpointWithStandardFamily` is the intended single-tuple version, but the type does not enforce it. |
| `Modular/PluginFinal.lean` | **P1 fixed except one genuine store specialization.** Standard-component relocation, prune, signals, wall/fresh-set, transition/final-step, run, and priority bridges are generic in `PluginCore` and reused by base/rejecting plugins. Only `rejecting_relocState_store_eq` remains store-specific because it encodes the rejecting buffer algebra directly. |
| `Modular/PluginChecks.lean` | **Deleted.** The old `pluginDPA_*` language wrappers had no consumers; the two live breakpoint-store helpers moved to `Plugin.lean`, and setup data had already moved to `SccSetup`. |
| `Modular/ExecGate.lean` | **P1 fixed/stale.** The concrete `gateNBA`/`gate_*` regressions moved to `LeanNbadetTests/ExecGateRegression.lean` (`2f4a108`); the module now contains only `sccSetupE`, `totalizeStart`, and the production language theorems. |
| `Modular/HeuristicSoundness.lean` | **P0 fixed for the shipped API (`9726d1f`); P1 split.** The legacy empty-store `FamStateE.transition`/`run`/`prioSeq` machine and counterexamples were deleted with the legacy tests. The 2,442-line module is now a 19-line aggregator over `HeuristicSoundness/Core.lean` (1,400 lines: rule kinds, `FamStateE`, mirror definitions) and `HeuristicSoundness/Correspondence.lean` (1,076 lines: executable strategy/run correspondence and kind-generic bridge). |
| `Modular/Admissibility.lean` | **P1 docstring fixed.** It now states that it depends on `FamilyProfile` and is not a lightweight, dependency-free interface. |
| `Modular/AdmissibleLanguage.lean` | **P1 fixed.** The generic chain is single-NBA: `HeuristicData` carries the fixed `σ`, `p`, `hSCC`, and `hadm`, and `heuristicDPAFam_language_of_admissible` supplies that bundle directly. `localizedHeuristicData`, the all-standard fallback, and the `Eq.ndrec` transport were deleted. Data-independent generic lemmas no longer carry spurious `[HeuristicData]` binders. |
| `HeuristicComposition/HeuristicFamilyDefs.lean` | **P3 fixed.** The module header now points to `HeuristicComposition/Executable.lean` instead of the deleted `wip/legacy-heuristic/` archive. |
| `HeuristicComposition/AdmissibleConcrete.lean` | **P2 fixed.** `heuristicFamily_admissible` now reuses `heuristicFamily_ruleOf_cases`; the duplicate dispatch case split is gone. |
| `HeuristicComposition/Executable.lean` | **P2 fixed.** The abstract-family and executable-dispatch admissibility proofs share `heuristicDispatchBranches`; `kindFamily_heuristicFamilyE` reuses `kindFamily_heuristicFamilyOf`. |
| `HeuristicComposition/Generic/*` | **P1 fixed.** All seven modules are now aggregators over semantic submodules: `Soundness` (`Core`/`Analysis`), `BreakpointTransfer` (`Core`/`Regime`), `DetTransfer` (`Core`/`Transfer`), `Composition` (`Core`/`GoodPieces`/`Completeness`), `Engine` (`Core`/`Sigma`/`Soundness`), `ProfileMono` (`Core`/`Mhpsi`/`Regime`), and `RankStabilization` (`Core`/`Stabilization`/`Step34`). The wrapper chain is fixed (1.10), and all `maxHeartbeats` overrides are gone. |
| `Modular/Sanity.lean` | **P2 (fixed).** Moved to `LeanNbadetTests/Sanity.lean` in `1bcd0b8`. |

---

## 3. Thesis-conformance and semantic deviations

### 3.1 cslib pin in D0 is wrong (confirmed, P3)

`DEVIATIONS.md:16` says cslib is pinned at `87c249d`.  The actual pin is
`e806c8e639ed114bae022841ee2a3e92c0082dbe` (`lakefile.toml:29`,
`lake-manifest.json:8`).  `DEPS.md:8` records the correct pin.

### 3.2 Two priority encodings (fixed in `5e636ce`)

- Legacy `mPrio` (`Modular/Transition.lean:1149`) and `RawState.prio`
  (`PluginCore.lean:441`) use `2*k` / `2*max 1 k - 1`.
- Faithful `prioFamFaithful` (`PluginFamily.lean:403`) and
  `pluginDPAFamFaithful` (`HeuristicFamily.lean:28`) use
  `2*(k+1)` / `2*(k+1)-1`.

The heuristic capstone is about the faithful DPA.  `pluginDPA_base_language`,
`pluginDPA_rejecting_*`, and `pluginDPA_extSetup_language`
(`PluginChecks.lean:622–1178`) are about the legacy DPA.  There is no theorem
relating the two priority sequences.

**Question for the thesis mapping:** which of these is the intended final
semantics?  The docs call both the “sound final construction” and the
“heuristic capstone” final.  This must be resolved before publication.

### 3.3 Canonical SCC setup vs literal thesis buffer (confirmed, P1)

`ZeroRedBuffer.lean:29–64` contains a kernel-checked counterexample showing
that the literal unranked rejecting buffer is unsound in the 0-based model.
The sound construction is the ranked `extSetup` (`PluginChecks.lean:1058`),
whose theorem is `pluginDPA_extSetup_language*`.  `sccSetup`
(`Scc.lean:143`) and `modular_language_scc` (`PoolFrom.lean:808`) are a
different, ranked-tuple construction.

Do not describe `modular_language_scc` as the thesis-literal heuristic.  The
README currently says the canonical family uses the ranked rejecting buffer;
check all public prose for consistency.

### 3.4 Legacy breakpoint rule exposure (confirmed, P0)

`breakpointComponentRule` is still in:
`Plugin.lean:645`, `PluginFamily.breakpointPluginFamily:91`,
`RuleKind.breakpointRule:95`, and `kindFamily:161`.
The final executable theorem excludes it through `hnoLegacy`
(`Executable.lean:415/450`, `HeuristicSoundness.lean:3469`), not by type.

`soundBreakpointComponentRule` is used only by `PluginRegression`; no
language/transfer theorem exists for it.

### 3.5 `acceptingBreakpointFamily` has hidden `m = 1` restrictions
(confirmed, P0/P1)

`PluginFamily.lean:942` applies the breakpoint rule to every tuple and uses
`backgroundStoreRule Set.univ`.  The release rule removes `store ∩ A` in every
emptied tuple, so with `m > 1` the same `A`-states can be released into
multiple tuples.  The only language theorems require `σ.m = 1`, univ
responsibilities, and (often) all-accepting (`BreakpointCorrectness.lean:1171`,
`:1947–1948`, `:1985–1986`; `HeuristicFamily.lean:90`).

`breakpointWithStandardFamily` (`PluginFamily.lean:962`) is the intended
single-tuple version, but the type allows arbitrary `i0`/`A`.

### 3.6 `FamStateE.transition` vs `transitionStrategy` (mitigated, P0)

`FamStateE.transition` sets

`store := ⋃ deferred`

and drops the stepped background store.  `transitionStrategy` sets

`store := (image s.store x \ ⋃ released) ∪ ⋃ deferred`.

The store-discarding machine is now exposed only as
`legacyFamilyDPAE`/`legacyFamilyDPAEFaithful`, which are documented as
regression material.  Production and the language theorem use
`familyDPAEFaithfulStrategy` / `transitionStrategy`
(`HeuristicSoundness.lean` and `HeuristicComposition/Executable.lean`).

The breakpoint store-release counterexample is stated for the legacy
`legacyFamilyDPAE`; it is not a counterexample to the abstract
`pluginDPAFam`/`RawState.finalStepFam`, which passes the stepped store.

**Recommendation.** Move `legacyFamilyDPAE`/`legacyFamilyDPAEFaithful` and the
two counterexample namespaces to `LeanNbadetTests`, leaving only the
`transitionStrategy` machine in the shipped library.  Alternatively, delete the
legacy definitions and keep the counterexamples as comments.

### 3.7 `Generic.HeuristicData` per-NBA bundle (fixed, P1)

`HeuristicData` is now indexed by one distinguished NBA and stores the fixed
setup, plugin family, SCC-preservation proof, and admissibility proof.
`AdmissibleLanguage.heuristicDPAFam_language_of_admissible` constructs that
bundle locally. The former total `bundle`/`localizedHeuristicData` fallback and
its `if nba' = nba`/`Eq.ndrec` transport are gone.

Data-independent generic lemmas were also cleaned of the spurious
`[HeuristicData]` binders introduced by the fallback design, so the concrete
deterministic layer now elaborates without inventing a fake distinguished
instance (the dead `AdmissibleDet` module was later deleted).

### 3.8 `SCCPreserving` quantifies over unreachable SCCs (likely, P2)

`Scc.lean:136` requires every SCC to be contained in a responsibility.  A
setup covering only reachable SCCs fails the definition although the run never
visits the others.  This is a strengthening, not an unsoundness; document it
or restrict to reachable SCCs.

### 3.9 `modular_language_of_nonempty_total` naming (fixed)

The theorem was renamed from `modular_language_unconditional` to
`modular_language_of_nonempty_total`, which states its `hne`/`htotal`
hypotheses.  The totalized canonical form is `nbaToDpa_language`
(`Modular/NbaToDpa.lean`); `ExecGate.lean` retains the SCC-instance totalized
form `modular_language_scc_total_any`.  The unused `modular_language_of_mK`
capstone was deleted.

---

## 4. Dead code, orphan modules, and layering

Confirmed dead or orphaned:

- `Modular/RankBlock.lean`: zero declarations; only `LeanNbadet.lean:88`
  imported it.  Removed in `de8bf44`.
- `Modular/RankZero/Settled` route: deleted in `354b71c`; its key lemmas had no
  external consumers.
- `Correctness/Profile/Level.lean`: removed in `cb68347`.
- `PruneZero.lean`: reduced to the externally used `zeroBit` interface in
  `6d81297`; no further dead half remains.
- `Lineage.lean`: the unused DAG/carrier API was removed in `0d20186`; the
  remaining `mSlot` API is used by `GoodPred`/`LeftNoEntry`/`RightNoEntry`.
- `ReducedSplitTree.lean`: the unreferenced level machinery was deleted; the raw-tree hinge lemma remains.
- Dead capstones/wrappers removed: `Language`’s event capstone,
  `PoolFrom`’s `accepts_mDPA_of_eventual_mK`, `EventFrom`’s event capstone,
  `Correctness`’s prefix/two-head wrappers, and the specialized engine in
  `ProfileMonoKNeverRed` (`90e414e`, `2d93bfe`).
- Dead settled bridges removed: `GlobalProfileMono`’s pool helpers,
  `RankPrune`’s green/domRank bridges, and their `Transition` step forms
  (`3b80130`, `2d93bfe`).
- Removed in the pre-discussion cleanup: the unused heuristic language
  wrappers `_of_complete`, `_of_ruleTransfers`, `_of_settled`,
  `_of_settled_of_det`, `_of_settled_complete`, and `_viaAdmissible`; the
  settledness helper cluster in `Generic/Composition.lean`; and the unused
  modular `TerminalRegime.profileAt_stabilizes` / `profileAt_hbounded` pair.
- `RunDag`/`BufferDag`: buffer-aware predecessor is primary; the empty-buffer
  form is a one-step specialization.
- `Modular.lean:11–12`: only plain (non-`public`) imports in the library.
- `Normalize/Defs.lean`: imports reduced to `Pipeline`/NA basics; `Ranks`
  owns `MergeTheory`.
- `Exec.lean`: overgrown; `Examples.lean`: orphan comments and duplicate
  example data.

---

## 5. Documentation staleness

The high-impact contradictions in this section have been resolved: the dependency
pin, the priority encoding, the E3/E2 completeness forks, the engine/`PoolFrom`
duplication notes, and the build-status claims now match the tree.  The
`README.md` and `PLAN.md` module diagrams now list `RankTuple.lean`,
`RankTreeCore.lean`, `StateCount.lean`, and `PruneZero.lean`, and drop the
deleted `Profile/Level` module; the stale “remaining” wording in `PLAN.md` was
refreshed against the current tree.

---

## 6. Tests, CI, and repository hygiene

- **P1 test driver is mostly unasserted.** As audited,
  `LeanNbadetTests/ExecDemo.lean:23–46` and `ModularDemo.lean:34–46` were
  unasserted `#eval` prints; a wrong value still exited 0.  `9f464c8` added
  kernel-checked `example … := by decide` assertions for the inexpensive
  values.  The full `determinizeE` priority and reachable-cardinality checks
  still need a dedicated test executable or a higher-heartbeat kernel check.
- **P1 regression/probe modules were library modules (fixed).**
  `Sanity`, `PluginRegression`, `Regression`, and `BreakpointSoundProbe` moved
  to `LeanNbadetTests` in `1bcd0b8`; the `gate_*` regressions moved in
  `2f4a108`.
- **P2 CI is coarse (fixed).** `.github/workflows/lean_action_ci.yml` now has
  `paths-ignore` for docs/wip/opencode files, `concurrency` with
  `cancel-in-progress`, `timeout-minutes: 45`, and pinned action SHAs.
- **P2 pre-commit hook is not tracked (fixed).** `scripts/pre-commit` and
  `scripts/install-hooks.sh` are tracked; the installer copies the gate into
  `.git/hooks/pre-commit`.
- **P2 archived `wip` tree is text-only and has broken imports.**
  `wip/legacy-heuristic/*.lean` import old module paths that no longer exist;
  `wip/ExtSim.lean` imports `ExtReloc`, which is archived as `wip/ExtReloc.lean`.
  Add a README stating the archive is not buildable, or fix the imports.
- **P3 `.lake.old-4.31` is a 2.5 GB local artifact** documented in
  `DEPS.md:54–55`; delete if the revert procedure is no longer needed.
- **P3 `RankBlock.lean` empty module (fixed):** removed in `de8bf44`.

---

## 7. Performance and classical-choice debt

- **`maxHeartbeats` overrides (fixed):** all 101 library-wide
  `set_option maxHeartbeats` overrides have been removed; the root build is
  green at the default heartbeat budget.
- **33 file-scoped `attribute [local instance] Classical.propDecidable`**
  declarations and 115 `Classical.propDecidable` uses remain.  Fourteen
  removable file-scoped attributes were deleted in the performance pass; the
  remaining ones are required by `if h : ∃ …` definitions or by local proof
  elaboration and must be scoped to individual declarations if removed.
- **`ambientDec` is `Classical.propDecidable`** (`ProfileMono.lean:185–186`);
  the “executable” final theorems instantiated with it are not computational.
- **12 `haveILetI` suppressions, 8 `unusedArguments` suppressions.**
  `RightNoEntry.lean:26` is file-scoped, not local.  Correct and, where
  possible, scope locally.

---

## 8. Recommended remediation order

### P0 — resolve semantic/API hazards before calling this publication-ready

1. ~~Decide the final priority encoding.~~  Fixed in `5e636ce`: green `2k+2`,
   red `2k+1` everywhere.
2. ~~Resolve `FamStateE.transition` vs `transitionStrategy`~~ **Mitigated:**
   the store-discarding API is now explicitly `legacyFamilyDPAE` /
   `legacyFamilyDPAEFaithful`, production uses
   `familyDPAEFaithfulStrategy`, and the counterexamples are scoped to the
   legacy machine.  The legacy definitions and tests were later deleted.
3. ~~Remove the legacy breakpoint rule from the public dispatch~~ **Fixed for
   the DPA API:** the legacy DPAs and counterexamples were removed with the legacy tests;
   `kindFamily` still has the branch for the executable mirror, but the
   correctness theorem requires `hnoLegacy`.
4. State `acceptingBreakpointFamily`/`breakpointWithStandardFamily` with the
   actual single-tuple/all-accepting restrictions in the types, or generalize
   them.
5. Fix the wrong cslib pin and the “final construction” claims in
   `DEVIATIONS.md`/`README.md`.

### P1 — reduce the proof-architecture duplication

6. ~~Make one arbitrary-start global-never-red engine primary; delete the
   `…From` copies.~~ Done in `90e414e`; `PoolFrom` now specializes the shared
   `ProfileFrom` analysis.
7. Make σ-general E2/E3 primary; derive the base path at identity.
8. ~~Collapse `RankTree`/`RankTreeCore` onto `RankTuple`.~~ Done in `221b0b4`.
9. ~~Unify `hpsi`/`hpsiσ` and the `StepCtx` generic/σ proofs.~~ StepCtx done in `8c088d9`; Hpsi partially done in `d925c60` (`hpsiσ` wrapper + five lemmas).
10. Collapse `PluginCore`/`PluginFamily`/`FamStateE` onto one rule
    interpreter; delete the `RawState` relocation bridge lemmas.
11. ~~Replace the per-NBA `HeuristicData` bundle with a fixed single-NBA
    setup/family.~~ Done.
12. Unify the six heuristic-dispatch case splits and the six wrapper
    language theorems.

### P2 — delete dead code and fix layering

13. Dead-code sweep largely done: `Profile/Level`, `PruneZero`’s unused half,
    `Lineage`’s DAG section, and the dead capstones/wrappers are removed.
    Remaining: none from this group.  (`RankBlock` was
    removed in `de8bf44`.)
14. ~~Move `ExecGate`’s remaining `gate_*` regressions to tests.~~  Done in
    `2f4a108`; all regression/probe modules are now in `LeanNbadetTests`.
15. ~~Split `Exec`, `HeuristicSoundness`, `BreakpointCorrectness`, and the
    Generic chain into semantic modules.~~ Done.
16. ~~Move setup data out of the correctness layers.~~  Done: `extSetup` /
    `rejectingStates` / `activeSCCSetup` live in the light `Modular/SccSetup`,
    and `startSlice` / `initialMacroState` live in `Correctness/ExecCorr`.
17. ~~Fix `Normalize/Defs` and `RankTreeCore` imports.~~ Done.

### P3 — documentation and performance

18. Correct all stale docs in section 5; make `README`/`PLAN`/`DEVIATIONS`
    describe the actual final semantics and module layout.
19. ~~Harden CI and track the hook; assert all inexpensive demo values.~~  CI
    now has path filtering, concurrency, a timeout, and pinned action SHAs;
    `scripts/install-hooks.sh` installs the tracked gate.  The demos now assert
    the step/transition/run values; only the full `determinizeE` priority and
    `reach` cardinality stay prints because kernel reduction is impractical.
20. ~~Remove `maxHeartbeats` overrides.~~ All are gone. Remaining: scope the
    33 necessary file-scoped `Classical.propDecidable` attributes.

---

## 9. Verification notes

- Duplication pairs were checked by declaration-name search and direct source
  comparison at the cited lines.
- Dead-code claims were checked by searching for references outside the
  defining module.  “No external reference” means no other `.lean` file
  mentions the declaration; it does not rule out use by `simp`/typeclass
  search.
- The `FamStateE.transition`/`transitionStrategy` difference and the
  `mPrio`/`prioFamFaithful` difference were checked directly in the
  definitions.
- The `acceptingBreakpointFamily` restriction was checked in the language
  theorems (`σ.m = 1`, `prt = univ`, `nba.accept = univ`).
- Documentation counts were checked against the source at this commit:
  12 `haveILetI`, 8 `unusedArguments`, 0 `maxHeartbeats` overrides, and 33
  local `Classical.propDecidable` attributes (115 uses including those).
- `RankZero`/`Settled` is marked “largely dead” rather than “definitely dead”
  because a few settlement names still appear in `Correctness.lean` and
  `GlobalProfileMono.lean`; those uses should be traced to the final capstone
  before deletion.
