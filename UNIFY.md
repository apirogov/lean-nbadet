# Unify base, modular, and heuristic constructions

Status: **implemented; the full quality gate is green**.
Branch: do the work on `unify/store-parametric`, merge to `main` only when the
whole gate is green.

## Implementation result

- `HeuristicData` now carries `AdmissibleRuleCases` and `FamilyFacts`; it no
  longer assumes the background store.  The store-sensitive predecessor chain
  takes explicit family/store equations, and `backgroundFamilyFacts` packages
  the resulting background reachability proof.  `rejectingFamilyRules` and
  `rejectingFamilyFacts` package the rejecting instance.
- `heuristicDPAFam_language_of_admissible` accepts rule/fact parameters.
  `modular_language_of_nonempty_total` is the rejecting-plugin instantiation,
  via the priority bridge to `mDPA`.  The canonical, kind-family, executable,
  and single-tuple language theorems are preserved.
- The duplicated arbitrary-start/language chain (`EngineFrom`, `EventFrom`,
  `Language`, `ProfileFrom`), `GlobalProfileMono`, and the old tail-transfer
  modules (`Regime`, `Transfer`, `TailTransfer`) are deleted.  The old pool
  engine, the `mRun` Step-3/4 tail, and the general capstone in `Correctness`
  are removed as well.
- `ModularLanguage` (formerly `PoolFrom`) is now a small capstone interface.
  `ProfileMonoReloc` and
  `TerminalRegime` remain only as shared profile infrastructure actually used
  by the generic engine; they no longer contain the old modular language proof.
  `Correctness` retains the shared event facts and single-tuple priority
  bridge.  `TotalizeStart` and `TimeShift` are leaf modules introduced to break
  import cycles without retaining the old engine.

## Goal

One rule-parametric framework proves the language theorem for:

- the base construction (single tuple, full coverage, empty store);
- the modular construction (arbitrary SCC-preserving setup, rejecting buffer);
- the heuristic construction (admissible dispatch, background store).

No loss of functionality: every current public capstone must still be proved,
with the same or a clearly documented compatibility statement.  No `sorry`,
`native_decide`, custom axioms, or heartbeat overrides.

## Current facts (verified in the tree)

`RawState` is already store-parametric.  `RawState.relocStoreOf`
(`Modular/PluginCore.lean`) computes the new store as

```
(store.relocate stepStore (store.carrier stepStore ∩ U) (⋃ Wi) U
  \ ⋃ released) ∪ ⋃ deferred
```

The three instances are in `Modular/RuleDefs.lean` / `Modular/Plugin.lean`:

| instance | `init` | `step` | `relocate` |
|---|---|---|---|
| `emptyStoreRule` | `∅` | `∅` | `∅` |
| `backgroundStoreRule A` | `st ∩ A` | `setImage st x ∩ A` | `st` |
| `rejectingStoreRule` | `id` | `setImage st x` | `(st \ W₀) ∪ (Wᵢ \ U)` |

`AdmissibleFamily` (`Modular/Admissibility.lean:45`) currently hardcodes
`p.store = backgroundStoreRule Set.univ`; that is the only thing preventing the
framework from being instantiated at the other two stores.

### Existing bridges (do not reprove)

- `RawState.ofMacroState` and `RawState.run_eq_ofMacroState_of_step`
  (`Modular/PluginFinal.lean`).
- `rejecting_run_eq_ofMacroState`, `rejecting_prio_eq`
  (`Modular/PluginFinal.lean:604–629`): the rejecting-plugin run/priority is
  exactly `MacroState.mRun`/`MacroState.mPrio`.
- `base_run_eq_ofMacroState`, `base_init_eq_of_U_univ`,
  `pluginDPA_base_prioSeq_eq`, `pluginDPA_base_accepts_iff`
  (`Modular/PluginFinal.lean:493–583`): base-plugin run/priority is exactly
  `MacroState.mRun`/`MacroState.mPrio` under `Relocate.U σ = univ` and empty
  buffer.
- `mDPA_single_prioSeq_eq_determinizeG`
  (`Modular/Correctness.lean`): identity-strategy single-tuple priority
  equality with executable base `determinizeG`.
- `dpa_accepts_congr_prioSeq` (`Automata/Acceptance.lean`): acceptance is
  determined by the priority sequence.

### Store-sensitive proof obligations

Only a small part of the heuristic chain uses the store rule directly.

1. `Admissibility.initFam_tracked_of_admissible`
   (`Modular/Admissibility.lean:221`)
   - background/rejecting: `Tracked = nba.start`;
   - empty: only `Tracked = nba.start ∩ U`, so the empty instance needs
     `Relocate.U σ = Set.univ`.
2. `Admissibility.trackedStepOfAdmissible`
   (`Modular/Admissibility.lean:386`): final-step tracking; uses `step` and
   `relocate`.
3. `Analysis.heuristicRelocQtOfMemStoreOfPrt`
   (`Generic/Soundness/Analysis.lean:1099`): needs `step = setImage`.
4. `Analysis.heuristicExistsPredOfMemStepStore` (`:1201`): needs
   `step = setImage`.
5. `Analysis.heuristicTrackedRunReach` (`:1466`): initial and final-step
   tracking/reachability.
6. `Analysis.heuristicStoreSuccMemRelocOfBreakpoint` (`:1635`): needs
   `step = setImage`.
7. `Generic/Soundness/Core.lean:75` (`admissibleStore`): the canonical
   `heuristicFamily` store equation.

The modular instances for (1), (2), and (5) already exist:

- `mRun_tracks_from` (`Modular/Dpa.lean:225`) and `mRun_tracks`
  (`Modular/Scc.lean:182`);
- `mReachFromStart_of_Qs` (`Modular/BufferDag.lean:119`), using
  `exists_predecessor_mRun_of_mem_Qs_next` and `Prelim.Konig.ancestor`.

These must be **extracted before deleting any modular analysis module**.

## Target architecture

```
RuleDefs / StoreRule
        │
        ▼
StoreFacts nba σ st          -- small interface, three obligations
        │
        ▼
AdmissibleFamily nba σ p     -- store facts + per-tuple rule cases
        │
        ▼
HeuristicComposition/Generic -- ONE language engine
        │
        ├── backgroundStoreRule  → heuristicDPAFam_language_of_admissible
        ├── rejectingStoreRule   → modular_language_of_nonempty_total
        └── emptyStoreRule + U=univ → base single-tuple language theorem
```

`mDPA` and `determinizeG` remain as compatibility/executable views; their
language theorems must be derived from the framework, not from a second engine.

## Revised execution plan (after the store-hook investigation)

The per-tuple hook and tail-sound engine already exist.  The blocker is the
store policy: `AdmissibleFamily` hardcodes `backgroundStoreRule`, and the
background reachability/soundness lemmas are written against it.  The correct
order is to make those lemmas store-fact-parametric **first**, then change the
data bundle, then delete the modular engine.

### 1. Generalize the background reachability lemmas to store-fact parameters

Replace the `[HeuristicData]`/`admissibleStore` coupling in
`HeuristicComposition/Generic/Soundness/Analysis.lean` with explicit parameters
`(p : PluginFamily Q Symbol σ)` and `(hstoreBg : p.store = backgroundStoreRule univ)`.

Named lemmas to generalize, in dependency order:

1. `heuristicRelocQtOfMemStoreOfPrt`
2. `heuristicExistsPredOfMemStepStore`
3. `heuristicExistsPredOfMemWall`
4. `heuristicExistsPredOfMemReloc`
5. `heuristicExistsPredOfMemFinalStep`
6. `heuristicTrackedRunReach`
7. `heuristicStoreSuccMemRelocOfBreakpoint`
8. `heuristicBreakpointTrackedFromBreakpoint`
9. `heuristicBreakpointTailSoundFamOfSettlesAcc`
10. `heuristicGreenFam_reach`
11. `heuristicDPAFam_sound_of_all_accept`
12. `heuristicBreakpointTrackedRunOfNoBreakpoints`

These are the lemmas that actually use the store equation.  Their proofs keep
their mathematical content; only the store/fact parameters change.  Build after
each lemma and commit when green.

### 2. Change the generic data bundle

In `Generic/Soundness/Core.lean` replace `HeuristicData.adm` by
`rules : AdmissibleRuleCases` and `facts : FamilyFacts`.  The class must no
longer carry the background-store equation.

Replace the chain's uses:

- `heuristicTrackedStep` → `facts.tracked_step`
- `heuristicRunMemCompOrStoreOfMemPrt` → `runFamMemCompOrStoreOfFacts`
- the three `heuristicTrackedRunReach` call sites → `facts.reach`
- `admissibleStore` → the explicit store-fact parameter from step 1

The rule-case-only lemmas already accept `AdmissibleRuleCases`.

### 3. Build the rejecting instance

`RejectingTracking.lean` already proves `rejecting_tracked_step` and
`rejecting_reach`; `StoreFacts.lean` supplies `initFam_tracked_rejecting` and
the step/carrier facts.  Package them as `FamilyFacts` for
`PluginFamily.ofPlugin rejectingPlugin`.

Build `FamilyFacts` for the background family generically with the generalized
lemmas from step 1, and for the canonical/kind families by instantiation.

### 4. Derive the modular capstone from the framework

`RejectingBridge.lean` already proves
`pluginDPAFamFaithful_rejecting_prioSeq_eq_mDPA` and a conditional
`modular_language_of_admissible_rejecting`.  Replace the `hadm` hypothesis by
the rejecting rules/facts from step 3, then replace the body of
`modular_language_of_nonempty_total` by the framework instantiation.

The public `mDPA` capstone must remain available with the same statement.

### 5. Delete the duplicated modular engine

Only after step 4 is green, remove `EngineFrom`, `ProfileFrom`, `PoolFrom`,
`GlobalProfileMono`, `ProfileMonoReloc`, `TerminalRegime`, `Language`, and the
generic parts of `Correctness` that only served the old capstone.  Keep `mDPA`,
`mRun_tracks_from`, `mReachFromStart_of_Qs_mem`, and the store-specific
tracking lemmas.

Expected deletion: **roughly 10–13k lines**.

### 6. Unify base and modular (separate phase)

After step 5, handle `determinizeG` vs modular single-tuple.  The remaining
obstacle is the `A = ∅` merge key (`domRank = 2|Q|+1` vs `poolSize + arity + 2`).
Either align that key and reprove the arbitrary-strategy single-run equality, or
prove acceptance equivalence without pointwise priority equality.  This is a
separate semantic/proof task and must not block steps 1–5.

## Checkpoints and rollback
## Checkpoints and rollback

- Run `lake build 2>&1 | tee /tmp/build_check.log` after **every** `.lean`
  edit; inspect `/tmp/build_check.log` rather than rebuilding blindly.
- Run `scripts/check-quality.sh` at each lettered milestone and before every
  commit.
- If an instance cannot be discharged, stop at the last green commit and record
  the exact failing invariant here; do not delete anything until A5 is green.
- `main` stays green throughout; merge only when the whole sequence is done.

## Open risks

1. `StoreFacts.step_tracked` may be family-specific, not store-specific.  If so,
   make it a field of `AdmissibleFamily` and supply it per instance instead of
   forcing a single store-only proof.
2. The rejecting instance may need buffer-specific hypotheses beyond
   `SCCPreserving`; add them to the instance, not to the shared framework.
3. `determinizeG` arbitrary-strategy alignment is a semantic choice and must be
   reviewed separately; it is not covered by the store-parametric work.
4. Line-count estimates assume A5 lets the old modular engine be deleted.  If
   the capstone derivation fails, the estimate does not apply.
