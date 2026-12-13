# Unify base, modular, and heuristic constructions

Status: **investigation complete, implementation not started**.
Branch: do the work on `unify/store-parametric`, merge to `main` only when the
whole gate is green.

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

## Work items

### A0 — branch and baseline

- [x] `git checkout -b unify/store-parametric`
- [x] Record `lake build` and `scripts/check-quality.sh` green at the current
      `main` commit.
- [ ] Write down the current capstone statements that must survive:
  `modular_language_of_nonempty_total`, `modular_language_scc`,
  `determinizeG_language`, `determinizeG_complete`,
  `heuristicDPAFam_language_of_admissible`,
  `executableHeuristic_language_generic_total_any`, and the three strategy
  instances.

### A1 — extract the modular tracking lemmas

Move the following to a low module (`Modular/Dpa.lean` or a new
`Modular/Tracking.lean`) so they survive later deletions:

- [x] `mRun_tracks_from`, `mRun_tracks`; (already below the deletion set)
- [x] `mReachFromStart_of_Qs`, `exists_predecessor_mRun_of_mem_Qs_next`;
      (already below the deletion set)
- [x] any `mInit_Qs` / initial-tracking helper they need.
- [x] `lake build`; tracking already extracted in effect.

### A2 — introduce the store-facts interface

Progress: `Modular/StoreFacts.lean` now provides `initFam_tracked_of_init`
and the background / rejecting / empty initial-tracking instances.
`Modular/RejectingTracking.lean` provides `rejecting_tracked_step`,
`rejecting_reach`, and the rejecting step-state correspondence, so the
rejecting instance's four core facts are already available.

Add a small structure in `Modular/RuleDefs.lean` or `Modular/Admissibility.lean`:

```lean
structure StoreFacts (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (st : StoreRule Q Symbol) : Prop where
  init_tracked : (RawState.initFam st nba σ).Tracked = nba.start
  step_tracked : ...   -- final-step tracking for a standard-rule family
  reach : ...          -- tracked states are reachable from nba.start
```

The exact statements must match the current proofs of
`initFam_tracked_of_admissible`, `trackedStepOfAdmissible`, and
`heuristicTrackedRunReach`; do not strengthen them unnecessarily.

- [ ] Define `StoreFacts`.
- [ ] Change `AdmissibleFamily` to carry `StoreFacts nba σ p.store` instead of
      `p.store = backgroundStoreRule univ`.
- [ ] Keep `AdmissibleFamily.ruleCases` unchanged.
- [ ] Prove the `backgroundStoreRule univ` instance from the current lemmas.
- [ ] `lake build`; fix all downstream uses of `AdmissibleFamily.store`.
- [ ] Commit `Parameterize admissibility by store facts`.

### A3 — generalize the store-sensitive lemmas

For each of the seven lemmas above:

- [ ] Replace `h.store`/`admissibleStore` rewrites by the corresponding
      `StoreFacts` field or by a case split on the store rule.
- [ ] `heuristicRelocQtOfMemStoreOfPrt`,
      `heuristicExistsPredOfMemStepStore`, and
      `heuristicStoreSuccMemRelocOfBreakpoint` need only `step = setImage`;
      prove a shared helper for that case.
- [ ] `initFam_tracked_of_admissible`, `trackedStepOfAdmissible`, and
      `heuristicTrackedRunReach` use the three interface fields.
- [ ] `lake build`; commit `Generalize store-sensitive analysis lemmas`.

### A4 — rejecting-store instance (modular construction)

- [x] Show `PluginFamily.ofPlugin rejectingPlugin` has store
      `rejectingStoreRule` and all rules standard.
- [x] Discharge the rejecting tracking/reachability facts using
      `StepState.relocate_tracks`, `mReachFromStart_of_Qs_mem`, and
      `rejecting_run_eq_ofMacroState`.
- [ ] Prove `AdmissibleFamily nba σ (PluginFamily.ofPlugin rejectingPlugin)`
      for any `SCCPreserving nba σ` (pending the interface refactor).
- [ ] `lake build`; commit `Instantiate the framework at the rejecting store`.

### A5 — derive the modular capstone from the framework

- [x] Prove `pluginDPAFamFaithful (PluginFamily.ofPlugin rejectingPlugin)`
      has the same priority sequence as `MacroState.mDPA nba σ dec σs` using
      `rejecting_prio_eq` and `rejecting_run_eq_ofMacroState`
      (`RejectingBridge.lean`, conditional derivation already compiled).
- [ ] Use `heuristicDPAFam_language_of_admissible` plus
      `dpa_accepts_congr_prioSeq` to obtain
      `ωAcceptor.Accepts (MacroState.mDPA …) w ↔ ωAcceptor.Accepts nba w`.
- [ ] Replace the body of `modular_language_of_nonempty_total` by this
      derivation, keeping its statement unchanged.
- [ ] `lake build` and `scripts/check-quality.sh`; commit
      `Derive modular language from the shared framework`.

### A6 — delete the duplicated modular engine

Only after A5 is green, delete the generic modular analysis that is no longer
used by the capstone:

- [ ] `Modular/EngineFrom.lean` (1653 lines)
- [ ] `Modular/ProfileFrom.lean` (835)
- [ ] `Modular/PoolFrom.lean` (698)
- [ ] `Modular/GlobalProfileMono.lean` (226)
- [ ] `Modular/ProfileMonoReloc.lean` (5364)
- [ ] `Modular/TerminalRegime.lean` (452)
- [ ] `Modular/Language.lean` (292)
- [ ] the generic parts of `Modular/Correctness.lean` that only served the old
      capstone.

Keep `mDPA`, `mRun_tracks_from`, `mReachFromStart_of_Qs`, the `ofMacroState`
bridges, and all store-specific tracking lemmas.

- [ ] Remove the deleted modules from `LeanNbadet.lean` via
      `lake exe mk_all --lib LeanNbadet`.
- [ ] `lake build`, `scripts/check-quality.sh`.
- [ ] Commit `Delete the duplicated modular standard engine`.

Expected deletion: **roughly 10–13k lines**.

### A7 — empty-store instance (base construction)

- [ ] Prove `StoreFacts nba σ emptyStoreRule` under `Relocate.U σ = univ`.
- [ ] Show `PluginFamily.ofPlugin basePlugin` is admissible for
      `SCCPreserving nba σ` with `Relocate.U σ = univ`.
- [ ] Derive the base-plugin language theorem from the framework and
      `pluginDPA_base_accepts_iff`.
- [ ] `lake build`, `scripts/check-quality.sh`; commit
      `Instantiate the framework at the empty store`.

### A8 — executable base `determinizeG`

This is **not** solved by the store interface.  `determinizeG` is the
`RankTuple` executable construction, and for arbitrary merge strategies it
differs from modular at `A = ∅` (`domRank = 2|Q|+1` vs `poolSize + arity`).

Choose one:

- [ ] **Preferred:** align the base A-empty merge key with modular and reprove
      `mDPA_single_prioSeq_eq_determinizeG` for arbitrary strategies; or
- [ ] prove acceptance equivalence without pointwise run equality; or
- [ ] keep the base correctness engine if the semantic change is not acceptable.

Only then consider deleting `Correctness/Soundness/*` and
`Correctness/Completeness/*`.  Preserve `determinizeG_language`,
`determinizeG_complete`, the three strategy theorems, and the finite-DPA size
bound.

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
