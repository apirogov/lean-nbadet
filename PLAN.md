# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).  This file is the current status + road map.
Workflow rules are in `AGENTS.md`; the deviation register in `DEVIATIONS.md`.

---

## Current state

`lake build` (root target) is green: **1838 jobs, 0 errors, 0 sorries,
0 warnings, 0 `maxHeartbeats`** (toolchain `v4.35.0-rc3`).  Every theorem is
kernel-checked with only the three standard axioms; the project has **zero
`native_decide`**; the pre-commit hook blocks any `sorry` (baseline 0).

**The base thesis statement is proven, for all merge strategies.**  Soundness
`nba_to_dpaσ` (arbitrary `MergeStrategy`), completeness `determinizeG_complete`
(any `StrategyCorr`), the identity (Muller–Schupp), Safra and max-collapse
strategies with executable DPAs and language-equality theorems;
`exists_finite_dpa_all` (unconditional finite-state form); priority bound
`≤ 4|Q|+3`; size bound on `(|Q|²+1)^{|Q|}` states.  (See *Deliverables* below.)

**The modular (optimizing) general-`m` language theorem (`m > 1`) is the
remaining work.**  It is reduced on branch `global-soundness` (green,
hole-free) to the three blocks below; the `m = 1` theorem
`mDPA_single_language` is unconditional and is the regression gate.

---

## Modular language (general m) — FAITHFUL WORK PLAN

Guiding principle: this follows `optimizations.tex` (thm, §145–320) and the base
`determinization.tex` proofs (`lem:nba_to_dpa`, `lem:dpa_to_nba`) **structurally**.
No assumption may be introduced that is not in the thesis: in particular **no
"bottom SCC" / `hclosed`**, no tuple-wide "settledness" (`hsub`/`S_new = ∅`),
no "position `0` carries rank `0`" (`hr0`), and no `Qt`-closure over all tracked
states. Those are generally false for non-bottom SCCs and are removed.

### Status: what is reduced

`modular_language_of_not_mRed` proves `Accepts (mDPA nba σ dec σs) w ↔
Accepts nba w` **modulo**:
1. `SCCPreserving nba σ` (per-instance; discharged by `sccSetup`);
2. `hnred` and `hev` (soundness analysis, Block A);
3. `hCompleteAnalysis` (DPA acceptance → `TailComplete`, Block B);
4. `hCompleteTransfer` (`TailComplete` → NBA acceptance, Block C).

Everything else is wired (`hEvent_of_eventually_not_mRed`, `tailSound_of_event`,
`accepts_of_tailSound`).  The `m = 1` theorem is unconditional.

### Removed (incorrect shortcuts — do not reintroduce)

Deleted `Modular/GreenZeroSettled.lean`, `Modular/AcceptingRun.lean`, and the
`SettledAt`/`Qt`-closure/live lemmas from `GlobalProfileMono`:
* `settledAt_of_QtClosed_at`, `eventually_settled_of_eventually_QtClosed`
  (`QtClosedAt` = "every tracked successor stays in `prt i`"); **false for a
  non-bottom SCC**.
* `settledAt_of_live` (`hlive` for the actual letter); false when a tracked
  state has no `w n`-successor in `prt i`.
* `reducedSucc_zero_inter_prt_nonempty_of_green_zero` (`hr0`); ranks are not
  position-sorted, so position `0` need not carry rank `0`.
* `mem_mDagPiece_of_mem_finalComp_settled`, `pred_of_mem_finalComp_settled`
  (assume `S_new = ∅`); states can enter a tuple from other tuples.
* `mPruneOf_zero_not_red_of_settled(_arity_zero)`,
  `eventually_zero_not_red_of_eventually_settled` (assume the settled regime).
* `Modular/CompleteAnalysis.lean` (`hsettled` capstone restructure).

Kept (genuinely general): `Scc.exists_hom_same_scc_of_ne` /
`path_exists_hom_of_length_ne_zero`; `Prune/Absorption`
(`pruneWalk_some/none_ranks_ne_zero`, `zero_not_mem_slice_of_two_head_empty`);
`GlobalProfileMono.mState_poolSize_pos`, `mState_poolSize_add_offset_ne_zero`.

### Block A — Soundness (faithful: run profile, no closed SCC)

Thesis: an accepting run `ρ` eventually stays in one SCC `C ⊆ prt(i)`; `relocate`
cannot worsen `ρ`'s rank-profile after that (it only acts across SCC/tuple
changes); then apply `lem:nba_to_dpa` to the tuples `t_{i,k}`.
* Tracking is done (`mRun_final_tuple`): `ρ` stays in tuple `i` from some `N`.
* **Structural crux (replaces `StepRegime.hclosed`):** prove `relocate` **does
  not worsen `ρ`'s global rank profile** relying only on `ρ`'s states lying in
  `prt i` (`hprt`) — not on all of `prt i` being closed.  Use
  `mPruneOf_slice_eq` / the relabel form and show partial `Wᵢ` removal can only
  make the run's `kcut`/`profileLEk` smaller (delete downward, never extend).
  This is the only place `hsub` was being abused; do it as a one-sided
  non-worsening lemma, per thesis, not as equality.
* Then per-step profile monotonicity of `ρ` (`hmono` on `ρ`'s profile) and the
  thesis's Step 3/4 (`k = mK` is not red, then green i.o.) give `hnred`/`hev`.
* Keep the global-rank engine work already done (`GlobalProfileMono` ψ package,
  density toolkit, `left_child_lt_k_step_global`,
  `merged_prelude_of_lt_k_global`); it operates on `ρ`'s profile and is
  unaffected by the removed tuple-wide assumptions.

### Block B — Completeness analysis (faithful: priority + same-tuple)

Thesis: the most important rank `k` is green i.o. and red f.o.; eventually `k`'s
set lies in a fixed tuple `i`; apply `lem:dpa_to_nba` to `t_{i,k}`.
* **Red-`k` finiteness for all `k`** from acceptance's min-i.o.-even priority.
  Use the thesis's 1-based encoding correctly in 0-based form (trivial, as you
  said): green `2(k+1)`, red `2(k+1)−1`, so red-`k` `<` green-`k` for **every**
  `k` (including `0`).  Then `red_fin_of_no_smaller` holds for `k = 0` as well —
  no settledness, no `hsettled`, no run needed.
* **Same-tuple property:** from `SCCPreserving` and
  `nba_scc_eventually_constant`, the important rank's carrier eventually stays
  in one tuple `i` (the run's terminal SCC tuple).  Formalize as: `mRankSet`/
  rank-`k` set is eventually in a fixed tuple, green i.o./red f.o. there.
* Produce `TailComplete` for `(i, j, k)` from these — **using only per-tuple
  rank facts**, not the old `SettledAt` machinery.

### Block C — Completeness transfer (faithful: `lem:dpa_to_nba` on `t_{i,k}`)

* `tailComplete_transfer : TailComplete … i j r → Accepts nba w`, general
  `σ, σs, m`, **no bottom-SCC assumption**, by reducing to the already-proven
  single-tuple `Completeness/E3σ.exists_accepting_runσ` for the fixed tuple `i`.
* **Foundation built (`Modular/RunDag.lean`):** `sccPreserving_mem_prt`
  (`⋃prt=Q`), `buffer_eq_empty_of_scc`, and the faithful cross-tuple
  *coverage* `mem_reducedSucc_of_mem_finalComp` — every state of a successor
  set has a predecessor in some tuple via a reduced-successor edge, with **no
  `S_new=∅` / bottom-SCC assumption** (fresh-set states are chased to the tuple
  they were relocated from, using only buffer-emptiness).
  `mem_finalComp_of_mem_reducedSucc` (successor coverage),
  `mDagPieceX`/`mDagEdgeX`/`mDagMarkedX`, `exists_nacc_of_not_markedX`
  (unmarked edge carries a non-accepting successor), `mDagPieceX` source/target
  projections and `exists_nacc_spec`.
* **Cleanup:** the cross-tuple infinite-path definitions (`mBadRunPath`,
  `mBadFrom`) were removed; the good-left neighbour now uses the faithful
  same-tuple `mBadFromSame` (bad path inside the fixed tuple `i`).
* **Built (`Modular/GoodSet.lean`):** `mRankIdx`, `mGoodLeftCand`/`mGoodLeft`
  (+ `_spec`/`_lt`), `mGoodSet` (`good(i)` on the `k`-cut), `mGoodSet_nonempty`,
  `mBadFromSame`-based `mGoodLeft_bad`.
* **Global-rank foundation complete (`GoodSet`):** `finalComp_ranks_globally_dense`,
  `allRanks_dense_below_k`, `rankShift_allRanks_eq_of_frozen` (`rankShift k = k`),
  `mStep_rightChild_rank`, `mergedEntry_rank_of_lt_k`, `mergedEntry_r_eq_of_grp`,
  `mPruneOf_domRank_eq_mK` (per-tuple `domRank = mK` when `k` active),
  `nextComp_sets_mem`, `prune_slot_lt_of_lt`, `mPrunedSlice_rank_inj`.
  (`allRanks_dense_below_k`/`rankShift_allRanks_eq_of_frozen` use a temporary
  `maxHeartbeats 2000000` workaround with justification comments; refactor over a
  generic macro-state pending.)
* **Done (`Modular/LineageStep.lean`):** `finalComp_rank_eq_k_of_rightChild`
  and `mK_lineage_step_of_rightChild` — the same-tuple, in-`prt i` rank-`k`
  lineage step (rank preserved + `k` not green), which is the thesis
  `k_lineage_step` on the fixed tuple.
* **Insight (relocated slice structure, for `right_no_entry`/`left_no_entry`).**
  `mReloc_toPreSlice` decomposes tuple `i`'s pre-slice as
  `step.toPreSlice.map (e ↦ ⟨e.s \ Wi, e.r⟩) ++ [⟨Snew, poolSize+i⟩]`, with
  `Wi = (step comps i).Qt \ prt i`.  So the only difference to the base `step`
  slice is (a) states outside `prt i` are deleted from the first `step.arity`
  entries (positions/ranks unchanged) and (b) one trailing `Snew` with fresh
  high rank `poolSize+i > k` (append order).  Consequences:
  - the unique rank-`k` pre-position is `a = 2·rIdx+1` (right child of the
    rank-`k` position `rIdx`; left children get fresh ranks `≥ poolSize`), with
    set `rightChild · \ Wi` and rank `k` (`mStep_rightChild_rank/_set`);
  - the successor `q`'s entry is at `b = 2j`/`2j+1` with `a < b` when
    `rIdx < j`, and `q ∈ finalComp ⊆ prt i` keeps it nonempty;
  - deleting outside-`prt i` states can only drop entries, not reorder them, so
    the slot order is preserved: `prune_slot_lt_of_lt` gives `slot a < slot b`
    regardless of `Wi`, then `MergeSpec.grp_lt_of_right` gives
    `grp(slot a) < grp(slot b)`, and `mergedEntry_r_eq_of_grp` +
    `rankShift_allRanks_eq_of_frozen` + `finalComp.rank_injective` identify
    `mRankIdx(t+1) = grp(slot a)`.  This ports `right_core` to the modular
    prt-intersected slice with no new assumptions.
* **Done (`Modular/RightNoEntry.lean`):** `mRightCore` — right-side no-entry
  on the fixed tuple (states right of the rank-`k` position stay right at the
  next level), reduced to `mRankIdx`; supporting: relocated-pre-slice accessor,
  rank-`k` right-child entry, left/right child membership, positional
  `nextComp_sets_mem`.  Uses `kSlot_lt_count_of_right` + `MergeSpec.grp_lt_of_right`
  (reused from `Completeness.E2`, generic over the pre-slice) and
  `rankShift_allRanks_eq_of_frozen`.  Note: `mPruneOf` vs `prune` Decidable
  instances must coincide — `mRightCore` uses `ambientDec` and a local `letI`
  (documented exception to `linter.style.haveILetI`).
* **Built (`Modular/LeftNoEntry.lean`):** `mGoodLeft_none_iff`,
  `mGoodLeft_some_of_mem_cand` (candidate ⇒ `some` bound).
* **Obstacle (bad-path tail reindexing):** taking the tail of `mBadFromSame`
  from `t₀` to `t₀+1` needs the dependent transport across
  `(t₀+1)+s = t₀+(s+1)` inside `mRun` (`Nat.rec`), which makes `whnf`/`isDefEq`
  blow up (timeout at 4M heartbeats; `attribute [local irreducible] mRun`
  insufficient).  **Fix (next):** redefine `mBadFromSame` with an explicit time
  sequence `τ : ℕ → ℕ` and `∀ s, τ (s+1) = τ s + 1` (plus `τ 0 = t₀`), dropping
  the `t₀+s` arithmetic; then the tail is `τ' s := τ (s+1)` definitionally and
  `mGoodLeftCand`/`mGoodLeft_bad`/`not_mBadFromSame_of_rank_eq_k` adapt by
  feeding the canonical `τ s = t₀+s`.  **Tried and rejected:** `τ (s+1)=τ s+1`
  is only propositional, while `exists_nacc_spec`/`mK_lineage_step` need the
  *definitional* successor `n+1`; so the transport just moves into the lineage
  step (and the def still needs a per-edge `Fin.cast`).  `t₀+s` is good for the
  lineage step (since `t₀+(s+1)=(t₀+s)+1` is rfl) but bad for the tail;
  `τ`/`(t₀+1)+s` is good for the tail but bad for the lineage step.  **Robust
  fix (next, larger refactor):** parameterise the whole bad-path/good-set
  machinery over an abstract run `v : ℕ → MacroState Q σ` with letters
  `x : ℕ → Symbol` and `hv : ∀ n, v (n+1) = mTransition (v n) (x n)`; then the
  tail is `v' s := v (s+1)`, `x' s := x (s+1)` **definitionally**, and all
  time arithmetic disappears from the run-DAG.  Instantiate at the end with
  `v s := mRun (t₀+s)`, `x s := w (t₀+s)` (where `hv` is `rfl`).

  **Execution plan (started):**
  1. `BadSeq (v x hv) i j0` over an abstract run sequence — **done**
     (`Modular/RunDag.BadSeq`, with `BadSeq_tail` definitional; commit `5e2681a`).
  2. Redefine `mBadFromSame t0 i j0` as
     `∃ v x hv, v 0 = mRun t0 ∧ (∀ s, x s = w (t₀+s)) ∧ BadSeq v x hv i j0`
     (keep `j0 : Fin ((mRun t0).comps i).arity`, linked by `HEq`).
  3. `mBadFromSame_tail`: apply `BadSeq_tail` to the witness; the tail
     `(v' s := v (s+1), x' s := x (s+1))` is a valid witness for `t₀+1`
     because `v 1 = mRun (t₀+1)` and `x' s = w ((t₀+1)+s)` are **state/letter**
     equalities (cheap `congrArg` + `omega`), and `j 1` is cast by the state
     equality.  No `mRun` index rewrite.
  4. `not_mBadFromSame_of_rank_eq_k`: from `h0`/`hx` prove
     `∀ s, v s = mState (t₀+s)` by induction (state equality, cheap), transfer
     `hreg`/`hgreen` along it, then run `mK_lineage_step_of_rightChild` at the
     state `v s` (regime at `t₀+s`), and contradict `k` green i.o.
  5. `mGoodLeftCand`/`mGoodLeft_bad` unchanged (they already call `mBadFromSame`).
  6. Then `mLeftNoEntry` (tail + `count_le_kSlot_of_nonempty_lt` + group order),
     `mGoodPred`, `mGoodReach`, `tailComplete_transfer` (reduce to `E3σ`).

  **Blocker hit while executing steps 2–3 (state-equality transport).**  Keeping
  the concrete `mBadFromSame` and building the tail via state equalities
  (`mRun (t₀+s+1) = mRun ((t₀+1)+s)` by `congrArg`) still needs to carry the
  position `j (s+1) : Fin ((mRun …).comps i).arity` to the new state, i.e. a
  `Fin.cast` over the state equality *inside* `mDagEdgeX` (which has many
  state-dependent implicit arguments).  `simpa [Fin.cast]` there fails a genuine
  type mismatch and the elaborator/pretty-printer times out at `whnf`.
  **Recommended escape (not yet done):** eliminate `Fin` from the run-DAG
  positions — state edges/positions with `ℕ` plus an explicit bound hypothesis
  (`j : ℕ`, `hj : j < (v s).comps i |>.arity`), so all transports are `ℕ`
  equalities (cheap, no `Fin.cast`).  Alternatively, reduce completeness
  directly to the existing single-tuple `Completeness/E3σ.exists_accepting_runσ`
  by constructing a `Regimeσ`/`pipeSeqσ` for the stabilised tuple via
  `GlobalProfileMono`/`RankProfile` (the original "reduction to `E3σ`" plan),
  avoiding the modular run-DAG tail altogether.

* **Done (`Modular/LineageStep`, `RightNoEntry`, `LeftNoEntry`):**
  `not_mBadFromSameN_of_rank_eq_k`, `mRightCore`, `mLeftNoEntry`,
  `mRankIdx_eq_grp_kSlot`, plus `getElem_congr_idx` (index congruence),
  `prune_slot_le_of_le`, `mFinalComp_sets_eq_grp`, `mChildSlot`,
  `mReloc_leftChild_subset_accept(N)`.
* **S_new-exclusion proof sketch (for `mGoodPred`):** if the `S_new`
  pre-position is nonempty it survives prune at the *last* slice slot; the
  rank-`k` slot is different (its slice entry has rank `k`, `S_new` has fresh
  rank `poolSize+i > k`), so `kSlot < last`; by `MergeSpec.eq_k_right` the
  rank-`k` entry is the rightmost of its group, hence `grp kSlot < grp last =
  grpMax`; with `mRankIdx = ⟨grp kSlot,_⟩` this gives `mRankIdx < grpMax`, so
  any `j ≤ mRankIdx` is not the `S_new` group and the predecessor is same-tuple.
  If `S_new` is empty it is pruned and cannot carry `q`.  (Needs `mRankIdx <
  grpMax` lemma + C2.)
* **`mGoodPred` design insight:** `mem_reducedSucc_of_mem_finalComp` can return a
  predecessor in a *different* tuple (the `S_new`/`Wall` branch, line ~119).  But
  `mGoodSet(t+1,i)` positions are `≤ mRankIdx`, while `S_new` entries have fresh
  high ranks (appended last, positions `> mRankIdx` after merge), so a state of
  `mGoodSet` is never an `S_new` state: it lies in the kept part, whose
  predecessor is in the *same* tuple `i`.  So `mGoodPred` is same-tuple after
  all (the cross-tuple/S_new branches are excluded by the position bound).
* **`mGoodPred` DONE** (`Modular/GoodPred.lean`) after building the `S_new`
  exclusion: `pruneWalk_append_singleton_head`, `mKSlot_lt_last_of_Snew_hne`,
  `mRankIdx_lt_grpMax_of_slot_lt`, `mRankIdx_lt_grpMax_of_Snew_hne`,
  `mSnew_mem_implies_grpMax`, `mGoodSet_not_Snew`,
  `mem_reducedSucc_same_of_mem_finalComp`.
* **`mGoodReach` DONE** (`Modular/GoodPred.lean`): König/`ancestor` over
  `mGoodPred` with `mRegime`; plus `mUnmarkedRun`, `mRegime`,
  `mRankIdx_eq_of_heq`, `mGoodSet_congr_hk`.
* **`Modular/UnmarkedBound.lean` built:** `mS`, offset-indexed `MReach`,
  `mUReach` (+ `.bound`, `.start`), `mBadRel`.  Next: the main
  `mUnmarkedLengthBound` (port of `E3.unmarked_length_bound`).  Known fixes for
  the draft: in `hbad` use `x := fun r => w (t+r)` (not `w`); for
  `mGoodLeftCand` membership supply the `range arity` bound
  `lt_trans hlt mRankIdx.isLt` and reduce the `if` with `hlt`; in the rank-`k`
  trichotomy case apply `not_mBadFromSameN` directly at `mRankIdx`
  (`mRankIdx.isLt`, `mRankIdx_spec`).
* **`mUnmarkedLengthBound` DONE** (`Modular/UnmarkedBound.lean`): König
  uniform unmarked bound, using `MReach`/`mUReach`/`mBadRel` and
  `not_mBadFromSameN`.
* **KEY design finding (blocker for `tailComplete_transfer`):** the committed
  no-entry/goodpred/regime lemmas (`mRightCore`, `mLeftNoEntry`, `mGoodPred`,
  `mRegime`, `mUnmarkedLengthBound`) take **per-step `hgreen_k : k ∈ green`**,
  but `TailComplete` only gives `k ∉ red` eventually + green **i.o.**.  The base
  `E3` no-entry lemmas use only **`hk_nred : k ∉ red`** per-step (the rank-`k`
  slice slot survives `prune` whenever `k ∉ red` — `E2.k_mem_pruned`), which
  suffices.  **Fix (next):** refactor `mRegime`/`mGoodPred`/`mRightCore`/
  `mLeftNoEntry`/`mUnmarkedLengthBound` to consume `hk_nred` (+ existence
  `hk_t`) instead of `hgreen_k`; then `TailComplete` (red f.o. + no-smaller
  priority i.o.) yields the per-step `hk_nred`/`hno`/`mK=r` regime directly.

  **Refactor detail:** `mRightCore` derives `k ≤ mK` from
  `mPruneOf_domRank_eq_mK` (needs `hact : k ∈ green ∪ red`).  The faithful base
  route uses `le_domRank_of_not_active_below` (needs only per-step `hno`), so
  also replace the `hact`→`domRank=k` step by `le_of_...` and drop `hact`.
  `exists_slice_entry_of_nred` (committed) already supplies the k-slot from
  `k ∉ red`.  Files to touch: `RightNoEntry` (`mRightCore`), `LeftNoEntry`
  (`mLeftNoEntry`), `GoodPred` (`mGoodPred`, `mRegime`).
* **FINAL refactor detail (`mK=k → k≤mK`), fully traced:** in
  `finalComp_rank_eq_k_of_rightChild`, replace `hk : mK = k` by
  `hk_le : k ≤ mK` and add `hfrozen : rankShift (allRanks …) k = k`:
  - `hmerged := mergedEntry_rank_eq_of_member σg hk_le sl hsl_r` (spec `σg`'s
    pre-slice is the *pruned slice*, `sl` its rank-`k` position — no `mK=k`);
  - `hrank_fc := by rw [hget', hmerged]; exact hfrozen`.
  Then `mK_lineage_step`, `mRightCore`, `mLeftNoEntry`, `not_mBadFromSameN`,
  `mGoodPred` thread `hk_le`+`hfrozen` (regime already has `hfrozen`; get
  `k ≤ mK` by `le_mK_of_no_smaller hno hkbound`).  Change `mRegime`'s first
  field `mK=k` → `k ≤ mK`.  `mUnmarkedLengthBound` similarly.
* **Then:** `tailComplete_transfer`: from `TailComplete` (rank `r`, green i.o./
  red f.o.) derive an `mRegime` (with `k = r`) and `k` green i.o., then
  assemble the accepting run via `mGoodReach` + `mUnmarkedLengthBound`
  (goodpieces → König tree of `RunSegAcc` edges), mirroring
  `E3σ.exists_accepting_runσ`/`tailComplete_transfer_single`.  (Old note:)
  `tailComplete_transfer`.  (Old note:) (König/`ancestor` over `mGoodPred`),
  `tailComplete_transfer` (reduce to `E3σ`).

* **Next:** that `mBadFromSame` refactor, then `mLeftNoEntry` (interval argument
  via `mGoodLeft_bad` + `not_mBadFromSame_of_rank_eq_k` + generic
  `count_le_kSlot_of_nonempty_lt`) → `mGoodPred` → `mGoodReach` →
  `tailComplete_transfer` (reduction to `E3σ`).

### Block D — Assembly

Feed A (`hnred`,`hev`), B (`hCompleteAnalysis`), C (`hCompleteTransfer`) into
`modular_language_of_not_mRed`; then `sccSetup`.

### Order / milestones

1. **B red-`k` uniform-in-`k`** (trivial priority normalization) → `hzero_red`
   without settledness.
2. **B same-tuple property** → `TailComplete`.
3. **C good-pieces on the cross-tuple modular run** → `tailComplete_transfer`
   (general SCC).
4. **A** run-profile non-worsening under partial `relocate` → `hnred`/`hev`.
5. **D** assembly + `sccSetup`.
Each milestone: `lake build` green, `scripts/check-quality.sh` clean, commit.
The `m = 1` theorem guards regressions.

## Lean gotchas & techniques (living reference)

Keep this current as new ones are found.  (Workflow rules — build after every `.lean` edit, never `lake clean`,
quality gate — live in `AGENTS.md`, not here.)

* **Dependent-index `rw` "motive is not type correct":** rewriting a term like
  `mergeNormSlice c' x σ'` to `mergeNormSlice c x σ` *under* `List.get`/`getElem`
  fails because the index type depends on the list.  Fix: `getElem_congr_coll h`
  transports the element across a list equality `h` without `rw`.  The same
  failure occurs when the index's *bound proof* depends on the list being
  rewritten (e.g. `rw [happ]` where `hjlt : i < (normalize (ps ++ [e])).length`);
  again use `getElem_congr_coll happ` then `List.getElem_append_left`.
* **`rw` on `.sets`/`.rank` at a `Fin T.arity` index does not match** the
  `@[simp]` lemmas stated at `Fin (normalize ps).length` (syntactically
  different, though defeq).  Use `change` to unfold `.sets i` to its getElem form
  (the `…_sets` lemma is `rfl`), or `getElem_congr_coll`.
* **`show` must not change the goal** (linter `tactic.show`): `show` is for
  readability only; use `change` to move to a definitionally-equal goal.
* **`Fin` / `.arity` dependent-index opacity:** never state an index as
  `Fin T.arity` and then `rw` on it.  State it as `Fin (normalize ps).length`
  and transfer **by value**: pass `hidx : (idx : ℕ) = (j : ℕ)` and use
  `Fin.ext hidx`, instead of baking a `Fin.cast (by … hdecomp …)` into the
  statement (a cast proof that references a hypothesis blocks `subst`).
* **`hcomp … (h.symm ▸ σ.relabel ρ hmono)` in a statement → `whnf` timeout:**
  pass `σ'` explicitly with an `hσ'` hypothesis; do not transport inside the
  statement.  **Corollary (`rw` on a `▸`-containing spec times out):** rewriting
  `settledSpecGeneral …` (which internally is `(mPruneOf_slice_general_relabel …
  ▸ σs.choose …).restrictPrefix … .unrelabel …`) via `rw [hsg]` whnf's the `▸`
  transport and times out — even though the *defeq* `settledSpecGeneral =
  σr'.unrelabel` is `rfl`-fast.  Fix: **don't `rw`;** use `σr'.unrelabel`
  uniformly in the proof body and let `exact`/`trans` bridge
  `settledSpecGeneral ≡ σr'.unrelabel` by defeq.  Also `set σg := (… ▸ …)` whnf's
  the `▸` (use `let` or explicit terms).
* **`simp` on `i < … + 1`** rewrites it to `i ≤ …` and stalls; finish with
  `omega`.
* **Parse error `l[i](proof)`:** the side condition goes inside as `l[i]'proof`.
* **`PreEntry` has no `@[ext]`:** use a local `preEntry_ext` (`cases; simp_all`).
* **`Fin.cast` source inference:** ascribe the cast's equality explicitly
  (e.g. `Fin.cast hlenT'`) to stop inconsistent cast-source inference.
* **Raw vs normalized `RankTuple` builder:** state profile lemmas at the raw
  `preSliceToRankTuple (normalize ps) h1 h2 h3` level with *explicit* side
  conditions (avoids `.arity` opacity), then bridge to the
  `preSliceToRankTupleNormalize` wrapper via
  `preSliceToRankTupleNormalize_eq_raw` / `preSliceToRankTuple_proof_irrel` —
  the side-condition proofs are interchangeable by proof irrelevance.
* **Side-condition extraction:** `preSliceToRankTupleNormalize` derives its three
  normalized side conditions from a single disjointness hypothesis `hdj`; these
  are the named lemmas `normalize_pairwise_disjoint_of` / `normalize_rank_ne_of`
  / `normalize_rank_lt_of`, so callers supply only `hdj`.  Reuse them; do not
  re-inline the lambda proofs.
* **`RankTuple` equality without dependent elimination:** use `Fin.heq_fun_iff`
  (via `RankTuple.eq_snoc_of_fields`) to turn value-level `arity`/`sets`/`rank`
  data into a `RankTuple` equality.
* **`rfl`-based `sets` reduction:** `toRankTupleLocal.sets ⟨a.val, _⟩` reduces
  by `rfl` (`finalComp_toRankTupleLocal_sets_apply`).
* **`RankTuple.parent` / `walkUp` / `rankProfile` depend only on ranks and
  position indices, never on `sets`** (`if ∃ j, i < j ∧ rank j < rank i ∧ …`).
  So a merged group's *set* growth is irrelevant to profile invariance; only
  rank preservation matters.
* **`maxHeartbeats` bumps are a symptom, not a fix.**  The root cause was a
  `dec` / ambient-`Classical.propDecidable` mismatch, fixed via `ambientDec`
  (`Modular/ProfileMono.lean`).  Repo-wide there are **zero** `maxHeartbeats`;
  restructure rather than bump.

---

## Deliverables (theorem inventory)

| Result | Where |
|---|---|
| σ-general soundness `nba_to_dpaσ` (arbitrary `MergeStrategy`) | `Correctness/Soundness/Main.lean` |
| completeness `determinizeE_complete` (`lem:dpa_to_nba`), iff `determinizeE_accepts_iff` | `Correctness/Completeness/Main.lean` |
| generic soundness/language/completeness `determinizeG_*` (any `StrategyCorr`) | `Correctness/Packaging.lean`, `Completeness/Main.lean` |
| identity / Safra / max-collapse `StrategyCorr` + accepts + language + complete | `Packaging.lean`, `Completeness/Main.lean` |
| executable DPA `determinizeE`, generic `determinizeG` + spec | `Exec.lean` |
| finite output DPA `determinizeEFin` + `exists_finite_dpa` | `Packaging.lean`, `Completeness/Main.lean` |
| non-total / empty-start / unconditional `exists_finite_dpa_all` | `Completeness/Main.lean` |
| priority range `≤ 4|Q|+3` (`determinizeE_prioSeq_le`) | `Completeness/Main.lean`, `ComponentOf.lean` |
| size-bounded DPA `determinizeVFin`, `exists_finite_dpa_card` (`(|Q|²+1)^{|Q|}`) | `StateCount.lean`, `Completeness/Main.lean` |
| σ-general chain E0–E3 | `Completeness/{E0,E1,E2σ,E3σ}.lean` |
| calibration: DBA ⊂ DPA (`dba_to_dpa_language`) | `Automata/Dpa.lean` |
| thesis `fig:concreteex`: successors, full determinization tables/runs, language instantiations | `Examples.lean` (`ex_successor_*`, `e2e_*`, `e2e_language_*`) |
| thesis trace bridges `thesisPruned_eq_expected`, `thesisNormalized_eq_expected` | `Examples.lean` |

---

## Open items

### WP-UPSTREAM — CSLib contribution readiness (active)

Correctness is done; the remaining work is presentation.  Strict CSLib lints
(`mathlibStandardSet`) are at **0 warnings**, `lake exe runLinter LeanNbadet`
reports **0 findings**, full build 0 errors / 0 sorries; the gate is pinned in
`AGENTS.md` and enforced by `scripts/check-quality.sh` + the pre-commit hook.
The `#eval` demos live in the `LeanNbadetTests` test-driver (outside the
library).  **Remaining: U9 (API/branding/scope)** — namespace/module move
`LeanNbadet.*` → `Cslib.*`, naming/public-surface decisions, splitting into
reviewable PRs, README/porting notes (needs maintainer discussion).

**M6 — heuristics (future).** Instantiate the framework: rejecting-SCC buffer,
accepting-SCC breakpoint construction, deterministic SCCs, language-inclusion
pruning, smart successor selection, powerset/topological reduction, Mealy
minimization, edge redirection.  First instance `sccSetup` (one tuple per SCC)
+ `sccSetup_sccPreserving` is done (`Modular/Scc.lean`).

---

## Module layout

```
lean-nbadet/
├── lakefile.toml          # project + pinned cslib git dep
├── lean-toolchain         # leanprover/lean4:v4.35.0-rc3
├── LeanNbadet.lean        # library root (imports the aggregators)
├── AGENTS.md              # build workflow rules (build after every edit)
├── PLAN.md                # THIS FILE (status + open items)
├── README.md              # entry point
└── LeanNbadet/
    ├── Automata/Dpa.lean              # DPA (min-even) + DBA→DPA calibration
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees (documented oracle)
    │   └── Konig.lean                 # König's lemma
    └── Determinize/
        ├── Component.lean             # ranked slices (shared basic type)
        ├── Modular/                   # optimizing construction (opt:145–252)
        │   ├── State.lean             # macro-states, relocate, step
        │   ├── Transition.lean        # prune/merge/rerank/signals/bridge
        │   ├── RankZero.lean          # rank-0 red elimination (step/relocate)
        │   ├── Settled.lean           # SettledAt, hzero_red (r = 0 case)
        │   └── Dpa.lean               # modular DPA packaging (M4)
        ├── Pipeline.lean              # PreSlice / step / prune / reducedSucc
        ├── MergeTheory.lean           # MergeSpec / mergeSlice / strategies
        ├── Normalize.lean             # aggregator → Normalize/{Defs,Ranks,TreeInvariants}
        ├── PruneFacts.lean            # aggregator → Prune/{Invariants,Preservation,Survivors,Order,Absorption}
        ├── ComponentOf.lean           # component view, transSliceM, priority bound
        ├── StateCount.lean            # valid-slice counting ((|Q|²+1)^{|Q|})
        ├── Exec.lean                  # Finset mirror, bridges, strategies, determinizeE/G
        ├── ExecDemo.lean              # moved to LeanNbadetTests (U8)
        ├── Examples.lean              # thesis trace + fig:concreteex/e2e machine checks
        └── Correctness/
            ├── ProfileTheory.lean     # aggregator → Profile/{Kcut,Order,Monotone,Measure,Boundaries,Level}
            ├── RankTree.lean          # rank-tree parent/chain/profile theory
            ├── Hpsi.lean              # macroTransition + ψ family
            ├── StepCtx.lean           # aggregator → StepCtx/{Seam,BoundaryFacts,RightChild,LeftChild}
            ├── Soundness.lean         # aggregator → Soundness/{Basic,ProfileMono,RoomBound,KNeverRedPieces,KNeverRed,Main}
            ├── Packaging.lean         # run correspondence + language theorems
            └── Completeness.lean      # aggregator → Completeness/{E0,E1,E2,E2Transition,E3,E2σ,E3σ,Main}
```

Aggregators re-export their submodules (a `## Contents` header, no
declarations of their own); the root imports the aggregators, so every
submodule is covered by the root build.

Build: `lake build` (root).  The pre-commit hook runs the full build and
blocks on errors or any `sorry`.

## Modular completeness — status after `mK=k → k≤mK` refactor

DONE (green, committed):
- `ef20b7f` full `mK=k → k≤mK` refactor: `RightNoEntry` (`mRankIdx_eq_grp_kSlot`,
  `mRightCore`), `LineageStep` (`finalComp_rank_eq_k_of_rightChild`,
  `mK_lineage_step`, `not_mBadFromSameN*`), `LeftNoEntry` (`mLeftNoEntry`,
  `mRankIdx_lt_grpMax_of_slot_lt/_of_Snew_hne`, `mGoodSet_not_Snew`),
  `GoodPred` (`mGoodPred`, `mRegime` first field `k≤mK`, `mGoodReach`),
  `UnmarkedBound` (`mUnmarkedLengthBound`).  All use `hfrozen` (threaded) and
  `mergedEntry_rank_eq_of_member`.
- `b29b27d` relaxed `allRanks_dense_below_k` / `rankShift_allRanks_eq_of_frozen`
  to `hk_le : k ≤ mK` (they only need `v < mK` for `v < k`).

NEXT: `mRegime_of_TailComplete` (new file `Modular/Regime.lean`, imported after
`GoodPred`).  From `TailComplete … i j r`, pick `t0` so that for all `n ≥ t0`:
`r ∉ red_n` (red f.o.) and `mPrio_n ≥ 2r` (no smaller priority i.o. ⇒ finitely
many exceptions).  Then:
- `r ≤ mK_n` and `∀ v<r, v∉mEvents_n`: from `mPrio_n ≥ 2r` (helper
  `le_mK_of_mPrio_ge` + `not_mem_events_of_mPrio_ge`).
- `r ≤ poolSize_n`, `r < stepPool_n + i`: from `r < rankBound Q σ`
  (helper `lt_stepPool_add_of_lt_rankBound`).
- `buffer = ∅`: `buffer_eq_empty_of_scc` (needs `hSCC : SCCPreserving nba σ`).
- existence + `rankShift… r = r` (frozen): forward persistence.  Choose a green
  step `n0 ≥ t0` (`TailComplete` green i.o.); at `n0` use
  `exists_slice_entry_of_green` + `allRanks_dense_below_k`; then `mStep`'s
  leftChild keeps rank `r` (`mStep_leftChild_rank`/rank shift identity once
  frozen), so rank `r` is present and ranks `0..r` dense for all `n ≥ n0`
  (induction; needs a small `mStep`-rank-persistence lemma).
- green i.o.: `TailComplete` green i.o. (already).

Then `tailComplete_transfer` (König over `mGoodReach` checkpoints) and Block D.

Subtlety: `mRegime`'s existence field is required for *all* `n ≥ t0`; the
persistence induction above is what makes this valid (rank `r` never disappears
once green, because every component spawns a rank-preserving leftChild).

### `mRegime_of_TailComplete` — refined proof sketch (post e743895)

Eventual part (easy, done helpers):
- `eventually_two_mul_le_of_forall_lt_not_frequently` (e743895) + no-smaller ⇒
  `∀ᶠ n, 2r ≤ mPrio_n`; then `le_mK_of_mPrio_ge` (1d1ffcb) ⇒ `∀ᶠ n, r ≤ mK_n`.
- red f.o. ⇒ `∀ᶠ n, r ∉ red_n`.  Take `t0` beyond both via `eventually_atTop`.

Per-step part:
- `r ≤ poolSize_n` and `r < stepPool_n + i` FOLLOW FROM EXISTENCE: a component
  rank is `Fin poolSize`, so `r < poolSize_n ≤ stepPool_n` (`stepPool = poolSize
  + totalArity`).  So only EXISTENCE must be shown per step (not bounds).
- `buffer = ∅`: `buffer_eq_empty_of_scc`.
- frozen `rankShift(allRanks_n) r = r`: from `r ≤ mK_n`, `r ≤ poolSize_n`,
  no-smaller events ⇒ `rankShift_allRanks_eq_of_frozen` (b29b27d).

Existence persistence (the one remaining real lemma):
- Base: a green step `n0` (`TailComplete` green i.o.) gives a slice entry of
  rank r (`exists_slice_entry_of_green`), hence `∃ p, comps.rank p = r`.
- Step: assume `∃ p, (s_n.comps i).rank p = r` and `r ∉ mRed_{n+1}`.  The
  rightChild of that slot inherits rank r (`mStep_rightChild_rank`, GoodSet:380),
  lands in `(mStep s_n x).comps i` preSlice; `r ∉ red` ⇒ `not_red_mem_slice_of_rank`
  puts it in the pruned slice; `mergedEntry_rank_of_lt_k` (r < mK) or
  `mergedEntry_r_eq_of_grp` (r = mK) gives `mergedEntry.r = r`;
  `rankShift(r) = r` (frozen) ⇒ rank-r position in `finalComp`.
- Induct over `n ≥ n0`, using `r ∉ red_n` for all `n ≥ t0`.  Set
  `t0 := max n0 (red/prio thresholds)`.

Needed small lemma: `mem_red_rank_or_exists_comp` (rank r in every preSlice but
not red ⇒ rank-r component at successor) packaged once.

### BLOCKER for `mRegime_of_TailComplete` (`e743895`+)

The existence-persistence **step** is done:
- `finalComp_exists_rank_of_slice` (RightNoEntry): rank-`r` pruned-slice entry ⇒
  a `finalComp` position of rank `r`, given `r ≤ mK` + `rankShift … r = r`.
- `exists_comp_rank_succ` (RightNoEntry): existence at `s` + `r ∉ red_i` +
  `r ≤ mK` + frozen ⇒ existence at `finalComp s x` (rightChild inherits the
  rank; not-red keeps it in the slice).

But the **base case** of the induction is stuck.  Existence of a normalized
component of rank `r` at `n₀+1` from a green step `n₀` requires
`rankShift(allRanks_{n₀}) r = r` (frozen at `n₀`), and
`rankShift_allRanks_eq_of_frozen` needs `r ≤ (mState n₀).poolSize`.  This does
NOT follow from `TailComplete`: `mGreen` is a *pre-normalization* rank of the
relocated pre-slice (can be `≥ poolSize`, up to `stepPool + σ.m`).  So `r` may
exceed the normalized `poolSize` at the first green step, and the induction has
no base.

Resolution needed (a modeling decision): either
(a) strengthen `TailComplete` with a per-step invariant that the important rank
    is a normalized component rank (existence + `r < poolSize`) from the outset,
    or
(b) prove a "normalization fixes the important rank from the first green step"
    lemma — i.e. the eventual `mK = r` (which is a *post*-normalization-compatible
    value via `mPrio`/`mK_run_le`) coincides with a component rank at green
    steps.  This needs a base-case density/frozen argument not currently
    available.

Until resolved, `mRegime_of_TailComplete` cannot be stated for all `n ≥ t0` with
existence (as `mGoodReach` requires).

## Modular completeness — architecture finding (d45a578..566f804)

The capstone `modular_complete` needs four obligations; the two completeness
ones are:
- `hCompleteAnalysis : Accepts (mDPA …) w → ∃ i j r, TailComplete …` — analysis
  side, largely present (`tailComplete_of_accepts_of_settled`,
  `tailComplete_of_accepts_of_green` …).
- `hCompleteTransfer : TailComplete … i j r → Accepts nba w` — THE remaining
  hard obligation.

Two ways to prove `hCompleteTransfer`, both ultimately the thesis sentence
"eventually the run stays in tuple i":
- (A) reduction: show tuple i of the modular run after j equals the single-tuple
  run, then apply the DONE `tailComplete_transfer_single` (1606). Needs:
  "eventually only tuple i active" + tuple-i run = single run.
- (B) low-level re-derivation: `mRegime` + `mGoodReach` + `mUnmarkedLengthBound`
  then König. Needs the low-level analogue of `green_lt_poolSize`
  (base: E3.lean:180) so the important rank is a real component rank
  (`r < poolSize`), which is the crux currently missing.

Facts now proven and committed (green):
- `comps_rank_dense` (566f804): component ranks are exactly `0..poolSize-1` at
  every `n > 0`.
- `mem_reloc_preSlice_of_comp_rank` (d45a578): every component rank reappears in
  the next step's pre-slice (right child inherits rank).
- existence-persistence step: `finalComp_exists_rank_of_slice`,
  `exists_comp_rank_succ` (430b8ab).
- `mEvents_lt` (Transition.lean): every event rank `< s.stepPool + σ.m` (note:
  this is the *relocated* bound, weaker than `green_lt_poolSize`'s `< poolSize`).

The pipeline proof exists and is complete: `regime_of_witnessσ` (Main.lean:315)
uses `green_lt_poolSize`; `determinizeG_complete` (Main.lean:387). But it is a
*dfiferent* state object (`DState`/`Component` + `EMergeStrategy`), so it cannot
be reused without the (A) reduction.

DECISION NEEDED: (A) reduction to single-tuple/pipeline, or (B) port
`green_lt_poolSize` to `mPruneOf` and finish the low-level derivation.

## Stabilization insight (user, decisive)

A fresh/S_new rank CAN be the minimum event at a single transition.  But if it is
the minimum event **infinitely often** while no smaller rank keeps going red,
all smaller ranks are permanently present ("stabilized"), so renumbering counts
the same number of smaller ranks and maps it to itself.  Therefore:

- Do NOT need `mGreen_lt_poolSize` (`r < poolSize`) at each step.
- Instead prove: `(∀ v < r, v ∉ mEvents_n) → rankShift (allRanks_n) r = r`
  (frozen/stabilized), for `r ≤ mK_n`.
- Ranks below the threshold `mK` are singleton merge groups (`MergeSpec.lt_k_single`),
  so `{0..r-1} ⊆ allRanks` if all `0..r-1` occur in the relocated pre-slice.
- Pre-slice rank coverage:
  - old ranks `0..poolSize-1`: `comps_rank_dense` + `mem_reloc_preSlice_of_comp_rank`
    (DONE);
  - fresh left-child ranks `poolSize..stepPool-1`: `mStep_leftChild_rank` (DONE,
    `3aac476`) + `offset_cover`;
  - `S_new` ranks `stepPool..stepPool+σ.m-1`: appended entries in `mReloc_toPreSlice`
    (always present, empty or not).
- So the one remaining FOUNDATIONAL lemma is `offset_cover`
  (`q < totalArity → ∃ i j, offset i + j = q`), then `mReloc_preSlice_rank_mem`,
  then the frozen lemma, then `mRegime_of_TailComplete` (base at a green time via
  `finalComp_exists_rank_of_slice`, step via `exists_comp_rank_succ`), then
  `tailComplete_transfer`, then capstone.

`offset_cover` attempts failed only on `omega` arithmetic (`q - O < A`); the
mathematics is a standard prefix-sum tiling.  Next implementation should use a
cleaner arithmetic proof (e.g. explicit `Nat.sub_lt_iff_lt_add` / `Nat.find`),
not the `set`-based induction currently sketched.

## Stabilization lemma DONE (4abe9d5) — user insight realized

`rankShift_allRanks_eq_of_no_events` (RightNoEntry): for `n>0`, `r < stepPool+σ.m`,
`r ≤ mK`, and `∀v<r, v ∉ mEvents`, the global renumbering fixes `r`
(`rankShift (allRanks) r = r`).  Proven via
`allRanks_dense_below_of_no_events` (new density using
`mReloc_preSlice_rank_mem`, no `poolSize` bound).  Supporting lemmas committed:
- `offset_cover` (6ffc6b7)
- `mReloc_preSlice_rank_mem` (48fed6a)
- `mStep_leftChild_rank` (3aac476)
- `comps_rank_dense` (566f804), `mem_reloc_preSlice_of_comp_rank` (d45a578)

So the important rank is stabilized exactly as the thesis/user intuition says —
no `green < poolSize` needed, no settledness shortcut.

## Remaining: `mRegime_of_TailComplete` (assembly, in progress)

Plan is fully worked out (base existence at a green time via
`finalComp_exists_rank_of_slice` + this stabilization lemma; induction via
`exists_comp_rank_succ`; all per-step fields derive from existence + eventual
priority/red facts + `buffer_eq_empty_of_scc`; add `hSCC : SCCPreserving nba σ`).

Blocked only by a Lean tactic-scoping annoyance: a `have hper : ∀ n ≥ n0+1,
<big tuple> := by intro n hn ...` where `intro` does not place `n` in scope for
the body (symptoms: "Unknown identifier n" in the body).  Next attempt should
state it as a curried function `have hper : ∀ n, n0+1 ≤ n → <tuple>` and prove
via `fun n hn => by ...`, or prove `<tuple>` as a `have` with `n`/`hn` as
hypotheses introduced before the big `refine ⟨...⟩`, avoiding the multi-line
`∀ n ≥ ...` header.

## mRegime_of_TailComplete DONE (3a17a2a)

`mRegime_of_TailComplete` (Regime.lean): `TailComplete … i j r` + `SCCPreserving`
⇒ `∃ t0, mRegime … r t0 i`.  Base existence at a green time
(`finalComp_exists_rank_of_slice`), induction via `exists_comp_rank_succ` with
`rankShift_allRanks_eq_of_no_events`.  Refactor: `mRegimeStep` extracted in
GoodPred so the per-step predicate has a short type (avoids a Lean layout pitfall
with a giant `∀ n ≥ t0, <tuple>`).  In aggregator; full build 1869 jobs, green.

## Remaining: the final transfer (`TailComplete → Accepts nba`)

Mirror `E3.goodpieces` + checkpoint-König (`E3.exists_accepting_run`) but for the
modular `mGoodSet`/`mGoodReach`/`mUnmarkedLengthBound`:
1. `mGoodpieces`: from `mUnmarkedLengthBound` get `S>0` with the unmarked bound,
   then `mGoodReach` gives, for `q ∈ mGoodSet(t+S)`, a length-`S` accepted
   segment from some `p ∈ mGoodSet(t)`.  (At each checkpoint the existence
   witness is `(hreg.1 _ _).2.2.2.2.2.1`.)
2. Checkpoint-König (`ckLen`/`ckTimes`/`ancestor`) over these segments → an
   infinite NBA run visiting accept i.o.
3. A modular `reach_from_start` (start → `mGoodSet`-state at `t0`), then
   concatenate prefix + tail.
These are mechanical adaptations of E3 (955–1250); all modular ingredients
(`mGoodSet`, `mGoodReach`, `mUnmarkedLengthBound`, `mUnmarkedRun`,
`mDagEdgeXN`, `mRankIdx_spec`, `mGoodLeft_mem_bounds`) are in place.

## Final transfer — ingredients DONE, König remains (HEAD 4d081e3)

Committed:
- `mGoodpieces` (9bd1cd0): length `S>0` s.t. every state of `mGoodSet(t+S)` is
  reached by an accepting length-`S` segment from `mGoodSet(t)`.
- `mReachFromStart` (4d081e3): every state in `(mState t).comps i`.sets is
  reachable from `nba.start` over the first `t` letters (uses
  `mem_reducedSucc_of_mem_finalComp` + `buffer_eq_empty_of_scc`).

Remaining `tailComplete_transfer` (new `Modular/TailTransfer.lean`): a faithful
mirror of `E3.exists_accepting_run` (E3:1197–end) on modular `G`/`RR`/`ckLen`:
- start checkpoints at `i0 = t0 + 1` (mGoodpieces needs `0 < t`);
- `ckLen t := (mGoodpieces … (hkAt t …)).choose`, `ckLen_pos`, `ckLen_spec`;
- `tsAux`/`ts` over `{t // t0 ≤ t ∧ 0 < t}`; `ts_*` lemmas;
- `G 0 = nba.start`, `G (j+1) = mGoodSet (ts j) (hkAt …)`; `RR` via RunSeg(Acc);
- `hS` (needs `nba.start.Nonempty` → ADD `hne` hypothesis), `hSfin`,
  `hR` (case j=0 uses `mReachFromStart`, case j>0 uses `ckLen_spec`);
- `konig_finite`, then the segment/`segIdx`/`sg` boundary bookkeeping
  (copy verbatim from E3 — it is base-agnostic), and `Run`/accept-frequent proof.

IMPORTANT: `hCompleteTransfer` in the capstone must take `hne`/`htotal`; the
general completeness theorem should carry them. The `RunSeg`/`RunSegAcc` defs
live in E3 (import `Correctness.Completeness.E3`).

A sorry-free attempt must be completed in one pass (an intermediate `sorry`
would violate the quality gate). The König bookkeeping is ~150 lines copied from
E3 with the modular substitutions above.

## COMPLETENESS TRANSFER DONE (c5a3529)

`tailComplete_transfer` (TailTransfer.lean): `TailComplete … i j r` +
`nba.start.Nonempty` + `SCCPreserving` ⇒ an accepting NBA run.  Faithful mirror
of `E3.exists_accepting_run` on modular `G`/`RR`/`ckLen` (checkpoint König), using
`mGoodpieces` + `mReachFromStart` + `konig_finite`.  In aggregator; full build
1871 jobs, 0 errors/warnings/sorries, linter clean.

This discharges `hCompleteTransfer` in the capstone (`modular_complete`).

## Remaining to full language theorem

The capstone `modular_language_of_event` / `modular_language_of_not_mRed` still
take:
- `hCompleteAnalysis : Accepts mDPA → ∃ TailComplete`.  `tailComplete_of_accepts_of_settled`
  (Correctness:1985) proves this from `exists_green_frequently_of_accepts`,
  EXCEPT it needs `hzero_red`: for tuples where rank `0` is green i.o., rank `0`
  is eventually not red.  This is the `r = 0` "settledness" obligation (the
  red-finiteness of rank 0), not derivable from DPA acceptance alone in general;
  it must come from SCC-preservation + the accepting run (the thesis's
  "relocate cannot worsen the important run's rank-profile after `j`").
- `hEvent` (soundness analysis): `tailSound_of_event` needs it; `hEvent_of_eventually_not_mRed`
  exists for the `not_mRed` variant.

So the two hard remaining pieces are the `r = 0` red-finiteness (`hzero_red`) and
the soundness `hEvent`; the completeness TRANSFER (the hard König construction) is
finished.

## Capstone wired (7c45c37)

`modular_language` (TailTransfer.lean): the DPA↔NBA language equivalence now
reduces to just THREE analysis hypotheses about the modular run, with all
combinatorial parts (good-pieces + König transfer, acceptance analysis
`exists_green_frequently_of_accepts` + `tailComplete_of_green_pos`,
`tailComplete_of_accepts_of_settled`) wired in:
- `hnred`: `mK` eventually ∉ `mRed` (smallest event eventually not red);
- `hev`: `mEvents` eventually nonempty;
- `hzero_red`: green-`0` tuples have rank `0` red only finitely often.
Plus `hne` (start nonempty), `htotal`, `hSCC`.

These three are the thesis's "relocate cannot worsen the accepting run's
rank-profile" analysis facts (Settled.lean has the `SettledAt`/`QtClosedAt`
machinery and `hzero_red_of_eventually_settled`), not yet derived from
acceptance+SCC-preservation. That derivation is the remaining open analysis.

## CORRECTION (do NOT change priority encoding)

The 1-based note was a mistake.  The base engine is 0-based (`Pipeline.lean`:
`2k` green / `2·max 1 k − 1` red), `single_mPrio_base` ties `mPrio` to it, and
`determinizeG_complete` / `mDPA_single_language` are proven with it.  Keep 0-based.

The base already handles `k = 0` in 0-based: `exists_rank_witnessσ` (E0:256)
produces `k = 0 → ∀n, 0 ∉ red` via `zero_not_red` (E0:72, rank 0 is the minimum
and survives `prune (step …)`), then `regime_of_witnessσ` (Main:114) consumes
`hred0`/`hred_ev`.

Modular `r = 0` differs ONLY because relocation can empty rank `0`: `mPruneOf`
prunes `map (· \ Wi) (mStep pre-slice) ++ [S_new]`, and deleting wrongly-placed
states can empty the rank-`0` entry.  So the modular analogue of `zero_not_red`
must use the accepting run: under `SCCPreserving` the important rank's carrier
eventually stays in a fixed tuple `i` (`mRun_final_tuple`), and `relocate`
cannot worsen the rank-0 set's profile (the Block A one-sided lemma), giving
rank-0 red only finitely often.  This is the faithful Block A/B argument — same
0-based shape as the base, no encoding change, no `SettledAt`/`QtClosed`.

## Block A — concrete proof plan for the one-sided lemma (pruneWalk semantics)

`pruneWalk` (Pipeline.lean:559) consolidates: while walking, a nonempty entry is
"held"; on the next nonempty entry it is EMITTED with rank `minD(own.r, trailing)`
where `trailing` are the ranks of empty entries seen since it was held.  Empty
entries are absorbed (dropped, their rank recorded in `trailing`).

Consequence: **deleting states from the entries (the `Wi`-removal in `mReloc`)
cannot increase any surviving entry's consolidated rank.**  Reason: deletion only
turns entries *more* empty, which (a) does not change ranks, and (b) only adds
ranks to `trailing`, and `minD` over a *superset* is `≤` (monotone in the
rank-list under insertion).  Concretely:
- A surviving (nonempty) entry's emitted rank is `minD(r, trailing)`; adding
  elements to `trailing` can only lower (or keep) the minimum — never raise it.
- A nonempty entry that becomes empty is absorbed into the previous held entry's
  `trailing`, which again only lowers the previous entry's emitted rank.

So for the run `u` (whose states lie in `prt i`, hence survive), its position's
emitted rank at `n+1` is `≤` the rank it would have without deletion; and the
rank-tuple/parent structure used by `profileAt` can only consolidate further (or
identically), never extend above the cut.  That is exactly the "deletion is
downward, never extends" one-sided monotonicity.

Proof steps (kernel first):
1. `minD`/`List.minD` is monotone under list insertion (`minD (x :: l) ≤ minD l`
   and under weakening) — trivial.
2. `pruneWalk`-emitted rank of a nonempty entry is non-increasing when a
   suffix/entry of the pre-slice is weakened (`e.s ↪ e.s \ Wi`): induction on the
   pre-slice, cases on which entry becomes empty; the emitted `sliceRev` rank of
   any surviving position only moves to a *smaller-or-equal* group rank
   (insertion into `trailing` can only add candidates to `minD`).
3. The run's position `p` survives (its set still has `u n`/`u (n+1)` in
   `prt i`), and its *rank tuple* (parent chain) after deletion is a
   refinement/consolidation of the original — giving `profileLEk (n+1) ≤
   profileAt n`-shaped one-sided bound with **no** `hsub`/`hclosed`.
4. Feed into `hmono_step` → `hnred`/`hev`; `r = 0` then has red only finitely
   often (the rank-0 entry survives because `u`'s reduced successors stay in
   `prt i`).

This avoids the forbidden `settledSpecLocalGeneral`/`hsub` route entirely.

## Block A weakening — kernel committed (7a34831), weakening structure

`List.foldl_min_le(_append)` / `List.minD_cons_append_le` prove `minD`/fold
monotone under insertion — the exact fact that, in `pruneWalk`, adding empty
ranks to `trailing` can only LOWER the emitted group rank, never raise it.

Weakening structure (for the slice-level induction, plan step 2): `W e :=
⟨e.s \ Wi, e.r⟩` (same rank, smaller set).  When an entry that was nonempty
becomes empty under `W`, `pruneWalk` no longer "holds" it; its rank is absorbed
into the previous held entry's `trailing`, so the previous group's emitted rank
`= minD(prev.r, trailing ∪ {its rank}) ≤ minD(prev.r, trailing)`.  All later
emitted ranks are unchanged.  Inductively, the weakened slice is a subsequence
of the original with some group ranks lowered — hence every surviving position's
emitted rank is `≤` its un-weakened counterpart, and the run's ancestor ranks
(and therefore `profileLEk`) only decrease.  This gives the one-sided
non-worsening with NO `hsub`/`hclosed`.

## Block A weakening — existing machinery to reuse (found)

Absorption lemmas already in repo, directly supporting the weakening:
- `Prune/Absorption.pruneWalk_absorb_of_later_empty`: absorbing an empty entry
  `e_b` yields an emitted entry with rank `≤ e_b.r` (so absorbing newly-emptied
  entries only lowers the previous group's rank).
- `Prune/Invariants.prune_absorb_empty_rank_le`: a nonempty head `h` followed by
  empties (including `e`) yields an emitted entry `e'.s = h.s ∧ e'.r ≤ e.r`.

The weakening lemma is then: induction over the relocated pre-slice; whenever
`Wi` turns a nonempty entry empty, apply the above to show the previous group's
emitted rank only decreases (it is absorbed into `trailing`); surviving
positions keep rank `≤` their un-weakened value.  Combined with the committed
kernel (`List.minD_cons_append_le`), this yields the one-sided non-worsening.

## Block A weakening — kernel complete (a180643)

`List.minD_le_of_subset`: `List.minD` is anti-monotone under list inclusion
(nonempty first list).  Combined with the emitted-rank form
`minD (e.r) (e.r :: trailing)` in `pruneWalk`, this gives:
**if `trailing ⊆ trailing'` then the weakened emitted rank `≤` original.**

So the one-sided weakening reduces to a single simulation lemma:
`trailing ⊆ trailing'` at each surviving position, i.e. in `pruneWalk` over the
`Wi`-weakened relocated pre-slice, the trailing empty-rank list at any surviving
position contains (as a sub-multiset) the original trailing list — because
entries that `Wi` turns empty only *add* ranks to `trailing`.  Prove by induction
on the pre-slice, tracking both walks (the weakened `held`/`trailing` vs the
original), reusing `Prune/Absorption` lemmas (`pruneWalk_absorb_of_later_empty`,
`prune_absorb_empty_rank_le`).

## Block A weakening — mechanism via `pruneWalk_empties_fold`

`Prune/Absorption.pruneWalk_empties_fold`: a block `empties` of empty entries
folds into the held entry's `trailing`:
`pruneWalk (empties ++ rest) (some h) tr acc = pruneWalk rest (some h)
  ((empties.map ·.r).reverse ++ tr) acc`.

The `Wi` weakening = replacing some nonempty entries by empty ones (same rank).
Each newly-emptied block folds into the previous held entry's `trailing`
(`empties.map r ++ trailing`), which by the committed kernel
(`List.minD_cons_append_le` / `List.minD_le_of_subset`) can only LOWER the
previous group's emitted `minD` rank.  Subsequent entries then carry the
extended trailing (only more candidates to `minD`, again only lower).  So the
weakened slice is the original slice with newly-emptied groups removed and
neighbouring group ranks lowered — the one-sided non-worsening.

## Block A weakening — DONE (`pruneWalk_weaken_dominated`)

`Determinize/Prune/Absorption.lean` now proves the one-sided weakening:

- `pruneWalk_weaken_dominated` (the two-walk simulation): for any `Wi`, pre-slice
  `ps` and state, the `pruneWalk` slice of `ps.map (⟨·.s \ Wi, ·.r⟩)` is pointwise
  rank-dominated by the `pruneWalk` slice of `ps` (`∀ e ∈ weakened, ∃ e' ∈
  original, e.r ≤ e'.r`).
- `prune_weaken_dominated` (Block-A interface): the same for `prune`'s final
  slice.

Invariant (`SimInv`): (1) accumulator `sliceRev` domination; (2) trailing
superset `trO ⊆ trW`; (3) the weakened held entry is either the weakened twin
of the original held entry, or an entry the original walk has already emitted
(the `Wi`-offset case), witnessed in the original accumulator.  Base case and
all three per-entry cases (survives / emptied / both-empty) verified; newly
emptied entries fold into `trailing` and `minD` over a superset is smaller
(`minD_cons_mono`/`minD_cons_mono_ext`/`minD_insert_le`).

Next: instantiate into `hmono_step` → `hnred`/`hev` (Block A) and the `r = 0`
argument (Block B), then discharge the analysis hypotheses of
`modular_language`.

## Block A — relocate non-worsening slice lemma DONE (`mPruneOf_slice_dominated`)

`Modular/Transition.lean` proves: the `Wᵢ`-removed relocated slice of tuple `i`
(`mPruneOf … i`.slice) is pointwise rank-dominated by `prune (stepPreSlice ++
[⟨S_new, …⟩])` — the un-relocated step slice with the fresh set appended.  No
tuple-closure assumption.  Assembled from `mPruneOf_slice_eq` + the weakening
`prune_weaken_dominated`, plus `S_new ⊆ prt i` so `S_new \ Wᵢ = S_new`.

This is the structural crux ("delete downward, never extend") for `hmono_step`.
Next: lift this slice dominance to the run's `profileLEk`/`kcut` (Block A
`hnred`/`hev`) and the `r = 0` non-increasingness (Block B `hzero_red`).

## Block A — faithful one-sided rework (CHOSEN direction)

The existing `hstep_mono_of_regime` / `hmono_general` assembly is complete but
consumes `StepRegime.hsub` (`∀ e ∈ stepPreSlice, e.s ⊆ Wᵢᶜ`) — the forbidden
closure shortcut.  The faithful replacement keeps the *same* assembly but
replaces the equality bridge `hcomp-to-finalComp` (via `settledSpec`, which needs
`hsub`/`hSnew`) by a **one-sided** `profileLEk` bridge, and constructs the merge
spec `σs.choose` on the **base** slice `(prune (step c x)).slice` (no `Wᵢ`
removal), not on the modular slice.

Target lemma chain for the run state `q = u (n+1)` at the reduced-successor
position `p`:

1. **Base step monotonicity (exists):** `step_profile_mono_spec` with
   `σ_base := σs.choose ((prune (step c x)).slice) (mK …) …` gives
   `profileLEk K (hcomp_base.profileOf q) (rankProfile c p)`.
2. **One-sided successor correspondence (NEW):**
   `profileLEk K (finalComp.profileOf q) (hcomp_base.profileOf q)`, from
   `mPruneOf_slice_dominated` and `q ∈ prt i` (so `q ∉ Wᵢ`, `q` survives the
   slot).  Needs:
   - a **source-indexed** strengthening of the weakening: the weakened emission
     for source entry `e` has rank `≤` the base emission for the same source
     (positional within the surviving subsequence), and the same set minus `Wᵢ`;
   - a one-sided `rankProfileOf` monotonicity: if two `Component`s have the same
     set list and pointwise rank `≤`, and all ranks `< K` are quiet/dense, then
     `rankProfileOf` is `profileLEk K`-dominated.
3. Chain 1+2 by `profileLEk_trans` ⇒ faithful `hstep_mono` ⇒ `hmono` ⇒
   `hnred`/`hev` (reuse `hEvent_of_eventually_not_mRed`, `exists_mK_event`).

`hzero_red` (r=0, Block B) uses the same single-rank instance of (2) at `K=1`
plus rank-0 survival (`q ∉ Wᵢ`).

No `hsub`/`hSnew`/`SettledAt` anywhere in the faithful chain; the only run
hypothesis is `hprt : ∀ n, u n ∈ σ.prt i` (thesis `C ⊆ prt i`).
