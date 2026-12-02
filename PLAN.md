# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).  This file is the current status + road map.
Workflow rules are in `AGENTS.md`; the deviation register in `DEVIATIONS.md`.

---

## Current state

`lake build` (root target) is green: **1908 jobs, 0 errors, 0 sorries,
0 warnings** (toolchain `v4.35.0-rc3`).  Every theorem is kernel-checked with
only the three standard axioms; the project has **zero `native_decide`**; the
pre-commit hook blocks any `sorry` (baseline 0).

**The base thesis statement is proven, for all merge strategies.**  Soundness
`nba_to_dpaσ` (arbitrary `MergeStrategy`), completeness `determinizeG_complete`
(any `StrategyCorr`), the identity (Muller–Schupp), Safra and max-collapse
strategies with executable DPAs and language-equality theorems;
`exists_finite_dpa_all` (unconditional finite-state form); priority bound
`≤ 4|Q|+3`; size bound on `(|Q|²+1)^{|Q|}` states.  (See *Deliverables* below.)

**The modular (optimizing) general-`m` language theorem (`m > 1`) is proven**
(`modular_language_unconditional`, `Modular/PoolFrom.lean`): for every finite
total NBA, every merge strategy and every `SCCPreserving` tuple setup, the
modular DPA accepts exactly the NBA's words.  Soundness runs the faithful
`det:1441–1536` Steps 1–4 on the accepting run's terminal-tuple profile
(including the Step-3 pool bound, which is *derived*, not assumed); the
completeness analysis uses zero-red finiteness from any infinite run.  The
canonical instance is `modular_language_scc` (`sccSetup`).  The `m = 1` theorem
`mDPA_single_language` remains the regression gate.

**The per-SCC heuristic family is also complete** (commit `254d288`,
`Modular/HeuristicDetTransfer.lean`): `heuristicDPAFam_language` proves
`Accepts (heuristicFamily nba) w ↔ Accepts nba w` from only
`nba.start.Nonempty` and totality, and `heuristicDPAFam_language_total_any`
gives the empty-start-safe `totalizeStart` form.  The deterministic transfer
uses the thesis's fixed-tracked-set/König argument; fresh green ranks are
handled by frozen-count stabilization; rank-zero red finiteness is derived
directly from red/green disjointness, so no settledness hypothesis remains.

---

## Modular language (general m) — FAITHFUL WORK PLAN

Guiding principle: this follows `optimizations.tex` (thm, §145–320) and the base
`determinization.tex` proofs (`lem:nba_to_dpa`, `lem:dpa_to_nba`) **structurally**.
No assumption may be introduced that is not in the thesis: in particular **no
"bottom SCC" / `hclosed`**, no tuple-wide "settledness" (`hsub`/`S_new = ∅`),
no "position `0` carries rank `0`" (`hr0`), and no `Qt`-closure over all tracked
states. Those are generally false for non-bottom SCCs and are removed.

### Status: complete

`modular_language_of_not_mRed` / `modular_language` prove
`Accepts (mDPA nba σ dec σs) w ↔ Accepts nba w` **modulo**:
1. `SCCPreserving nba σ` (per-instance; discharged by `sccSetup`);
2. soundness analysis (Block A): the i.o.-smallest event rank `k` with
   `hklt`/`hdom`/`hhits` (from `exists_mK_event`), the **weak**
   `hnred : ∀ᶠ n, mK = k → mK ∉ mRed`, `hev : ∀ᶠ n, mEvents.Nonempty`,
   and `hzero_red : (∀ᶠ, 0 ∈ green) → (∀ᶠ, 0 ∉ red)`;
3. `hCompleteAnalysis` (DPA acceptance → `TailComplete`, Block B);
4. `hCompleteTransfer` (`TailComplete` → NBA acceptance, Block C).

All four are now discharged:

* (1) by `sccSetup_sccPreserving` (`Modular/Scc.lean`).
* (2a) `hklt`/`hdom`/`hhits` by `exists_mK_event` (`Modular/Correctness.lean`);
* (2b) `hnred`/`hev` by `mRun_hEvent_of_mK` (`Modular/PoolFrom.lean`): the
  eventual pool bound is derived from the stabilized profile, which supplies
  `hev` at hits (`mRun_hev_at_hits_of_pool`) and feeds the global never-red
  pack (`mRun_hnred_of_pack`) after shifting to the terminal tuple.
* (2c) `hzero_red` by `mRun_hzero_red_auto` (`Modular/PoolFrom.lean`): an
  arbitrary infinite run (from `hne`/`htotal`) supplies the terminal tuple for
  `mRun_hzero_red`; the per-tuple signals are time-shift invariant.
* (3) by `tailComplete_of_accepts_of_settled` with the above `hzero_red`;
* (4) by `tailComplete_transfer` (`Modular/TailTransfer.lean`).

Hence `modular_language_unconditional` and its SCC instance
`modular_language_scc` are unconditional in the analysis facts.  No `hpool`,
`hA` (prune activity), `hdense`, `kdom`, `hclosed`/`hsub`, `hr0` or invented
graph argument appears in the final statements; the pool comparison is an
internal proof device only (`accepts_mDPA_of_pool`, `Modular/EventFrom.lean`).

**Weak vs strong `hnred` (commit `704a878`).**  `hnred` is in the weak form
`∀ᶠ n, mK = k → mK ∉ mRed` (only `= k` steps are not red), not the strong
all-steps form `∀ᶠ n, mK ∉ mRed`.  The strong form is false: in the terminal
regime ranks `≤ k` are never red, `= k` is green i.o., and ranks `> k` can be
red (there exist `mK > k` red transitions), so `mK ∉ mRed` cannot hold at every
step.  The weak form is what holds and is exactly what the soundness
monotonicity step consumes (at `mK ≠ k` steps the mono is vacuous; at `mK = k`
steps it uses `k ∉ mRed` via `mem_mGreen_of_mK_eq`).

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
* **Profile engine (DONE):** `relocate` does not worsen `ρ`'s global rank
  profile (relocate-aware seam: `mhpsiF_profileLEk_ge`,
  `mhpsiF_profileLEk_ge_leftChild`), and per-step profile monotonicity
  (`step_profile_mono_succ_of_rank_lt/_ge`, `step_profile_mono_succ`,
  `hmono_global_of_dense`, `profileAtGlobal_stabilizes_of_dense`) is proved on
  `ρ`'s global profile with no `hclosed`/`hsub` (the `hsub` abuse is gone; the
  non-worsening is one-sided, per thesis).
* **Step 3/4 + regime kill (DONE):** `mRun_step3_4(_of_mK)` (Case b: `k ≤ mK ∧
  ∀ v < k, v ∉ mEvents` eventually), C1 (`mRun_visits_leftChild_inf`),
  `mRun_regkill_kcutLast_lt` + `mRun_poolSize_ge_k_eventually` (Case a:
  `poolSize ≥ k` eventually; the density gate is met at `mK = k` steps).
* **Case-(b) helper tier (DONE, `ProfileMonoKNeverRed.lean`):** the per-tuple
  `domRank = k → k ∉ red` machinery — entry/rank tracking, survivors,
  `mRun_k_never_red_dropσ`/`_landing`/`_res3`/`_case2`/`_tail_ord` (the
  persistence/landing/endgame engine).
* **`res` engine + tail (DONE, `ProfileMonoKNeverRed.lean`, global/relocate
  scale):** the **global-scale density redesign** of `k_never_red_res` is done
  (slice-local `h_val` replaced by `finalComp_rank_eq_merged_of_lt_k` +
  `allRanks_dense_below_of_mK` / `rankShift_le_pred_of_missing`).  Built as clean
  sub-lemmas: `mRun_k_never_red_res_jz_gt_B`, `finalComp_merged_rank_lt_of_rank_lt`
  (`hz_raw_lt`), `_grp_gt_pos` (`huv_gt`), `_grp_rank_lt` (`hrle'`), `_group_mem`,
  `_provenance_entry`, `mReloc_rank_eq_of_set_eq` (`hunique` — **resolved the
  `Snew` blocker**: reloc pre-slice pairwise-disjoint via
  `toPreSlice_pairwise_disjoint`), `_survivor_set` (`hz_set`), `_provenance_jz`,
  `mReloc_toPreSlice_rightChild_set`/`_leftChild_set`, landing (refactored
  **generic in `s`/`x`**), `_slot_order`; **capstone `mRun_k_never_red_res`**
  (residual kill = `res3`'s `h_res`); **`mRun_k_never_red_tail`** (composes
  res3/case2/tail_ord/res).  Also: **time/tuple decoupling fix** (helpers reused
  tuple index `i` as run time; now time `n`, tuple `i`); **`hrank_c` bug fix**
  (tail/tail_ord used raw `mergedSlices[pos_i1].r`; corrected to
  `rankShift(allRanks)(raw)`).
* **σ_lt_pool setup (DONE):** `mRun_k_never_redσ_ek` (`e_k` empty rank-k entry),
  `mRun_k_never_redσ_estar` (`e*` successor entry + `h_gt`),
  `mRun_k_never_redσ_profile` (stage 1: `pos_i`/`pos_i1`/profile eqns/`h_fact3`/
  `h_meq`).
* **Remaining:** (i) **σ_lt_pool Stage 2 (residual config)** for
  `mRun_k_never_redσ_lt_pool` — derive `e_s`/`n_s`/`hn_s`/`hgrp_s`,
  `hk_lt_merged`/`hu_s_val`, `h_mi_prof`/`B`/`hB_rank`/`hB_ge`/`hB_slot_lt`/`hB_r`,
  `hMk`/`h_dropσ`/`h_dist`/`hM_inj`, `h_rc_rank`/`h_absorb`/`h_pos`/`h_mi_gt`;
  then assemble σ_lt_pool (call `res`/`case2`/`tail` → False); (ii)
  **`mRun_k_never_redσ`** (case-split: `k = poolSize` dies, `k < poolSize` via
  σ_lt_pool) → per-tuple `domRank_i = k → k ∉ red_i`; then derive the weak
  `hnred : ∀ᶠ n, mK = k → mK ∉ mRed` (`mPruneOf_domRank_eq_mK` + rank-disjoint;
  `mK ≠ k` steps vacuous); (iii) `hev : ∀ᶠ n, mEvents.Nonempty`; (iv) `hzero_red`.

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

**DONE** (`Modular/PoolFrom.lean`): `modular_language_unconditional` feeds the
derived `hnred`/`hev` (`mRun_hEvent_of_mK`) and `hzero_red`
(`mRun_hzero_red_auto`) into `modular_complete`; `modular_language_scc`
instantiates `σ = sccSetup nba`.

### Order / milestones — COMPLETE

All blocks are finished and the full build is green with the quality gate
clean:

1. **A** profile engine, Step 3/4, `res` engine + tail, `σ_lt_pool` +
   `k_never_redσ` → weak `hnred`.
2. **A (this milestone)** eventual pool bound derived from the stabilized
   terminal-tuple profile (`mRun_poolSize_ge_k_eventually_from`) → `hev` and
   `hnred` without any pool premise.
3. **B** `hzero_red` without settledness (`mRun_hzero_red_auto`) and
   `TailComplete` (`tailComplete_of_accepts_of_settled`).
4. **C** `tailComplete_transfer` (general SCC).
5. **D** assembly (`modular_language_unconditional`, `modular_language_scc`).

The `m = 1` theorem `mDPA_single_language` guards regressions.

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
| **modular general-`m` language theorem** (unconditional) `modular_language_unconditional` | `Modular/PoolFrom.lean` |
| modular SCC-partition instance `modular_language_scc` | `Modular/PoolFrom.lean` |
| modular eventual pool bound from the run profile | `Modular/PoolFrom.lean` |
| modular single-tuple regression gate `mDPA_single_language` | `Modular/Correctness.lean` |
| **per-SCC heuristic family language theorem** `heuristicDPAFam_language` | `Modular/HeuristicDetTransfer.lean` |
| empty-start-safe heuristic language theorem `heuristicDPAFam_language_total_any` | `Modular/HeuristicDetTransfer.lean` |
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

**M6 — heuristics (core per-SCC instantiation done).** `heuristicFamily`
(`Modular/HeuristicComposition/Soundness.lean`) instantiates the ranked
rejecting buffer, the all-accepting breakpoint rule, and the deterministic-SCC
rule, with unconditional language theorem `heuristicDPAFam_language` and
totalized form `heuristicDPAFam_language_total_any`
(`Modular/HeuristicDetTransfer.lean`).  The first general modular instance
`sccSetup` + `sccSetup_sccPreserving` remains in `Modular/Scc.lean`.

**Executable M6 bridge (DONE).**  `Modular/HeuristicSoundness.lean` now has a
fully generic executable bridge: arbitrary executable setup `SetupE`, arbitrary
per-tuple `RuleKind`, arbitrary abstract `PluginFamily`, and arbitrary
compatible merge strategy (`StrategyCorr`).  The key declarations are
`transitionStrategy_corr`, `runStrategy_corr`, `runStrategyPrio_corr`, and the
kind-generic family `kindFamily` with its `transitionStrategy_corr_kindFamily`
and `runStrategyPrio_corr_kindFamily` instances.  The corrected
acceptance-aware breakpoint rule uses the thesis background store (stepped
store retained and released only at breakpoints), and the relocation wall
includes the stepped store image (`W₀`), as in `opt:217–235`.

`Modular/HeuristicComposition/Executable.lean` supplies the executable extended
SCC setup `extSetupE`, the thesis rule dispatch `heuristicKinds`, and the
capstone `executableHeuristic_language`: for any NBA and any executable merge
strategy compatible with the abstract strategy, the executable DPA over
`extSetupE` accepts exactly the NBA's words.  This theorem is obtained from
the abstract `heuristicDPAFam_language` through the priority-sequence bridge
and `dpa_accepts_congr_prioSeq`; the fixed canonical dispatch is only the final
instantiation, while the bridge itself supports every partition, per-tuple
sound rule kind, and merge strategy.  The companion
`executableHeuristic_language_total_any` handles arbitrary NBAs via
`totalizeStart`, including empty starts and non-total transitions.

The remaining generalization is to state the abstract heuristic language
theorem over an arbitrary SCC-preserving setup with an admissible per-tuple
dispatch.  The executable core is already setup-generic; the abstract analysis
and transfer files currently hard-wire `extSetup`, so this is a separate
substantial refactor rather than a bridge completion issue.

Target path for that generalization:

1. **DONE** (`726de95`, `e4a9665`).  `AdmissibleKinds` and
   `AdmissibleSCCDispatch` encode the thesis restrictions: no legacy
   breakpoint rule, deterministic rule only on a deterministic responsibility,
   accepting breakpoint only on an all-accepting responsibility, standard rule
   always allowed.  `heuristicKindsOf` is the canonical arbitrary-setup
   dispatch, `heuristicKindsOf_admissible` proves it admissible, and
   `extSetup_admissible` connects it to the canonical extended setup.
2. **OPEN — abstract refactor.** Parameterize the abstract soundness analysis
   and completeness transfer over an admissible setup/dispatch, discharging the
   four obligations of `pluginDPAFam_complete` without `extSetup`-specific
   assumptions.  `Admissibility.lean` now provides `AdmissibleFamily`,
   `ruleCases`, `detOnIn`, and `exists_mem_prt_of_scc`; `AdmissibleConcrete`
   proves `heuristicFamily_admissible` for the canonical family, and
   `heuristicFamilyOf_admissible` covers the generic canonical construction,
   `kindFamily_admissible` proves every admissible executable dispatch yields
   an abstract `AdmissibleFamily`, `kindFamily_admissible_of_dispatch` covers
   the canonical dispatch.  `Admissibility.lean` also now provides
   `signalsBoundedOfAdmissible`, `existsMKFamEventOfAdmissible`, the
   generic `tailSoundFamOfEventGreen`, and `initFam_store_eq_empty`, so the
   generic soundness chain already has its signal/event/terminal-regime and
   initial-store inputs.  The generic tracking chain is also in place:
   `initFam_tracked_of_admissible`, `trackedStepOfAdmissible`,
   `runFamTrackedOfAdmissible`, `relocCompFamQtSubsetPrtOfAdmissible`,
   `runFamCompsQtSubsetPrtOfAdmissible`,
   `runFamMemCompOrStoreOfMemPrtOfAdmissible`,
   `runFamMemCompOfMemPrtFromOfAdmissible`, and
   `runTrackedFromOfMemPrtOfAdmissible`.
   `HeuristicComposition/AdmissibleDet.lean` now contains the full generic
   deterministic sound-analysis chain: `redFamOfAdmissible`,
   `redFam_not_mem_allRanksOfAdmissible`,
   `detRunRankNonincreaseFromOfGenericRule`,
   `detRunRankEventuallyConstantFromOfGenericRule`,
   `detStablePruneRankOfGenericRule`, `detStableAllRanksOfGenericRule`,
   `detRunRedRankGtFromOfGenericRule`, `detRunGreenMemFromOfGenericRule`,
   `detEventGreenFromOfStableOfAdmissible`,
   `detEventGreenFromOfTrackedOfAdmissible`,
   `detTailSoundFamOfTrackedOfAdmissible`, and
   `detSoundAnalysisOfSettlesOfAdmissible`.  Keep
   `Admissibility.lean` out of the heavy `HeuristicComposition` barrel so
   admissibility-only edits rebuild in seconds rather than rebuilding the whole
   family-composition chain.  Finally,
   `executableHeuristic_language_of_admissible_extSetup` re-derives the
   canonical theorem through the generic interface.
   The remaining work is statement threading through
   `HeuristicComposition/Soundness.lean`, `ProfileMono.lean`,
   `RankStabilization.lean`, `Engine.lean`, `HeuristicComposition.lean`,
   `HeuristicBreakpointTransfer.lean`, and `HeuristicDetTransfer.lean`.
   Genuine non-mechanical replacements are limited to
   `heuristicDeterministicOnInOfRule` (use `AdmissibleFamily.detOnIn`), the
   buffer branch of `heuristicSoundAnalysisAll` (replace by rule dispatch plus
   SCC coverage), and the store/coverage assumptions in
   `heuristicTrackedStep`, `heuristicRunTracked`,
   `heuristicRelocQtOfMemStoreOfPrt`, `heuristicRunMemCompOrStoreOfMemPrt`, and
   `heuristicRunTrackedNonempty`.  Section-variable shadowing of
   `extSetup`/`heuristicFamily` is the lowest-edit route, but it must be applied
   across the whole chain at once because it changes all declaration types; a
   partial staged change does not keep downstream imports green.
3. **DONE on the executable side** (`cf91701`, `0f99de8`).  For any executable
   setup, arbitrary non-legacy dispatch, and compatible merge strategy,
   `executableHeuristic_prioSeq_eq_of_kinds` proves the executable DPA has the
   same faithful priority sequence as the abstract `kindFamily`.
   `executableHeuristic_language_of_abstract` turns that into the executable
   language theorem assuming only the abstract language theorem for the same
   `kindFamily`; `executableHeuristic_language_of_admissible` derives the
   initial-state coverage from `SCCPreserving`.  No setup-specific executable
   assumption remains.
4. **DONE.** The canonical `extSetupE` instantiation and
   `executableHeuristic_language_total_any` remain as regression special cases.

The remaining M6 items are separate optimizer features, not correctness
obligations for the per-SCC construction: language-inclusion pruning, smart
successor selection, powerset/topological reduction, Mealy minimization, and
edge redirection.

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

So the hard remaining pieces are: the soundness `hEvent` (reduced to the **weak**
`hnred`; the `res` engine + tail are done, remaining is the `σ_lt_pool`
Stage-2 residual config + `σ_lt_pool` + `k_never_redσ` + `hev`), and the `r = 0`
red-finiteness (`hzero_red`); the completeness TRANSFER (the hard König
construction) is finished.

## Capstone wired (7c45c37)

`modular_language` (TailTransfer.lean): the DPA↔NBA language equivalence now
reduces to just THREE analysis hypotheses about the modular run, with all
combinatorial parts (good-pieces + König transfer, acceptance analysis
`exists_green_frequently_of_accepts` + `tailComplete_of_green_pos`,
`tailComplete_of_accepts_of_settled`) wired in:
- `hnred` (**weak form**, commit `704a878`): `∀ᶠ n, mK = k → mK ∉ mRed`
  (at `mK = k` steps, `k` is not red); the strong all-steps form is false
  (see *Status: what is reduced* above);
- `hev`: `mEvents` eventually nonempty;
- `hzero_red`: green-`0` tuples have rank `0` red only finitely often.
Plus `k` with `hklt`/`hdom`/`hhits` (from `exists_mK_event`), `hne` (start
nonempty), `htotal`, `hSCC`.

These three are the thesis's "relocate cannot worsen the accepting run's
rank-profile" analysis facts (Settled.lean has the `SettledAt`/`QtClosedAt`
machinery and `hzero_red_of_eventually_settled`), not yet derived from
acceptance+SCC-preservation. That derivation is the remaining open analysis.

### Status update (global never-red and zero-red complete)

The remaining same-tuple reduction has been eliminated.  A red rank in any
tuple is absent from `allRanks` (`mPruneOf_red_not_mem_allRanks`), and every
larger surviving rank drops under `rankShift`
(`finalComp_rank_le_pred_of_red`).  Rank disjointness also shows that this red
rank cannot survive in the run tuple's pruned slice.  Thus the residual engine
applies directly to the run profile, regardless of which tuple emitted the red
event (`mRun_k_never_red_global`).

* **Engine:** the residual `res`/`case2`/`res3`/`tail`/`tail_ord` arguments are
  unchanged.  Their configuration layer now takes global missing-rank evidence
  directly; red-rank provenance and the old same-tuple wrapper are no longer
  part of the global argument.
* **Soundness:** `mRun_k_never_red_global_pack` combines Steps 1–4 with the
  global engine and proves eventual `k ∉ mRed` in every tuple.
  `mRun_hnred_of_pack` derives the capstone's weak `hnred` with **no**
  `hk_in_run` hypothesis.
* **Zero:** `mRun_zero_not_mem_mRed` instantiates the global engine at `k = 0`.
  Domination, density, pool and Step-3 bounds are trivial, so it needs neither
  accepting visits nor same-tuple tracking.  `mRun_hzero_red` discharges the
  complete per-tuple `hzero_red` interface from any permanently tracked run.
* **Capstone:** `modular_language_of_tracked_run` (Modular/Language.lean)
  assembles the actual DPA↔NBA equivalence.  The activity-free variant
  `modular_language_of_tracked_run_of_pool` replaces prune activity by the
  thesis Step-3 pool bound: `mRun_k_never_red_global_pack_of_pool` derives
  `kdom`/`hrB`, and `mRun_hev_at_hits_of_pool` proves the hit-local `hev`.
  Event nonemptiness is required only at `mK = k` hits, not at every step.

The pool bound now has an independent reduction
(`mRun_poolSize_ge_of_hev_hits`): if events are nonempty at the `mK = k` hits,
then one event rank is below `stepPool + m`, density gives `k ≤ poolSize` at
the next step, and the bound bootstraps itself because `poolSize ≤ stepPool`.
The assembled capstone is `modular_language_of_tracked_run_of_events`.

The tail regime is now implemented.  `mRun_final_prt` supplies eventual
responsibility tracking; `eventual_prt_shift_data` packages the shifted run's
permanent tracking and initial `Qs`/`Qt` facts.  The arbitrary-start profile
layer and global never-red engine are integrated (`EngineFrom.lean`), including
`profileAtGlobalFrom`, stabilization, dense Steps 2–4, the residual red-killing
engine, and `mRun_k_never_red_global_pack_of_pool`.

The soundness capstone `accepts_mDPA_of_event_hits`
(`EventFrom.lean`, commit `b834f7d`) shifts the accepting run to its terminal
tuple, proves `hnred` there, transfers it back with `mRed_hits_shift`, and uses
`tailSound_of_event`/`accepts_of_tailSound`.

`accepts_mDPA_of_pool` (`EventFrom.lean`, `803b40d`) is only an **internal
proof device**: it isolates the Step-3 event/pool facts.  It is not a final
soundness assumption, and there is no fixed or special global pool bound.
The eventual comparison `k ≤ poolSize` is to be derived inside the Step-3
profile argument, exactly as in the thesis (`det:1441–1536`): a late accepting
left visit forces the cut boundary above `k`, and this contradicts the
regime assumption `poolSize < k`.

The final soundness theorem does not expose `hpool` as a hypothesis.  The
eventual pool bound is now **proved internally** (`Modular/PoolFrom.lean`, no
new premise), following `det:1441–1536` Steps 1–4.  It is not a
fresh-set-emptiness theorem, and no tuple-level cycle, SCC-quotient
acyclicity, or invented graph argument is used.

* `step_profile_mono_succ_from_mK`: one-step `k`-cut monotonicity using only
  `k ≤ mK`.  A position of rank `≥ k` already implies `k ≤ poolSize`, which
  supplies the density below `k` needed by the `≥ k` seam; a position of rank
  `< k` needs only the tuple's `domRank` floor, obtained from the event bound
  and `poolSize ≤ |Q|` (`mPruneOf_domRank_ge_of_hk`).
* `hmono_step_from_mK` / `profileAtGlobalFrom_stabilizes_mK`: Step 2.  At a
  step with `poolSize < k` the profile is compared at level `poolSize`
  (density and `domRank` are then automatic) and the comparison is transferred
  back to level `k` by `profileLEk_of_forall_lt_of_le`.
* `mRun_kcutLast_ge_k_from_mK`: Steps 3/4, *without* any pool hypothesis.  If
  the cut boundary dropped below `k`, the profile would be entirely `< k` and
  constant; a late accepting left visit moves the run into a fresh left-child
  group strictly left of its transported parent profile, giving
  `profileLT` — a contradiction, exactly as in the thesis.  The transport uses
  the existing `mhpsiFOr_rankProfile_eq` instantiated at the smaller level
  `rank q + 1`, where the `domRank` floor and density hold automatically.
* `mRun_poolSize_ge_k_eventually_from` / `_of_dom`: `kcutLast ≥ k` is a state
  rank, hence strictly below `poolSize`, so `k ≤ poolSize` eventually.

The pool bound then feeds `accepts_mDPA_of_pool` (which is thereby an internal
device), and the soundness event conjunct follows via `mRun_hEvent_of_mK`.  It
is not a fresh-set-emptiness theorem, and no tuple-level
cycle, SCC-quotient acyclicity, or invented graph argument is used.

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

## Block A — faithful plan (CHOSEN: direct `finalComp` port, per thesis)

Thesis (`optimizations.tex`, modular theorem proof): an accepting run `ρ`
eventually stays in one SCC `C ⊆ prt i`, i.e. one tuple `i`; `relocate` only acts
on cross-SCC transitions handled by *different* tuples, so from that time it does
not touch `ρ`'s tracked states or their tree path.  Hence `ρ`'s rank-profile on
the tail evolves exactly as in the base construction, the only difference being
the **global rank order** (`rankShift/allRanks`).  Conclusion: apply the base
step-analysis (`lem:nba_to_dpa`) to the tuple sequence `t_{i,k}`.

Formal target (**Option 1**): port `step_profile_mono_spec` (stated for
`Component`/`hcomp`) to the modular `finalComp` / `MComponent.toRankTupleLocal`
at the global rank scale, giving `hstep_mono` directly on the modular tuple.
No `settledSpec`, no `hsub`/`hSnew`, no base bridge.

The global-rank ψ-package needed for the port already exists in
`Modular/GlobalProfileMono.lean`:
- `hpsiH_rank`, `hpsiH_parent`, `hpsiH_finalComp_img`,
- `hpsi_finalComp_rank`, `hpsi_finalComp_parent`,
- `left_child_lt_k_step_global`, `rankShift_allRanks_eq_of_density`,
- `merged_prelude_of_lt_k_global`, `finalComp_rank_lt_iff` /
  `finalComp_rank_le_iff`, `finalComp_rank_val`.

Status of this plan (now done): the modular per-step monotonicity is proved
directly at the global scale (no `settledSpec`/`hsub`/`hSnew`) as
`step_profile_mono_succ(_of_rank_lt/_ge)` feeding `hmono_global_of_dense` and
`profileAtGlobal_stabilizes_of_dense` (see Block A status).  Remaining:
1. `hmono` + `k_never_red`-engine (global scale): helper tier + **`res` engine +
   tail** done (global-scale density redesign of `res` complete); remaining is
   the **`σ_lt_pool`** Stage-2 residual config + `σ_lt_pool` + `k_never_redσ`
   ⇒ weak `hnred`; then `hev`.
2. `hEvent_of_eventually_not_mRed` ⇒ soundness; `hzero_red` (r=0) uses the
   single-rank instance at `K=1` plus rank-0 survival (`u n ∈ prt i`).

Only run hypothesis: `hprt : ∀ n, u n ∈ σ.prt i` (thesis `C ⊆ prt i`).

## Block A faithful port — progress

Foundations (done): `mPruneOf_survivor_of_step_mem` (`bc3fce0`),
`reducedSucc_survivor` (`dc5e3cf`), `finalComp_group_of_survivor`.

Done (green, committed) — the full Case-(b) helper tier:
- relocate-aware seam: `mhpsiF_profileLEk_ge` (`b571aba`),
  `leftChild_group_le_mhpsiF_of_nonempty` (`a8990db`),
  `mhpsiF_profileLEk_ge_leftChild` (`ebee67d`).
- one-step / global monotonicity (hneP-free): `step_profile_mono_succ_of_rank_lt`
  (`570c6ba`), `_of_rank_ge` (`b2502cd`), `step_profile_mono_succ` (`974391d`),
  `hmono_global_of_dense` (`1fd13bf`), `profileAtGlobal_stabilizes_of_dense`
  (`0678e06`), C1 `mRun_visits_leftChild_inf` (`43c588d`), `mRun_step3_4`
  (`3870977`), `_of_dense` (`4576202`), `_of_mK` (`98c49e7`),
  `allRanks_dense_below_of_mK` (`0edaf65`), `mK_domRank_ge` (`658228b`).
- regime kill / Case a: `mRun_regkill_kcutLast_lt` (`d79facc`),
  `mhpsiFOr_rankProfile_eq` (`bc8faa8`), `mlpsiF_lt_mhpsiFOr_of_le` (`1cd429e`),
  `mRun_left_visit_profileLT` + `mRun_poolSize_ge_k_eventually` (`3224fd6`),
  `mRun_pool_ne_k_of_step3_4` (`8a00466`).
- Case-(b) persistence/landing/endgame (`ProfileMonoKNeverRed.lean`):
  entry-shape/rank tracking (`f0fa55e`–`e98b7e9`), absorb/pos-split/grp-gt
  (`6f0ec12`–`2987dcc`), pruning/transport (`6a53ac6`–`6da15b7`), and
  `mRun_k_never_red_dropσ` (`86561d5`) / `_landing` (`966f60b`) / `_res3`
  (`9b3d5bf`) / `_case2` (`9788058`) / `_tail_ord` (`95fc99b`).
- build split: `c16fc0e` (`ProfileMonoKNeverRed.lean` off `ProfileMonoReloc`,
  ~20 s builds for the active file).
- **global-scale `res` engine + tail (DONE, 21 commits):** decoupling fix
  (`071e9b0`), `jz_gt_B` (`5fe38fb`), `hz_raw_lt` (`1881992`), `huv_gt`
  (`5cd09bc`), `hrle'` (`41a567b`), `group_mem` (`8ccf621`), `provenance_entry`
  (`c6adb26`), `hunique`/`mReloc_rank_eq_of_set_eq` (`43ab967`, Snew blocker
  resolved), `survivor_set` (`6b0a636`), `provenance_jz` (`f89106a`/`23d4dc2`),
  LC/RC reloc entries (`391b8ea`/`87b061b`), landing generic (`910b313`),
  `slot_order` (`9858830`), **`mRun_k_never_red_res`** (`4f9cab5`), **tail**
  (`fd5d167`), `e_k` (`9ad7f6c`), `e*` (`7b3b439`), `hrank_c` bug fix
  (`33db326`, raw→`rankShift`), **σ_lt_pool Stage 1 profile facts** (`c06bc56`).

Next: **σ_lt_pool Stage 2 (residual config)** → assemble `mRun_k_never_redσ_lt_pool`
(call `res`/`case2`/`tail` → False) → `mRun_k_never_redσ` (case-split `k =
poolSize`) → weak `hnred`, then `hev` and `hzero_red`.

## WP-EXEC — executable modular packaging (gate for SCC heuristics)

The abstract general-`m` theorem is complete, but the modular DPA is still
noncomputable: `mTransition` uses arbitrary `Set` operations and an abstract
`MergeStrategy`.  The next gate is an executable modular construction comparable
on equal terms with the executable base `determinizeG`.

**Status: complete** (branch `exec-modular`; full root build + strict linter
green: 0 errors, 0 warnings, 0 sorries).  The abstract theorem and priority
encoding are unchanged.

1. **Executable data.** **Done** (`LeanNbadet/Determinize/Modular/Exec.lean`).
   - Base `EEntry`/`ESlice`/`EComponent` reused.
   - `SetupE`, `MacroStateE`, `MacroStateECorr`, executable `offsetE`/
     `stepPoolE`, and the executable initial state `mInitE` with
     `mInitE_corr`.
2. **Executable transition.** **Done.**
   - `stepSliceE`/`stepCompE`, `WiE`, `WallE`, `SnewE`, `relocCompE`,
     `bufferE`, `pruneCompE`, `greenE`/`redE`/`eventsE`/`mKE`,
     `mergedCompE`, `allRanksE`, `finalSliceE`/`finalCompE`, `mTransitionE`.
   - Executable DPA `mDPAE` and priority `mPrioE`.
3. **Bridge.** **Done.**
   - Per-tuple equalities: `stepSliceE_bridge`, `stepCompE_bridge`,
     `relocCompE_bridge`, `pruneCompE_bridge`, `mergedCompE_bridge`.
   - Global equalities: `greenE_eq`, `redE_eq`, `eventsE_eq`, `mKE_eq`,
     `allRanksE_eq`, `finalCompE_corr`, `mTransitionE_corr`, `mPrioE_eq`.
   - Run/priority/acceptance transfer: `mDPAE_run_corr`,
     `mDPAE_prioSeq_eq`, `mDPAE_language`.
4. **Gate.** **Done** (`LeanNbadet/Determinize/Modular/ExecGate.lean`).
   - Canonical executable SCC partition `sccSetupE`, with
     `sccSetupE_toSetup` and `sccSetupE_sccPreserving`.
   - Language theorems for identity (`mDPAE_language_identity`), Safra
     (`mDPAE_language_safra`), and max-collapse
     (`mDPAE_language_maxCollapse`), for arbitrary finite setups/partitions.
   - Concrete NBA `gateNBA` with two non-trivial SCCs and the three
     kernel-checked strategy regressions, plus base-vs-modular language
     equivalences `gate_language_eq_determinizeG{,_safra,_maxCollapse}`.
   - General capstones: `mDPAE_language_sccE` (canonical SCC partition for any
     finite total NBA) and `mDPAE_language_eq_determinizeG` (base-vs-modular
     language equality for any compatible strategy).
   - Quality gate: `scripts/check-quality.sh` reports
     `QUALITY OK: 0 errors, 0 warnings, 0 sorries, runLinter clean`.

SCC-based heuristics may now proceed on top of the executable modular DPA.

## WP-PLUGIN — component/store interface refactor (next gate)

Goal: make the modular core parametric over the tuple/managed-set shaped
construction rules, with the base construction as one instance, before adding
the other Chapter 4 optimisations.

### Semantic decomposition

The core owns only the operations that are genuinely global:

- the shared rank pool and fresh-rank allocation;
- `Wi = Qt_i \ prt(i)`, `Wall`, relocation triggering and `Snew`;
- global `G`/`R`/`mK`;
- the global `MergeStrategy`;
- global `normalize`.

The following are pluggable local rules:

1. **`ComponentRule`** for ranked managed tuples:
   - local tuple payload / auxiliary state;
   - local `step` (split or no-split, track/background logic);
   - fresh-rank request into the global allocator;
   - prune signal interpretation (default, accepting-state green, breakpoint
     green/red);
   - incoming-state relocation policy (take now, or defer to a store).
2. **`StoreRule`** for unranked unmanaged states:
   - carrier set;
   - successor/absorb operation;
   - no green/red contribution.

Base construction: standard component rule + empty store.
Rejecting SCCs: store-only plugin.
Accepting SCCs: breakpoint component rule + background store.
Deterministic SCCs: no-split component rule + accepting-state green signal.

Successor selection, language inclusion, tries, Mealy minimisation and edge
redirection are out of scope for this gate; they attach at other layers.

### Order of work

1. **Totality and empty start.**
   - totalize an NBA with a rejecting sink;
   - prove language preservation;
   - handle empty start separately (empty language / fixed rejecting DPA);
   - state the modular language theorem without a user-facing `htotal`.
2. **Plugin interface skeleton.**
   - `RankBlock`/allocator;
   - `ComponentRule`;
   - `StoreRule`;
   - plugin record combining setup, component rules and store.
3. **Base instance.**
   - adapt the existing standard component rule and empty store;
   - show the plugin transition agrees with the existing `mTransition` on the
     base instance;
   - keep the existing abstract language theorem as the base sanity theorem.
4. **Base per-SCC check.**
   - all-SCC setup, empty store, identity/Safra/max-collapse;
   - concrete multi-SCC regression remains green.
5. **Only after this gate:** add the rejecting store and the breakpoint /
   deterministic component rules as new plugin instances.

Status: first slices landed.
- `Modular/Plugin.lean`: `ComponentRule` (`step`, `signals`, `relocate`),
  `StoreRule`, `Plugin`, standard component rule, empty store and base plugin;
  `standardComponentRule_step_mStep` gives the base step bridge.
- `Modular/ExecGate.lean`: `modular_language_scc_total` and
  `modular_language_scc_total_any`; the latter uses `totalizeStart`, so it
  covers non-total transitions and empty start without a `htotal`/`hne` premise.
- `Modular/PluginCore.lean`: `RawState` now carries `stepPool` and its
  offset-bound proof, plus generic `stepComp`, store step, `Wi`/`Wall`/`Snew`,
  `relocComp`/`relocState`, generic prune/signals/mK, merge/rerank,
  `RawComp`/`FinalState`, and `transition : RawState → FinalState`.
  `standardRelocate_eq_relocatedComp` connects standard relocation to the base
  `StepState.relocatedComp`.
- `Modular/Plugin.lean`: `rejectingStoreRule`,
  `deterministicComponentRule`, `breakpointComponentRule`, and the
  store-aware `relocateStore` hook.
- `Modular/PluginCore.lean`: complete base plugin correspondence
  `base_stepComp_eq_mStep`, `base_relocComp_eq`, `base_pruneComp_eq`,
  `base_green_eq`, `base_red_eq`, `base_events_eq`, `base_mK_eq`,
  `base_merged_eq`, `base_allRanks_eq`, `base_finalComp_eq`,
  `base_transition_eq`.
- Full root build and `runLinter LeanNbadet` are green.

`relocateStore` is now wired through `RawState.relocComp`/`relocState`, and
the base transition store proof is re-established.

Rejecting-SCC plugin:
- `PluginChecks`: `activeSCCSetup` (one tuple per non-rejecting SCC), its
  coverage theorem, and the initial state `activeRejectingInit` whose store is
  exactly the initial rejecting states;
- the store stays inside `rejectingStates` after relocation and after the raw
  transition, while every active tuple contains only non-rejecting states;
- semantic facts: no rejecting-SCC state is accepting, accepting runs
  eventually leave rejecting SCCs, and hence eventually leave any
  rejecting-only store.

`PluginFinal`: proof-carrying merged/reranked components (`finalCompC`), the
iterable generic `finalStep`/`RawState.run`, and `pluginDPA` with the generic
priority.  This makes the plugin transition a DPA without the proof-carrying
`FinalState` obstruction.  The base plugin is now fully connected to the
abstract construction:

- `base_finalStep_corresponds` and `base_finalStep_eq_ofMacroState` give the
  one-step equality for an empty buffer under full responsibility coverage;
- `base_run_eq_ofMacroState` lifts it to whole runs;
- `pluginDPA_base_prioSeq_eq` and `pluginDPA_base_accepts_iff` identify the
  priority sequences and acceptance;
- `pluginDPA_base_language` gives the end-to-end theorem for any
  SCC-preserving setup; `pluginDPA_base_language_scc`, `..._scc_total`, and
  `..._total_any` are the all-SCC and totalized/empty-start corollaries.

Rejecting plugin semantics are now identified with the abstract macro
construction on `activeSCCSetup`:

- `rejecting_transition_eq`, `rejecting_finalStep_eq_ofMacroState`, and
  `rejecting_run_eq_ofMacroState` compare the store-aware raw transition to
  `mTransition`/`mRun` on the active setup;
- `pluginDPA_rejecting_prioSeq_eq` and `pluginDPA_rejecting_accepts_iff` show
  the accepting languages of the rejecting plugin and `mDPA` on the active
  setup coincide;
- `pluginDPA_rejecting_language_of_no_rejecting` is the no-rejecting-SCC
  specialization with the full NBA language theorem.

The terminal-tuple layer is now available under `CoversNonRejecting`:

- `accepting_run_eventually_not_rejecting` and
  `accepting_run_eventually_not_mem_prt_of_covers`;
- `mRun_final_prt_of_covers` and `mRun_final_tuple_of_covers`;
- `tailSound_of_event_of_covers`, `mRun_hEvent_of_mK_of_covers`, and
  `mDPA_accepts_of_covers` replay the completeness/soundness-analysis direction
  (NBA accepts ⇒ modular DPA accepts) with only coverage;
- `pluginDPA_rejecting_accepts_of_nba_accepts` transfers that direction to the
  rejecting plugin.

The missing direction is modular DPA accepts ⇒ NBA accepts under
`CoversNonRejecting`.  The existing `TailComplete` transfer uses
`buffer_eq_empty_of_scc` and `mReachFromStart` with `SCCPreserving`.

`Modular/BufferDag.lean` now provides the buffer-aware run-DAG coverage layer:

- `mem_reducedSucc_or_buffer_of_mem_finalComp`
- `mem_mDagPieceX_or_buffer_of_mem_target`
- `mem_finalComp_or_buffer_of_mem_reducedSucc`
- `mem_mDagPieceX_or_buffer_of_mem_source`

The empty-buffer assumptions have been removed from the good-regime chain:

- `mRegimeStep` no longer stores `buffer = ∅`;
- `mem_reducedSucc_same_of_mem_finalComp` and `mGoodPred` no longer need it;
- `mRegime_of_TailComplete` and `tailComplete_transfer` no longer need
  `SCCPreserving`;
- `mReachFromStart_of_Qs` replaces `mReachFromStart` using the buffer-aware
  predecessor layer.

`modular_language_of_covers` now proves the full modular language equivalence
under `CoversNonRejecting`, with exactly one remaining obligation:
`hzero_red` (rank 0 is never red at tuples with infinitely many green events).

`pluginDPA_rejecting_language_of_covers` is the corresponding rejecting-plugin
theorem: it is now reduced to the same `hzero_red` obligation on the active
setup.  The remaining work is the zero-red bridge for a buffer containing only
rejecting states; the old `mRun_hzero_red_auto` requires a managed terminal run
and cannot be reused directly.

An extended setup `extSetup` is now available: active tuples first and **one**
final buffer tuple containing all rejecting states (not one tuple per rejecting
SCC).  It is SCC-preserving (`extSetup_sccPreserving`).

The active macro-state map `extMapState` now embeds an active macro-state into
this setup: active components are kept, the buffer becomes the final component,
and the extended buffer is empty.  `extMapState_mInit` shows the mapped initial
state is the extended initial state.

The next step is the one-step rank-0 analysis: active fresh ranks in the extended
setup are shifted by the single buffer rank, but existing rank `0` entries are
unchanged and fresh rank `0` is impossible outside the empty-pool degenerate
case.  The plan is to prove rank-0 green/red membership is preserved using the
`green_iff_in_slice_and_ranksAtEmpty` and `red_iff` characterizations.

`Modular/PruneZero.lean` now contains the complete rank-0 prune congruence:

- `zeroImgAux_spec` and `zeroEmptyAux_spec`;
- `pruneWalk_ranksAtEmpty_zero` and `pruneWalk_imgAlphaHat_zero`;
- `zeroSliceBits` / `zeroSliceP` and `pruneWalk_slice_zero_iff`;
- `prune_slice_zero_iff`;
- `zeroSliceP_congr`;
- `prune_zero_green_congr` and `prune_zero_red_congr`.

Thus rank-0 green/red membership depends only on the `(nonempty, rank=0)` bit
pattern of the pre-slice.

The remaining step is to relate the relocated pre-slices of `activeSCCSetup`
and `extSetup` by this bit pattern.  Active component sets and rank-0 entries
match; the only delicate case is the degenerate fresh-rank-0 case when the
active source pool is empty (possible only when the active tuple has no
nonempty set).  In that case rank-0 green is already false, so the case can be
separated from the nondegenerate green-active regime.  After this relation, the
all-SCC zero-red theorem transfers to the active setup.

The refactor must keep the full root build at 0 errors, 0 warnings, 0 sorries
and `lake exe runLinter LeanNbadet` clean.


### Update: extended-setup simulation obstruction

The rank-0 prune congruence and extended-setup mapping are complete, but a
generic one-step active/extended simulation is **false** for arbitrary merge
strategies and global reranking:

- `MergeStrategy.choose` sees the full rank values, so active and extended
  prunes can choose different groupings;
- `rankShift` includes the extra buffer-tuple ranks, so an active rank `0` can
  become `1` after one transition even when the sets agree.

`Modular/ExtReloc.lean` and `Modular/ExtSim.lean` record the valid partial
results and the precise residual successor facts.  The thesis-faithful route is
therefore **not** a generic simulation into `extSetup`; the never-red engine
must be generalized to the unranked rejecting buffer directly (or the
augmented setup must use a rank-invariant/equivariant merge strategy).


### Resolution: ranked one-buffer construction

The unranked rejecting-buffer route is unsound in the 0-based rank model;
`Modular/ZeroRedBuffer.lean` contains a kernel-checked counterexample.  The
sound construction keeps the active tuples and assigns all rejecting SCCs to
one final **ranked** tuple (`extSetup`), using the base plugin with an empty
store.  Its language theorem is now available unconditionally on totalized
input:

- `pluginDPA_extSetup_language`
- `pluginDPA_extSetup_language_total_any`

The earlier `hzero_red` interface remains documented as the precise conditional
reduction of the unranked route, but is not part of the final construction.


### Final plugin status

- Base plugin: executable DPA and language theorem for any SCC-preserving setup;
  total/empty-start version needs no `htotal`/`hne`.
- Rejecting SCCs: the unranked store is unsound in the 0-based model (see
  `ZeroRedBuffer.lean`); the sound construction is `extSetup` (active tuples +
  one ranked buffer tuple) with the base plugin, with total language theorem
  `pluginDPA_extSetup_language_total_any`.
- Deterministic and breakpoint rules: local step/signal/relocation sanity
  lemmas are in `PluginChecks.lean`.  They are not yet packaged as sound
  language theorems because the current `Plugin` has one global component rule,
  while these heuristics need per-SCC rule dispatch (`ruleOf : Fin σ.m →
  ComponentRule`).  That dispatch is the next interface extension.


### Per-tuple rule dispatch landed

`Modular/PluginFamily.lean` adds `ComponentRuleFamily` / `PluginFamily` with
`ruleOf : Fin σ.m → ComponentRule`, a complete executable family layer
(step/relocation/transition/final step/run/DPA), constant-family bridges back to
the existing `Plugin` layer, and interface instances
`deterministicPluginFamily` / `breakpointPluginFamily`.

- Correctness/language theorems for the deterministic and breakpoint families
  are not yet proved; the executable/plugin interface and local rule sanity
  lemmas are in place.


### Concrete rule regressions

`Modular/PluginRegression.lean` adds a one-state self-loop NBA and concrete
checks for:

- deterministic rule arity and successor set;
- breakpoint store release/defer outcomes;
- rejecting-store relocation.

These complement the local rule lemmas and are part of the full quality build.


### Heuristic soundness findings (2026-11-19)

The breakpoint rule as currently formalized is **unsound**; two kernel-checked
counterexamples are in `Modular/HeuristicSoundness.lean` (wrong SCC class green
signal; unstepped store release).  The deterministic rule passed exhaustive
small-NBA search but still lacks a correctness proof.  Per-tuple dispatch and
regression coverage are complete; heuristic correctness remains research work.


### Breakpoint repair

The core now passes the stepped store to `relocateStore`, and
`soundBreakpointComponentRule` uses an acceptance-aware green signal.
`soundBreakpointPluginFamily` is the repaired interface instance.  The legacy
`breakpointComponentRule` remains documented via the counterexamples.  Full
soundness/language proof for the repaired breakpoint family remains open.


### Thesis proof obligations for remaining heuristics

From `optimizations.tex` §“Deterministic SCCs” (lines 548–593):

- a deterministic SCC tracks the set of states occupied by a fixed family of
  runs; splitting sends all but one successor outside the SCC;
- the number of tracked runs in the component can only decrease until new runs
  enter from outside, creating a fresh lower-priority set;
- rank order follows entry order; green means the set contains an accepting
  state;
- proof obligation: if green occurs infinitely often, one tracked run visits
  accepting states infinitely often (finite pigeonhole/König argument).

From `optimizations.tex` §“Accepting SCCs” (lines 447–547):

- one track tuple for all accepting SCCs, background states outside it;
- release background only at a breakpoint, after stepping it;
- green: track set nonempty; red: track set emptied;
- proof obligation: if the track set stays nonempty eventually, an accepting
  run is extracted; if not, it restarts and red is visited infinitely often.

The repaired `soundBreakpointComponentRule` implements the thesis signal/release
semantics; the deterministic rule already matches the thesis step/signal recipe.


### Deterministic core and repaired breakpoint regressions

`Modular/DeterministicSCC.lean` now proves:

- cardinality of tracked successor sets is nonincreasing in a deterministic
  region;
- iterated successor sets stay in the region and have antitone cardinality;
- nonempty iterated sets yield an internal run by König extraction.

`PluginRegression.lean` now also checks the deterministic-region API and the
repaired breakpoint step/signal behavior concretely.


### Deterministic lineage status

`DeterministicSCC.lean` has the finite/core part of the thesis argument:
non-growing tracked sets, iterated-set Königs extraction, and uniqueness of runs
inside a deterministic region.  The rank-lineage step is now also proved (see
the current-status section near the end of this file):

- `detPruneMergedRankLe` / `detFinalStepTrackedRankLe`: the successor's rank is
  at most its source rank;
- `detRunRankNonincrease` / `detRunRankEventuallyConstant`: the rank attached
  to the tracked run is eventually constant.

What remains is the global red-event (minimal-rank persistence) analysis, as
for the breakpoint tuple.


### Deterministic rule and the zero-red interface

The deterministic rule overrides `signals`: green is determined by slice
entries containing accepting states, not by `prune.green`.  Therefore the
existing `hzero_red` obligation (which speaks about `mPruneOf.green`) is not the
right correctness interface for deterministic tuples.  The deterministic proof
must use the rank-`k` lineage/green analysis (minimal surviving accepting rank),
not rank-`0` red elimination.  The finite deterministic core in
`DeterministicSCC.lean` is the first part of that argument.


### Breakpoint background store and probe

`soundBreakpointPluginFamily` now uses `backgroundStoreRule`, which retains
the stepped store until a breakpoint releases it.  The previous incompleteness
witness is kernel-checked accepted in `BreakpointSoundProbe.lean`, and the
exhaustive small-automaton probe found no remaining soundness/completeness
counterexample.  The abstract-language bridge/theorem remains open.


### Thesis-faithful buffer core

The extra `buffer_subset : B ⊆ (⋃ prt)ᶜ` invariant was removed from
`MacroState`; the thesis only requires buffer/component disjointness.  The
breakpoint background store now faithfully retains deferred assigned states.
The dead extended-setup simulation files were moved to `wip/` because they were
invalidated by the earlier extra invariant and by the merge/rank-shift
obstruction.  The ranked one-buffer construction remains necessary only for
the rejecting rank-0 issue.


### Breakpoint correctness layer and priority-encoding decision

`BreakpointCorrectness.lean` proves the relocation branch API, exact
post-relocation tracked sets, one-step tracking, and the reachability invariant
for `acceptingBreakpointFamily`.  The 0-based priority/rank confusion is
resolved by `prioFamFaithful`, the exact 1-based translation `2*(k+1)` (green)
/ `2*(k+1)-1` (red): red at rank 0 is priority 1, below green at rank 0
(priority 2).  `breakpointDPA` uses this faithful encoding.

An external probe of the intended per-tuple construction ran on 2–4 state NBAs
(all 2-state tables, all 3-state tables up to renaming, random 4-state tables;
periodic words p≤10; all F/start/order/family combinations).  The construction
had one breakpoint tuple for `A = F` plus standard tuples for the non-accepting
SCCs, with the background store.  It found **0 false acceptances and 0 false
rejections** for both store variants.  The next Lean step is to switch
`acceptingBreakpointFamily` to the per-tuple form (breakpoint at `i0`, standard
elsewhere), generalize the tracking/reachability lemmas over the rule dispatch,
and prove the parity theorem: at a breakpoint the empty rank-0 entry is red, so
the priority is 1; infinitely many breakpoints reject, finitely many leave a
persistent track and an accepting run.  Then repeat for the deterministic rule.


### Breakpoint parity layer started

`BreakpointCorrectness.lean` now has the pruning/relocation facts needed for
the parity argument:

- `toPreSlice_standardRelocate`: the relocated pre-slice is the old entries
  (wrong states removed) followed by the fresh incoming set;
- `pruneWalk_empties_append_singleton` and
  `prune_slice_empties_append_singleton`: leading empties are discarded; a
  final nonempty entry survives with its own rank;
- `zero_mem_red_of_standardRelocate` and
  `zero_mem_pruneCompFam_red_of_breakpoint`: at a breakpoint that still carries
  rank 0, the relocated tuple keeps the empty rank-0 entry and prune reports
  `0` as red.

Remaining for the breakpoint theorem: show `0` is not green in that situation
(so the faithful priority is exactly `1` rather than `2`), then the parity
argument.  The per-tuple dispatch and global rank-disjointness bookkeeping are
the next sub-steps.


### Breakpoint priority = 1

`BreakpointCorrectness.lean` now also has
`prioFamFaithful_eq_one_of_red_zero`: if rank `0` is red and not green, the
faithful priority is exactly `1`.  Combined with the rank-0-red lemma, a
breakpoint transition carrying rank 0 has odd priority `1`.  The remaining
rank-0-green exclusion is purely bookkeeping: at a breakpoint the surviving
slice is either empty or the single fresh restart set, whose rank is
`s.stepPool + i ≥ 1`; the single-tuple (`σ.m = 1`) case needs no global
rank-disjointness argument.


### Breakpoint priority = 1 completed

`BreakpointCorrectness.lean` now proves the full single-tuple breakpoint
priority lemma:

- `pruneCompFam_slice_ranks_of_breakpoint`: at a breakpoint the surviving
  slice is empty or the single fresh restart set;
- `zero_not_mem_breakpoint_green_of_breakpoint` and
  `zero_not_mem_greenFam_of_breakpoint_single`: rank 0 is not green;
- `prioFamFaithful_eq_one_of_breakpoint_single`: a single-tuple breakpoint
  carrying rank 0 has faithful priority exactly `1`.

The remaining breakpoint step is the run-level parity argument: infinitely
many such breakpoints give odd priority `1` infinitely often; otherwise the
track set eventually persists and yields an accepting run.  After that, the
same priority layer can be reused for the deterministic rule.


### Faithful parity interface

`even_prioFamFaithful_iff` proves that the faithful encoding is green exactly
at even priorities.  This is the interface for the run-level argument: an
accepting DPA gives green events infinitely often.  The next proof step is to
turn a green event into a reachable tracked state of the successor and then
apply König to the finitely branching prefix tree (no store-emptiness or
consecutive-track argument is needed in the all-accepting soundness case).


### Breakpoint soundness for all-accepting NBAs

`breakpointDPA_sound_of_all_accept` is proved: if every NBA state is
accepting, DPA acceptance implies NBA acceptance.  The proof uses:

- `even_prioFamFaithful_iff` to turn the accepting even priority into green
events;
- `exists_reach_of_greenFam_run` to turn a green event into a reachable state
at the next time;
- `reachAt_truncate` / `reachable_nonempty_all` to get a reachable state at
every time;
- `exists_infinite_run_of_frequently_reach` (König on the finitely branching
prefix tree) to obtain an infinite NBA run; all states accepting then finish
the proof.

This is the no-false-acceptance direction for the breakpoint heuristic on the
all-accepting class.  Next: completeness on the same class, then the general
per-tuple accepting/rejecting composition, then the deterministic rule.


### Two-head green lemma for completeness

`prune_zero_green_of_two_head` is proved: if the pre-slice starts with a
nonempty positive-rank entry followed by an empty rank-0 entry, then rank 0 is
green.  This is the key step for completeness on total all-accepting inputs:
the stepped tuple's first two entries are the left child at a positive fresh
rank and the empty right child of rank 0.  The remaining completeness work is
to instantiate this to the single-tuple/univ setup and prove the invariant that
the first tuple position has rank 0 and is nonempty after every step.


### Total/all-accepting step lemma

`step_prune_green_zero` is proved: for a total NBA whose states are all
accepting, if the first set of a component is nonempty and has rank 0, then
rank 0 is green in the pruned pre-slice of its step.  Together with
`prune_zero_green_of_get_two`, this is the component-level core of breakpoint
completeness.  Remaining: transfer the first-two-entry facts across
`relocCompFam` (non-breakpoint, `prt = univ`) and derive the deterministic
green signal, then the `priority = 2` invariant on the run.


### Priority 2 from first rank zero

`greenFam_zero_of_first_rank_zero` transfers the component two-head lemma
across `relocCompFam` in the non-breakpoint `prt = univ` case, and
`prioFamFaithful_eq_two_of_first_rank_zero` proves the faithful priority is
exactly 2.  The remaining completeness step is the run invariant: after each
transition the first position has rank 0 and a nonempty set, so the next step
again has priority 2.


### Completeness reduced to the first-position invariant

`breakpointDPA_accepts_of_invariant` proves that if the single tuple's first
position has rank 0 and a nonempty set at every run step, the DPA priority is
constantly 2 and the DPA accepts.  The only remaining completeness obligation
for the total all-accepting class is preservation of that invariant, i.e. that
the first surviving set after each step is nonempty and normalized to rank 0.


### Identity-merge first-entry transfer

`mergedFam_identity` shows the identity merge leaves the pruned slice
unchanged, and `finalCompCFam_head_identity` transfers a nonempty rank-0 first
pruned entry to the final tuple.  The last invariant-preservation input is the
corresponding `step_prune_head` lemma: the first pruned entry of the step is
the leftmost left child, nonempty and rank 0.


### Breakpoint language theorem (total all-accepting, identity merge)

`breakpointDPA_language_total_all_accept_identity` is proved: for a total NBA
whose states are all accepting, with nonempty start and identity merge, the
breakpoint DPA recognizes exactly the NBA language.  This combines:

- soundness `breakpointDPA_sound_of_all_accept` (any merge strategy);
- invariant preservation `first_inv_run_identity` (first set nonempty, rank 0);
- constant priority 2 `breakpointDPA_accepts_of_invariant`;
- completeness `breakpointDPA_accepts_of_total_all_accept_identity`.

Next targets: remove the totality assumption via totalization, then extend
from the all-accepting class to the per-tuple `A` + rejecting-SCC setup, and
repeat for the deterministic rule.


### Breakpoint language theorem: arbitrary merge

The identity restriction was removed.  `breakpointDPA_language_total_all_accept`
is now proved for any `MergeStrategy Q`:

- `mergeSlice_head` and `finalCompCFam_head` work for an arbitrary merge spec;
- `first_inv_finalStep` and `first_inv_run` preserve the first-position
  invariant for any strategy;
- soundness uses the all-accepting König argument;
- completeness uses the constant-priority-2 invariant.

Remaining assumptions for this component theorem: totality and all-accepting.
Both are handled at the outer construction level by totalization and the
rejecting part, so the next target is the per-tuple `A` + rejecting-SCC setup.


### Eventually-invariant completeness

`breakpointDPA_accepts_of_eventually_invariant` weakens the completeness
hypothesis from "first-position invariant at every step" to "eventually".
This is the interface needed for non-total inputs, where dead-only low-rank sets
may exist transiently: once the first surviving set has a successor at every
step, the priority is eventually 2.


### Arity bookkeeping for eventual invariant

`MergeSpec.grpMax_succ_le_length` and `prune_slice_length_le` bound the
post-prune/post-merge tuple size by the pre-slice size.  The remaining input to
the arity-decrease argument is `step_preSlice_filter_length_le`: under an
all-accepting `accept = univ`, only even (left-child) step positions can be
nonempty, so the filtered step slice has at most the old arity many entries.


### Filtered-step arity bound

`filter_nonempty_length_le_of_odd_empty` proves the combinatorial list bound,
and `step_preSlice_filter_nonempty_length_le` instantiates it: under
`accept = univ`, only even left-child positions can be nonempty, so the filtered
step slice has at most the old tuple arity many entries.  Combined with
`prune_slice_length_le` and `grpMax_succ_le_length`, this gives the arity bound
for the eventual-invariant argument.


### Tuple arity nonincrease

`stepStoreFam_eq_empty_of_store_empty`, `SnewFam_eq_empty_of_prt_univ`,
`relocCompFam_filter_length_le_arity`, and `finalStepFam_arity_le_of_prt_univ`
are proved: with all responsibilities `univ`, empty store, and all-accepting
input, the successor tuple has at most the old arity.  This is the base of the
finite-descent argument for the eventual first-position invariant.


### Strict filtered-step bound input

`filter_nonempty_length_le_pred_of_odd_empty` proves the strict list bound: if
the first entry is also empty, at most `n-1` entries are nonempty.  This is the
combinatorial input for the strict arity decrease when the first set has empty
image.


### Strict arity decrease

`step_preSlice_filter_nonempty_length_le_pred`,
`relocCompFam_filter_length_le_arity_pred`, and
`finalStepFam_arity_lt_of_first_empty` are proved: if the first set has empty
reduced successors, the successor tuple has strictly smaller arity.  Together
with arity nonincrease this gives the finite-descent argument for the eventual
survival of the first set.


### Run tracking for the single-tuple all-univ setup

`run_mem_comps_of_prt_univ` proves that any infinite NBA run stays tracked in
the single tuple when every responsibility is `univ`.  In particular the tuple
arity is positive at every step, so the strict-decrease finite descent cannot
stabilize at arity zero.


### Total-free first-step invariant

`step_prune_head_of_left` and `first_inv_finalStep_of_left` prove the
first-position invariant without `htotal`, using a nonempty first left child
instead of totality.  This is the form needed after the finite-descent argument
shows that the first left child is eventually nonempty.


### Finite strict drops

`eventually_constant_of_nonincreasing` proves that any nonincreasing natural
sequence has only finitely many strict drops.  Applied to the run arity, this
turns the strict-decrease-on-first-death lemma into "only finitely many first-set
deaths", which is the remaining step before the eventual first-position
invariant.


### Store emptiness preservation

`relocCompStoreFam_released_of_empty/nonempty` and
`store_empty_finalStep_of_prt_univ` are proved: with `prt = univ` everywhere
and an empty store, the successor store is empty.  This makes the arity
nonincrease and strict-decrease lemmas usable along an entire run.


### Eventual nonempty first left child

`run_store_empty_of_prt_univ` and `eventually_leftChild_nonempty` are proved:
under `prt = univ` everywhere, positive tuple count, and all-accepting input,
the first left child is eventually nonempty at every step.  The proof combines
the finite-strict-drop lemma, arity nonincrease, and strict decrease on a
first-set death.  The remaining completeness input is the eventual rank-0
normalization of the first position.


### Rank-order invariant started

`MComponent.RankMono` is defined, with initial/vacuous, `castLE`, and
`removeWrong` preservation lemmas.  The remaining rank-order work is the
step/prune/merge preservation chain, which will make the first position carry
the minimum rank and recover rank 0 after first-set deaths.


### Rank-order through merge and normalize

`PreSliceRankMono`, `mergeSlice_rankMono`, and `finalCompCFam_rankMono` are
proved: contiguous merge groups and dense renumbering preserve position-monotone
ranks.  The remaining rank-order step is the alternating step/prune lemma:
under `accept = univ`, each surviving left child inherits its parent old rank,
leading empty pairs are discarded, and the surviving old ranks are increasing.


### Per-tuple breakpoint/standard family interface

`breakpointWithStandardFamily` is the intended dispatch: breakpoint at tuple
`i0`, standard elsewhere, all-state background store.  The next composition
proof can now target this concrete family.  Note that the outer construction
can use totalization, so the component theorem may keep its totality assumption
until the outer language theorem discharges it.


### Held-entry prune lower bound

`pruneWalk_held_rank_ge` is proved: a held nonempty entry survives the rest of
the prune walk with rank at least `B`, provided its own rank and every trailing
empty rank are at least `B`.  This is the key pruneWalk induction for the
rank-order lemma.


### Reaching a held prune entry

`pruneWalk_reaches_held` proves that any nonempty pre-slice entry is eventually
held by `pruneWalk` with empty trailing list, regardless of the prefix.  This
unlocks `pruneWalk_held_rank_ge` for an arbitrary source position, giving the
longed-for trailing-rank lower bound and hence rank-order preservation of
`prune` on the pair-structured step slice.


### Survivor rank lower bound

`prune_survivor_rank_ge` is proved: for a nonempty entry at position `i`, if
its own rank and every trailing empty rank are at least `B`, then some survivor
with the same set has rank at least `B`.  This combines `pruneWalk_reaches_held`
and `pruneWalk_held_rank_ge`, and is the final pruneWalk ingredient for the
pair-structured step rank-order lemma.


### Even/odd step positions

`MComponent.stepSplit_two_mul` and `stepSplit_two_mul_add_one` identify the
left/right children of an arbitrary tuple position.  These are the index
prerequisites for the exact survivor-rank instantiation on the step pre-slice.


### Step entry characterizations

`step_entry_even` and `step_entry_odd` identify the left/right child entries and
their ranks at arbitrary step positions.  These make the trailing-rank
condition for `prune_survivor_rank_ge` a simple parity case split.


### Exact survivor rank of a left child

`step_prune_left_survivor_rank` is proved: under an all-accepting NBA and
position-monotone component ranks, the survivor of a nonempty left child has
exactly the parent old rank.  The proof uses the survivor lower bound, the
adjacent empty right child for the upper bound, and slice-set injectivity for
uniqueness.  The remaining rank-order step is assembling these exact ranks
into `PreSliceRankMono (prune (step ...).toPreSlice)`.


### Pruned step ranks are position-monotone

`step_prune_rankMono` is proved: under an all-accepting NBA and position-
monotone component ranks, the pruned step slice has position-monotone ranks.
The proof uses the exact left-child survivor ranks, source-position order, and
parity of step entries.  This completes the rank-order preservation chain up to
prune; merge and normalize preservation are already proved.


### Transition rank-order preservation

`finalStepFam_RankMono_of_prt_univ` is proved: one breakpoint-family transition
preserves position-monotone ranks when `prt = univ`, the store is empty, and
the NBA is all-accepting.  The non-breakpoint case composes step/prune/merge/
normalize rank order; the breakpoint case has arity zero.


### Run rank order and first rank zero

`run_RankMono_of_prt_univ` proves the rank-order invariant at every run step,
and `run_first_rank_zero_of_prt_univ` proves the first rank is `0` at every
step (single-tuple setup).  The proof uses the rank-pool cardinality trick:
with `σ.m = 1`, the component ranks form a bijection onto `Fin arity`, and
position monotonicity makes the first rank the minimum.


### Totality-free breakpoint language theorem

`breakpointDPA_language_all_accept` is proved without `htotal`:

- `step_prune_green_zero_of_left` and
  `greenFam_zero_of_first_rank_zero_of_left` give rank-0 green from the
  first-position/first-left invariants;
- `run_first_rank_zero_of_prt_univ` gives first rank 0 at every run step;
- `eventually_leftChild_nonempty` gives eventual nonempty first left child;
- `breakpointDPA_accepts_of_eventually_left_rank_zero` yields eventual priority
  2 and completeness;
- soundness is the existing all-accepting Koenig argument.

Thus the breakpoint component is total-free on the all-accepting single-tuple
class.  The next milestone is the per-tuple `A` + rejecting-SCC composition.


### Deterministic DPA interface

`deterministicDPA` exposes the deterministic-family transition with the faithful
priority encoding, plus run/prioSeq lemmas.

### Deterministic language theorem

`deterministicDPA_language_all_accept` is proved without `htotal`, by a direct
rank/priority argument rather than a breakpoint-state equivalence:

- `detStep_getElem` / `detStep_entry` identify deterministic step entries;
- `det_relocCompFam_toPreSlice` shows relocation appends exactly one empty set
  with a high fresh rank;
- `prune_slice_rankMono_of_rankMono` and `det_finalStep_rankMono` preserve
  position-monotone ranks through prune, merge and normalize;
- `det_run_first_rank_zero` gives first rank `0` at every run step;
- `det_finalStep_arity_lt_of_head_empty` and
  `det_run_head_nonempty_eventual` give an eventually nonempty first entry;
- `detPrio_eq_two_of_head` yields eventual priority `2`, hence completeness;
- `det_run_comp_reach` and `det_greenFam_reach` turn green events into
  reachable states, and the König argument gives soundness.

Soundness does not depend on `prt`: relocated states either survive from the
same tuple or come from another tuple's wrong set, so `det_run_comp_reach`
tracks them through the union of stepped tuples.

### Faithful family interface and singleton corollaries

`pluginDPAFamFaithful` packages an arbitrary per-tuple plugin family with the
faithful parity encoding.  `deterministicDPA_eq_family` and
`breakpointDPA_eq_family` identify the two component DPAs with their family
instances.  `breakpointWithStandardFamily_eq_accepting_of_m_eq_one` shows that
the intended breakpoint/standard dispatch collapses to the accepting-breakpoint
family for one tuple, yielding
`breakpointWithStandardFamily_language_all_accept_single` and
`deterministicFamily_language_all_accept_single`.

The remaining overall milestone is the per-tuple `A` + rejecting-SCC
composition for both the breakpoint and deterministic rules.  This requires a
generic per-tuple family language theorem with standard rejecting tuples, which
is the next major work package.  The family interface is now anchored to the
proven base construction by `pluginDPAFam_base_language` (the constant family
induced by `basePlugin` has the NBA language), which also acts as a regression
gate for the per-tuple composition.


### Weak-NBA breakpoint/rejecting composition scaffold

`Modular/WeakBreakpoint.lean` starts the concrete composition for weak NBAs
(every SCC uniformly accepting or rejecting):

- `WeakNBA`, `weakNBA_union`, `weakNBA_disjoint`;
- `weakBreakpointSetup`: tuple `0` owns `acceptingStates`, tuple `1` owns
  `rejectingStates`;
- `weakBreakpointFamily`: breakpoint at tuple `0`, standard at tuple `1`,
  all-state background store;
- numeral-friendly rule/store simp lemmas.

The structural partition invariant is proved:

- `weak_reloc_zero_Qt_subset`: tuple `0` always relocates into `A`;
- `weak_reloc_one_Qt_subset`: tuple `1` always relocates into `R`;
- `weak_finalStep_Qt_subset`, `weak_run_Qt_subset`: the same holds for every
  final/run state.

The accepting-run tracking invariant is also proved:

- `weak_step_zero_Qt`: tuple `0`'s stepped union is its successor image;
- `weak_mem_store_or_reloc_zero_of_mem_stepStore`: a stepped background state
  either stays in the store or is released into tuple `0`;
- `weak_step_to_reloc_zero_of_mem_accept`: an accepting stepped state survives
  tuple `0`'s relocation;
- `weak_track_accepting_run`: every state of a run that stays in `A` is in
  tuple `0` or in the background store at every step.

Tuple `0`'s single-track-set shape is proved:

- `weak_reloc_zero_toPreSlice_of_nonempty` / `_of_empty`: exact relocated
  pre-slice formulas;
- `weak_step_zero_second_mapped_empty`: the rejecting right child is removed
  by the wrong set;
- `weak_reloc_zero_filter_empty_of_step_empty`: at a breakpoint every stepped
  entry is empty;
- `weak_prune_zero_length_le_one`;
- `weak_finalStep_zero_arity_le_one`;
- `weak_run_zero_arity_le_one`: tuple `0` keeps arity at most one throughout
  the run.

The run-tracking and arity invariants combine into a stronger fact:

- `weak_run_zero_mem_of_hA`: a run that starts in `A` and stays in `A` remains
  in tuple `0` at every step (the store case never occurs from the initial
  tuple-`0` membership).

This removes the rank-restart case for accepting runs: tuple `0` never empties,
so its single track set keeps the rank lineage.  The next obligation is the
step-level rank-zero lemma: the pruned first entry of the relocated step is
nonempty with rank `0`, then `finalCompCFam_head` transfers rank `0` to the
next component.

Next composition obligations:

1. prove the step-level pruned/final first-rank-zero invariant;
2. derive constant green rank `0` and priority `2` for accepting words;
3. prove soundness from the minimal green lineage and König's lemma.


### Weak composition: rank-restart obstacle

The current completeness theorem `weakAccepts_of_accepting_run` assumes the
NBA run stays in `A` from the initial state.  Removing this assumption is not
just a word-shift: after the last breakpoint the accepting tuple is restarted
with a fresh rank, and the global dense renumbering may keep smaller ranks from
the rejecting tuple alive indefinitely.  Proving eventual rank `0` therefore
requires the full minimal-event/rank-dynamics argument of the outer modular
correctness theorem, not only the component-level breakpoint invariant.

Two viable routes:

1. **Restricted component theorem**: assume `nba.start ⊆ A` (or that the run
   stays in `A`), keeping the current rank-`0` invariant and completeness proof.
2. **Full composition**: prove the outer rank-dynamics/tail-soundness argument,
   showing that the rejecting tuple's smaller events cannot be the minimal
   infinitely-often event on an accepting word, and that the breakpoint tuple's
   fresh rank eventually dominates.

Route 1 is a clean deliverable for the weak start-in-`A` subclass; route 2 is
the remaining research-scale composition proof.


### Family profile: remaining stabilization obligation

The family engine now has:

- `TailSoundFam` / `TailCompleteFam`;
- `pluginDPAFam_complete`;
- generic sound transfer from a stable terminal green regime;
- run-level step-pool bound, `SignalsBounded`, bounded minimal event existence;
- weak-family signal and relocated-rank bounds;
- `weak_tailSoundFam_of_hA` for runs staying in `A`;
- `runFam_shift` for suffix shifting.

The breakpoint tuple's profile stabilization is now **proved**
(`weakProfileFromStabilizes`): from any raw state that already tracks the
accepting run in tuple `0`, the arity-one singleton profile is non-increasing
and stabilizes in every `k`-cut.  No relocation-aware port of the full
`ProfileMono` argument is needed for the breakpoint tuple itself.

The remaining inputs for the composition are:

1. the **entry obligation** (see the DONE section above): an accepting run that
   eventually stays in `A` must eventually be tracked by tuple `0`;
2. progress for the **standard/rejecting tuple**: the rejecting tuple's ranks
   are not singleton and are not covered by the breakpoint argument, so the
   sound composition still uses the ranked `extSetup` buffer or the base
   rejecting plugin for them.

Item 2 is the reason the weak two-tuple scaffold remains a scaffold.


### Why the weak two-tuple scaffold cannot close the composition

The two-tuple weak family uses a **standard** tuple for the rejecting states.
A standard rejecting tuple keeps its own old ranks and can remain nonempty
forever on branches that stay in `R`, even when the accepting run has left `R`.
After a breakpoint, tuple `0` restarts with a fresh rank `F = stepPool`, which
is larger than every old rank.  If tuple `1` keeps a persistent old rank,
`rankShift` keeps that rank below `F` forever; the fresh track rank never
becomes the global minimum.  Thus the rank-tree/profile argument cannot make
the breakpoint tuple's green rank 0 on this scaffold.

This is not a missing lemma: the scaffold is not the sound rejecting
composition.  The sound construction separates rejecting states in the ranked
`extSetup` buffer (or uses the base rejecting plugin), where their ranks do not
compete with active-tuple events.  The right rank-tree reuse is therefore:

- base/profile correctness for standard/active tuples;
- breakpoint/deterministic component correctness inside the **extSetup**
  ranked-buffer composition;
- not a new standard rejecting tuple in the weak two-tuple family.

The weak two-tuple file remains a scaffold and regression source, not the
target of the final language theorem.


### Breakpoint/standard family tracking (2026-11-24)

The mixed-family persistence layer is now available:

- `relocCompFamQtOfMemCompOfMemPrt` (generic breakpoint rule):
  a stepped successor that stays in `prt i` survives relocation into tuple `i`;
- `relocCompFamQtOfMemCompOfMemPrtOfStandard` (generic standard rule);
- `breakpointWithStandardFamily_relocCompFamQtOfMemCompOfMemPrt`: the mixed
  family (breakpoint at `i0`, standard elsewhere);
- `runFamMemCompOfMemPrt` / `runFamMemCompOfMemPrtBreakpoint`: full run tracking
  from an arbitrary raw start, and
  `breakpointWithStandardFamily_familyTracksFromZero`: the `FamilyTracksFrom`
  instance from time `0`.

These reduce the per-tuple tracking obligation to the **entry** case at a
later time `N`.  The weak-family entry case is now resolved by:

- `weakStoreSuccMemRelocZeroOfBreakpoint`: at a breakpoint, a stored accepting
  successor is released into tuple `0`;
- `weakRunZeroEventuallyCompOrNonempty`: a run staying in `A` either eventually
  enters tuple `0`'s track set, or tuple `0`'s track set is nonempty at every
  step.

Thus the accepting run either directly supplies the breakpoint profile from
some `N`, or the breakpoint tuple permanently carries an `A`-branch.

The SCC-assignment principle is now recorded as a formal interface:

- `weakMemCompZeroOfMemTrackedOfMemA`: an accepting state tracked by the
  weak family, outside the buffer, is in tuple `0` (tuple `1` only holds
  rejecting states);
- `weakRunMemCompZeroOfMemA` / `weakRunZeroMemOfTrackedAndStoreFree`:
  run-level forms; under “every run state tracked, no accepting state in the
  buffer”, the accepting run is in the breakpoint tuple from `N` on.

Caveat: the breakpoint rule's `Snew` deferral puts assigned states in the
unranked store, so this store-free hypothesis is **not** met by
`acceptingBreakpointFamily` with `backgroundStoreRule`.  The sound
construction must either use a store-free rule (standard/deterministic) over
a fully covered `extSetup`, or rank the deferred buffer.

The store-free route is now proved:

- `storeEmptyFinalStepFamOfNoDeferral` / `runFamStoreEmptyOfNoDeferral`:
  standard/deterministic rules with an empty store rule keep the store empty;
- `trackedFinalStepFamOfNoDeferral` / `runFamTrackedOfNoDeferral`: under full
  responsibility coverage, every state of every NBA run is in a ranked tuple.

Thus, for the deterministic/standard heuristic family over a fully covered
`extSetup`, the accepting run is always in a ranked tuple — the SCC-assignment
principle the composition needs.  The containment step is:

- `relocCompFamQtSubsetPrtOfNoDeferral` / `runFamCompsQtSubsetPrtOfNoDeferral`:
  every standard/deterministic tuple stays inside its `prt`;
- `runFamMemCompOfMemPrtOfNoDeferral`: a run staying in `prt i` is tracked by
  tuple `i` at every step.

This is the exact formal counterpart of “the accepting run is always in a
ranked tuple”.  The eventual form is:

- `relocCompFamQtOfMemCompOfMemPrtOfDeterministic` and the standard analogue:
  one-step persistence inside `prt i`;
- `runFamMemCompOfMemPrtFromOfNoDeferral`: persistence from a time `N`;
- `runFamMemCompOfMemPrtEventuallyOfNoDeferral`: a run staying in `prt i` from
  `N` is tracked by tuple `i` from `N` on.

Thus the settling time `N` from `family_eventually_mem_prt` feeds directly
into `weakRunZeroMemFrom` / `weakProfileFromStabilizes`.

The concrete sound instance is now set up:

- `extDeterministicFamily`: `extSetup` with the deterministic rule on active
  SCC tuples, the standard rule on the rejecting buffer, and `emptyStoreRule`;
- `extDeterministicFamily_ruleOf_cases`, `extSetup_prt_union` /
  `extSetup_prt_covers`: the family is standard/deterministic and the setup
  covers every state;
- `extDeterministicFamily_runTracked`: every run state is in a ranked tuple;
- `extDeterministicFamily_tracksEventually`: the run settling in `prt i` is
  tracked by tuple `i` from the settling time on.

The deterministic green activity is now available:

- `detGreenNonemptyOfTrackedSucc`: an accepting deterministic-tuple successor
  in the responsibility set makes the global green set nonempty;
- `extDeterministicFamily_greenNonempty`: for the accepting run settling in an
  active tuple, the global green set is nonempty at every sufficiently late
  step.

Remaining for this instance is the red-event analysis; the deterministic
green-rank lineage itself is fully proved (see below).  The ingredients:

- `existsReducedSuccLeOfMemSet`: a successor is claimed by a reduced-successor
  position at or left of its source position;
- `detRelocPreSlice`: the deterministic relocated pre-slice is the stepped
  pre-slice with the wrong set removed plus the incoming fresh-rank entry.

The transport is now proved:

- `detPruneMergedRankLe`: the merged entry carrying a tracked successor has
  rank at most the successor's source rank (via
  `prune_survivor_rank_eq_of_rankMono` and `mergedEntry_rank_le_of_grp'`);
- `detFinalStepTrackedRankLe`: the final reranked entry has rank at most the
  source rank (via `rankShift_le_self_of_nodup`).

The run-level lift is now proved:

- `detRunRankNonincrease`: the deterministic-tuple rank attached to the
  tracked run's state is non-increasing;
- `detRunRankEventuallyConstant`: it is eventually constant;
- `detPruneRankLe`: the pruned survivor carrying the tracked successor has
  rank at most the source rank.

The stable green rank is now proved:

- `detRunGreenRankNonincrease`: the pruned-survivor green rank attached to the
  accepting successor is non-increasing;
- `detRunGreenRankEventuallyConstant`: it is eventually constant.

Together with `detGreenNonemptyOfTrackedSucc`, this gives the deterministic
terminal green witness, analogous to `weakEventuallyGreenRankFrom` on the
breakpoint side.  What remains is the global red-event/value-recycling
analysis.

This is the deterministic analogue of the breakpoint singleton stabilization.
Remaining is the red-event analysis for the global minimal event rank.

The reduction is now explicit:

- `weakTailSoundFam_of_eventGreen`: given the accepting-run tracking, the
  eventual lower bound / i.o. hits for `k`, and the terminal green condition
  `mKFam = k → k ∈ greenFam`, `TailSoundFam` follows.

Thus the only remaining mathematical input for the weak soundness direction is
the event-green condition.


### Store-entry obstruction for the weak scaffold (found 2026-11-24)

The generic `RawState.Tracked` invariant for the accepting breakpoint family is
available (`BreakpointCorrectness.tracked_finalStepFam`: every successor of a
tracked state stays in the store or some tuple).  It does, however, **not**
imply that an accepting run in `A` is tracked by the breakpoint tuple:

- tuple `1` (standard) relocates only into `R` (`weak_reloc_one_Qt_subset`);
- an `A`-state reached from the store enters `Snew 0`; if tuple `0` is already
  nonempty, the accepting-breakpoint relocation **defers** it back to the
  store (`acceptingBreakpointRelocateStore_deferred_of_nonempty`);
- the background store steps `A`-states within `A`, so such a state can stay in
  the store forever while tuple `0` never breaks.

Hence the entry obligation `u N ∈ comps 0.Qt` is not derivable for the weak
scaffold without ranking the store.  This is the same obstruction as the
rejecting-tuple rank competition above, seen from the tracking side, and it
confirms that the sound composition must rank the store (`extSetup` buffer).


### Breakpoint profile monotonicity: DONE

For the tracked breakpoint tuple with arity one, the final first rank is
`rankShift (allRanks_next) r`, where `r` is the current tuple rank.  Since
`allRanks_next` is duplicate-free, `rankShift_le_self_of_nodup` gives

`rankShift (allRanks_next) r ≤ r`.

Implemented:

- `mergeSliceSingleton` (MergeTheory): a singleton pre-slice is fixed by every
  merge spec;
- `prunePairSlice` / `weakStepZeroPruneSlice`: the arity-one relocated step
  prunes to a single survivor with the current tuple rank;
- `weakFinalStepZeroHeadRank`: the next final first rank is exactly
  `rankShift (allRanksFam) r`;
- `weakRunZeroMemFrom` / `weakRunZeroArityOneFrom`: tracking and arity one
  from an arbitrary raw start that already contains the run;
- `weakProfileLEk`: the singleton breakpoint profile is non-increasing in
  `profileLEk` order;
- `weakProfileFromLEk` / `weakProfileFromStabilizes`: the arbitrary-start
  ("fresh restart") profile is non-increasing and stabilizes in every `k`-cut
  via `Soundness.profile_stabilizes`;
- `weakGreenRankFrom`: the breakpoint tuple's current rank is green at every
  tracked accepting step;
- `weakEventuallyGreenRankFrom`: some fixed rank is green at every sufficiently
  late step of a tracked accepting run;
- `weakProfileFromEventuallyConstant` / `weakEventuallyMKFamLeFrom`: the
  breakpoint rank itself is eventually constant, and the global minimal event
  rank is eventually bounded by it.

The remaining composition input is the **entry obligation**: for an accepting
NBA run that eventually stays in `A`, exhibit a time `N` with
`u N ∈ (runFam … w N).comps 0.Qt` (or a store state released at `N + 1`).
`weakProfileFromStabilizes` then applies to the shifted run.  This is a
tracking/coverage statement about the store, not a rank-dynamics statement.


### Decision: add rank-disjointness to the plugin interface

**Status: implemented** in the `rank-disjoint-field` worktree.  `RawState`
carries global `rank_disjoint`, and the `Plugin` / `PluginFamily` interfaces
expose the decomposed rank-block obligations:

- step ranks stay inside each tuple's rank block (fresh left ranks allocated
  from the tuple offset, right ranks inherited from the tuple);
- relocation preserves the block and appends only the tuple's fresh
  `stepPool + i` rank;
- prune and merge choose ranks from the relocated tuple's rank set;
- final reranking via `rankShift` preserves disjointness;
- `allRanksFam` is duplicate-free, giving `rankShift_le_self_of_nodup` and
  `rankShift_inj_of_mem` for family runs.

Each concrete plugin (standard, breakpoint, deterministic, rejecting buffer)
discharges these obligations; the full build and linter gate are green.


### Rank-block interface: block containment is not enough

The first decomposed interface used interval containment (`RankBlock c lo hi`).
For cross-tuple disjointness this is insufficient: knowing two relocated ranks
both lie in `[0, poolSize)` does not identify them as old tuple ranks.

The interface must expose **rank-set membership**:

`rank ∈ Set.range (fun j => (c.rank j).val)` or `rank = freshRank`

for relocation, and analogously old-rank-set membership or fresh-step-block
membership for step.  Only then can `s.rank_disjoint` be used to compare two
old ranks, and fresh offsets to compare fresh ranks.

The next interface revision should replace the interval-only fields by these
membership fields (or add them alongside).  (Superseded: the membership form
is what `Plugin`/`PluginFamily` now expose.)


## Heuristic composition work package (thesis-faithful route)

**Decision (2026-11-24).**  Port the base engines to the plugin-family run;
do not invent a new construction or a new argument.  The proof plan below is
the work package for the per-tuple heuristic composition.  It replaces the
earlier exploratory notes that suggested closing the composition from the weak
two-tuple scaffold.

### Non-negotiables

1. **Thesis semantics first.**  Every assignment and every rule is checked
   against `optimizations.tex`.  No rule is changed merely because it makes
   tracking easier: in particular, no replacing the thesis `Snew` deferral by
   direct insertion into a tuple, and no “rank the store” trick to avoid the
   background semantics of the breakpoint heuristic.
2. **No invented invariants.**  No `hclosed`, no `hsub`, no `hr0`, no
   `htotal`, and no assumed pool bound in final statements.  The pool bound is
   derived from the stabilized profile, exactly as in the base proof.
3. **The weak two-tuple scaffold is not a deliverable.**  It remains a source
   of regression examples, not the construction used for the final language
   theorem.
4. **Heuristic rules only where the thesis permits them.**
   `extDeterministicFamily` is a *tracking scaffold*: the deterministic rule is
   sound for the composition only on deterministic SCCs.  The final family must
   dispatch per SCC (deterministic rule on deterministic SCCs, breakpoint rule
   on accepting SCCs, standard rule on the ranked rejecting buffer).  It must
   not claim that every active SCC is deterministic.
5. **Stable green rank is not acceptance.**  The rank-lineage and green-rank
   stabilization results proved so far are inputs to the event analysis, not a
   proof of `TailSoundFam`.  Red event *values* can be recycled after dense
   `rankShift` renumbering; a naive “each position dies once” argument is not
   accepted.
6. **Quality gate unchanged.**  0 errors, 0 warnings, 0 sorries, 0
   `native_decide`, and `lake exe runLinter LeanNbadet` clean.  Every phase
   lands as a small, independently checked commit.

### Exact target

For a weak NBA (every SCC uniformly accepting or rejecting), for a valid SCC
assignment `SCCPreserving nba σ`, and for every merge strategy `σs`:

```lean
ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w
  ↔ ωAcceptor.Accepts nba w
```

where `heuristicFamily` uses the thesis dispatch: deterministic rule on
deterministic SCCs, breakpoint rule on accepting SCCs, and the standard rule
on the ranked rejecting buffer.  Only states in completely rejecting SCCs may
be left in the buffer.  The final statements are given both directly and in
the `totalizeStart` form, so the component proof may use totality internally
without leaking `htotal` into the public theorem.

### Dependency order

Do not start all directions at once.  The order is:

1. global invariants and per-tuple profiles;
2. soundness analysis for the standard family (control case);
3. soundness analysis for deterministic active tuples;
4. soundness analysis for the breakpoint accepting tuples;
5. completeness analysis and the run-DAG/König transfer;
6. packaging, regression, and the final language theorems.

### Phase 0 — construction and statement audit

**Status: construction interface landed (commit pending).**
`Modular/HeuristicComposition.lean` defines `heuristicFamily` over `extSetup`
with the thesis dispatch; `heuristicFamily_ruleOf_buffer`,
`heuristicFamily_ruleOf_active_of_det`,
`heuristicFamily_ruleOf_active_of_not_det`, and
`heuristicFamily_ruleOf_cases` expose the rule choice.  No language claim is
made there yet.

Define the actual heuristic family and its `SCCPreserving`/coverage facts.
`HeuristicAssignment` records that every non-rejecting SCC is assigned to a
tuple with its permitted rule, and that rejecting SCCs are the only states
left in the buffer.  The family is built on `extSetup`, not on the weak
scaffold.  Record the precise target statements above before writing the
analysis, so no additional assumptions are introduced later.

### Phase 1 — global invariants

Reuse and finish the infrastructure already present:

- `RawState.rank_disjoint` and `allRanksFam_nodup`;
- `SignalsBounded` for the actual heuristic family (all signal ranks below
  `stepPool + σ.m`);
- `family_eventually_mem_prt`, full run tracking, and tuple containment;
- `TailSoundFam` / `TailCompleteFam`, `pluginDPAFam_complete`, and the
  soundness/completeness transfer interfaces;
- `heuristicExistsMKFamEvent` (bounded minimal-event existence for the
  concrete family) and `heuristicTailSoundFamOfEventGreen` (the terminal
  regime reduction) are proved.

The accepting run eventually stays in one assigned SCC.  Tracking is then
proved from that time on.  If the breakpoint deferral puts the run in the
background store, keep the dichotomy (`weakRunZeroEventuallyCompOrNonempty`)
and handle both alternatives; do not assume the run is in the tuple by fiat.

**Status: Phase 1 tracking is done.**  `heuristicTrackedStep`,
`heuristicRunTracked`, `heuristicRunCompsQtSubsetPrt`,
`heuristicRunMemCompOfMemPrtFrom`, and
`heuristicRunMemCompOrStoreOfMemPrt` are proved.  The accepting run is either
in its terminal tuple or in the background store at every late step; the store
alternative is handled in the Phase 3 breakpoint analysis, exactly as in the
weak-family dichotomy.

### Phase 2 — per-tuple profile engines

Follow the thesis Steps 1–4: first stabilize the accepting run's global rank
profile, then use it to obtain the pool bound and the event regime.

- **Standard tuples:** port the base `profileAtGlobalFrom` /
  `profileAtGlobalFrom_stabilizes_of_dense` development to `finalStepFam`.
  Use the `ofMacroState`/`base_run_eq_ofMacroState` bridge wherever the base
  plugin applies, and port statement-level lemmas where the bridge does not
  apply.
- **Breakpoint tuples:** the per-SCC singleton engine is proved:
  `heuristicBreakpointPruneSlice`, `heuristicBreakpointFinalHeadRank`,
  `heuristicBreakpointProfileFrom`, `heuristicBreakpointProfileEqSingleton`,
  `heuristicBreakpointProfileLEk`, `heuristicBreakpointProfileStabilizes`,
  plus `heuristicBreakpointRunArityLeOne` and the prune-survivor membership.
  The weak two-tuple versions remain regression/scaffold only.
- **Deterministic tuples:** do **not** port the standard `RankTuple` profile
  engine.  The thesis deterministic-SCC argument is the lineage/set-cardinality
  argument already present in `DeterministicSCC.lean`:
  `setImage_inter_ncard_le_of_deterministicOnIn`,
  `iterImageSeq_ncard_antitone`, `exists_run_of_iterImageSeq_nonempty`,
  `eq_of_deterministicOn_runs`.

  The per-rule rank chain proved here is still useful support:
  `detRelocCompFamEqStandardOfRule`, `detRelocPreSliceOfRule`,
  `detStepRankMonoOfRule`, `detRelocCompFamRankMonoOfRule`,
  `detRelocPreSliceEntryRankLeOfRule`, `detPruneRankLeOfRule`,
  `detMergedLeOfPrunedOfFamily`, `detPruneMergedRankLeOfRule`,
  `detFinalStepTrackedRankLeOfRule`, `detFinalStepRankMonoOfRule`,
  `detRunRankMonoOfRule`, `detRunRankNonincreaseOfRule`,
  `detRunRankEventuallyConstantOfRule`.

  The deterministic terminal analysis must extract an accepting run from the
  shrinking tracked set sequence (König) and use the green marks, exactly as
  `deterministicDPA_language_all_accept` does in the all-`univ` case.  No
  `mhpsiF`/profile seam is required for this rule.

  The red-event side has its counting core: `rankShift_lt_of_mem_not_mem`
  shows that a rank below `r` disappearing from the dense rank pool strictly
  decreases the count of present ranks below `r`.  This is the combinatorial
  input for “a red event below the stable tracked rank contradicts rank
  constancy”.

  The step-level assembly is partially done:

  - `RawState.currentRanks` and `currentRanks_nodup`: the flattened current
    component ranks are duplicate-free (component injectivity +
    `rank_disjoint`);
  - `currentRanks_lt_poolSize`: every current rank is below `poolSize`;
  - still needed: `currentRanks.length = totalArity` (sum of component
    arities) and the run invariant `poolSize = totalArity`, hence
    `currentRanks` is a permutation of `0 … poolSize-1` and
    `rankShift currentRanks r = r`;
  2. a red rank below the tracked component rank is present in the current
     component-rank pool and absent from the next merged pool, while every
     next merged rank below the tracked rank is an old component rank
     (deterministic step has no fresh ranks below the old pool);
  3. apply `rankShift_lt_of_mem_not_mem` to get
     `nextTrackedRank < currentTrackedRank`;
  4. `detRunRankEventuallyConstantOfRule` rules this out after stabilization,
     so no red event below the stable rank occurs eventually.

### Phase 2 progress (2026-11-26)

The standard-tuple profile engine is now complete for **all** claimers:

- ψ-map layer: `heuristicMhpsiFOr`, rank bounds, parent correspondence,
  slot/order monotonicity, subset, left/right child bridges.
- rank-`< k` seam: `heuristicStepProfileMonoMhpsiFOr`,
  `heuristicStepProfileMonoSucc`.
- rank-`≥ k` seam: `heuristicMhpsiF_rank_ge`, `heuristicMhpsiF_min_window`,
  `heuristicMhpsiF_profileLEk_ge_root/_parent`, the full slot-map fallback
  `heuristicMhpsiF_profileLEk_ge` (via family `heuristicGekRegimeGap` and
  `heuristicGekRegimeAllGe`), and the left-child ψ machinery
  (`heuristicMlpsiR/F`, ranks, order, window, the full
  `heuristicMlpsiF_profileLEk_ge`) with dispatcher
  `heuristicLeftChildProfileLEkGe`.
- run level: `heuristicHmono`, `heuristicProfileStabilizes`,
  `heuristicProfileStabilizesOfDense`, and the all-claimer
  `heuristicStepProfileMono`.

Never-red helpers already ported to the family:
`heuristicPrunedRedSubset`, `heuristicMergedFamRankMemPruned`,
`heuristicPrunedRedNotMemOfRelocMem`, `heuristicPrunedRedNotMemAllRanks`,
`heuristicFinalCompRankLePredOfRed`, `heuristicPoolSizeSuccGeOfDense`.
Still remaining for the soundness analysis: the family `allRanks` density
below `mKFam` (`allRanks_dense_below_of_no_events` port), the
standard-tuple `k_never_redσ` / `k_never_red_global` engine
(`mRun_step3_4`, the red-lowering core), the pack wrappers
(`mRun_k_never_red_global_pack_of_pool`, `mRun_hnred_of_pack`) against
`heuristicRun`/`pruneCompFam`, plus their use in `exists_mKFam_event`.
The rule-specific breakpoint/deterministic red-elimination is unchanged.

### Resolution: order-based soundness (route B, 2026-11-27)

Thesis reading (`determinization.tex` `lem:nba_to_dpa`, Steps 1–4, and the
`normalize` definition; `optimizations.tex` per-SCC heuristics): `normalize`
only **preserves the rank order** and closes gaps caused by removed sets and
merges. The emitted priority is `2k` (green) or `2k-1` (red), so the language
depends on the *order* of event ranks, not on their contiguity. The base
formalization's `hdense` was a convenience to identify the raw event rank with
its normalized value, not a semantic requirement. For heterogeneous rules the
base density lemma `mReloc_preSlice_rank_mem` is false (deterministic/breakpoint
tuples leave their fresh-rank block unused), so `rankShift k = k` is not
available.

**Decision: route B (order-based), not route A.** Route A would change the
global `stepPool`/offset allocation to force contiguity, i.e. a rank-allocation
hack with no thesis counterpart and broad interface churn. Route B keeps the
DPA semantics (raw `prioFamFaithful`) and proves the analysis in the normalized
rank space, exactly as the thesis does.

Key technical facts that make route B concrete:

- `TailSoundFam` and `prioFamFaithful` need **no density**: the final argument
  only uses `k ≤ mKFam` eventually, `k = mKFam` infinitely often, and `k`
  green at hits. No `rankShift k = k` appears there.
- `rankShift` is monotone, and `rankShift a < rankShift b → a < b`. The
  normalized `rank ≥ k` seam can therefore use `rankShift k` as its cut: the
  floor `rankShift k ≤ finalRank` follows from `mergedRank ≥ k` by
  monotonicity, and `finalRank < rankShift k → mergedRank < k` is just the
  contrapositive. No `hdense` needed for these steps.
- The normalized cut `rankShift k` is **eventually constant**: ranks below the
  minimal event rank are frozen after no rank below `k` is active (no green/red
  below `k`, no merge below `k`). This replaces the base's frozen-density
  hypothesis and gives the fixed cut parameter needed for profile
  stabilization.

### Work plan WP-S (standard tuple, order-based)

**S1 complete (commits `e9ef427`, `792b274`).** The false density dependence is
removed from the profile engine:

- `heuristicStepOldRankMem` / `heuristicCompRankMemReloc`: every current
  component rank survives into the step/relocated pre-slice for **all** rules
  (standard: right child; deterministic: inherited position; breakpoint:
  standard step or `removeWrong`).
- `heuristicAllRanksDenseBelowOfPool`: if `poolSize = totalArity`, `k ≤
  poolSize`, `k ≤ mKFam`, and no rank below `k` is an event, then every `v < k`
  is in `allRanksFam`. This replaces the false `mReloc_preSlice_rank_mem`
  coverage; only old ranks are needed.
- `heuristicStepProfileMonoOfMinEvent`: one-step profile monotonicity from
  `k ≤ mKFam`, with **no** `hdense` input. The `≥ k` seam is only entered when
  `k ≤ rank p < poolSize`, so S1's old-rank density applies on demand; if
  `k > poolSize`, every claimer is in the already-density-free `< k` seam.
- `heuristicProfileStabilizesOfMinEvent`: profile stabilization from
  `k ≤ mKFam`, with no `hdense` input.

This unblocks the standard-tuple soundness chain: the completed `≥ k` seam
(`heuristicMhpsiF_profileLEk_ge`, `heuristicMlpsiF_profileLEk_ge`,
`heuristicGekRegimeGap/AllGe`) is now used only where its density assumption is
derivable.

**S2 — Step 3/4 order-based (in progress).**

**S2.1/S2.2 complete (commits `9158128`, `8fdd9bc`).**

- `heuristicMlpsiF_rank_ge_of_pool`: the left ψ-group's final rank is `≥ k`
  from `k ≤ poolSize` alone (no `rank p ≥ k`), via the fresh-left-rank /
  green-floor dichotomy.
- `heuristicLeftVisitKcutLastGe`: an accepting (left) visit at cut `K` forces
  `K ≤ kcutLast K (next profile)`, given `K ≤ mKFam`, `K ≤ domRank`,
  `K ≤ poolSize`, and density below `K`.

**S2.3 complete (commit `70a502c`).**

- `heuristicStep34`: the family Step 3/4. Given a stabilized `k`-cut, the
  event/domain/density/pool data, and infinitely many accepting left visits,
  the cut-last rank is `≥ k` at all late times. This is the full order-based
  replacement for `mRun_step3_4`.
- Supporting: `heuristicProfileVisitsLeftChildInf` (relative accepting visits
  are left-child visits).

**S2.4 complete (commit `d5d1810`).**

- `mergeSpec_grp_succ`: adjacent singleton groups below the merge threshold.
- `heuristicMlpsiFSurvivorRankOfLt` / `heuristicMhpsiFSurvivorRankEq`: exact
  left/right survivor ranks below the event threshold.
- `heuristicMlpsiFParent`: if the right sibling survives and the left survivor
  is a fresh rank `< k`, then
  `parent (mlpsiF p) = some (mhpsiF p)` in the final component. This supplies
  the path-height increase missing from the direct Step-3 argument.

**Remaining S2 work: the path-length correspondence and the `hpool`/`hdense`
discharge of `heuristicStep34`. Preferred route: the thesis's direct Step-3
cut argument (no density).** At a left visit whose source cut-last is `m_i < k`:
- if the left child's right sibling is empty, the left child inherits the
  more important rank, which is `< k` and becomes green — an event `< k`,
  contradicting minimality;
- if the sibling is nonempty, the left child gets a fresh rank; if that rank is
  `< k` the `k`-cut is strictly lengthened, and if it is `≥ k` the cut-last is
  `≥ k`. Either way the stabilized cut cannot stay equal (and a rank `< k`
  cannot go green).

The nonempty case now has the parent fact. **Path-length correspondence
complete (commit `3b48f9d`):**

- `rankProfile_length_of_parentMap`: a parent-preserving map preserves rank
  profile length along the `< k` path.
- `heuristicMhpsiFOr_rankProfile_length`: `ψ` preserves the source profile
  length for `rank j < k`.
- `rankProfile_elems_lt_of_parentMap` and
  `heuristicMhpsiFOr_rankProfile_elems_lt`: every rank on the `ψ` path is
  `< k`.

Combined with `heuristicMlpsiFParent`, the successor profile is
`ψ(p)`-profile `++ [rank (mlpsiF p)]`, with the new rank `< k`, hence its
`k`-cut is the full profile of length `len(p) + 1`.

**Direct Step-3 assembly (commit `19dbb32`).**

- `kcut_length_contra`: a stable `k`-cut cannot be strictly shorter than a
  `profileLEk`-sandwiched profile whose full length is one more.
- `heuristicLeftVisitLengthContra`: in the nonempty-right / fresh-rank-`< k`
  branch, an accepting left visit contradicts stability and a short cut. The
  claimer-vs-tracked subtlety is resolved because the claimer path itself is
  entirely below `k`, and `profile_monotone` plus stability force the claimer
  cut to equal the tracked cut.

**Remaining branches for the direct left-visit contradiction.**

1. `rank p ≥ k`: the `≥ k` seam (on-demand density) gives
   `next ≤_k p ≤_k tracked`; stability then makes the cuts equal, but the
   claimer cut-last is `≥ k`, contradicting the assumed tracked cut-last
   `< k`. No length argument needed.
2. Empty right sibling: **impossible** (commit `0e00d28`). The survivor rank
   is `≤ rank p < k`, hence by the fresh-floor dichotomy it must equal the
   fresh rank, contradicting `≤ rank p < fresh`. No green-event branch is
   needed.

**Final-rank floor branch complete (commit `d5d1e40`):**
`kcutLast_ge_stable_contra` + `heuristicLeftVisitFinalRankGeContra` show that
if the successor's `mlpsiF` final rank is `≥ k`, stability and the short
tracked cut contradict.

**Step 3/4 under the pool bound is complete (commit `69750ea`).**

- `heuristicMlpsiFFinalRankGeOfFreshGe`: fresh rank `≥ k` (with `k ≤ poolSize`
  and density) forces the successor final rank `≥ k`.
- `heuristicClaimerProfileLe`: the claimer profile is `profileLEk k`-dominated
  by the tracked profile.
- `heuristicLeftVisitContraOfPool` / `heuristicStep34OfPool`: the full Step 3/4
  under `k ≤ poolSize`, with **no** raw `hdense` hypothesis; the left-visit
  contradiction covers all cases.

**Remaining: bootstrap `k ≤ poolSize` at the settling threshold.**

Once `k ≤ poolSize` holds at some late time, `heuristicStep34OfPool` gives
`k ≤ kcutLast k (profile)`. The cut-last is a component rank (or the profile's
first rank `≥ k`), hence `< poolSize`, so `k < poolSize` at the same time and
the bound is self-sustaining.

The only open case is the initial step when the minimal event rank `k` is a
*fresh* rank `> poolSize`. There the raw pool can have deterministic-tuple
gaps below `k`, so the base density bootstrap does not apply.

**Normalized frozen-cut bootstrap (last residual).** Define, for the run
state `s_n`, the cut of the *next* profile by
`K_n = rankShift (allRanksFam at s_n) k`. Then:

1. `K_n ≤ s_{n+1}.poolSize` by construction (`rankShift ≤ length`), and no raw
   rank `< K_n` is an event because `K_n ≤ k` and `k` is minimal. Hence
   `heuristicAllRanksDenseBelowOfPool` applies at `s_{n+1}` with cut `K_n`.
2. `K_n` is monotone and bounded by `k`: after the settling threshold no rank
   below `k` is red/merged, so the current ranks below `k` survive; only fresh
   left/Snew ranks below `k` can be added, finitely many. Hence `K_n` is
   eventually constant, say `K`.
3. At the constant cut `K`, `heuristicStep34OfPool` applies to the profile at
   each late state and gives `K ≤ kcutLast K (profile)`. The cut-last is a
   component rank `< poolSize`, so `K < poolSize`.
4. Red at the raw important rank `k` removes exactly one rank from the frozen
   zone and strictly decreases `K`, contradicting constancy. Therefore `k` is
   eventually not red; being active infinitely often, it is green infinitely
   often, yielding `TailSoundFam` at the raw `k`.

**Progress (commits `6d40d33`, `bd34518`, `58ef9a6`, `2e5989b`):**

- `heuristicCompRankMemAllRanks`: a current component rank below `k` is in the
  raw merged pool (no pool bound needed).
- `heuristicAllRanksMemFinalRank`: every merged rank is a `rankShift` value at
  a final-component position.
- `heuristicFrozenCountMono` (two-symbol form): `#(allRanks below k)` does not
  decrease across a step when the successor has no event below `k`.
- `heuristicFrozenCountStabilizes`: the frozen count is eventually constant,
  via `aux_anti_bounded_stabilizes`.

**One-step engine at a frozen cut complete (commit `de0b577`):**
`heuristicStepProfileMonoAtCut` derives the density input from `K ≤ k`,
`K ≤ poolSize`, `K ≤ mKFam`, `K ≤ domRank`, and no events below `K`, then
applies the Step-1 engine at cut `K`.

**Profile stabilization at the frozen cut complete (commit `756277e`):**
`heuristicProfileStabilizesAtFrozenCut` instantiates the generic stabilization
at the constant cut `K = K_M`, with base `M+1`; `heuristicFrozenCutLeSuccPool`
supplies `K_n ≤ s_{n+1}.poolSize`.

**Red-shrink engine port in progress (commits `921de7f`–`8f582c8`):**
ported the family pieces of the base `k_never_red` engine:
`heuristicDeathSurvivor`, `heuristicKNeverRedSurvivorGt`,
`heuristicKNeverRedRcRank`, `heuristicPruneAbsorbBetween`,
`heuristicKNeverRedPosSplit`, `heuristicKNeverRedGrpGt`,
`heuristicKNeverRedMergedMissing`.  These are the rank-floor and positional
parts of the base `mRun_k_never_redσ_lt_pool`; the remaining port is the
`dropσ`/`landing`/`res`/`tail` residual configuration.

**Red-shrink engine port (cont.):** additionally ported
`heuristicPrunedSlotMemFinalComp`, `heuristicKNeverRedDropSigma`,
`heuristicKNeverRedLanding`, `heuristicExistsMaxNonemptyLe`,
`heuristicKNeverRedRes3`, `heuristicKNeverRedCase2`,
`heuristicKNeverRedTailOrd`, `heuristicKNeverRedResJzGtB`,
`heuristicFinalCompRankGeOfMergedGe`, `heuristicMergedRankLtOfFinalRankLt`.

Residual configuration ported (commits `a5639f5`–`c8177bb`):
`heuristicKNeverRedResGrpRankLt`, `_ResGrpGtPos`, `_ResGroupMem`,
`heuristicPrunedSliceRankInj`, `heuristicKNeverRedResProvenanceEntry`,
`heuristicRelocRankEqOfSetEq`, `_ResSurvivorSet`,
`heuristicStepEntryShape`, `heuristicStepEntryRightOfLt`,
`heuristicRelocRankLtPoolIsRightChild`, `_ResProvenanceJz`,
`_ResSlotOrder`, `heuristicKNeverRedRes` (the full residual kill) and
`heuristicKNeverRedTail` (the tail assembly), plus
`heuristicFinalCompRankEqMergedOfLtK`.

**σ_lt_pool plumbing ported before this stretch (commits `2f2a4ce`, `a07f649`):**
`heuristicRelocRankKEntryEmpty`, `heuristicKNeverRedSigmaProfile`,
`heuristicKNeverRedSigmaEk`.

**Full k-never-red σ chain ported (commits `3c894c6`–`b7bd702`):**
`heuristicSuccInStepEntry`, `heuristicKNeverRedSigmaEstar`,
`heuristicKNeverRedSigmaResconfig`, `heuristicKNeverRedSigmaTailconfig`,
`heuristicKNeverRedSigmaLtPool`, and `heuristicKNeverRedSigma`.

**Global never-red pack ported (commits `2dcd31c`–`716d9b0`):**
`heuristicKNeverRedGlobal`, `heuristicKNeverRedGlobalPackOfPool`,
`heuristicHnredOfPack`.

**Run-size bounds complete (commits `f303af1`–`41803d5`):**
`mergedEntrySetNonempty`, `finalCompCFamSetsNonempty`,
`rawOffsetNatOf_eq_sum`, `totalArityLeCardOfSets`,
`heuristicRun_totalArity_le_card`, `heuristicStepPool_eq_two_totalArity`
(commit `0553606`).  Hence `poolSize = totalArity ≤ |Q|` along the run and the
global pack now **derives** `k < 2|Q|+1` internally; the `hkbound` hypothesis is
gone.

**SOUNDNESS COMPLETE (commits `d24bc82`–`ab8c4c8`):**
- `heuristicEventuallyPoolSizeGe`: frozen-cut bootstrap of `k ≤ poolSize`.
- `heuristicSoundAnalysisOfStandard`: standard-tuple `TailSoundFam`.
- `heuristicSoundAnalysisAll`: full SCC dispatch (det/breakpoint/standard,
  rejecting buffer eliminated).
- `heuristicDPAFam_accepts_of_nba`: NBA ⊆ heuristic DPA, unconditionally.
- `heuristicDPAFam_language_of_complete`: the language theorem reduced to the
  completeness analysis + transfer.

Remaining: the completeness direction only.  Concrete dependency chain (base →
family):

1. `Regime.lean`: `mRegime_of_TailComplete` — from `TailCompleteFam`, produce
   a late position of rank `r` in the run tuple at every step
   (`heuristicRegimeOfTailCompleteFam`).  Ported so far (commits `210a871`,
   `7cd99cc`, `ece8e35`):
   - `le_mKFam_of_prioFamFaithful_ge`,
   - `heuristicExistsSliceEntryOfGreen`,
   - `heuristicFinalCompExistsRankOfSlice`.
   Also ported (commits `d9b6717`, `92fa275`):
   - `heuristicRankShiftAllRanksEqOfNoEvents`,
   - `heuristicNotRedMemSliceOfRank`,
   - `heuristicExistsCompRankSuccOfStandard`.
   Also ported (commits `21f62d0`, `82398d9`, `3aa5a50`):
   - `heuristicDetRelocPreSlice`, `heuristicExistsCompRankSuccOfDet`,
   - `heuristicExistsCompRankSuccOfBreakpoint`.
   Also ported (commits `c4d74f0`, `d370238`):
   - `heuristicRegimeStep` / `heuristicRegime`.
   Completed (`9408a74`, `cb05608`):
   - `heuristicStandardRelocRankLtOfFresh`: in the standard relocated
     pre-slice, any fresh rank exceeds all earlier ranks.
   - `heuristicGreenRankLtPool`: standard green ranks are old (`< poolSize`),
     so the frozen `rankShift` identity applies.
   - Dec-generic ports of the prune source lemmas:
     `existsSourceOfFilterGetElemDec`, `sliceSourceCountDec`,
     `sliceRankSourceSpanDec`.
   - `heuristicRegimeOfTailCompleteFam` (standard tuple): priority floor →
     eventually `r ≤ mKFam`; green hit → slice/final rank; iterate
     `heuristicExistsCompRankSuccOfStandard`; package the regime.
   Remaining for the general regime: the deterministic/breakpoint tuples need
   the normalized-cut treatment (their green ranks can be fresh).
   Note: deterministic and breakpoint tuples may need dedicated completeness
   transfers.  Refined analysis of the rank-space issue:
   - Standard rule: a green rank is a slice rank; fresh empty ranks are always
     red, so green ranks are old (`r < poolSize`) and `rankShift r = r`.  The
     old-rank route is valid for standard.
   - Breakpoint rule: a green rank can be a fresh surviving slice rank
     (`r ≥ poolSize`).  It is in the raw pool `L_n`, and the next state's comp
     rank is `K = rankShift L_n r < r`.  The completeness transfer must track
     this normalized image `K` (not the raw priority rank `r`); the priority
     condition at the green hit still refers to `r`.
   - Deterministic rule: no fresh step ranks, so all ranks are old; the old-rank
     route applies directly.
2. `GoodSet.lean`: family `mGoodSet`/`mGoodpieces`/`mReachFromStart_of_Qs`
   using the rule-specific `signals` and `prioFamFaithful`.
   Started (`764ee7a`, `07a8321`, `5f134cf`):
   - `heuristicDagPieceXN`/`heuristicDagEdgeXN`/`heuristicDagMarkedXN`,
     `heuristicBadFromSameN` (+ tail), `heuristicRankIdx`,
     `heuristicGoodLeftCand`/`heuristicGoodLeft` (+ spec/lt/bad/mem_bounds),
     `heuristicGoodSet` (+ congr/nonempty), `heuristicPredSplit`,
     `heuristicMemFinalCompOfMemMergedEntry`.
   - Coverage: `mcomponentStepEntryShape`,
     `mcomponentStepEntryMemReducedSucc`, `deterministicStepEntryShape`,
     `heuristicStepEntryMemReducedSucc`, `heuristicStepSetsMemReducedSucc`,
     `heuristicRelocEntryMemReducedSuccOrStore`,
     `heuristicFinalSetMemReducedSuccOrStore` (cross-tuple + background-store
     entrant cases).
   - Also ported (`b63ddb6`, `d866c4f`): `heuristicSlot`,
     `heuristicSlot_spec`, `heuristicRankSet`,
     `heuristicExistsSliceEntryOfNred`, `heuristicRankIdxEqGrpKSlot`
     (successor rank-`k` index = merge group of the rank-`k` slot).
   - Snew / group-order chain (`6db07cc`):
     `heuristicRankIdxLtGrpMaxOfSlotLt`,
     `heuristicKSlotLtLastOfSnewHne`,
     `heuristicFinalCompSetsMergedEntry`,
     `heuristicSnewMemImpliesGrpMax`,
     `heuristicRankIdxLtGrpMaxOfSnewHne`,
     `heuristicGoodSetNotSnew` (standard rule).
   Completed (commits `198da09`–`fa04ff9`):
   - `heuristicPruneNotGreenOfRightChildNonempty`,
     `heuristicExistsNaccSpecN`, `heuristicKLineageStepOfRightChild`,
     `heuristicNotBadFromSameNOfRankEqK`.
   - `heuristicKSlotSourceLe`, `heuristicCountLeKSlotOfNonemptyLt`,
     `heuristicKSlotLtCountOfRight`.
   - `heuristicRelocLeftChildSubsetAccept`, `heuristicChildSlotOfStandard`,
     `heuristicRelocRightChildRankK`, `heuristicFinalCompSetsEqGrp`.
   - `heuristicLeftNoEntry`, `heuristicRightCore`, `heuristicGoodPred`.
   - `heuristicGoodLeftSomeOfMemCand`,
     `heuristicMemReducedSuccSameOfMemFinalComp`,
     `heuristicUnmarkedRun`, `heuristicGoodReach`,
     `heuristicMReach`/`heuristicUReach`/`heuristicBadRel`,
     `heuristicUnmarkedLengthBound`, `heuristicGoodLeft_none_iff`,
     `heuristicGoodpieces`.
   - `heuristicReachFromStartOfQs`, `heuristicRunCompsSetsNonempty`, and the
     König assembly `heuristicTailCompleteTransferFam` (**standard rule**:
     `TailCompleteFam → NBA accepting run`).
   Analysis direction completed (commits `1b8a78e`, `7c26b8c`, `3233449`):
   - `heuristicPrioFamLeOfMemEvents`, `heuristicSignalRedEq`,
     `heuristicSignalGreenMemSlice`, `heuristicSliceRankRelocRank`,
     `heuristicPruneRedRankOf`/`heuristicPruneGreenRankOf`,
     `heuristicPruneNotMemGreenOfMemRed`/`heuristicPruneNotGreenOfRedOfNe`,
     `heuristicRedFinOfNoSmaller`.
   - `heuristicRunTrackedNonempty`; `TailCompleteFam`'s first field now uses
     the global tracked set (`Tracked.Nonempty`), matching the thesis/base and
     provable from `hne`+`htotal`.
   - `heuristicExistsFrequentlyOfFinset`,
     `heuristicTailCompleteOfGreenPos`,
     `heuristicTailCompleteOfGreenZeroOfSettled`,
     `heuristicTailCompleteOfAccepts` (DPA accepts ⇒ `TailCompleteFam`,
     modulo the rank-0 red-finiteness obligation `hzero_red`).
   Also ported (`15439e5`):
   - `heuristicStandardZeroNotRedOfSettled` (rank-0 non-red under the family
     settled-tuple hypothesis for the standard rule),
   - `heuristicSettledAt`,
   - `heuristicZeroRedOfEventuallySettledStandard`.
   Conditional end-to-end theorem (`04d4531`):
   `heuristicDPAFam_language_of_ruleTransfers` — the family language
   equivalence follows from the sound analysis (discharged), the completeness
   analysis (discharged via `heuristicTailCompleteOfAccepts`, with `hzero_red`
   exposed), the standard transfer (discharged), and the deterministic /
   breakpoint transfers (exposed as hypotheses).
   Rank-`0` red elimination now covers all rules (`79164fe`):
   - `heuristicDetZeroNotRedOfSettled`,
     `heuristicBreakpointZeroNotRedOfSettled` (both via the first-two-entry
     decomposition of the relocated pre-slice and
     `prune_zero_not_red_of_two_head`), and
   - `heuristicZeroRedOfEventuallySettled` (rule dispatch via
     `heuristicSignalRedEq`).
   Completed (`ddd6911`):
   - `heuristicTailCompleteOfAcceptsOfSettled` — DPA acceptance +
     eventual settledness ⇒ `TailCompleteFam`,
   - `heuristicDPAFam_language_of_settled` — the family language equivalence
     with only the deterministic/breakpoint transfers exposed.
   Remaining for the full language theorem:
   1. Deterministic/breakpoint `TailCompleteFam → NBA` transfer (standard is
      done).  Refined route (lineage/König):
      - The rank-`k` final-set lineage stays inside tuple `i` when `k` is an
        old (frozen) rank: the mapped rank-`k` entry is the right child of the
        rank-`k` position, and `Snew` has a fresh rank.  Hence every state of
        the rank-`k` set at `n+1` has a predecessor in the rank-`k` set at
        `n`, and the sets are nonempty at all sufficiently late times (green
        i.o. + backward closure).
      - breakpoint (`prt i ⊆ accept`): any infinite backward branch of the
        rank-`k` set tree is an accepting run (all lineage states accepting).
      - deterministic: restrict the tree to states whose unique forward run
        reaches an accepting state at a future green time; an infinite branch
        then visits accepting states i.o. (determinism identifies the branch
        with the unique run).
      - Fresh green ranks: when `k` is fresh (breakpoint left-child/Snew), the
        next state keeps only `K = rankShift allRanks k < k` for that set;
        the transfer must be stated on the normalized cut `K` (the raw `k`
        only drives the priority).  This is the remaining rank-space gap;
        the old-rank case above is ready to be formalized first.
      - Required building blocks: rank-`k` lineage predecessor
        (`heuristicRankKPredOfFinalSet`), eventual nonemptiness of the
        rank-`k` set (`heuristicRankKSetEventuallyNonempty`), König
        extraction on the lineage tree, and the all-accepting/deterministic
        branch-acceptance lemmas.
      Breakpoint groundwork ported (`d34c799`–`56f6ee8`):
      `heuristicBreakpointRelocSetLeft`/`Right`, `heuristicBreakpointRelocLen`,
      `heuristicBreakpointChildSlot`,
      `heuristicBreakpointRelocLeftChildSubsetAccept`,
      `heuristicBreakpointSnewMemImpliesGrpMax`,
      `heuristicBreakpointKSlotLtLastOfSnewHne`,
      `heuristicBreakpointGoodSetNotSnew`.
      Note: the standard `LeftNoEntry`/`RightCore` proofs are tied to the
      standard green semantics (`prune.green`); the breakpoint green signal is
      "nonempty set" (all `prt i` accepting), so its no-entry/good-interval
      argument was re-derived:
      - `heuristicBreakpointNoBadPath`: all intra-tuple edges are marked;
      - `heuristicBreakpointGoodLeftEqNone` and
        `heuristicBreakpointGoodSetMem`: the good set is the union of tuple
        sets up to `rankIdx`;
      - `heuristicBreakpointMemReducedSuccSameOfMemFinalComp` (+ nonempty-`Qt`
        variant) and `heuristicBreakpointGoodSetNotLast`: predecessors avoid
        the last (`Snew ∪ store`) entry;
      - `heuristicBreakpointRightCore`,
        `heuristicBreakpointRelocRightChildRankK`,
        `heuristicBreakpointGoodPred`.
      **Breakpoint transfer COMPLETE** (`8f16994`, `297e46a`), including the
      fresh-rank case; the normalized-cut gap is closed.  The full chain is in
      `Modular/HeuristicBreakpointTransfer.lean`:
      - `heuristicBreakpointEventOfCompRank`: every old component rank of a
        breakpoint tuple is an event (right-child rank in the relocated
        pre-slice; not red ⇒ surviving nonempty accepting set).
      - `heuristicBreakpointOldRankOfGreen`: a green rank below the pool size
        is an old component rank (`pruneCompFam_rank_origin`).
      - `heuristicBreakpointNextRankLeOfEmpty`: an empty tuple with green `r`
        has a next component rank `K ≤ r`.
      - `heuristicBreakpointRegimeFromExists`: one old-rank witness plus the
        tail thresholds gives the full regime.
      - `heuristicBreakpointTailCompleteTransferFam`: the unconditional
        transfer.  At a minimal green witness (`mK = r` from
        `heuristicPrioLtOfMKLt`/`heuristicMKLeOfTupleEvent`), either the old
        rank `r` is present (arity > 0), or the tuple is empty and the next
        rank `K ≤ r` must equal `r`: `K < r` would be an event below `r`,
        giving a smaller priority and contradicting the tail minimality.
      - `heuristicDPAFam_language_of_settled_of_det`: the language theorem
        with `hbrk` discharged; only `hdet` remains.

      **Old-rank breakpoint transfer DONE** (module
      `Modular/HeuristicBreakpointTransfer.lean`, split out of
      `HeuristicComposition.lean` in `4c66e6d`):
      - `heuristicBreakpointDagMarkedXN`: every same-tuple edge of an
        all-accepting breakpoint tuple is marked (target states lie in
        `prt i ⊆ accept`), hence `heuristicBreakpointNotUnmarkedRun`.
      - `heuristicBreakpointTrackedRunOfEventuallyNonempty` and
        `heuristicBreakpointAcceptsOfEventuallyNonempty`: König extraction of
        an accepting run from eventual nonemptiness of the track set
        (successor images are nonempty by `htotal`).
      - `heuristicBreakpointExistsSliceEntryOfGreen`,
        `heuristicBreakpointExistsCompRankSucc` (rank persistence: present +
        not red + `k ≤ mK` + frozen ⇒ present at `t+1`, via the relocated
        right-child rank and `heuristicFinalCompExistsRankOfSlice`),
        `heuristicBreakpointAcceptsOfRegime` (regime ⇒ accepting run).
      - `heuristicBreakpointRegimeOfTailCompleteFamOld`: `TailCompleteFam`
        plus **old green ranks arbitrarily late** yields the regime, so the
        transfer is complete for the old-rank case.  Only the fresh-rank case
        (green rank a fresh slice/S_new rank) remains open; that is exactly
        the normalized-cut gap above.

      Build hygiene: `HeuristicComposition.lean` (≈19k lines, ≈500 s) was
      split at declaration boundaries into a chain of five modules with
      identical declaration order (`3b3f17f`):
      - `HeuristicComposition/Soundness.lean` (family, soundness, tracking;
        26 s)
      - `HeuristicComposition/ProfileMono.lean` (profile/ψ-map monotonicity;
        41 s)
      - `HeuristicComposition/RankStabilization.lean` (frozen-rank analysis;
        38 s)
      - `HeuristicComposition/Engine.lean` (step engines, `heuristicRegime`;
        38 s)
      - `HeuristicComposition.lean` (good sets, regimes, transfers, language
        theorems; 44 s), re-exporting the chain, then
        `HeuristicBreakpointTransfer.lean` (16–38 s).
      Any edit now rebuilds only its own module and the downstream chain, so
      iterations cost tens of seconds instead of ~9 minutes.  New breakpoint
      work belongs in `HeuristicBreakpointTransfer.lean`; the split script
      cuts only at top-level declaration boundaries (doc comments travel with
      their declaration), so no dependency analysis is needed.  Note the family priority
      helper `eventually_two_mul_le_of_forall_lt_not_frequently` lives in
      namespace `MacroState` (Modular/Correctness.lean) and must be qualified
      there or used via `open MacroState`; also `obtain … := h` consumes the
      local name `h` in this toolchain, so keep a `have h' := h` copy when the
      hypothesis is needed again.
   2. Deterministic/breakpoint `TailCompleteFam → NBA` transfer.  **COMPLETE.**
      Standard and accepting-breakpoint transfers were already complete.  The
      deterministic transfer in `Modular/HeuristicDetTransfer.lean` follows the
      dedicated deterministic-SCC proof in `optimizations.tex`: green means that
      a tracked set contains an accepting state, so the standard-rule
      `NotBad`/`GoodPred` argument does not apply.  Instead:
      - `existsAcceptingRunOfIterImageSeq` implements the thesis's fixed-family
        tracked-set/König argument: split iterated tracked sets by their finite
        initial states, apply finite-set pigeonhole, and use `DeterministicOnIn`
        to identify green witnesses with the extracted run;
      - `heuristicCompRankSet`, `heuristicDetCompRankSetPred`, and
        `heuristicDetCompRankSetSubsetIterImageSeq` give predecessor closure and
        iterated-image membership of the rank carrier;
      - `heuristicDetFrequentlyAcceptCompRankSet` places green witnesses in that
        carrier, and `heuristicDetAcceptsOfRegime` prepends a reachable prefix to
        obtain an accepting NBA run.
      Fresh green ranks are covered by `heuristicDetRegimeOfTailCompleteFam`:
      `heuristicFinalCompExistsRankShiftOfSlice` produces the normalized
      successor rank `rankShift allRanks r`.  If it were below `r`,
      `heuristicFrozenCountLtOfNormalizedRank` would strictly increase the frozen
      rank count, contradicting `heuristicFrozenCountStabilizes`.  Hence a late
      green successor carries rank `r`, with no old-rank side condition.
      `heuristicDetTailCompleteTransferFam` is therefore unconditional.
   3. **Final language theorem COMPLETE.**  Rank-zero red finiteness no longer
      needs a settledness assumption: `heuristicSignalNotGreenOfRed` proves
      same/cross-tuple red-green exclusion for every rule's signal, so red zero
      forces odd priority `1`; `heuristicZeroRedFinOfNoSmaller` then applies the
      minimal-priority condition.  `heuristicTailCompleteOfAcceptsUnconditional`
      discharges the completeness analysis, and `heuristicDPAFam_language`
      proves the language equivalence from only `nba.start.Nonempty` and
      totality; `heuristicDPAFam_language_total_any` gives the canonical
      empty-start-safe `totalizeStart` form.  Full build and quality gate:
      0 errors, 0 warnings, 0 sorries, `runLinter` clean.
3. `RunDag.lean` + `TailTransfer.lean`: König extraction of an accepting NBA
   run (`heuristicTailCompleteTransferFam`).
4. Analysis direction: `tailComplete_of_accepts_of_settled` analogue from
   `heuristicDPAFam_accepts` + zero-red settlement.

Then instantiate `heuristicDPAFam_language_of_complete`.
2. Red-shrink: a red at the raw important rank `k` removes the *boundary* of
   the `K`-cut (the image of `k`), not a rank below `K`; track the cut length
   (`kcut` boundary), not just the count. Contradicts the stability of the
   `K`-cut. Then the raw `k` is eventually green and `TailSoundFam` follows.

After these, package the contradiction as a `NoDense` left-visit bound, drop
`hdense`/`hpool` from `heuristicStep34`, and proceed to the never-red pack.
This is exactly the thesis's Step 3 and needs no `rankShift`/density. The
formal target is a `NoDense` variant of `heuristicLeftVisitKcutLastGe` using
`heuristicProfileFrom_succ_eq` and the exact left-slot rank lemmas
(`heuristicStepPreSliceLeftRank`, `heuristicRelocEntryLeft`,
`heuristicMlpsiF_rank_le'`), plus generic `kcutLast` combinatorics. If this
case split proves awkward, fall back to the frozen normalized cut below.

0. **Direct Step-1 cut argument (preferred over the ψ-rank seam).** The thesis's
   `lem:nba_to_dpa` Step 1 does not use rank density: it argues directly about
   the `k_i`-cut of the tracked state's profile, splitting on whether the
   profile's last cut rank `m_i` is `< k_i` or `≥ k_i`. If `m_i < k_i` the cut
   is the full profile and is unchanged; otherwise prune/normalize can only
   shrink it. This is order-based and independent of fresh-rank gaps. The
   family should port this direct argument using `profile_monotone`,
   the `rank < k` seam already proved, and the `≥ k` seam only where the
   claimer's rank actually crosses the cut. This may remove the need for the
   frozen-cut sequence below; keep the cut lemmas as fallbacks.

0b. **Precise obstruction for the direct left-visit case split.** The case
   "left child's fresh rank `< k`" must show the successor's `k`-cut is
   *strictly longer* than the source cut. The successor's profile lives in the
   `finalCompCFam` rank tree (post-`rankShift`), the source profile in
   `s.comps i` (previous normalization), so this is not literally
   `source ++ [r]`; one needs an order-isomorphism between the source path and
   the successor path. The existing ψ-map gives order/parent/rank-≤
   correspondence and `profileLEk`, but not the strict length increase at the
   cut. Required: a lemma relating the number of ancestors below `k` in
   `rankProfileOf finalComp q` to that in `rankProfile c p`, using the
   left-child group position and the fresh/inherited rank. Without it the
   direct Step-3 argument is not yet formalizable.

1. **Frozen normalized cut (fallback).** The raw pool bound `k ≤ poolSize`
   is not automatic with heterogeneous fresh-rank gaps (an event rank can be a
   fresh rank `poolSize + offset + j` or `stepPool + i`). If it cannot be
   derived directly, use the normalized cut `K = rankShift (incoming allRanks)
   k`; prove `K` is eventually constant via the frozen zone, then feed
   `heuristicStep34` with `K` and map back to the raw priority. Define the state-profile cut
   `K_n = rankShift (allRanksFam at the incoming transition) k` (the
   normalized value of the minimal event rank in the state's rank space).
   Prove the set of ranks below the minimal event is frozen: no green/red
   below `k` and no merge below `k`, so `K_n` is nondecreasing and bounded by
   `k`; hence it is eventually constant. At that point `K_n ≤ poolSize(n)` and
   no event occurs below `K_n`, so S1's density lemma supplies the `hdense`
   used by the step engine at cut `K`.
2. **Step 4 red shrink.** A red event at the minimal rank `k` removes exactly
   one rank from the frozen zone above the old cut and strictly decreases the
   normalized cut, contradicting its constancy. Reuse
   `heuristicPrunedRedNotMemAllRanks`, `heuristicPrunedRedNotMemOfRelocMem`,
   `heuristicFinalCompRankLePredOfRed`, and
   `currentRanks_dense`/`no_red_below_of_dense`.
3. **Residual engine.** Port `mRun_step3_4`, `mRun_k_never_redσ_lt_pool`,
   `..._estar`, `..._res`, `..._tail`, `..._case2`, `..._grp_gt` with the
   eventually-constant cut `K`; the pack wrappers
   (`mRun_k_never_red_global_pack`, `mRun_hnred_of_pack`) then follow as in the
   base.

**S3 — assembly.** Instantiate `TailSoundFam` with the minimal event rank from
`heuristicExistsMKFamEvent`, using S2 for the eventual-green condition; apply
`pluginDPAFam_accepts_of_tailSoundFam`. Breakpoint/deterministic green
elimination uses the existing per-rule analyses.

**Completeness (separate).** Port `RunDag`/`TailTransfer` for
`TailCompleteFam`, then `heuristicDPAFam_language_of_analyses`.

No `RawState`/`stepPool` definitions are changed; the DPA semantics (raw
`prioFamFaithful`) is untouched.

### Phase 3 — soundness analysis

The per-tuple `k_never_red` argument must have the same logical shape as the
base `mRun_hnred_of_pack`: `mK = k` implies `k ∉ mRed` at sufficiently late
steps, hence `k ∈ greenFam`, hence `TailSoundFam` and acceptance.

1. Obtain the minimal event rank from `exists_mKFam_event`, including its
   eventual lower bound and infinitely-often hits.
2. Derive the pool bound from the stabilized profile (thesis Step 3), and the
   event-activity condition at hits.
3. Prove the red-elimination per rule:
   - standard tuple: port `ProfileMonoKNeverRed` (`σ_lt_pool`, `k_never_redσ`,
     `k_never_red`, `hnred`);
   - breakpoint tuple: use `prunePairSlice` and
     `weakStepZeroPruneSlice` to identify the consolidated survivor, and the
     stable breakpoint rank to eliminate smaller red events;
   - deterministic tuple: use no-split rank inheritance and leftmost claiming,
     then `detPruneRankLe` / `detMergedLeOfPruned` to eliminate red events
     below the stable rank.
4. Combine into `TailSoundFam i N` and apply
   `pluginDPAFam_accepts_of_tailSoundFam`.

The standard-family case is the control case: its final theorem should match
the already-proven base language theorem and serves as the template for the
other two rules.

### Phase 4 — completeness analysis and transfer

Follow the base `TailComplete`/`TailTransfer` structure, not a new proof:

1. From DPA acceptance, obtain the i.o.-smallest even priority and use the
   encoding (green `2(r+1)`, red `2(r+1)-1`) to prove red-`r` finiteness for
   every rank `r`, including `r = 0`.
2. Show that the important rank's carrier eventually stays in one tuple, and
   produce `TailCompleteFam i j r`.
3. Port `RunDag`/`TailTransfer`: marked green edges at rank `r`, good-left
   candidates, unmarked-edge non-acceptance, checkpoint König extraction.
   The transfer must produce an accepting NBA run, not merely a nonempty
   tracked set.

### Phase 5 — integration and packaging

- Assemble `TailCompleteFam` transfer, `TailSoundFam`, and
  `pluginDPAFam_complete` into `heuristicFamily_language`.
- Add totalized variants (`totalizeStart`, `totalizeStart_total`), keeping
  `htotal` out of the public statements.
- Run exhaustive small-automaton regression probes for each rule and each
  SCC pattern (accepting, deterministic, rejecting, and the transitions
  between them).
- Update `DEVIATIONS.md` only if an unavoidable semantic deviation is found;
  no silent deviations.

### Current status (2026-11-25)

The per-rule soundness event-green layer is now complete for the heuristic
family:

- deterministic tuples: `detEventGreenFromOfTracked` via the stable tracked
  rank, the raw-rank density forced by stability (`detStableAllRanks`,
  `mem_lt_of_rankShift_self`) and global red elimination
  (`heuristicRedFam_not_mem_allRanks`);
- breakpoint tuples: `heuristicBreakpointEventGreenOfTracked` via the
  stabilized singleton rank (`heuristicBreakpointRankFrom`), the arity-one
  survivor lemma (`heuristicBreakpointPruneSlice`) and the same global red
  elimination;
- `detTailSoundFamOfTracked` and `heuristicBreakpointTailSoundFamOfTracked`
  assemble these into `TailSoundFam`.

Supporting rank pool / provenance infrastructure:

- `heuristicRedFam`, `heuristicRedFam_not_mem_allRanks`,
  `relocCompFam_rank_origin`, `pruneCompFam_rank_origin`;
- `currentRanks`, `currentRanks_nodup`, `currentRanks_lt_poolSize`,
  `currentRanks_length_eq_totalArity`, `currentRanks_dense`,
  `currentRanks_rankShift_self`;
- run invariants `runFam_poolSize_eq_totalArity`,
  `runFam_poolSize_le_stepPool`;
- from-`N` rank chains `detRunRankEventuallyConstantFromOfRule`,
  `heuristicBreakpointRankFrom`;
- `mKFam_mem_events_of_le` (sentinel case of the dominating rank);
- settling/tracking transfer for deterministic/standard tuples:
  `heuristicRelocQtOfMemStoreOfPrt` (a store successor in `prt i` enters the
  relocated tuple) and `heuristicRunTrackedFromOfMemPrt` (a run settling in
  `prt i` from `N` is tracked from `N+1`), hence
  `heuristicDetTailSoundFamOfSettles`.

Breakpoint soundness is now complete for responsibility sets contained in the
accepting states (`prt j ⊆ nba.accept`):

- `heuristicBreakpointTailSoundFamOfSettlesAcc`: dichotomy between a breakpoint
  releasing the settling run into the tuple
  (`heuristicBreakpointTrackedFromBreakpoint`) and a never-breaking tuple whose
  nonempty track sets yield a tracked accepting run by König extraction
  (`heuristicBreakpointTrackedRunOfNoBreakpoints`).

Consequently the heuristic DPA's language theorem now holds for **all-accepting
NBAs without any determinism assumption**:

- `heuristicDPAFam_language_all_accept`:
  `DPA accepts w ↔ NBA accepts w` when `nba.accept = Set.univ`.

NBA-to-DPA inclusion was further extended to NBAs **without mixed SCCs**
(every non-rejecting SCC entirely accepting):

- `extSetup_active_prt_subset_accept_of_noMixed`;
- `heuristicDPAFam_accepts_of_nba_noMixed`.

Remaining for the general language theorem: DPA-to-NBA for general NBAs
(`RunDag`/`TailTransfer` for `TailCompleteFam`) and NBA-to-DPA for mixed SCCs,
the latter now reducing to the standard-rule engine (mixed SCCs use the
standard rule per the thesis).

The final assembly is now isolated in

- `heuristicDPAFam_language_of_analyses`: `pluginDPAFam_complete` specialized to
  `heuristicFamily`, with only `hSoundAnalysis`, `hCompleteAnalysis` and
  `hCompleteTransfer` as inputs; the sound transfer is discharged by
  `pluginDPAFam_accepts_of_tailSoundFam`.

Thus the exact remaining work is to discharge `hSoundAnalysis` for mixed SCCs
and to port the `RunDag`/`TailTransfer` completeness analysis for
`hCompleteAnalysis`/`hCompleteTransfer`.

End-to-end results now proved for two concrete classes:

- all-accepting, all-deterministic class: full language theorem
  `heuristicDPAFam_language_all_accept_allDet` (both directions);
- all-deterministic active class: NBA-to-DPA inclusion
  (`heuristicDPAFam_accepts_of_nba_allDet`).

The DPA-to-NBA direction uses the new reachability infrastructure:

- `heuristicExistsPredOfMemStepStore`, `heuristicExistsPredOfMemStepComp`,
  `heuristicExistsPredOfMemWall`, `heuristicExistsPredOfMemReloc`,
  `heuristicExistsPredOfMemFinalStep`;
- `heuristicTrackedRunReach`: every tracked heuristic-family state is reachable;
- `heuristicGreenFam_reach`: a nonempty green event yields a reachable state;
- `heuristicDPAFam_sound_of_all_accept`: on all-accepting NBAs, DPA acceptance
  yields an infinite NBA run (hence acceptance), via infinitely many green
  events and `BreakpointSound.exists_infinite_run_of_frequently_reach`.

End-to-end inclusion is now proved for the all-deterministic active class:

- `heuristicSoundAnalysisDetOfAllDet`: an accepting NBA run settling in its
  (deterministic) active SCC yields `TailSoundFam`;
- `heuristicDPAFam_accepts_of_nba_allDet`: the heuristic DPA accepts every
  word accepted by an NBA whose active SCCs are all deterministic.

Thesis-faithful SCC dispatch (corrected after consulting `optimizations.tex`
§“Using Properties of SCCs in the NBA”):

- rejecting SCCs: buffer / standard rule;
- deterministic SCCs: deterministic rule;
- accepting SCCs with no rejecting runs (every state accepting):
  accepting breakpoint rule;
- mixed SCCs: standard rule.

The accepting-SCC heuristic is explicitly restricted in the thesis to SCCs
where each state can be assumed accepting, so the breakpoint arity-one analysis
is applied exactly where `prt j ⊆ nba.accept` holds.  `heuristicFamily` now
implements this dispatch (`heuristicFamily_ruleOf_cases` carries the
`prt j ⊆ nba.accept` side condition in its breakpoint case).

Remaining soundness work:

0b. Profile-step seam progress: the ψ-map layer and the rank-`< k` seam are
   complete (`heuristicStepProfileMonoMhpsiFOr`,
   `heuristicStepProfileMonoSucc`).  Remaining for `step_profile_mono_succ`:
   the `rank ≥ k` seam, which needs family versions of
   `leftChild_profileLEk_ge` and `mhpsiF_profileLEk_ge` (both consume the dense
   `allRanks` hypothesis) plus the accepting/non-accepting successor split.
   After that: `hmono_global` → `profileAtGlobal_stabilizes_of_dense` →
   `mRun_hnred_of_pack`.

0. ψ-map residue (in progress): `heuristicMhpsiF_rank_le` has complete
   mathematical content (`heuristicMhpsiR_mergedEntry_rank` plus
   `rankShift ≤ id`), but its direct proof is blocked only by dependent
   `Fin`/`List.get` proof transport: `mergedFam` is rewritten by
   `mergedPosFam`, and the `Fin (mergedFam.length)` index carried by
   `heuristicMhpsiF` is not syntactically the `Fin` index used by
   `heuristicMergedFam_rank_eq_mergedEntry`.  Use `List.get?`/`getElem`
   transport or a cast-normalized merged-entry lemma to close it.
1. Standard-rule engine for mixed SCCs and the rejecting buffer: port the base
   `mRun_hnred_of_pack`/`ProfileMonoKNeverRed` event-green analysis to
   `runFam` (the breakpoint store case is solved by the release-or-König
   dichotomy).  Concrete port targets, in dependency order:
   - family `profileAtGlobal` (replace `mState`/`mRun` by `runFam` and
     `allRanks` by `allRanksFam`);
   - family `allRanks_dense_below_of_mK`;
   - family `profileAtGlobal_stabilizes_of_dense`;
   - family `mRun_hnred_of_never_red` / `mRun_k_never_red_global_pack`;
   - assemble the standard tuple's `TailSoundFam`.
2. Completeness transport (`RunDag`/`TailTransfer` for `TailCompleteFam`),
   then the final assembly through `heuristicDPAFam_language_of_analyses`.

### Immediate next actions

1. Audit the breakpoint store-release path against the thesis
   (`optimizations.tex` §“Accepting SCCs”, opt:447–547): prove the eventual
   tracking-or-infinitely-many-breakpoints dichotomy.
2. Keep the deterministic/standard settling route as the control; do not
   assume the accepting run itself is tracked by the breakpoint tuple.
3. Port the standard-family `mRun_hnred_of_pack` shape for the rejecting
   buffer.

If a step has no counterpart in `optimizations.tex` or
`determinization.tex`, stop and ask before inventing a replacement.
