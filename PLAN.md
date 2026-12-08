# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's PhD
thesis *"Determinization and Ambiguity of Classical and Probabilistic Büchi
Automata"* (RWTH Aachen, 2020).  This file is the current status + road map.
Workflow rules are in `AGENTS.md`; the deviation register in `DEVIATIONS.md`.

---

## Current state

The root target builds all **116 library modules** and is green:
**0 errors, 0 warnings, 0 sorries** (toolchain `v4.35.0-rc3`).  Every theorem
is kernel-checked with only the three standard axioms; the project has **zero
`native_decide`**.  The pinned gate `scripts/check-quality.sh` also enforces
`runLinter` cleanliness, CSLib text style, root-import completeness
(`mk_all --check`), and transitive `Cslib.Init` imports; the pre-commit hook
runs the gate for `.lean` changes.

**The base thesis statement is proven, for all merge strategies.**  Soundness
`nba_to_dpaσ` (arbitrary `MergeStrategy`), completeness `determinizeG_complete`
(any `StrategyCorr`), the identity (Muller–Schupp), Safra and max-collapse
strategies with executable DPAs and language-equality theorems;
`exists_finite_dpa_all` (unconditional finite-state form); priority bound
`≤ 4|Q|+3`; size bound on `(|Q|²+1)^{|Q|}` states.  (See *Deliverables* below.)

**The modular (optimizing) general-`m` language theorem (`m > 1`) is proven**
(`modular_language_of_nonempty_total`, `Modular/PoolFrom.lean`): for every finite
NBA with nonempty start and total transition, every merge strategy and every
`SCCPreserving` tuple setup, the modular DPA accepts exactly the NBA's words.  Soundness runs the faithful
`det:1441–1536` Steps 1–4 on the accepting run's terminal-tuple profile
(including the Step-3 pool bound, which is *derived*, not assumed); the
completeness analysis uses zero-red finiteness from any infinite run.  The
canonical specialization is `modular_language_scc` (`sccSetup`), a sound
ranked variant rather than the thesis-literal unranked rejecting-buffer
construction (the latter is refuted by `ZeroRedBuffer`); the canonical sound
heuristic construction is the ranked `extSetup` / `heuristicFamily`.
The `m = 1` theorem `mDPA_single_language` remains the regression gate.

**The per-SCC heuristic family is also complete**
(`Modular/AdmissibleLanguage.lean`): the setup-generic theorem
`heuristicDPAFam_language_of_admissible` proves language equivalence for every
`SCCPreserving` setup and every admissible per-tuple dispatch.  The canonical
family theorem `heuristicDPAFam_language` follows from only
`nba.start.Nonempty` and totality, and
`heuristicDPAFam_language_total_any` gives the empty-start-safe `totalizeStart`
form.  The deterministic transfer uses the thesis's fixed-tracked-set/König
argument; fresh green ranks are handled by frozen-count stabilization;
rank-zero red finiteness is derived directly from red/green disjointness, so no
settledness hypothesis remains.  The setup-generic proof chain is
`Modular/HeuristicComposition/Generic/`; the canonical family definitions and
deterministic rank chain live in `HeuristicFamilyDefs.lean` and
`AdmissibleDet.lean`.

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

Hence `modular_language_of_nonempty_total` and its SCC instance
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
`GlobalProfileMono` no longer contains the retired settledness pool helpers.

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
* **Resolved (historical plan):** the σ_lt_pool residual configuration,
  `mRun_k_never_redσ`, the weak `hnred`, `hev`, and `hzero_red` are all
  discharged in the arbitrary-start engine (`EngineFrom.lean`), its shared
  utility core (`ProfileMonoKNeverRed.lean`), and `PoolFrom.lean`.  The engine
  duplication is resolved (see below); the remaining `…From` profile analysis
  in `PoolFrom` is tracked in `AUDIT.md`.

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

**DONE** (`Modular/PoolFrom.lean`): `modular_language_of_nonempty_total` feeds the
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
5. **D** assembly (`modular_language_of_nonempty_total`, `modular_language_scc`).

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
* **`maxHeartbeats` bumps are a symptom, not a fix.**  The root cause of the
  historical profile-mono blowup was a `dec` / ambient-`Classical.propDecidable`
  mismatch, fixed via `ambientDec` (`Modular/ProfileMono.lean`).  The remaining
  overrides are inherited proof-performance debt; restructure rather than add
  new ones.

---

## Deliverables (theorem inventory)

| Result | Where |
|---|---|
| σ-general soundness `nba_to_dpaσ` (arbitrary `MergeStrategy`) | `Correctness/Soundness/Main.lean` |
| completeness `determinizeE_complete` (`lem:dpa_to_nba`), iff `determinizeE_accepts_iff` | `Correctness/Completeness/Main.lean` |
| generic soundness/language/completeness `determinizeG_*` (any `StrategyCorr`) | `Correctness/Packaging.lean`, `Completeness/Main.lean` |
| identity / Safra / max-collapse `StrategyCorr` + accepts + language + complete | `Packaging.lean`, `Completeness/Main.lean` |
| executable DPA `determinizeE`, generic `determinizeG` + spec | `Exec.lean` |
| finite output DPA `determinizeVFin` + `exists_finite_dpa` | `Completeness/Main.lean` |
| non-total / empty-start / unconditional `exists_finite_dpa_all` | `Completeness/Main.lean` |
| priority range `≤ 4|Q|+3` (`determinizeE_prioSeq_le`) | `Completeness/Main.lean`, `ComponentOf.lean` |
| size-bounded DPA `determinizeVFin`, `exists_finite_dpa_card` (`(|Q|²+1)^{|Q|}`) | `StateCount.lean`, `Completeness/Main.lean` |
| σ-general chain E0–E3 | `Completeness/{E0,E1,E2σ,E3σ}.lean` |
| **modular general-`m` language theorem** (nonempty/total) `modular_language_of_nonempty_total` | `Modular/PoolFrom.lean` |
| modular SCC-partition instance `modular_language_scc` | `Modular/PoolFrom.lean` |
| modular eventual pool bound from the run profile | `Modular/PoolFrom.lean` |
| modular single-tuple regression gate `mDPA_single_language` | `Modular/Correctness.lean` |
| **setup-generic heuristic language theorem** `heuristicDPAFam_language_of_admissible` | `Modular/AdmissibleLanguage.lean` |
| canonical per-SCC heuristic language theorem `heuristicDPAFam_language` | `Modular/AdmissibleLanguage.lean` |
| empty-start-safe heuristic language theorem `heuristicDPAFam_language_total_any` | `Modular/AdmissibleLanguage.lean` |
| executable generic heuristic capstones `executableHeuristic_language_generic(_total_any)` | `Modular/HeuristicComposition/Executable.lean` |
| consumer-facing canonical entry point `nbaToDpa`, `nbaToDpa_language`, `_identity`, `_safra`, `_maxCollapse` | `Modular/NbaToDpa.lean` |
| CSLib language-level form `nbaToDpa_language_eq` and optimization toggles `nbaToDpaWithOptions` | `Modular/NbaToDpa.lean` |
| thesis running example through the modular DPA for identity/Safra/max-collapse (`thesisExample_language_*`, `thesisExample_language_eq_base_*`) | `LeanNbadetTests/Sanity.lean` |
| alternate setup sanity `gate_language_single_eq_scc` | `LeanNbadetTests/Sanity.lean` |
| same-language / different-SCC sanity `allWords_modular_language_eq`, `empty_modular_language_eq` | `LeanNbadetTests/Sanity.lean` |
| calibration: DBA ⊂ DPA (`dba_to_dpa_language`) | `Automata/Dpa.lean` |
| thesis `fig:concreteex`: successors, full determinization tables/runs, language instantiations | `Examples.lean` (`ex_successor_*`, `e2e_*`, `e2e_language_*`) |
| thesis trace bridges `thesisPruned_eq_expected`, `thesisNormalized_eq_expected` | `Examples.lean` |

---

## Open items

### WP-UPSTREAM — CSLib contribution readiness (active)

Correctness is done; the remaining work is presentation and upstreaming.
The CSLib validation steps are wired and green:

- `lake build --wfail --iofail` (strict build, 0 findings);
- `lake exe runLinter LeanNbadet` (0 findings);
- `lake exe lint-style LeanNbadet` (0 findings);
- `lake exe mk_all --check --lib LeanNbadet` (root aggregator complete);
- `python3 scripts/check-init-imports.py` (all 116 modules reach `Cslib.Init`);
- `lake shake --keep-public --keep-implied --keep-prefix LeanNbadet` (no unused
  imports in the public-API-preserving mode);
- `lake test` (runs the `#eval` demos in the test driver, outside the library).

All of these run through `scripts/check-quality.sh` and the pre-commit hook.
**Remaining before an upstream PR:** U9 (API/branding/scope) — namespace/module
move `LeanNbadet.*` → `Cslib.*`, naming/public-surface decisions, splitting into
reviewable PRs, and porting notes (needs maintainer discussion).  The stricter
CSLib shake invocation (`--add-public` without `--keep-public`) proposes
flattening the aggregator modules into direct submodule imports; that is not
adopted because the aggregators are the intended public surface.

**M6 — heuristics (core per-SCC instantiation done).** `heuristicFamily`
(`Modular/HeuristicComposition/HeuristicFamilyDefs.lean`) instantiates the
ranked rejecting buffer, the all-accepting breakpoint rule, and the
deterministic-SCC rule.  The setup-generic language theorem
`heuristicDPAFam_language_of_admissible` and its canonical corollaries
`heuristicDPAFam_language` / `heuristicDPAFam_language_total_any` are in
`Modular/AdmissibleLanguage.lean`.  The first general modular instance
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

The setup-generic generalization is complete: the abstract heuristic language
theorem is stated over an arbitrary SCC-preserving setup with an admissible
per-tuple dispatch, and the executable core is setup-generic.  The historical
target path below records how it was reached:

1. **DONE** (`726de95`, `e4a9665`).  `AdmissibleKinds` and
   `AdmissibleSCCDispatch` encode the thesis restrictions: no legacy
   breakpoint rule, deterministic rule only on a deterministic responsibility,
   accepting breakpoint only on an all-accepting responsibility, standard rule
   always allowed.  `heuristicKindsOf` is the canonical arbitrary-setup
   dispatch, `heuristicKindsOf_admissible` proves it admissible, and
   `extSetup_admissible` connects it to the canonical extended setup.
2. **DONE.** `Modular/AdmissibleLanguage.lean` proves
   `heuristicDPAFam_language_of_admissible` for every SCC-preserving setup and
   every `AdmissibleFamily`, with the canonical `heuristicDPAFam_language` as a
   corollary.  The generic composition/transfer chain lives in
   `HeuristicComposition/Generic/*`; it is parameterized by bundled
   `HeuristicData`, so no global setup or admissibility assumption remains.
   The main-tree `Admissibility.lean` and `AdmissibleDet.lean` contain the
   reusable generic tracking and deterministic-soundness facts.
3. **DONE.** `executableHeuristic_language_generic` combines the generic
   abstract theorem with `executableHeuristic_language_of_admissible`: for every
   executable setup, every admissible per-tuple dispatch, and every compatible
   merge strategy, the executable DPA is language-equivalent.
   `executableHeuristic_language_generic_total_any` removes the nonempty-start
   and totality assumptions via `totalizeStart`.
4. **DONE.** The canonical `extSetupE` instantiation and
   `executableHeuristic_language_total_any` remain as regression special cases.

### Optimization coverage

Formalized in the modular construction:

- `relocate` / tuple relocation with the thesis background store and wall `W₀`;
- ranked rejecting buffer (the sound replacement for the literal unranked
  buffer; see `ZeroRedBuffer.lean`);
- deterministic-SCC no-split rule;
- accepting-breakpoint rule with acceptance-aware signals and stepped release;
- arbitrary SCC-preserving tuple partitions and per-tuple rule dispatch;
- compatible merge strategies (identity, Safra, max-collapse);
- consumer toggles `HeuristicOptions` for breakpoint and deterministic-SCC
  optimizations.

**Not formalized** (optional optimizer features from `optimizations.tex`):
language-inclusion pruning, smart successor selection, powerset/topological
reduction, Mealy minimization, and edge redirection.  These are separate
optimizer passes, not correctness obligations of the modular construction.

**Post-cleanup extension candidates that could fit the current rule framework:**

- **smart successor selection** — a new `ComponentRule.step` variant, once a
  soundness/rank-transfer theorem is added to the admissible-rule catalogue;
- **edge redirection** — a new `relocate`/`step` rule variant, with the same
  requirement.

The other three are preprocessing, state-space reduction, or postprocessing
passes and do not fit as per-tuple `ComponentRule`s.

### Publication-quality audit (2026-12-02)

The generic theorem is kernel-clean, the module fan-out has been reduced, and
the superseded concrete heuristic proof chain is now archived under
`wip/legacy-heuristic/` (outside the root build).  The publication graph
contains a single setup-generic proof chain plus the canonical definitions and
regression corollaries.  Remaining structural debt:

- `Generic.HeuristicData` bundles setup, family, SCC preservation, and
  admissibility **per NBA**.  `localizedHeuristicData` extends target data to
  all NBAs by falling back to `sccSetup` plus the all-standard family.  This is
  logically sound and documented, but a publication version should use fixed
  setup/family data with per-NBA hypotheses.
- The library retains **106** `set_option maxHeartbeats` overrides and **47**
  local `attribute [local instance] Classical.propDecidable` declarations
  (**129** `Classical.propDecidable` uses overall).  They are proof-engineering
  aids, not axioms; a performance/golf pass should remove most of them.
- `lake shake --keep-public --keep-implied --keep-prefix` is clean.  The
  stricter `--add-public` variant would flatten the aggregator modules; the
  public aggregator API is intentional, so that rewrite is not applied.  The
  `Cslib.Init` cut is deliberately attached to the four import-graph leaves.
- Full rebuild takes about twenty minutes with the `Cslib.Init` tactic set;
  incremental edits are seconds to a few minutes.  A no-op root build remains a
  few seconds.
- No `sorry`, `admit`, `native_decide`, or custom axioms were introduced.  The
  12 `haveILetI` and 9 `unusedArguments` suppressions are local presentation
  exceptions documented in `DEVIATIONS.md`.

---

### Consumer API and remaining refactor roadmap

The canonical consumer entry point is now `Modular/NbaToDpa.lean`:
`nbaToDpa` uses `totalizeStart`, `extSetupE`, and `heuristicKinds`, and
`nbaToDpa_language` (plus `_identity`, `_safra`, `_maxCollapse`) gives language
equivalence for every finite NBA and compatible merge strategy, without asking
for start-nonempty, totality, SCC-preservation, or admissibility proofs.  It is
noncomputable, as expected for the abstract rank machinery.  The CSLib set-level
form is `nbaToDpa_language_eq`.  `HeuristicOptions` and `nbaToDpaWithOptions`
allow toggling the breakpoint and deterministic-SCC optimizations; every toggle
combination is admissible and language-equivalent.

For custom setups and dispatches, use
`executableHeuristic_language_generic` or its totalized form.  These are **not**
boolean validators: `SCCPreserving` and `AdmissibleSCCDispatch` are propositions
that must be proved.  There is currently no computable checker that returns
"accepted/rejected" for an arbitrary partition.  A future helper should either
construct those proofs or report the failing SCC/tuple; it must not silently
accept an invalid partition.

Remaining API and architecture work, with evidence in `AUDIT.md`:

- **Deduplicate arbitrary-start analysis (DONE in `90e414e`):** the
  arbitrary-`s0` engine in `EngineFrom.lean` is now primary.  Its profile
  helpers live below it in the new `ProfileFrom.lean`; `ProfileMonoKNeverRed`
  was reduced from 3,121 to 1,000 lines of shared pruning utilities, and
  `Language` instantiates the engine at `mInit`.  The remaining `…From` Step
  2/3/4 copy in `PoolFrom` is still tracked in `AUDIT.md`.
- **Deduplicate base/σ completeness (DONE):** `E3σ` is primary and independent;
  `E3` is a 177-line identity-merge layer deriving `exists_accepting_run` from
  `exists_accepting_runσ`.  `E2σ` is independent, and the base assembly in
  `Completeness/Main` is now the identity specialization via
  `determinizeG_complete` + `determinizeG_identity`; the separate
  `E2Transition` module was deleted.
- **Collapse rank-tree duplication (DONE in `221b0b4`):** `RankTuple`/
  `RankTreeCore` is the single canonical API; `RankTree.lean` is now a
  383-line `Component` compatibility view.
- **Hpsi/StepCtx generic-σ dedup (DONE):** the σ StepCtx lemmas were deleted
  and `ProfileMono` instantiates the generic `MergeSpec` lemmas.  `d925c60`
  made `hpsiσ` and its local lemmas wrappers; `hpsi_rankProfile_eq` is now the
  generic chain-transport engine, with `hpsiσ_rankProfile_eq` as its strategy
  specialization.
- **ProfileMono generic/spec dedup (DONE in `5311e71`):** `hquiet` is now
  branch-conditional, `hmono_stepσ` calls the generic
  `step_profile_mono_spec` directly, and `step_profile_monoσ` was deleted
  (**1,749 → 1,359 lines**).
- **Rule-interface trim (DONE):** removed the unused `ComponentRule`
  rank-block proof fields and their helpers; the interpreter unification below
  remains.
- **Unify the rule interpreter:** `PluginCore`, `PluginFamily`, and `FamStateE`
  implement the same step/prune/relocate/store logic; `PluginFinal` has a
  rejecting-plugin clone.  Parameterize once by per-tuple `ruleOf` and derive
  the others.
- **Replace the per-NBA `HeuristicData` bundle:** `localizedHeuristicData`
  uses an `if nba' = nba` fallback plus `Eq.ndrec`.  Thread the distinguished
  setup/family explicitly instead.
- **Resolve the two transition semantics:** `FamStateE.transition` and
  `transitionStrategy` still coexist.  The legacy empty-store machine is now
  named `legacyFamilyDPAE`; decide whether to delete it or make it a thin
  specialization of `transitionStrategy`.
- **Type the breakpoint single-tuple restriction:**
  `acceptingBreakpointFamily` still has an `m = 1` / univ-responsibility /
  all-accepting requirement only in theorem hypotheses, not in its type.
- **Split or delete remaining dead code:** `Profile/Monotone` unused lemmas.
  The `RankZero`/`Settled` branch has been deleted; regression/sanity/probe
  modules, including the `gate_*` block, are now in `LeanNbadetTests`.
- **Completed small dedups:** test/probe modules moved to `LeanNbadetTests`;
  `ExecGate` regressions split out; duplicate `filter_count_mono` removed;
  `RawState.prioFam` remains an alias of its faithful priority counterpart, and
  the legacy `FamStateE.prio` alias now lives with the test regressions.
- **Performance and proof style:** 106 `maxHeartbeats` overrides and 47 local
  `Classical.propDecidable` attributes remain.  These are documented debt, not
  semantic assumptions; remove them after the duplication refactors.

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
├── scripts/
│   ├── check-quality.sh             # pinned build + CSLib gate
│   └── check-init-imports.py        # transitive `Cslib.Init` check
├── wip/legacy-heuristic/            # archived concrete proof chain (not built)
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
        │   ├── Admissibility.lean     # admissible dispatch + shared tracking API
        │   ├── AdmissibleLanguage.lean # abstract + canonical language theorems
        │   ├── HeuristicSoundness.lean # executable bridge for generic rules
        │   ├── HeuristicComposition/
        │   │   ├── HeuristicFamilyDefs.lean # canonical extSetup/heuristicFamily
        │   │   ├── AdmissibleConcrete.lean  # canonical admissibility instance
        │   │   ├── AdmissibleDet.lean       # generic deterministic rank chain
        │   │   ├── Executable.lean          # executable language capstones
        │   │   └── Generic/                 # setup-generic proof chain
        │   └── Dpa.lean               # modular DPA packaging (M4)
        ├── Pipeline.lean              # PreSlice / step / prune / reducedSucc
        ├── MergeTheory.lean           # MergeSpec / mergeSlice / strategies
        ├── Normalize.lean             # aggregator → Normalize/{Defs,Ranks,TreeInvariants}
        ├── PruneFacts.lean            # aggregator → Prune/{Invariants,Preservation,Survivors,Order,Absorption}
        ├── ComponentOf.lean           # component view, transSliceM, priority bound
        ├── StateCount.lean            # valid-slice counting ((|Q|²+1)^{|Q|})
        ├── Exec.lean                  # Finset mirror, bridges, strategies, determinizeE/G
        ├── Examples.lean              # thesis trace + fig:concreteex/e2e machine checks
        └── Correctness/
            ├── ProfileTheory.lean     # aggregator → Profile/{Kcut,Order,Monotone,Measure,Boundaries,Level}
            ├── RankTree.lean          # Component view of the RankTuple rank tree
            ├── Hpsi.lean              # macroTransition + ψ family
            ├── StepCtx.lean           # aggregator → StepCtx/{Seam,BoundaryFacts,RightChild,LeftChild}
            ├── Soundness.lean         # aggregator → Soundness/{Basic,ProfileMono,RoomBound,KNeverRedPieces,KNeverRed,Main}
            ├── Packaging.lean         # run correspondence + language theorems
            └── Completeness.lean      # aggregator → Completeness/{E0,E1,E2,E2σ,E3,E3σ,Main}
```

Aggregators re-export their submodules (a module header, no declarations
of their own); the root imports every module, so the whole library is covered
by the root build.

Build: `lake build` (root), then `scripts/check-quality.sh`.  The pre-commit
hook runs the full gate and blocks on errors, warnings, `sorry`, linter
findings, style findings, stale root imports, or a missing `Cslib.Init` edge.

The engineering log from the development of the modular and heuristic chains
has been moved to [`wip/PLAN_HISTORY.md`](./wip/PLAN_HISTORY.md) for provenance;
it is historical and may cite archived modules or superseded plans.
