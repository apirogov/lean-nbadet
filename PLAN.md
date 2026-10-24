# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's
PhD thesis *"Determinization and Ambiguity of Classical and Probabilistic
Büchi Automata"* (RWTH Aachen, 2020).  This file is the current status +
road map; the dated audit, extraction and hygiene logs that used to live here
are preserved in git history.  Workflow rules are in `AGENTS.md`.

---

## Current state

`lake build` (root target) is green: **1838 jobs, 0 errors, 0 sorries,
0 warnings, 0 `maxHeartbeats`** (toolchain `v4.35.0-rc3`, cslib `e806c8e`,
mathlib `9a6fbe02` since the 2026-10-07 dependency migration; see
`DEPS.md`).  Strict CSLib lints are enabled while WP-UPSTREAM runs, so the
build log may list style warnings until that work package lands.  Every theorem — deliverable, example and
demo — is checked by the kernel with only the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); the project has **zero
`native_decide`**.  The pre-commit hook blocks any `sorry` (baseline 0).
All files are under the 2000-line cap (largest: `Modular/Correctness` 1999,
`Modular/Transition` 1940, `Exec` 1821).

**The thesis statement is proven, for all merge strategies.**  Soundness
`nba_to_dpaσ` holds for an arbitrary `MergeStrategy`; completeness
`determinizeG_complete` for any compatible `StrategyCorr` pair; the concrete
identity (Muller–Schupp), Safra and max-collapse strategies all have
executable DPAs with language-equality theorems.  `exists_finite_dpa_all`
gives the unconditional finite-state form for every NBA (non-total via
`totalize`, empty start via the one-state empty DPA).  Explicit bounds
(WP-SIZE) are proven: priorities `≤ 4|Q|+3`, and a size-bounded DPA on
`(|Q|²+1)^{|Q|}` states — same `2^{O(n log n)}` class as the thesis's
optimal `O(n!²)`, weaker in the polynomial factor and documented as such
(citing `thm:det_correctness`).

---

## Modular language (general m) — WORK PLAN (read this first)

**Status.** `master` is green/sorry-free; branch `global-soundness` is green and
hole-free.  The general-`m` language theorem (`m > 1`) still needs **three
blocks** (plus assembly); `mDPA_single_language` (m = 1) is unconditional and is
the regression gate.  Block A (soundness) prerequisites are **mostly built**
(full global ψ package, bridges, density toolkit, `left_child_lt_k_step_global`,
`merged_prelude_of_lt_k_global`); its **remaining crux is the global-dense
`kcut`-based Step-1/2** — see "SEAM — CORRECTED" and the Path-B corrections
below (the naive base-engine/seam reuse is provably unsound on the global
scale).  Blocks B (completeness `hsettled`) and C (general `tailComplete_
transfer`) are untouched by this session.  Work continues on `global-soundness`; commit after every green build.

### What is already reduced (branch `global-soundness`; run `git log -1` for HEAD)

`modular_language_of_not_mRed` proves
`Accepts (mDPA nba σ dec σs) w ↔ Accepts nba w`, hole-free, **modulo**:

1. `SCCPreserving nba σ` (per-instance hypothesis; discharged for `sccSetup`);
2. `hnred : ∀ᶠ n, mK_n ∉ mRed_n`            — Block A (soundness, largest);
3. `hev   : ∀ᶠ n, (mEvents_n).Nonempty`      — Block A (sub-item A0′);
4. `hCompleteAnalysis : Accepts (mDPA) w → ∃ i j r, TailComplete …`
                                              — Block B (analysis);
5. `hCompleteTransfer : TailComplete … → Accepts nba w`
                                              — Block C (transfer, large).

`hEvent_of_eventually_not_mRed` already turns (2)+(3) into the `mK`/`mGreen`
event conjunct; `tailSound_of_event` / `accepts_of_tailSound` supply the
soundness analysis/transfer.

---

### Block A — Soundness `hnred` (+ `hev`) — global ProfileMono

**Why it is hard (verified).** `finalComp.rank = rankShift (allRanks …)` is
global-dense, while `hcomp`/`normalize` are local-dense.  `allRanks` is **not**
globally sorted (fresh `step` ranks sit above *all* old ranks, so tuple `i`'s old
ranks interleave with earlier tuples' fresh ranks), hence no per-tuple constant
offset and no naive local→global lift (`profileAt n` and `profileAt (n+1)` are
relabelled by *different* maps).  The four hard engines
`left/right_child_{lt,ge}_k_step` (`Correctness/StepCtx/`) are wired to
`normalize` (`normalize_length`, `normalize_rank_lt_iff`, `mergeSlotMapω`).

**Key planning insight — PARTIALLY SUPERSEDED (only the `< k` case; the `≥ k` seam is NOT mechanical, see "SEAM — CORRECTED").**  For a
settled tuple, the base merged slice `lm = mergeSlice sl σl` (σl =
`settledSpec`) and the modular merged slice `mergedSlices` satisfy
`mergedSlices = lm.map (PreEntry.relabel φ)` (`φ = if poolSize ≤ r then r + offset
else r`); and `hcomp.arity = normalize(lm).length = lm.length =
finalComp.arity`.  So **`hcomp` and `finalComp` share the same index space and the
same sets**; they differ *only* in the rank label, and both labels
(`normalize(lm)[i].r` and `rankShift allRanks (lm[i].r)`) are strictly increasing
functions of the same `lm[i].r`.  Therefore:
  * `hpsi` (merged-slot indices) is reused verbatim;
  * the `sets` bridge is `rfl`-level;
  * the rank bridge is `finalComp.rank i = rankShift allRanks (lm[i].r)`, and the
    needed order facts are `rankShift_lt_of_lt_of_mem` / `rankShift_inj_of_mem`
    on `allRanks` (both exist).
The right port is thus: keep the ψ package, swap the `normalize` rank bridge for
the `rankShift allRanks` one, and port the four case engines once (generalise
them over an abstract rank bridge, or copy into the new file).

**Concrete porting recipe (SUPERSEDED for the `≥ k` seam — see "SEAM — CORRECTED"; only `right_child_lt` is reusable this way).**  `cross_component_
profileLEk_chain` (`RankTreeCore.lean:1358`) is fully generic over two
`RankTuple`s, so it works in the global scale.  The four `*_k_step` case
engines take `c₁` and ψ **as parameters** and only touch `normalize` in two
places: `h_arityσ : c₁.arity = (normalize …).length` and the set bridge `hu_s`
(and `survivor_slot_eq_grp_of_rightChild` uses only `h_arityσ` + `hu_s`).  So
one can *call the base engines with `c₁ := finalComp.toComponent hpos hne`*
(global ranks) provided:
  * `h_arityσ` : `finalComp.arity = (normalize (mergeSlice …)).length`
    (both `= mergeSlice.length`, via `mergedSlices_eq_map_relabel` +
    `normalize_length`);
  * `hu_s` : `finalComp.sets u = rightChild …`, obtained from
    `mergedSlices = lm.map relabel φ`, `normalize_get_s`, `PreEntry.relabel_s`;
  * the ψ package `hψ_rank` / `hψ_parent` / `h_parent_stays` for
    `ψ j := ⟨(hpsi nba c x σ k hdom j).val, _⟩` (same `.val` as `hpsi`, cast to
    `Fin finalComp.arity`).
The ψ package is the remaining work:
  * `hψ_parent`: `finalComp.parent` and `hcomp.parent` are the *same function*
    on the shared index space (parent is order-only); use
    `RankTuple.parent_relabel` (`GlobalProfileMono` precursor in
    `RankProfile.lean`) with the order-equivalence `finalComp.rank_lt_iff` /
    `normalize_rank_lt_iff`, then the base `hpsi_parent`.
  * `hψ_rank`: `rankShift allRanks (φ (lm[ψj].r)) ≤ c.rank j`.  For a `< k`
    position the RC survivor has `φ (c.rank j) = c.rank j` and `allRanks`'
    elements below it are surviving old ranks, so
    `rankShift allRanks (c.rank j) ≤ c.rank j` (the pre global rank is dense).

**Sub-tasks, in order (each ends green + commit).**

* **A0 — DONE (`1b16524`).** `mGreen_disjoint_mRed`:
  `mGreen ⋂ mRed = ∅`, via `prune_slice_ranks_subset` (green ⊆ step ranks),
  `pruneWalk_imgAlphaHat_subset` (red ⊆ step ranks), `MacroState.rank_disjoint`
  (tuples' step ranks disjoint) and `mPruneOf_not_mem_green_of_mem_red` (same
  tuple).  Corollary `mK ∈ mGreen → mK ∉ mRed`.  (Note: this alone does *not*
  give `hnred` — it needs `mK` green, which is the profile content.)
* **A0′ (small/medium).** `hev`: `∀ᶠ n, (mEvents_n).Nonempty`.  **Caveat found:** for an *arbitrary* run events can be empty (both children of a position nonempty ⇒ no green and no red), so `hev` cannot follow from `mK`'s bound alone; it must use the accepting-run structure (it is the event conjunct in disguise at `mK = k` times).  Use
  `mK_run_le` + `exists_mK_event` (eventual constant `k`, attained i.o.); at
  hits `mK = k`, and `k` is a genuine rank (not the `stepPool + m + 1` sentinel)
  once `k < sentinel`, so events are nonempty; combine with eventual constancy.
  Investigate the sentinel/`k` edge case first; if it is genuinely a hard edge,
  keep `hev` as an explicit hypothesis and note it.
* **A1 (large).** New `Modular/GlobalProfileMono.lean`:
  1. **DONE (`a96b4f4`)** `RankTuple.parent_relabel` / `walkUp_relabel` /
     `rankProfile_relabel` in `Modular/RankProfile.lean`: `rankProfile` is
     equivariant under an order-preserving rank relabel (the local↔global bridge).
  2. `hcomp_toFinalComp_profile` : `rankProfile finalComp u =
     (rankProfile hcomp u).map ψ` (via `RankTuple.rankProfile_cast_eq` and (1)),
     with ψ the `normalize(lm) → rankShift allRanks` relabel.
  3. `step_profile_mono_global` : port of `step_profile_mono_spec`
     (`ProfileMono.lean:677–1011`) with `c = toComponent` (global pre) and
     `c₁ = finalComp`, threshold `mK`; reuse `settledSpec`/`hκ : φ ks = mK`,
     substitute `rankShift` rank facts for `normalize` ones.
  4. port the four `{left,right}_child_{lt,ge}_k_step` engines (generalise over a
     `c₁`-rank bridge `h_arity`/`hc1_rank`; the index space is unchanged).
  *Result:* `profileLEk mK (profileAtGlobal (n+1)) (c_n.toRankTuple.rankProfile p)`
  in the terminal regime.
* **A2 (medium).** `hmono_global_from` / `hmono_global` on `profileAtGlobal`
  (iterate A1, mirroring `hmono_from`).
* **A3 — DONE (`9b15efc`-era).** `profileAtGlobal_stabilizes` in
  `GlobalProfileMono.lean` (generic `profile_stabilizes` + `profileAtGlobal_
  hbounded`); consumes the A1 Step-1 conclusion.  (`GlobalProfileMono.lean`
  also has `rankShift_lt/le_iff_of_mem`, `finalComp_rank_lt/le_iff`.)
* **A4 (large).** Global Steps 3/4.  **Promising shorter route (consider):**
  use the run's own rank `m_i` (= deepest ancestor = rank of the run-state's
  set) as a decreasing measure.  If `mK = k` and `k` is red: (i) `k ≠ m_i`
  (`k = m_i` would empty the run's set, impossible since the run state is
  tracked / not green); (ii) **Step 3** gives `m_i ≥ k`, so `m_i > k`; (iii) a
  red `k < m_i` shifts every global rank `> k` down by ≥ 1 after
  merge/normalize, so `m_i` strictly decreases; (iv) `m_i ≥ 0` is bounded, so
  `k` is red only finitely often ⇒ `hnred`.  This needs only **Step 3**
  (`k ≤ m_i` eventually: left-visit growth) + the rank-shift, not the full
  Steps 1/2 monotonicity.  **Step 3** itself can use the already-proven LOCAL
  `profileAt` stabilization (`profileAt_stabilizes`) plus a `kcutLast`/
  `m_i` comparison — investigate.  (Caveat: if `k > m_i` were possible, this
  route fails; Step 3 is exactly what rules it out.)
  Fallback: port `k_never_redσ`
  (`Correctness/Soundness/KNeverRed.lean:1676`, with `regkill_m_lt_kσ` /
  `k_never_red_packσ` in `Main.lean`) to `profileAtGlobal`; supply the global
  room/`domRank`/frozen facts from `mK_run_le` + `exists_smallest_io_of_bounded`
  + `rankBound`.  *Result:* `hnred`.
* **A5 (small).** `hnred` + `hev` ⟹ `modular_language_of_not_mRed` soundness
  half (already wired).

### Block B — Completeness analysis: discharge `hsettled` → `hCompleteAnalysis`

Moderate; independent of the global rank order (works per tuple).
* `hsettled : ∀ i, (∃ᶠ n, 0 ∈ green_i) → ∀ᶠ n, SettledAt nba σ σs dec w i n`.
  Build on `Settled.settledAt_of_closed` / `settledAt_of_QtClosed`: the rank-`0`
  set is the tracked lineage of the run's SCC; from green-`0` i.o. and
  `SCCPreserving`, the tuple becomes `Qt`-closed (`QtClosedAt`) eventually, and
  `reducedSucc_zero_inter_prt_nonempty` + positive pool give `SettledAt`.
* Then `hCompleteAnalysis = tailComplete_of_accepts_of_eventually_settled`
  (`Correctness.lean:1976`) with `hsettled` and the `r = 0` / `r > 0` split
  already proven.
* Key existing bricks: `hzero_red_of_eventually_settled`, `mPruneOf_zero_not_red_
  of_settled`, `reducedSucc_zero_inter_prt_nonempty`, `RankZero.lean`.

### Block C — Completeness transfer: general `tailComplete_transfer`

Large ("the largest piece" in the old PLAN); independent of Block A.
* `tailComplete_transfer : TailComplete … i j r → Accepts nba w` for general
  `σ, σs`, `m`.
* Route: (i) `exists_tracked_run_of_tailComplete` (`Correctness.lean:693`) gives
  a run `u` through the tracked sets; (ii) reconstruct the accepting regime /
  good pieces in tuple `i` and use the carried-rank green-i.o./red-f.o. to show
  `u` hits `nba.accept` infinitely often (modular port of
  `Completeness.exists_accepting_runσ`, using `Lineage.lean`, `RankPrune.lean`,
  `RankZero.lean`); (iii) `SCCPreserving` + `nba_scc_eventually_constant` keep
  the run in the SCC.
* The single-case proof (`tailComplete_transfer_single`,
  `Correctness.lean:1549`) is the template (it goes via `mRun_single_corr` +
  `Completeness.exists_accepting_runσ`).

### Block D — Assembly

`mDPA_language` unconditionally for general `m` (assuming `SCCPreserving`,
`nba.start.Nonempty`, `htotal` as needed):
`modular_complete` / `modular_language_of_not_mRed` with A5 (`hnred`, `hev`),
B (`hCompleteAnalysis`), C (`hCompleteTransfer`).  Then the concrete
`sccSetup` instance follows from `sccSetup_sccPreserving`.

---

### Recommended order (and why)

1. **A0, A0′** (small soundness foundations) — cheap, reusable, clarifies the
   green/red geometry; `hev` may need an edge-case check, so do it early.
2. **Block B** (completeness analysis) — moderate, independent of the global
   rank order, reuses `Settled`/`RankZero`; closes the analysis half of the
   reverse direction.
3. **Block C** (completeness transfer) — large but self-contained; together with
   B it makes `Accepts nba w → Accepts (mDPA) w` fully unconditional for general
   `m` (one complete direction, framework validated).
4. **Block A1–A5** (soundness global engine) — the largest and riskiest block,
   kept as a focused dedicated effort *after* the completable direction lands, so
   progress is not gated on it.  (If preferred, A1 can be front-loaded to
   de-risk; the plan is written so the two directions are independent.)
5. **Block D** (assembly) — last, mostly wiring.

**Rationale:** completeness has lower architectural risk and more existing
machinery; the global soundness engine is a genuine multi-session port and
should get the full budget without blocking the other direction.  The `m = 1`
theorem guards regressions throughout.

### Milestones (each: `lake build` green, `scripts/check-quality.sh` clean, commit)

- M-A0: `mGreen_disjoint_mRed` + `mK ∈ mGreen → mK ∉ mRed`.
- M-A0′: `hev` (or documented explicit hypothesis).
- M-B: `hsettled` + unconditional `hCompleteAnalysis` (general `m`).
- M-C: `tailComplete_transfer` (general `m`) + `Accepts nba → Accepts (mDPA)`.
- M-A1: `step_profile_mono_global` (one settled step).
- M-A2/A3: `hmono_global`, `profileAtGlobal_stabilizes`.
- M-A4/A5: `hnred`, then the soundness half of `modular_language_of_not_mRed`.
- M-D: unconditional `mDPA_language` (general `m`) + `sccSetup` instance.

### Progress log (Block A)

- **A0 DONE** `mGreen ∩ mRed = ∅`; **A1.1 DONE** rank-relabel equivariance
  (`rankProfile_relabel`); **A1.2 DONE** `GlobalProfileMono.lean` rank facts;
  **A3 DONE** `profileAtGlobal_stabilizes`.
- **A1 bridges DONE:** `finalComp_arity_eq_normalize` (arity), `hcomp_sets_eq_
  finalComp_sets` (`hu_s` set bridge), `preSlice_get_eq_relabel{,_fin}`,
  `finalComp_rank_val_eq`, `hcomp_rank_val_eq`, and **`hcomp_finalComp_parent`**
  (the parent bridge, order-only, via `RankTuple.parent_relabel`).  Remaining ψ
  package: `hψ_rank` (the counting inequality `rankShift allRanks (c.rank j) ≤
  c.rank j`, needs a `Nodup`-filter length bound) and its assembly with the base
  `hpsi_parent`/`hpsi_rank` (needs the terminal-regime `hdom`/`hquiet`/`h_inj`).
  **Counting DONE:** `length_filter_lt_le` (via a `Fin r` injection),
  `rankShift_le_self_of_nodup`, `allRanks_nodup`, `rankShift_allRanks_le`.
  **`mergeSlice_survivor_rank` DONE** (`merged[σ.grp survivor].r = c.rank j`,
  via `mergeSlice_getElem` + `mergedEntry_of_lt_k` + `rc_survivor_rank`).
  **`hψ_rank` DONE** (`abb697e`: `mergeSlice_hpsi_rank`, `hpsi_finalComp_rank`
  via `finalComp_rank_val_eq` + `mergeSlice_hpsi_rank` + `rankShift_allRanks_le`).
  **`hψ_parent` DONE** (canonical-arity `hpsiH` + `hpsis_finalComp_parent`, the
  `hpsiH` defeq trick): the **full global ψ package is now complete**
  (`hpsiH`, `hpsiH_parent`, `hpsi_finalComp_rank` = hψ_rank,
  `hpsi_finalComp_parent` = hψ_parent; `hψ_img`/`h_parent_stays` are immediate
  from the base `hpsi_val`/`parent_rank_lt`).  Remaining A1 core (corrected): only `right_child_lt_k_step` is directly
  reusable at `c₁ := finalComp.toComponent` (it delegates to the order-only
  `cross_component_profileLEk_chain` + the slot identification, needing only
  `h_arityσ`/`hu_s`).  The other three (`left_child_{lt,ge}`, `right_child_ge`)
  use `hc1_rank_nsσ : c₁.rank i = (normalize …).get i .r`, which is false for
  `finalComp` (rank = `rankShift allRanks ∘ φ`).  So the real remaining work is
  to generalise those three over an abstract rank bridge `ρ` (both `normalize`
  and `rankShift allRanks ∘ φ` are strictly increasing relabels of the merged
  ranks, so the comparisons agree via `normalize_rank_lt_iff` vs
  `finalComp_rank_lt_iff`), then assemble `step_profile_mono_global` with
  `ψ := Fin.cast har ∘ hpsiH` and the now-complete ψ package.
  (Historical blocker, resolved:) blocked by a genuine Lean dependent-type issue:
  `hpsi` lands in `Fin (normalize (mergeSlice …)).length` while `hcomp.parent` /
  the parent bridge's `Fin.cast har` are typed at `Fin hcomp.arity`. These are
  definitionally equal but Lean refuses `rw`/`Option.map_map`/`Fin.ext rfl`
  across them ("not type-correct under implicit transparency").  **Concrete
  plan:** define `hpsiH : Fin c.arity → Fin hcomp.arity` with
  `(hpsiH j).val = (hpsi … j).val` and `isLt` via `hcomp_arity_eq`, prove
  `hcomp.parent (hpsiH j) = Option.map hpsiH (c.parent j)` by re-running
  `hpsi_parent`'s proof at `hpsiH` (or by `parent_eq_some` transfer between the
  two equal-valued `Fin`s), then `hcomp_finalComp_parent` + `Option.map_map`
  composes cleanly at `Fin hcomp.arity` (no hetero casts).
  After that, the remaining A1 piece is `step_profile_mono_global` (a copy of
  `step_profile_mono_spec`'s body, calling the four case engines with
  `c₁ := finalComp.toComponent` and the global ψ).
- **LATEST (supersedes the "generalise over ρ / step_profile_mono_global"
  plan above):** `left_child_lt_k_step_global` DONE (`a1490ce`),
  `merged_prelude_of_lt_k_global` DONE (`cdb68e5`), density reflection/le/ge
  DONE (`1241bad`,`277f1bc`).  The `≥ k` seam **cannot** be ported by calling
  the base engines / the rank-source-generic `gek_seam_profileLEk` at
  `D = finalComp.toPreSlice`: its `hD_le : D.get (ω m) ≤ prune[m].r` is FALSE
  globally for fresh slots (`φ_i` shift + earlier-tuple ranks).  The sound route
  is the thesis's `kcut`-based global Step-1/2 (determinization.tex:1425-1530);
  Path-B via the run's set rank is also invalid (cut max, not set rank).  See
  the dedicated sections appended just above `## Lean gotchas`.

- **Deferred:** the explicit local↔global profile bridge (`profileAt =
  profileAtGlobal.map densify`): it fights the `Fin` arity type-indices
  (`toRankTupleLocal.arity` is not syntactically `c.arity` to `rw`).  Avoid it:
  work directly in the global scale (the four engines use an explicit
  `har : c₁.arity = …` + `Fin.cast`, as the base engines do).

### Risks / open questions

- **A1 detail.** The four engines are the crux; the shared-index-space insight
  (above) is the reason to expect a mechanical port rather than a rewrite.
  Verify it first on `left_child_lt_k_step` (smallest).
- **A0′ sentinel edge.** Whether the eventual constant `mK = k` can equal the
  `stepPool + m + 1` sentinel at non-empty-event times; if so, split cases.
- **C regime port.** The modular `exists_accepting_run` is the bulk of C; the
  `Lineage`/`RankZero` modules were built for it.
- **Do not** resume the local-dense soundness detour; it is off the soundness
  path (see `cf5c059`).  Profile-API de-duplication stays postponed until after
  these blocks.


### Seam — KEY DISCOVERY

`gek_seam_profileLEk` (Seam.lean:730) is **already parameterized over the rank
source** `D : PreSlice Q` (`hD_len : c₁.arity = D.length`, `hrk : c₁.rank i =
D.get i .r`, `hD_le : D.get (ωs.ω m).r ≤ prune.slice[m].r`) — it is **not**
normalize-specific.  So do NOT port `_σ`/`_spec`/`boundary_facts`; instantiate
the master at `c₁ := finalComp.toComponent`, `D := finalComp.toPreSlice` (then
`hrk`/`hD_len` are `rfl`/`toPreSlice_length.symm`).  Supply for global:
`hD_le` and `hle₁` (via `rankShift_allRanks_le` + `φ`-fixed since `< poolSize`
+ merged ≤ pruned), `hpre_lt_k` (`merged_prelude_of_lt_k_global`, done), and
`hu_lt_ψ`/`hmin_window` (scale-agnostic slot `.val` facts + ψ values).  Thin
wrapper, not an 800-line port.

### Seam — CORRECTED (see below)

**SEAM — CORRECTED (master reuse is UNSOUND for fresh slots; do not use).**
`gek_seam_profileLEk` is rank-source-generic in `D` with `hD_le : D.get (ω m).r
≤ prune[m].r`.  For `D := normalize(mergeSlice)` this holds (`normalize` is
dense in-tuple, `≤ merged raw ≤ prune raw`).  For `D := finalComp.toPreSlice`
it is **FALSE**: at a *fresh* merged slot (`poolSize+p`) in tuple `i>0`,
`φ_i` shifts it to `poolSize+p+offset_i`, and `rankShift(allRanks)` counts all
old ranks plus the `offset_i` fresh ranks of earlier tuples below it, so the
global rank can exceed the raw prune rank `poolSize+p`.  Hence the seam on the
global scale is a genuinely different analysis (the slot is above the cut `k`,
and its large global rank may exceed `rank p`), NOT a mechanical port of
`_σ`/`_spec`.
**Open research question for the soundness engine:** how to prove global
Step-1's `≥ k` seam.  The base seam's `hle₁ : rank u ≤ rank p` can fail globally
for fresh `u`, so the thesis's global-rank-order argument must be re-derived
directly (likely via `kcut`/`profileLEk` monotonicity under the global renumber,
not the dense `hD_le`).  Until this is settled, `step_profile_mono_global` (and
hence `hnred`) cannot be closed by the existing seam lemmas.

### Soundness — Path B (Steps 3/4 on the CUT max; still needs global kcut stability)

Rather than global `profileLEk` monotonicity (Step 1, whose `≥ k` seam is the
open blocker), prove `hnred : ∀ᶠ mK ∉ mRed` directly:

* Let `m_i n` = `max (kcut k (profile_i n))` — the **largest ancestor rank of
  the run-state below the cut `k`**, exactly the thesis's `m_i = max c_i`
  (`c_i = kcut_{k_i}(p_i)`).  NOTE: this is NOT the run's own set rank; at
  accepting steps the left-child fresh rank would jump the set rank up, but it
  is above `k` (fresh `≥ poolSize`), so the cut max stays on the RC lineage.
  Hence this still needs the **global cut-profile** (`kcut`) stability — it
  does not avoid the global Step-1/2 cut argument.
* **Step 3** `∀ᶠ n, k ≤ m_i n`: use the proven LOCAL profile stabilization
  (`profileAt_stabilizes`) + accepting-run left-visit growth (a run accepting
  state i.o. forces the k-cut to grow, contradicting stability) — the base
  `lem:nba_to_dpa` Step 3 argument, but only for the run's own rank `m_i`.
* **Step 4** if `mK = k` and `k ∈ mRed` at `n`: `k ≠ m_i n` (the run's set is
  nonempty, so `k = m_i` can't be red); with `k ≤ m_i` (Step 3) get `k < m_i`,
  and removing raw rank `k` lowers `rankShift(allRanks)` of the run's raw rank
  ⇒ `m_{i,n+1} < m_{i,n}`. Since `m_i ≥ 0`, `k` is red only finitely often ⇒
  `∀ᶠ mK ∉ mRed`. Then `mGreen_disjoint_mRed` + `hnred` give `mK ∈ mGreen`.
* Needs: `rankShift` strictly decreases when a smaller present rank is removed
  (a small lemma), and `m_i` measured from `finalComp.rank`/`comps i`.

This avoids the specific `hD_le`/seam device of `step_profile_mono_global`, but
it is an alternative *framing* of the same global `kcut` Step-2 core — **not**
a way around it (Steps 3/4 still need the global cut-profile stability).  The
committed ψ package and bridges remain useful for the run's-set tracking.

## Lean gotchas & techniques (living reference)

Consolidated from the WP-MOD Layer-3 work; keep this current as new ones are
found.  (Workflow rules — build after every `.lean` edit, never `lake clean`,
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

### WP-DOC — thesis-rigor audit fixes: DONE (Oct 4)

Two read-only audits checked the base proof against the documentation
standard used for the modular framework.  Result: the algorithm core is in
good shape, but the capstone/plumbing layer under-cites the thesis and the
deviation register was lost with the old PLAN.  Doc-only; no statement
changes.

- **DOC1 — register: DONE.**  `DEVIATIONS.md` (D0–D12 restored, every
  base-proof deviation with thesis reference and a non-Lean explanation);
  `D…` references now point there.
- **DOC2 — stale comments: DONE.**  `prune`'s `A=∅` docstring and priority
  bullets now match the code; the `Set`-pipeline computability claim is
  corrected; the `unflatten` promise removed; stale cites fixed
  (`E0`→`def:dpanbadefs`, `E2`→`lem:goodpieces`, `E3`, `MacroState`).
- **DOC3 — rationale: DONE.**  Transition-based/min-even rationale in
  `Dpa.lean`; `htrans`/`htotal`/`totalize` explained at `nba_to_dpaσ` and
  `determinizeE_complete`.
- **DOC4 — reference sweep: DONE.**  Refs added in `Packaging`, the
  `Completeness/Main` capstones, `StepCtx/*`, `Prelim/*`, `Prune/Order`,
  `Profile/Level`+`Measure`, all aggregators, the root, `Exec` and `Dpa`;
  labels `thm:muller-schupp`/`prp:emulate-safra`/`lem:reduced-split-tree`
  now used.  An independent re-review of the doc diff caught and fixed the
  must-fix items (wrong `htrans` name, `htotal` wording, missing `A=∅`
  branch, D0 row, citation ranges).


### WP-MOD — modular construction + optimizations chapter (active)

Goal: formalize `optimizations.tex` and prove its correctness claims.  The
existing single-slice development supplies the per-tuple machinery; the new
part is the multi-tuple/buffer framework and the reduction back to the known
results.

- **M1 — modular state types: DONE (Oct 4).**  `MComponent` (sets may be
  empty, tuple may be empty, injective ranks into the shared pool),
  `ModularSetup` (`m` tuples with disjoint responsibilities `prt`), and
  `MacroState Q σ` (`Fin σ.m → MComponent`, buffer, global rank injectivity,
  cross-component disjointness, responsibility and buffer invariants), plus
  `MacroState.single` recovering the basic one-slice case.  All in
  `Modular/State.lean`.
- **M2 — `relocate`: DONE (Oct 4).**  `StepState` (post-`step` data with
  global rank injectivity), `Relocate.{U,W0,Wi,Wall,Bcircle,Scircle,Snew}`
  with the identities `Bcircle_eq`/`Qt_after`, and
  `MacroState.relocate : StepState → MacroState` (fresh rightmost rank per
  tuple, all invariants proven: rank injectivity, disjointness,
  `tracked_subset`, buffer invariants).  All in `Modular/State.lean`.
- **M3 — modular transition (in progress).**
  - *M3a (done Oct 4):* `MComponent.leftUnion`/`reducedSucc` (order-sensitive
    `Δ_t`, det:391), disjointness, `leftChild`/`rightChild` (det:395–396), and
    `MComponent.step`: flat `Fin (n*2)` parity indexing via
    `finProdFinEquiv`, fresh rank `poolSize + off + i`, inherited right rank
    (opt:216, det:389–400), with injectivity/disjointness proved.
  - *M3b (done Oct 4):* `MacroState.offsetNat`/`offset`/`totalArity`/
    `stepPool` (dense fresh-rank blocks, no ordered-sum imports) with the
    monotonicity/block lemmas, and
    `MacroState.mStep : MacroState → StepState` (per-tuple `MComponent.step`
    at its offset + `nba.setImage s.buffer x`), all `StepState` invariants
    proven.  Allocation choice documented in `DEVIATIONS.md`.
  - *M3c (done):* `Modular.lean` has the per-tuple list layer (`toPreSlice`,
    `mPrune`), the rank-shift global normalize library (opt:250–251), the
    rank/set provenance lemmas, and the full modular transition: `mReloc`,
    `mPruneOf`, `mGreen`/`mRed`/`mEvents`/`mK`, `mergedSlices`, `allRanks`/
    `mPool`, `finalComp`, `mTransition` (all `MacroState` invariants proven)
    and the global priority `mPrio` (opt:241–244).  The `MacroState.single`
    bridge is complete in the genuine-event regime: the modular
    `step`/`relocate` list is the base `step` plus one trailing empty set,
    `prune` keeps the slice and green signal (adding only the fresh rank to
    `red`), and `single_mPruneOf_*`, `single_mGreen`/`single_mRed`,
    `single_mK`, `single_mergedSlices`, `single_finalComp_toPreSlice_base`
    and the parity bridge `single_mPrio_even_iff` relate the single-tuple
    modular transition to `transSliceM`/`macroTransition`.  The `A = ∅`
    corner (relocate's empty set vs the base sentinel) is documented in
    `DEVIATIONS.md`; both regimes emit an odd priority above every genuine
    rank, so acceptance is unaffected.
- **M4 — global signals and priority: DONE.**  `G = ⋃ G_i`, `R = ⋃ R_i`,
  `k = min (G ∪ R)`, parity priority (`mGreen`/`mRed`/`mEvents`/`mK`/`mPrio`),
  and packaging into a DPA: `MacroState.mInit` (opt:205–207),
  `MacroState.mRun`, `MacroState.mDPA` with `mDPA_run_apply`/`mDPA_prioSeq`
  (`Modular/Dpa.lean`).
- **M5 — correctness (optimizations.tex theorem p.273) via eventual final
  tuple.**  Design (agreed 2026-10-06): the per-tuple rank allocation is the
  only real degree of freedom vs the base construction; the base proof uses
  ranks only through *order* facts (injective, fresh-left-above, right
  inherits, `normalize` order-preserving).  So: prove base correctness
  invariant under rank relabeling once; prove the modular allocation is an
  admissible instance; then only a generic "tail transfer" argument remains.
  Per-instance obligations (M6) reduce to `SCCPreserving` + local invariants.

  Detailed, actionable plan (build green + 0 warnings after every step):

  ### Layer 0 — rank-embedding library (relabel invariance)
  `Determinize/Modular/RankEmbedding.lean`.  Goal: base correctness
  statements are invariant under a strict order embedding of the ranks
  (foreign ranks may be inserted).
  1. Audit which base lemmas use rank *values* (vs only comparisons):
     `step_getElem_rank_leftChild/rightChild`, `prune` (k/green/red are
     rank-valued), `normalize` ranks, `parent`/`kcut`/`rankProfile`/`profile`.
     **Done (2026-10-08).**  Relabel-safe modulo `k ↦ φ(k)`: all order-only
     lemmas — `prune` signals/priority, `normalize`, profile/lex order
     (`profileLT/LEk/Eqk`, `profile_stabilizes`, `kcutLast_*`), `parent`-tree,
     `rankProfile`, `hmono_stepσ`/`step_profile_monoσ`/`step3_4_combinedσ`/
     `k_never_redσ`/`soundness_conclusion`, E1/E3 DAG lemmas, and
     `MergeSpec.mono`/`lt_k_single` reasoning.  Value-dependent and hence NOT
     transportable: `step` itself (`poolSize + i`), `green_lt_poolSize`,
     `zero_not_red`, `mem_step_rank_lt`/`active_rank_lt_step`/
     `domRank_le_poolSize_plus_arity`, `priority_gt_double_poolSize_of_A_empty`,
     `domRank_eq_default_of_no_active`/`le_domRank_of_not_active_below` (sentinel
     `2|Q|+1`), `Regime.hk_card`, `exists_rank_witness(σ)`, `rankIdx`/`kSlot*`/
     `leftBound_*`, StepCtx seam (`RightChild`/`LeftChild`), and
     `regime_of_witness`/`arity_succ_gt_of`.  Consequence for Layer 3: the
     terminal-tuple transfer must re-establish this value-dependent list in the
     modular setting (the modular step's fresh ranks are `poolSize + off + i`;
     `MComponent.toPreSlice` is target-pool independent), rather than reuse the
     base statements verbatim.
  2. Prove the invariance statement for `step`/`prune`/`mergeSlice`/
     `normalize` outputs under a strictly increasing relabel map.
     `prune`: done (RankPrune bricks 4–6).  `normalize`: done
     (`normalize_map_relabel`, brick 7).  `mergeSlice`: done
     (`MergeSpec.relabel`, `mergedEntry_relabel`, `mergeSlice_relabel`,
     brick 8).  `step`: no pure relabel statement exists (value-dependent
     fresh ranks); the modular step bridge is `ofComponent_step_toPreSlice`
     (off = 0) and Layer 3 handles the general `off` case.
  3. Sanity: re-derive the m=1 language equality (`single` bridge +
     `nba_to_dpaσ`/`determinizeE_complete`) through the relabeled interface.
     Already proven via the `single_*` bridge (`mDPA_run_apply` +
     `single_mPrio_even_iff`); kept as the m=1 regression check.

  ### Layer 1 — the SCC frame
  `Determinize/Modular/Scc.lean`.  **Done (2026-10-08).**
  1. `Quiver` instance for the NBA: `nbaQuiver` (arrows = labeled transitions
     `{x // nba.Tr a x b}`), SCCs as `Quiver.StronglyConnectedComponent` via
     the `NbaSCC` abbrev.  Deliberately NO `Fintype`/`DecidableEq` on SCCs:
     reachability in a finite quiver is not decidable by typeclass search, and
     the eventual-constancy argument only needs `Set.Finite` of the run's SCC
     image (finitely many vertices), not a `Finset`/`Fintype`.
  2. `scc_eventually_constant` (generic `[Finite V] [Quiver V]`) and
     `nba_scc_eventually_constant`: any run's SCC sequence is eventually
     constant (change is irreversible; range is finite).
  3. `SCCPreserving (nba) (σ) : Prop` (every SCC ⊆ some `prt i`), plus
     `eventually_mem_prt_of_scc`: under it a run eventually lies in a single
     `prt i`.
  4. `run_tracked`: `mRun_tracks` — every run state is tracked (`Qs`) and
     tracked by its responsibility tuple.  Built from
     `MComponent.step_Qt` (step covers the successor image),
     `mStep_tracks` (via `reducedSucc_union_eq_image` for `MComponent`),
     `StepState.relocate_tracks` (`relocatedComp_Qt` / `Relocate.Qt_after`),
     `mReloc_Qt_subset_finalComp` (states survive prune/merge; converse of
     `finalComp_Qt_subset`; required generalizing `prune_preserves_union` to
     an explicit `Decidable` instance), and `mTransition_tracks`.
  5. `run_final_tuple`: `mRun_final_tuple` — with `SCCPreserving`, from some
     `N` all run states lie in the same tuple's tracked set `Qt`.

  ### Layer 2 — the tail interface (statements only)
  `Determinize/Modular/Correctness.lean`.  **Done (2026-10-08).**
  1. Defined `TailSound nba σ dec σs w i N` (an accepting NBA run stays in
     tuple `i` from `N`; the global dominating rank `mK` is eventually always
     in `mGreen`) and `TailComplete nba σ dec σs w i j r` (the green rank `r`
     is in tuple `i`'s per-tuple prune signal from `j`; priority `2r` occurs
     i.o.; every smaller priority only finitely often), plus the parity
     lemmas `MacroState.mPrio_even_iff` / `mPrio_eq_of_green` /
     `mPrio_eq_of_not_green`.
  2. `modular_complete` (`Accepts (mDPA…) w ↔ Accepts nba w`) is proven from
     the four Layer-3 obligations: soundness analysis
     (`Accepts nba w → ∃ i N, TailSound …`), soundness transfer
     (`TailSound … → Accepts (mDPA…) w`), completeness analysis
     (`Accepts (mDPA…) w → ∃ i j r, TailComplete …`) and completeness
     transfer (`TailComplete … → Accepts nba w`).  Filling these in later
     does not change the capstone.

  ### Layer 3 — the generic transfer (the hard part)
  1. Soundness: multi-tuple profile measure; lift `k_never_redσ` /
     `frequently_le_min_eventually_ge` to the macrostate: eventual-always
     green dominating rank; then the densification gap argument (an event
     below the stable terminal value would shift the terminal rank,
     contradicting eventual-always) ⇒ smaller foreign events only finitely
     often ⇒ min-i.o. priority even.
  2. Completeness: the min-i.o. rank `r` is carried by one tuple forever
     after some `j` (new modular lemma, no base analogue; profile/finiteness
     over tuples); then König extraction of an NBA run from the tuple's
     tracked sets (reuse `Prelim/Konig` + `reducedSucc_union_eq_image`) plus
     the trivial prefix; conclude NBA acceptance.
  3. Both use Layer-0 embedding to apply base lemmas inside the terminal
     tuple, not re-derive them.

  ### Layer 3 — progress (2026-10-08)

  In place (all green):
  * bounds: `mTransition_poolSize_le_card`, `mTransition_totalArity_le`,
    `mK_le`, `mK_run_le` (uniform priority bound along the run);
  * parity: `mPrio_even_iff`, `mK_eq_of_mPrio_eq`;
  * soundness transfer **done**: `accepts_of_tailSound`
    (`TailSound → Accepts (mDPA …)`), via finite pigeonhole + `Nat.sInf`;
  * completeness parity: `exists_green_frequently_of_accepts`
    (`Accepts (mDPA …) → ∃ᶠ n, mK n = r ∧ r ∈ mGreen n` + smaller priorities
    finitely often), `exists_slice_entry_of_green`,
    `exists_tuple_green_frequently` (one tuple carries `r` green i.o.);
  * König path: `mTransition_Qs_subset_image` (backward coverage),
    `exists_nonempty_succComp_of_green`, `Qs_nonempty_of_tailComplete`,
    `exists_tracked_run(_of_tailComplete)` (an NBA run along the tail stays
    tracked).

  Remaining (the deep core):
  1. **Acceptance witness** (completeness transfer): the tracked run of
     `exists_tracked_run_of_tailComplete` must visit `nba.accept` i.o.  Note
     the modular green rank does NOT mean "the rank-`r` right child is empty"
     as in the base (`k_not_green_of_rightChild_nonempty`): a relocated set
     can be emptied by responsibility (`Scircle = sets j \ Wᵢ`).  The argument
     must use the settled tuple (run stays in the SCC ⊆ `prt i`, so relocation
     no longer empties the lineage) and then reduce to the base acceptance
     argument (`goodpieces`/`k_lineage_step`) on the tuple's sequence, via the
     Layer-0 embedding.
  2. **Rank stabilization** (completeness analysis): from
     `exists_tuple_green_frequently`, upgrade "green i.o. in tuple `i`" to
     "green eventually always in `i`" (profile/multi-tuple measure; needs the
     settled tuple and SCC preservation).  `TailComplete`'s rank domain is
     pre-`rankShift`; confirm/extend it to the stabilized post-`rankShift`
     value.
  3. **Soundness analysis** (`Accepts nba → ∃ i N, TailSound`):
     `mRun_final_tuple` + eventual-always-green global dominating rank
     (densification gap: a foreign event below the stable value would shift
     the terminal rank).  This is the hard core; Layer-0 embedding is meant to
     let the base `k_never_redσ`-style arguments run inside the terminal
     tuple.

  ### Layer 3 — cheap validation of the Layer-2 predicates (2026-10-08)

  Checked the actual conclusions of the already-proven base engines to decide
  whether the Layer-2 tail predicates are the right interface.

  Findings:
  * `Soundness.k_never_redσ` (KNeverRed.lean:1676) delivers: for the
    extracted smallest-i.o. rank `k` — eventual domination (`k ≤ domRank`
    eventually), i.o. hits (`domRank = k` infinitely often), and
    "when domRank = k, then k ∉ red" on the stabilized tail.  It does NOT
    give that `domRank` is eventually always green: at times with
    `domRank > k` the dominating rank can be red, emitting an odd priority
    `> 2k`, harmless for min-i.o. evenness but fatal for eventual-always-green.
  * Consequently `TailSound`'s "global `mK` eventually always green" is
    STRICTLY STRONGER than what the proven base engine (and even its m=1
    instance) establishes.  Obligation #1 as currently stated is not derivable
    from the existing base facts and is most likely the wrong interface.
  * Likewise the thesis's completeness sentence is "from some point this rank
    must always be ASSIGNED TO A SET inside the same tuple" — not "green at
    every step" as `TailComplete` currently demands; `TailComplete` should
    encode the rank-slot/assignment stabilization (rank carried by tuple `i`
    from `j` on, green i.o.), matching the base completeness engine.

  Decision (refactor, localized to `Modular/Correctness.lean`; the capstone is
  parameterized, so no machinery changes):
  1. Restate `TailSound` in the base-engine form: accepting run tracked in
     tuple `i` from `N`, plus an extracted `k` with (a) eventual domination of
     tuple `i`'s `domRank`, (b) i.o. hits at `k`, (c) `k ∉ red` whenever
     `domRank = k`.  The transfer lemma then reproduces the base
     `soundness_conclusion` argument lifted to the global priority.
  2. Restate `TailComplete` as: from `j` on the rank `r` is carried by a set
     of tuple `i` (rank-slot stabilization; `r` green infinitely often, red
     only finitely often), with `2r` the min-i.o. priority.  The König
     extraction and `exists_tracked_run_of_tailComplete` stay as-is once the
     nonemptiness hypothesis is derived from carrying rather than from
     step-by-step greenness.
  3. `accepts_of_tailSound` must be re-proved against the new `TailSound`
     (it is self-contained), and the two-line capstone updated.
  Note: the single-setup correspondence work (`mRun_single_corr` etc.) is
  independent of the tail predicates and is unaffected by this refactor.

  ### Layer 4 — per-instance obligations (M6 connects here)
  For each instance (SCC partition, breakpoint, rejecting-SCC buffer, …):
  prove `SCCPreserving`, the framework invariants, and local extras; then
  `modular_complete` is a one-liner.

  Estimates: Layer 0 ~0.5–1.5k lines; Layer 1 ~0.8–1.5k; Layer 2 ~0.2–0.4k
  (statements); Layer 3 ~2–6k (the risk: multi-tuple profile stabilization);
  Layer 4 ~0.1–0.3k per instance.  The m=1 case (thesis sanity check) is
  already proven via the `single_*` bridge.

  Decomposition originally sketched:
  (a) mathlib `Quiver.StronglyConnectedComponent` reuse (done in plan);
  (b) `SCCPreserving` + tracked-run invariant;
  (c) final-tuple transfer;
  (d) finitely-many-foreign-events (Layer 3).
### WP-UPSTREAM — CSLib contribution readiness (active, 2026-10-07)

Goal: make the library acceptable as a **CSLib contribution**: correct
(already), idiomatic, lint-clean under CSLib's settings, documented, packaged.
Measured 2026-10-07 with cslib's `weak.linter.mathlibStandardSet` (plus the
default `runLinter`): ~600 findings, all style/doc — no structural or proof
issues.  Categories: 183 long lines, 145 `show`-changing-goal, 55 module
doc placement, 49+4+1 whitespace, 34 empty lines in commands, 33 unused
hypotheses, 25 flexible `simp`, 10 missing `end`, 2 `open Classical`,
35 missing docstrings, 15 unused arguments, 5 underscore names, 2 missing
inductive docs; no copyright headers; `#eval` demos in the library; and the
API/branding/scope review is outstanding.

Progress (2026-10-07/08): **U1–U8 complete.**  Strict lints
(`mathlibStandardSet`) are at **0 warnings**; `lake exe runLinter LeanNbadet`
reports **0 findings**; full build 1838 jobs, 0 errors/0 sorries.  The
standard is pinned in `AGENTS.md` and enforced by `scripts/check-quality.sh`
+ the pre-commit hook.  The `#eval` demos now live in the
`LeanNbadetTests` test-driver library (`testDriver` in `lakefile.toml`),
outside the shipped library.  Remaining: U9 (API/branding/scope).

Phases (each ends with `lake build` 0 errors and a decreasing strict-lint
count; strict lints are enabled in `lakefile.toml` while the cleanup is
active so the build log is the audit report):

- **U1 headers:** copyright/file headers for all files (needs the real
  author name(s) — pending; see `DEPS.md` note).
- **U2 doc placement + `end`:** move `@[expose] public section` after the
  module doc (55 files); append missing `end LeanNbadet.Determinize` (10).
- **U3 whitespace/style:** `lake exe lint-style --fix` for spaces/line
  breaks; empty lines in commands (34); long lines > 100 chars (183).
- **U4 tactic style:** `show` → `change` where the goal changes (145);
  flexible `simp []` → `simp only` via the linter's `simp?` suggestions (25).
- **U5 unused binders:** unused hypotheses in statements (33) and unused
  arguments (15): remove the binders, fix call sites.
- **U6 docs/names:** docstrings for public declarations (35 + 2 inductive);
  rename the 5 underscore names (`Qt`, `Qs`, …); re-run `runLinter` to 0.
- **U7 long tail:** `open Classical` (2), any residual lints; decide on
  narrow `@[nolint]`/`set_option ... false` only where justified.
- **U8 demos: DONE.**  `LeanNbadetTests/ExecDemo.lean` (non-`module` leaf)
  is the `testDriver` library; `scripts/check-quality.sh` builds it too.
- **U9 API/branding (needs maintainer discussion):** namespace/module move
  `LeanNbadet.*` → `Cslib.*`, naming conventions (σ/thesis-specific API),
  public surface decision (Set pipeline vs executable mirror), splitting
  into reviewable PRs, and the contribution's README/porting notes.

Estimates: U1–U7 ≈ 1–2 focused weeks (mostly scripted, low risk); U8 ≈ 1–2
days; U9 ≈ 2–4 weeks including review latency.  The package is independent
of M5; the mechanical phases run first so M5 does not accrete lint debt.

- **M6 — heuristics.**  Instantiate the framework: rejecting-SCC buffer,
  accepting-SCC breakpoint construction, deterministic SCCs, then the
  language-inclusion pruning and smart successor selection
  (`validMerge`), powerset/topological reduction, Mealy minimization and
  edge redirection (the last two include algorithm/complexity claims).
  *First instance DONE (2026-10-12):* `sccSetup` (one tuple per SCC) with
  `sccSetup_sccPreserving` (`Modular/Scc.lean`), the canonical concrete
  witness of the per-instance obligation `SCCPreserving`; plus the
  `nbaSCCFinite`/`nbaSCCFintype` instances (SCCs of a finite NBA are
  finite).

**Declined items:** none (the former WP-CERT/dedup backlog was dropped;
history in git).

**Accepted exceptions (no action):**

- A few declarations above the 120-line review band were reviewed and
  accepted as coherent units (full list in git history);
  `maxHeartbeats` is not used as a fix anywhere.
- `Examples.lean`'s abstract `prune` is `noncomputable`; its trace equality
  is nonetheless machine-checked through `prune_bridge` +
  `pruneE_thesis` (`thesisPruned_eq_expected`).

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

## WP-MOD M5 Layer 3 — obligation #1 route (decided)

Status of the tail-predicate refactor: DONE (`e3328db`, `b730e4e`,
`c818a3b`).  `TailSound` and `TailComplete` are now in the base-engine forms
(extracted rank, eventual domination, i.o. hits, never-red-when-dominant;
resp. carried rank green i.o. / red finitely often, tail levels nonempty,
2r min-i.o.), and the transfer `accepts_of_tailSound` is proved from the new
`TailSound`.

Obligation #1 (`Accepts nba w → ∃ i N, TailSound …`) — route:

1. **Export a packaged k-with-never-red lemma from the base engine.**  The
   base `soundnessσ` (`Soundness/Main.lean`) internally derives, for the
   smallest i.o. dominating rank `k` of `macroStateSeqσ`, BOTH the i.o.-even
   priority conclusion AND (via `k_never_redσ` at line ~883) the fact that
   from some point `domRank = k → k ∉ red`.  `k_never_redσ` itself is
   standalone but needs profile-stability/room hypotheses that `soundnessσ`
   establishes internally (`exists_domRank_kσ` + `ProfileMono`).  So the
   right refactor is to factor the middle of `soundnessσ` into an exported
   `exists_k_domRank_soundσ : ∃ k N, (∀ i ≥ N, k ≤ domRank i) ∧
   (∀ d, ∃ i ≥ d, domRank i = k) ∧ (∀ᶠ i, domRank i = k → k ∉ red i)` and
   re-derive `soundnessσ` from it (pure proof reorganisation, statements
   unchanged).
2. **Single instance.**  Combine that lemma with the existing single-setup
   glue: `single_mGreen` / `single_mRed` / `single_mK` /
   `single_mPrio_even_iff` (`Modular/Transition.lean`) and
   `mRun_single_corr` (`Modular/Dpa.lean`) for the tracking conjunct
   (`run_containmentσ` gives the accepting state in the base component's
   `Qt`; `mRun_single_corr` transports it to `comps 0`).  Case split on the
   `A = ∅` sentinel regime (`domRank = 2|Q|+1`): there `single_mK` does not
   apply, and the argument goes through `single_mPrio_even_iff` / the
   sentinel-role deviation note (`DEVIATIONS.md`), not pointwise `mK`
   equality.
3. **m = 1 language theorem** then follows by feeding the single `TailSound`
   to `accepts_of_tailSound`, and the single `TailComplete` (obligation #3,
   to be stated from the completeness engine) to `modular_complete`, giving
   `Accepts (mDPA nba single identity) w ↔ Accepts nba w` — the regression
   gate for Layers 1–2.
4. **General m** needs the densification (opt:209–252): the accepting run's
   state is tracked in SOME tuple eventually (obligation #1's `i`), which is
   the Layer-3 deep core.

## WP-MOD M5 Layer 3 — single-setup progress (updated)

DONE for `σ = single`, identity strategy:
- Obligation #1: `tailSound_single` (tracking + k-conjunct).  Helpers:
  `single_tracks`, `single_k_conjunct`, `single_mK_base`,
  `single_mK_of_A_empty`, `single_mRed_base`,
  `domRank_lt_sentinel_of_pruneA_ne_nil`, `singleBase`.
- Obligation #2: `mDPA_single_accepts` (`Accepts nba w → Accepts mDPA w`).

Key insight (A = ∅ handling): for `n` with base `poolSize ≥ k`
(`Soundness.poolSize_ge_k_eventuallyσ`), the modular fresh rank
`poolSize + arity` is `≥ k+1 > k`, so whenever `mK = k` the step is in the
genuine-event regime (`pruneA ≠ []`); the never-red/dominance conjuncts then
reduce to `single_mK_base`/`single_mRed_base` + the base `hnr`.  No deep
sentinel argument is needed for the soundness side.

REMAINING for the m=1 language theorem `Accepts (mDPA nba single) w ↔
Accepts nba w`:
- Obligation #3 (`TailComplete` analysis): `Accepts (mDPA …) w →
  ∃ i j r, TailComplete …`.  The base completeness engine
  (`Completeness/Main.lean`) is LANGUAGE-level (`determinizeG_complete :
  Accepts detG → Accepts nba`), NOT structural (no exported "min i.o. even
  priority" theorem).  So #3 must be proved for the modular `mK`/`mPrio`
  directly, mirroring the base completeness proof.
- Obligation #4 (`TailComplete` transfer): `TailComplete … → Accepts nba w`.
  `exists_tracked_run_of_tailComplete` already builds a run tracking `Qs`
  (König); the missing part is "green rank i.o. ⇒ accepting state i.o."
  (SCC eventual constancy + the base `goodpieces`/lineage argument).

Alternative for m=1: relate `Accepts (mDPA nba single identity) w` to
`Accepts (determinizeG nba identity) w` by the sentinel-role argument (both
priority sequences are odd in `A = ∅` and agree elsewhere, so the min-i.o.
even-priority witness coincides), then apply `determinizeG_language`.  This
avoids #3/#4 but needs the i.o.-priority bisimulation
(`single_mPrio_base` in the genuine regime + the odd `A = ∅` value).

## WP-MOD M5 Layer 3 — single setup COMPLETE (m = 1 language theorem)

`mDPA_single_language` (Correctness.lean): `Accepts (mDPA nba single identity)
w ↔ Accepts nba w`, the regression gate for the Layer 1–2 interface.  All four
capstone obligations are proven for `σ = single` (identity strategy):

1. `tailSound_single` (tracking + k-conjunct; helpers `single_tracks`,
   `single_k_conjunct`, `single_mK_base`, `single_mK_of_A_empty`,
   `single_mRed_base`, `single_mPrio_base`, `single_mK_le_card`, ...).
2. `accepts_of_tailSound` (general σ, already had).
3. `tailComplete_single_of_accepts` (helpers `single_green_frequently_of_accepts`,
   `single_red_fin_of_accepts`, `single_not_mem_mGreen_of_mem_mRed`,
   `single_zero_not_mem_mRed`, `single_mK_le_card`; compact `singleRun`/`singleDec`).
4. `tailComplete_transfer_single` (transports the modular tail facts to the
   base pipeline via `single_mPruneOf_*`, reconstructs the base `Regimeσ`
   using `Completeness.arity_succ_gt_ofσ`/`green_lt_poolSize`, and applies
   `Completeness.exists_accepting_runσ`).

Import note: Modular/Correctness.lean now imports
`Correctness.Completeness.Main` (needed for `Regimeσ`/`exists_accepting_runσ`;
no cycle — Completeness does not import Modular).

## Next: general m

**Status (2026-10-12):** obligation #2 is general and done; obligation #3 is
fully packaged down to a single hypothesis — `tailComplete_of_accepts_of_eventually_settled`
(DPA acceptance + "the green-`0` tuple is eventually settled" ⇒ `TailComplete`),
with the `r > 0` case unconditional and the whole `r = 0` chain proven
(`Modular/RankZero.lean`, `Modular/Correctness.lean`).  Obligation #1 and #4
remain.

**The single blocking fact:** eventual settledness of the green-`0` tuple
(`SettledAt`, `Modular/Correctness.lean`).  It is *not* a `MacroState`
invariant and *not* derivable from DPA acceptance alone (obligation #3 has no
accepting run in hand), so it requires one of: (1) a witness/`TailComplete`
reformulation; (2) the full Layer-3 lineage/settled-tuple framework
(multi-week); (3) an explicit `Settled` hypothesis in the capstone (M6
supplies it per instance).  Partial discharge is proven for *successor-closed*
(sink) tuples: `hzero_red_of_closed`, `tailComplete_of_closed_zero`.

Historical detail follows.

- Obligation #2 is already general.  Obligation #1 needs the densification
  (opt:209–252): the accepting run is tracked in SOME tuple eventually.
- Obligation #3 (general): the parity part is `exists_green_frequently_of_accepts`
  (general).  Red-finitely-often generalizes via PER-TUPLE green/red
  disjointness (`not_mem_green_of_mem_red` on the tuple's relocated prune),
  since `TailComplete` fixes one tuple `i`.  The `r = 0` case needs a modular
  rank-0-never-red argument (the start set never empties).
- Obligation #4 (general): `exists_tracked_run_of_tailComplete` (König) gives a
  run tracking `Qs`; acceptance from green i.o. needs SCC eventual constancy
  (`Scc.lean`) plus the per-tuple lineage argument (Layer 4 `SCCPreserving`
  instances, M6).

### General-m obligation #3 — blocker identified

General parity part: `exists_green_frequently_of_accepts` (general).
Per-tuple green/red disjointness: `mPruneOf_not_mem_green_of_mem_red` (general,
done).  Red-finitely-often generalizes to the case `0 < r` directly (if
`r ∈ red_i` i.o. and no smaller events, then `mK = r`, `r ∉ green_i`, so
`mPrio = 2·max 1 r − 1 < 2r` i.o., contradicting minimality).

The `r = 0` case needs a modular rank-0-never-red invariant: rank 0 is the
start set's rank (initialMacroState), and its set must stay nonempty under
`mStep` + `rankShift` (the left/right child of a nonempty set under a total
NBA is nonempty).  Formalizing this invariant through `mStep`/`relocate`/
`normalize` is the remaining piece for general obligation #3.

#### Update: rank 0 can be empty in general m

`mInit` gives tuple `i` the single set `nba.start ∩ σ.prt i` with rank `i.val`.
So for general σ, tuple 0 has rank 0 with set `nba.start ∩ prt 0`, which can be
EMPTY (if `prt 0` contains no start state).  Hence the modular rank-0-never-red
invariant is FALSE in general: rank 0 can be red from the start.  Consequently
the `r = 0` case of general obligation #3 does not follow from a simple
zero-never-red; it needs the thesis's stabilization argument (the most
important rank is green i.o. and red finitely often), or a restriction on the
setup.  For the single setup `prt 0 = univ`, so `nba.start ∩ prt 0 = nba.start`
is nonempty and rank 0 never empties (base `zero_not_red` via the bridge) —
which is why the single-setup proof went through.

This is the key subtlety to resolve before general-m obligation #3 can be
completed.  Candidate routes: (a) prove that if `r = 0` is the green i.o.
witness then rank 0's set is nonempty i.o., and use monotonicity/stabilization
to get red-finitely-often; or (b) route the general transfer through the
priority-parity argument instead of the per-rank red signal.

Route (a) detail: rank 0's set is non-increasing along the run.  In
`MComponent.step`, a set's right child (states that stay) keeps the parent's
rank; so rank 0's set at step n+1 is the right child of rank 0's set at n,
hence a subset (via the tracking identification).  Therefore once rank 0's
set is empty it stays empty.  If `r = 0` is the green i.o. witness then rank
0's set is nonempty i.o.; by non-increasingness it is nonempty at every step,
so `0 ∉ red` always.  Formalizing this needs the per-set child/tracking
invariant of `MComponent.step` + `normalize` (the rank-0 set's right child).

### General-m obligation #3 — rank bound is single-specific

`TailSound`/`TailComplete` are stated with the bound `r < 2|Q|+1` (the base
sentinel).  For `σ = single` this is tight (`mK ≤ poolSize + arity ≤ 2|Q|`,
`single_mK_le_card`).  For general `m` the genuine rank range is
`stepPool + m = poolSize + totalArity + m ≤ (m+1)|Q| + m` (via
`mTransition_poolSize_le_card`/`mTransition_totalArity_le`), which EXCEEDS
`2|Q|+1` for `m ≥ 2`.  So the general `TailComplete` analysis needs a
setup-dependent sentinel/bound (e.g. `(m+1)|Q| + m + 1`) rather than the
constant `2|Q|+1`; the modular `mK` default `2|Q|+1` is likewise only
appropriate for `m = 1` (for `m ≥ 2` it can lie inside the genuine range).

Consequence: general-m obligation #3 (and the capstone's `TailComplete`
interface) must be re-parameterized over the setup's rank bound.  The single
proofs (`single_mK_le_card`, `tailComplete_single_of_accepts`) are correct for
`m = 1`; the general versions need this adjustment before the `r = 0` invariant
work is worth doing.

### Sentinel fixed for general m (commit a15b8f2)

`mK`'s no-event default is now `s.stepPool + σ.m + 1` (correct for all m);
`rankBound Q σ = 2|Q|+1+3(m+1)(|Q|+1)` is the uniform run bound; `TailSound`/
`TailComplete` use `rankBound`.  `TailSound`'s k-conjunct now asserts eventual
greenness (`mK = k → k ∈ mGreen`) rather than never-red, so
`accepts_of_tailSound` needs no per-step bound and handles the empty-events
case.  m = 1 language theorem still holds.

### General obligation #3 — remaining subtlety: fixed-tuple stabilization

`exists_green_frequently_of_accepts` gives i.o. `mK = r ∧ r ∈ mGreen`, but
`mGreen = ⋃ i green_i`, and the tuple carrying rank `r` can change across
steps (rankShift renumbers globally).  `TailComplete` fixes ONE tuple `i`, so
general #3 additionally needs the thesis's stabilization: eventually the
green rank `r` is carried by a single tuple.  This (with the `r = 0` case and
general Qs-nonempty invariant) is the remaining content of general #3.

## General-m roadmap (post sentinel fix)

Deliverables still open for `Accepts (mDPA nba σ dec σs) w ↔ Accepts nba w`:

1. **General Qs-nonempty invariant** `∀ n, (mRun … n).Qs.Nonempty`: from
   `mInit` (Qs = nba.start) by induction, using the successor-tracking of
   `mTransition` (`mTransition_tracks`) plus totality (`htotal`).  Needed for
   `TailComplete`'s second conjunct and the König extraction.
2. **Fixed-tuple stabilization** for the green rank `r`
   (`exists_green_frequently_of_accepts` gives i.o. `mK = r ∧ r ∈ mGreen`, but
   `mGreen = ⋃ i green_i` and the tuple carrying rank `r` can change across
   steps because `rankShift` renumbers globally).  Need: eventually the green
   rank is carried by a single tuple `i`; likely via `Scc.lean` eventual
   constancy / `rankSet` disjointness of the relocated components.  This
   yields general obligation #3 (`TailComplete` analysis).
3. **`r = 0` case** of red-finitely-often: rank-0 set non-increasingness (right
   child keeps the parent rank) through `MComponent.step` + `normalize`.
4. **Obligation #1 (densification)**: `Accepts nba w → ∃ i N, TailSound`.  The
   accepting run is eventually tracked in SOME tuple (opt:209–252).
5. **Obligation #4 (general transfer)**: `TailComplete → Accepts nba` via
   `exists_tracked_run_of_tailComplete` (König) + SCC eventual constancy +
   the per-tuple lineage argument (Layer 4 `SCCPreserving` instances, M6).

Obligation #2 (`accepts_of_tailSound`) is general and done.

### General #3: r = 0 is impossible (green witness has r > 0)

Key observation: rank `0` is never GREEN in the modular construction.  In
`prune`, `green = img(α̃) ∩ ranksAtEmpty`: a rank is green iff it is in the
(final, nonempty) slice AND was recorded at an empty position.  Rank `0` has a
unique position (rank injectivity of the component's `toPreSlice`), so it
cannot be simultaneously nonempty (to be in the slice) and empty (to be in
`ranksAtEmpty`); if its set is empty it is red, not green.  Hence
`0 ∉ mGreen`, and since the witness `r` from
`exists_green_frequently_of_accepts` satisfies `r ∈ mGreen`, automatically
`r > 0` — so `red_fin_of_no_smaller` (which needs `0 < r`) applies and the
`r = 0` case of general obligation #3 never arises.

To formalize: a prune-level lemma `0 ∉ (prune ps).green` under
`(ps.map (·.r)).Nodup`, using `green_iff_in_slice_and_ranksAtEmpty` plus
membership lemmas for `ranksAtEmpty` (empty positions) and the slice
(nonempty survivors).

Fixed-tuple selection for general #3 is EASY via finiteness:
`Filter.frequently_exists` (`[Finite ι]`) turns `∃ᶠ n, ∃ i, r ∈ green_i n`
into `∃ i, ∃ᶠ n, r ∈ green_i n` — no stabilization argument needed.

#### CORRECTION: r = 0 is NOT impossible

The earlier claim that rank `0` is never green is WRONG.  In `prune`,
`green = img(α̃) ∩ ranksAtEmpty`, and a *nonempty* survivor can be assigned the
consolidated rank `0` when a following empty entry has rank `0`
(`newRank = minD (held.r :: trailing)`); then `0 ∈ slice` (nonempty survivor)
and `0 ∈ ranksAtEmpty` (the empty rank-0 entry) → `0 ∈ green`.  So the green
witness `r` can be `0`, and the `r = 0` case of general obligation #3 is real:
it needs the rank-0 non-increasingness invariant (once rank 0's set is empty it
stays empty; if `r = 0` is the green i.o. witness then rank 0's set is
nonempty at every step, so `0 ∉ red`).  `ranksAtEmpty_exists_empty` is a valid
building block regardless.

#### CORRECTION 2: rank-0 monotonicity is FALSE (renumbering reassigns rank 0)

The proposed rank-0 non-increasingness is WRONG: `normalize`/`rankShift`
renumbers the smallest surviving rank to `0`, so when rank 0's set becomes
empty it is pruned and rank `0` is REASSIGNED to the next surviving set.
Hence "rank 0's set empty ⇒ empty forever" does not hold, and `0 ∈ red_i` is
not monotone.  The `r = 0` case therefore does not reduce to a simple rank-0
invariant; it needs the thesis's actual stabilization argument for the
minimum infinitely-occurring rank (the same machinery the base completeness
uses via `exists_rank_witnessσ`/`regime_of_witnessσ`, ported to the modular
run).  This is the genuine remaining core of general obligation #3 and of the
general completeness transfer.

#### CORRECTION 3: r = 0 red-finitely-often IS provable (consolidation)

The base `zero_not_red` (Completeness/E0.lean:72) shows `0 ∉ red` always, and
its proof does NOT use rank-0 monotonicity: if rank 0's entry is nonempty it
survives with rank 0; if empty, a preceding nonempty entry absorbs rank 0 via
`newRank = minD (held.r :: trailing)` (consolidation picks up 0), so rank 0 is
always in the slice and never red.  Hence `0 ∉ red_i` for every tuple `i` (for
tuples not containing rank 0, rank 0 is not in their pre-slice at all).  So the
`r = 0` red conjunct of `TailComplete` is provable after all — the missing
piece is a modular port of `zero_not_red` to `mPruneOf` (the relocated
component's pre-slice, using the step/consolidation structure and totality),
NOT a monotonicity invariant.  This supersedes CORRECTION 2.

# WP-MOD general-m completeness — the full port (decided, route A)

Goal: `Accepts (mDPA nba σ dec σs) w ↔ Accepts nba w` for every `σ`.  The
capstone `modular_complete` needs four obligations; #2 is general and done
(`accepts_of_tailSound`).  The rest is a modular port of the base completeness
chain.  Concrete staging:

## Obligation #3 (`TailComplete` analysis): Accepts mDPA → ∃ i j r, TailComplete
Building blocks DONE: parity part (`exists_green_frequently_of_accepts`),
red-fin.o. for `0 < r` (`red_fin_of_no_smaller` + per-tuple/cross-tuple
disjointness), bound (`mK_run_le`/`rankBound`), tuple selection
(`Filter.frequently_exists`), Qs (`mRun_Qs_nonempty`).

OPEN: the `r = 0` case.  Analysis (corrected): rank `0` can be green
(consolidation), so `r = 0` is possible; `red_fin_of_no_smaller` needs `0 < r`.
For `r = 0`, TailComplete needs `0 ∉ red_i` eventually.  Work:
- Prove a modular `zero_not_red` (`0 ∉ (mPruneOf … i).red`): the base
  `Completeness.zero_not_red` consolidates an empty rank-0 set into a preceding
  nonempty entry (so `0` lands in the slice).  Needs a modular port for the
  relocated pre-slice (`mPruneOf = prune (toPreSlice (relocatedComp i))`),
  handling the `i ≠ 0` case trivially (rank 0 is not in tuple i's pre-slice)
  and the `i = 0` case via consolidation.  Realistic; bounded.

## Obligation #1 (densification): Accepts nba → ∃ i N, TailSound
The accepting run is eventually tracked in SOME tuple (opt:209–252).  Work:
- `mRun_tracks` (Scc.lean) already tracks the run in Qs / tuples.
- `nba_scc_eventually_constant` + `SCCPreserving` (when present) pins the tuple.
- Need: the tracked tuple carries the accepting SCC; the dominating-rank k with
  domination/i.o.-hits/green-when-dominant from the base `exists_k_never_redσ`
  ported (or re-derived for the modular global signals).  Large.

## Obligation #4 (general transfer): TailComplete → Accepts nba
Modular port of `exists_accepting_runσ` (regime + goodpieces + left-visit
growth).  Work:
- Modular regime reconstruction: from `TailComplete` (r green i.o. in tuple i,
  red fin.o., no smaller events, arity growth via a modular
  `arity_succ_gt`-style lemma), derive a modular stabilized regime.
- Modular `exists_accepting_run`: build the run in tuple i (König over the
  tuple's tracked sets, already have `exists_tracked_run`/`exists_tracked_run_of_
  tailComplete`), with acceptance from green i.o. + `SCCPreserving`
  (`nba_scc_eventually_constant`).  Largest piece.

## Order of implementation
1. Modular `zero_not_red` + close the `r = 0` case of #3 (finish #3).
2. Modular regime + accepting-run transfer (#4).
3. Densification (#1).
4. Assemble general capstone + general language theorem.

Prerequisites noted: all current lemmas build cleanly with the corrected
sentinel; `red_fin_of_no_smaller`, `tailComplete_of_green_pos`,
`exists_tracked_run_of_tailComplete`, `mRun_tracks`/`mRun_final_tuple`,
`nba_scc_eventually_constant`, `SCCPreserving` are in place.

#### Brick 1 proof sketch (modular zero_not_red)

Target: `0 ∉ (mPruneOf nba s x dec i).red` for the tuple `i` whose relocated
component carries rank `0`.  Approach (mirror of `Completeness.zero_not_red`,
E0.lean:72):
- `mPruneOf = prune (toPreSlice (relocatedComp i))`; the rank-`0` entry of the
  relocated pre-slice is a `castSucc` entry with set `Scircle σ (mStep).comps i j`
  for the step-output position `j` with rank `0` (if any); the appended fresh
  rank is `poolSize + i > 0`.
- If that rank-`0` entry is nonempty, it survives in the slice (its rank `0`
  is minimal, so consolidation leaves it `0`), hence `0 ∈ imgAlphaTilde`,
  contradicting `0 ∈ red` (red = `imgAlphaHat \ imgAlphaTilde`).
- If it is empty, a preceding nonempty entry (or the following nonempty entry
  via the trailing consolidation) absorbs rank `0`: `minD (held.r :: trailing)
  = 0` when `0 ∈ trailing`.  Need: the tuple `i` has some nonempty entry at
  that step (`Qt` nonempty) so consolidation fires.  If the tuple is entirely
  empty, `0 ∈ red` is possible — hence `zero_not_red` is stated for tuples with
  `Qt` nonempty, and the `r = 0` handling in the analysis must supply that
  (from the green-i.o. witness + the rank-`0` set persistence, which is itself
  a small invariant to add: rank `0`'s set is the tracked start set and stays
  nonempty because every state has a successor (`htotal`) and the tracked set
  is closed under `mTransition`).

Refinement of the brick-1 sketch: the consolidation only puts rank 0 in the
slice if a nonempty entry PRECEDES the rank-0 entry in the relocated pre-slice
(absorb), or if a nonempty entry follows it and the trailing list is not reset
(but `pruneWalk` resets `tr` to `[]` when the first nonempty is held).  So if
the rank-0 empty entry precedes all nonempty entries, `0 ∈ red`.  Hence the
`r = 0` case genuinely requires the rank-0-set persistence/stabilization of the
base (`regime_of_witnessσ` machinery), not just a consolidation lemma.

#### Brick 1 correction (found while writing it): modular zero_not_red is FALSE unconditionally

`pruneWalk` resets `trailing` when the first nonempty entry becomes `held`, so
an empty rank-`0` entry that precedes all nonempty entries is genuinely red
(`0 ∈ red`), and this is realizable in the modular relocated component when the
step's rank-`0` kept set is emptied by the move-set `W`.  Hence
`0 ∉ (mPruneOf … i).red` does NOT hold unconditionally.  The `r = 0` case of
general obligation #3 therefore genuinely requires the stabilization argument
(port of `regime_of_witnessσ`/`exists_accepting_runσ` to the modular run), or
a witness reformulation that avoids `r = 0`.  Recommendation: strengthen the
witness extraction to produce the min-i.o. rank only when it is a carried rank
that stabilizes, following the base completeness structure.

#### Brick 1 result: the reusable prefix lemma (DONE, machine-checked)

The structural core of the `r = 0` case is now a standalone prune-level lemma,
stated for an arbitrary pre-slice (not the concrete `step` shape):

* `Prune.prune_zero_not_red_of_prefix` (`Prune/Absorption.lean`): if
  `ps = front ++ e₀ :: back` with `e₀.r = 0` and some non-empty entry in
  `front`, then `0 ∉ (prune ps).red`.  Proof: `e₀` survives directly if
  non-empty, otherwise `pruneWalk_absorb_of_later_empty` dominates its rank
  (`0`) by a surviving entry to the left.
* `mPruneOf_zero_not_red_of_prefix` (`Modular/Correctness.lean`): the modular
  wrapper for the relocated component of a tuple.
* `Prune.prune_zero_not_red_of_two_head` + its modular wrapper
  `mPruneOf_zero_not_red_of_two_head`: if the pre-slice begins
  `e₀ :: e₁ :: rest`, rank `0` is not the head (`e₀.r ≠ 0`), and one of the
  first two entries is non-empty, then `0 ∉ red`.  This is the exact shape the
  modular `step` produces: positions `0`/`1` are the left/right children of the
  leftmost parent, whose ranks are `poolSize+off` (fresh, `≠ 0`) and the
  parent's rank.

* `MacroState.mComponent_step_zero_not_red` (`Modular/Transition.lean`): after a
  modular step of one component, if the leftmost parent has a reduced successor
  and the fresh left-child rank `pool + off` is positive, then rank `0` is not
  red in the step output.  Proved by decomposing the step `toPreSlice` into its
  first two entries (`stepSplit_zero`/`stepSplit_one`) and applying the two-head
  lemma.
* `Relocate.Scircle_eq_inter_prt` / `Scircle_subset` (`Modular/State.lean`):
  `S_circle i j = sets j ∩ prt i` — the kept part of a set is exactly its
  `prt i`-states (the W-inertness simplification).

This isolates the *only* remaining obligation for `r = 0`: supply the two-head
hypothesis for the **relocated** component (`mReloc`), i.e. show that the
leftmost parent's `reducedSucc` is non-empty and contained in `prt i`.  Under
`SCCPreserving` (settled tuple) the successors of tuple-`i` states stay in
`prt i`, so `S_circle` keeps them.  Next brick: `relocatedComp` two-head bridge
— `reducedSucc(0) ⊆ prt i` + `reducedSucc(0).Nonempty` ⇒ `0 ∉ red`, via
`S_circle_eq_inter_prt` and the step-set identification; then discharge the
subset/nonempty hypotheses from `SCCPreserving` and totality.

#### Brick 1 result 2: the relocated-component bridge (DONE)

* `MacroState.mStep_relocatedComp_zero_not_red` (`Modular/Transition.lean`):
  after `relocate`, if some reduced successor of the step input's leftmost
  parent stays in `prt i` (`reducedSucc(0) ∩ prt i ≠ ∅`) and the fresh rank
  `stepPool + offset i` is positive, then rank `0` is not red in the relocated
  component.  Proved via the set identifications `((mStep…).comps i).sets 0 =
  leftChild` and `.sets 1 = rightChild` (using
  `stepSplit_zero`/`stepSplit_one`), then `S_circle_eq_inter_prt` and
  `prune_zero_not_red_of_two_head`.
* `MacroState.mPruneOf_zero_not_red_of_settled`: the `mPruneOf` form, with the
  positivity hypothesis `poolSize + offset i ≠ 0` and `harStep` discharged via
  `mStep_rank_zero`.

Remaining: discharge the hypothesis from the run (`harS` from `Qt`-tracking,
`hΔ : reducedSucc(0) ∩ prt i ≠ ∅` from the settled tuple, `hpool` from
`poolSize ≥ 1`), then close the `r = 0` case of obligation #3.

#### Brick 1 result 3: unconditional hypothesis discharge helpers (partial)

* `MComponent.leftUnion_zero`, `MComponent.reducedSucc_zero_nonempty`
  (`Modular/State.lean`): `leftUnion 0 = ∅` and `reducedSucc 0` is non-empty
  when `sets 0` is non-empty and the NBA is total.

**Open conceptual point (must resolve before finishing #3).**  The remaining
`hΔ` (`reducedSucc(0) ∩ prt i ≠ ∅`) is *not* a state invariant: successors of
`prt i`-states can leave `prt i` unless the run is settled (SCC ⊆ `prt i`).
Moreover, obligation #3 (`Accepts mDPA → TailComplete`) has **no accepting run
in hand**, so the settled condition cannot be obtained from
`mRun_final_tuple`/`SCCPreserving` a priori — it would have to come from the
green witness itself.  This confirms the earlier plan note that the `r = 0`
red conjunct of `TailComplete` is not derivable from DPA acceptance alone, and
that a witness reformulation (min-i.o. rank only when it is a *carried* rank
that stabilizes) or a different completeness-transfer argument is required.

#### Brick 1 result 4: the `r = 0` packaging (DONE)

`tailComplete_of_green_zero_of_settled` (`Modular/Correctness.lean`): if rank
`0` is green in tuple `i` infinitely often (with `mK = 0`) and rank `0` is red
in tuple `i` only finitely often, then `TailComplete … i 0`.  Together with
`tailComplete_of_green_pos` (the `r > 0` case, already proven), obligation #3
is now fully reduced to supplying the `r = 0` red-finite fact for the
green-witness tuple — i.e. exactly the settled-tuple argument above.

#### Brick 1 result 5: obligation #3 fully packaged (DONE, conditional)

`tailComplete_of_accepts_of_settled` (`Modular/Correctness.lean`): from DPA
acceptance and the single hypothesis

`hzero_red : ∀ i, (0 ∈ green_i i.o.) → (0 ∉ red_i eventually)`

derive `∃ i j r, TailComplete`.  The `r > 0` case is unconditional; the green
part of the `r = 0` case is derived from acceptance
(`exists_green_frequently_of_accepts` + `exists_tuple_green_frequently`), so
the **sole remaining gap of obligation #3 is exactly `hzero_red`**.  This is
the settled-tuple fact (see the open point above).

`SettledAt` + `hzero_red_of_eventually_settled` (`Modular/Correctness.lean`)
discharge `hzero_red` from *eventual settledness* of the green-`0` tuple:
`SettledAt … i n` is the per-step condition (tuple non-empty,
`reducedSucc(0) ∩ prt i ≠ ∅`, `poolSize + offset i ≠ 0`), and eventual
settledness gives `0 ∉ red_i` eventually via
`mPruneOf_zero_not_red_of_settled`.  So obligation #3 is now conditional on
the single, checkable fact "the green-`0` tuple is eventually settled".

---

# WP-MOD general-m completeness — refined plan (2026-10-12, after re-reading
# the thesis chapters 3 and 4)

The thesis's chapter-4 correctness proof (`optimizations.tex` thm at lines
273–304) reduces to the base correctness applied to the **terminal tuple**,
via the run's rank-profile:

- **Soundness** (NBA accepts ⇒ DPA accepts): the accepting run eventually
  stays in one tuple `i` (SCC-preserving + `nba_scc_eventually_constant`), and
  `relocate` does not worsen the run's rank-profile after that point because
  the run's states are already correctly placed (in `prt(i)`).  Then apply the
  base `lem:nba_to_dpa` (the rank-profile monotonicity/stabilization argument)
  to the sequence `t_{i,k}`.
- **Completeness** (DPA accepts ⇒ NBA accepts): the witness rank `k` (smallest
  rank green-i.o. and red-finitely-often) is eventually always assigned to a
  set in one tuple; then apply the base `lem:dpa_to_nba` (the `goodpieces`
  checkpoint/König argument) to `t_{i,k}`.

User clarifications (2026-10-12):
- **Q2 (rank-profile preservation).**  Confirmed: after the run settles in
  tuple `i`, its states are already in `prt(i)`, so `relocate` (which only
  moves wrongly-placed states) does not touch them.  The invariant to prove is
  exactly "the run's states in tuple `i` are unaffected by `relocate`" — the
  *run's lineage*, not the whole tracked set `Qt_i`.  (So `QtClosedAt`-style
  whole-set closure is NOT needed; that was too strong.)
- **Q3 (stabilization to one tuple).**  Confirmed: the SCC of an infinite run
  is eventually constant, and from then on the basic-construction reasoning
  applies — a rank "latches onto" the run after finitely many SCC switches.

## The refined route for the obligations

The thesis's argument is: **in the terminal tuple, the run's lineage behaves
like the basic construction.**  This is the "terminal-regime reduction", now
sharpened to *the run's lineage* (not the whole `Qt_i`):

1. **Soundness (#1):** prove that after the accepting run settles in tuple
   `i`, `relocate` is inert on the run's states (they're already in
   `prt(i)`), so the tuple's `step/prune/merge/normalize` restricted to the
   run's lineage equals the base construction.  Then `lem:nba_to_dpa`'s
   argument (rank-profile monotonicity + `k` cannot be red after
   stabilization) gives eventual-always-green dominating rank ⇒
   `accepts_of_tailSound`.
2. **Completeness (#3):** from DPA acceptance, extract the witness rank `k`
   (min-i.o. even priority).  Show the rank-`k` set's lineage latches onto
   the (extracted) run's tuple eventually, and apply `lem:dpa_to_nba`
   (`goodpieces` + König) to that tuple.
3. **Transfer (#4):** port `exists_accepting_runσ` to the terminal tuple's
   sequence.

## The one Lean-side issue (Q1, mine to resolve)

For `k = 0`, the base `lem:nba_to_dpa` step 4 uses `zero_not_red` (rank 0's
set is the initial set, never empty).  In the modular construction, the
initial state assigns tuple `i` the set `start ∩ prt(i)` with rank `i`, so
**rank 0 = `start ∩ prt(0)` can be empty**, making rank 0 red from the start.
The thesis's initial ranking is "arbitrary different ranks", so this is a
formalization choice, not a thesis gap.  Options to resolve:
- (a) prove that in the modular construction the witness rank `k` is never
  `0` (e.g. rank 0 is never green i.o., or the carried rank is always
  positive);
- (b) change the initial ranking so rank 0 is always a nonempty set (and keep
  the deviation documented);
- (c) port the modular `zero_not_red` via the settled-tuple fact
  (`mPruneOf_zero_not_red_of_settled` + eventual settledness), which is what
  the current `SettledAt` machinery targets.

Current stance: try (a) first — if the green witness can only be `0` when the
rank-`0` set is carried, then the red-finiteness of `0` follows from
carriedness, and the problem reduces to the lineage argument.  `Modular/Lineage.lean`
has the bricks: `finalComp_Qt_eq`, `mRun_succ_mem_Qt`, `not_red_mem_slice_of_rank`,
`mSlot`, the modular run-DAG, `mRankSet`, `mergedEntry_mSlot_rank`,
`rankShift_eq_of_density`, and the `k_not_green_of_rightChild_nonempty` port.



# WP-MOD M5 Layer 3 — shared RankTuple refactor + modular profile bricks (2026-10-15)

## Done (merged to master)

* **Shared `RankTuple` layer** (`d9e0cb5`): `Determinize/RankTuple.lean` (the
  5-field ranked-tuple structure + all rank-tree/rank-profile defs) and
  `Correctness/RankTreeCore.lean` (the 39 generic rank-tree lemmas over
  `RankTuple`).  `Component extends RankTuple` (with `arity_pos`/`nonempty`)
  and `MComponent extends RankTuple`; both reuse the shared theory via a
  coercion.  `Correctness/RankTree.lean` re-exposes it with the `Component`
  binder (delegating to `RankTreeCore`; the 8 `walkUp`-consuming lemmas are
  re-proved because `RankTuple.walkUp`'s recursive `match` does not reduce
  under the projection).  `MComponent`'s ~580-line duplicate rank-tree section
  and `Modular/RankProfile.lean`'s `MComponent.rp_idx`/`profile_monotone` were
  deleted.  No rank-tree proof is duplicated.

* **Modular soundness analysis** (`Modular/ProfileMono.lean`):
  * `MacroState.profileAt` — the tracked run-state's rank-profile in its tuple
    (mirrors base `profileAtσ`); `profileAt_eq_rankProfile` (modular `h_at_i`).
  * `hmono_step` — the run's rank-profile is `profileLEk`-non-increasing along
    the modular run, porting base `hmono_stepσ`.  **Takes the `finalComp`
    pipeline monotonicity `step_profile_mono` as a hypothesis.**
  * `hmono` — iterates `hmono_step` over a range.

## The single remaining crux: modular `step_profile_mono`

`hmono_step`'s only hypothesis is the modular analogue of
`step_profile_monoσ` (base: `Correctness/Soundness/ProfileMono.lean:248–670`):
for the run's reduced-successor position `p` in tuple `i`,

  `profileLEk k (profileAt (n+1)) (rankProfile c_i p)`

where the `finalComp` pipeline is `step → relocate → mPruneOf → mergedSlices
→ rankShift`.

**Route chosen: terminal-regime reduction via a `MergeSpec`-generic base
lemma.**  Instead of porting the `hpsi` helper family to the modular pipeline
(route 1), we generalized the base proof itself to an arbitrary `MergeSpec`
and arbitrary threshold `k ≤ domRank`, so the base proof *logic* is reused with
the modular **global** merge spec.

### Done (merged to master)

* **Generic `MergeSpec` machinery** (`Correctness/Hpsi.lean`): `hpsi`,
  `hpsi_val`, `hpsi_val_count`, `mergeNormSlice` (= `normalize (mergeSlice …)`),
  `hpsi_trans_lt_k`, `hcomp` (the generic merged component), `hcomp_arity_eq`,
  `hcomp_rank_eq_r`, `hpsi_rank`, `hpsi_pos_lt`, `lt_of_hpsi_lt`, `hpsi_parent`.
* **Generic `StepCtx` chain** (`Correctness/StepCtx/`): `left_child_lt_k_step`,
  `left_child_ge_k_step`, `right_child_lt_k_step`, `right_child_ge_k_step`,
  `survivor_slot_eq_grp_of_rightChild`, `boundary_facts_of_survivor_slot`,
  `gek_seam_profileLEk_spec` — all parameterized by an arbitrary `MergeSpec`.
* **Settled-tuple / threshold bridges** (`Modular/Transition.lean`,
  `Modular/RankPrune.lean`): `mPruneOf_slice_settled`, `mPruneOf_green_settled`,
  `mPruneOf_domRank_settled`, `mK_le_mPruneOf_domRank`.
* **`step_profile_mono_spec`** (`ce8ca09`,
  `Correctness/Soundness/ProfileMono.lean`): the `MergeSpec`-generic form of
  `step_profile_monoσ`.  For an arbitrary `c`, `x`, `σ`, and `k ≤ domRank`,
  concludes `profileLEk k (rankProfileOf (hcomp nba c x σ) q ·) (rankProfile c p)`.
  The base-sequence facts (`hquiet`, `hdensity`, `har`, `hne`) are taken as
  **hypotheses** so the modular terminal regime can supply them from the
  settled-tuple bridges; it dispatches to the generic `StepCtx` lemmas.

### Remaining

The bridge from the **modular successor component** to the `hcomp`-based
conclusion.  `finalComp nba s x dec σs i` uses **global** `rankShift (allRanks)`
ranks, whereas `hcomp nba ((comps i).toComponent …) (w n) globalSpec` uses
**local** per-tuple ranks.  Needed:

0. **Threshold generalization — DONE (`f9afad6`, `95b3e58`).**  The modular
   merge spec is `σs.choose (mPruneOf i).slice (mK) (mGreen) h : MergeSpec _ mK`
   (threshold = global `mK`), but the generic chain had pinned the spec's
   threshold to `(prune (step nba c x)).domRank`.  Since `mK ≤ domRank_i` (not
   `=`), and ranks in `[mK, domRank_i)` are *merged* (so `lt_k_single` fails at
   `domRank_i`), the modular spec cannot be re-packaged at `domRank_i`.  Fixed
   by generalizing the whole generic chain (`hpsi`/`hpsi_val`/`hpsi_val_count`/
   `mergeNormSlice`/`hcomp`/`hcomp_arity_eq`/`hcomp_rank_eq_r`/`hpsi_trans_lt_k`/
   `hpsi_rank`/`hpsi_pos_lt`/`lt_of_hpsi_lt`/`hpsi_parent`, the StepCtx lemmas
   `survivor_slot_eq_grp_of_rightChild`/`boundary_facts_of_survivor_slot`/
   `gek_seam_profileLEk_spec`/`left_child_*`/`right_child_*`, and
   `step_profile_mono_spec`) to an arbitrary implicit threshold `{t}` with an
   explicit `(hkt : k ≤ t)` (keeping `hdom : k ≤ domRank` for survivors/density).
   `{t}` is inferred from `σ`, so base callers are unchanged (`t = domRank`,
   `hkt = hdom`); the modular case uses `t := mK`, `k := mK`, `hkt := le_refl _`.
1. **Merge-step correspondence — DONE (`93844b4`, `461bf84`, `27b8154`).**
   Built `MergeSpec.unrelabel` (pull a spec on `ps.map (relabel φ)` back to `ps`,
   same `grp`, threshold match `hκ : φ k = K`), `mergeSlice_unrelabel_map_relabel`
   (`mergeSlice (ps.map φ) σg = (mergeSlice ps (σg.unrelabel hmono hκ)).map φ`),
   `mergeSlice_transport` (`mergeSlice ps σ = mergeSlice ps' (h ▸ σ)`), and the
   assembly **`mergedSlices_eq_map_relabel`** (`Modular/RankPrune.lean`):
   `mergedSlices i = (mergeSlice sl σloc).map (relabel φ)` where
   `sl := (prune (step nba ((comps i).toComponent …) (w n))).slice`,
   `σloc := (settled ▸ σs.choose (mPruneOf i).slice mK mGreen hlen).unrelabel …`,
   and `φ r = if poolSize ≤ r then r + offset i else r`.  The terminal regime
   supplies the settled hypotheses + `hκ : φ k = mK` + `hmono`.
2. **Rank-scale transport (the remaining crux).**  `step_profile_mono_spec`'s
   conclusion compares `hcomp` (LOCAL-dense, via `normalize`) against `c`'s ranks;
   it is only coherent when `c` is itself local-dense.  But the modular
   `(comps i).toComponent` is GLOBAL-dense (`rankShift` over `allRanks`), and
   `finalComp` keeps global-dense — so the base pipeline applied directly to
   `(comps i).toComponent` resets the scale and the conclusion is
   scale-incoherent.
   **Option B DONE (`c3be24e`, `8b4fbf8`, `67746df`):** built the local-dense
   views — `MComponent.toComponentLocal` (a `Component`, needs `hpos`/`hne`) and
   `MComponent.toRankTupleLocal` (a `RankTuple`, no hypotheses; same sets, ranks
   = `rankShift`/`normalize` dense to `0..arity-1`) — and refactored
   `MacroState.profileAt` / `profileAt_eq_rankProfile` / `hmono_step` / `hmono`
   to use `toRankTupleLocal`.  So the modular profile is now LOCAL-dense and
   `step_profile_mono_spec` is scale-coherent with it.
   **Remaining:**
   (a) **DONE (`9d1fad5`):** `toComponentLocal` redefined directly with
   `arity := c.arity`, `rank := toRankTupleLocal.rank`, so
   `(c.toComponentLocal …).toRankTuple = c.toRankTupleLocal` by `rfl`
   (`toComponentLocal_toRankTuple`).
   (b) **successor correspondence (the crux)**  Goal (up to poolSize):
   `toRankTupleLocal (finalComp … i) = hcomp nba ((comps i).toComponent …) (w n) σloc`.
   KEY FACT DONE (`ffe101a`): `rankShift_map_of_monoOn` —
   `rankShift (l.map φ) (φ r) = rankShift l r` for an order embedding `φ`.  This
   gives `toRankTupleLocal (finalComp … i)` (= local rerank of the
   `rankShift (allRanks) ∘ φ`-reranked merged slice) = `normalize (mergeSlice sl σloc)`
   = `hcomp nba ((comps i).toComponent …) (w n) σloc`, with
   `σloc := (globalSpec).unrelabel φ` and `sl := (prune (step nba ((comps i).toComponent …) (w n))).slice`
   (`mergedSlices_eq_map_relabel` + `normalize_dense_rank_eq_count`).
   WRINKLE RESOLVED (`65c3824`, `23f37c1`): the "same tree data ⟹ same profile"
   lemma is built — `RankTuple.parent_cast_eq`, `walkUp_cast_eq`,
   `rankProfile_cast_eq`, and `rankProfileOf_cast_eq {p₁ p₂} (c₁ : RankTuple Q p₁)
   (c₂ : RankTuple Q p₂) (har : c₁.arity = c₂.arity) (hsets : ∀ i, c₁.sets i =
   c₂.sets (Fin.cast har i)) (hrank : ∀ i, (c₁.rank i).val = (c₂.rank (Fin.cast har i)).val) :
   c₁.rankProfileOf q _ = c₂.rankProfileOf q _` (`Correctness/RankTreeCore.lean`).
   REMAINING for (b): establish the arity/sets/rank-value agreement between
   `hcomp nba ((comps i at n).toComponent …) (w n) σloc` and
   `toRankTupleLocal (finalComp … i)`, then apply `rankProfileOf_cast_eq`:
   * arity: `(mergeNormSlice …).length = (mergedSlices i).length` via
     `mergedSlices_eq_map_relabel` + `normalize_length`;
   * sets: `(mergeSlice sl σloc_loc)[j].s` (= `hcomp` sets) `= (mergedSlices i)[j].s`
     (`mergedSlices_eq_map_relabel`, `PreEntry.relabel` keeps sets);
   * rank values: `hcomp`'s rank `= rankShift (mergeSlice sl σloc_loc ranks) (…)`
     (`normalize_dense_rank_eq_count`) `= rankShift (finalComp ranks) (finalComp.rank j)`
     (`rankShift_map_of_monoOn` on `rankShift (allRanks) ∘ φ`).
   NOTE: this needs a module importing both `Correctness/Hpsi.lean` (`hcomp`) and
   `Modular/RankPrune.lean` (`mergedSlices_eq_map_relabel`) — add it to
   `Modular/ProfileMono.lean` (or a new `Modular/TerminalRegime.lean`).
   (c) supply `hquiet`/`hdensity`/`har`/`hne` for
   `c := (comps i).toComponentLocal …` from the terminal regime, with the cut
   = local-dense image of `mK` (`mK_le_mPruneOf_domRank` + the settled bridges).
3. Supply `hquiet`/`hdensity`/`har`/`hne` for the local-dense view from the
   terminal regime, then assemble 1–2 to discharge `hmono_step`'s `hstep_mono`
   hypothesis (`Modular/ProfileMono.lean:70`), then densification (obligation #1).
   TEMPLATE: the m=1 case (`mRun_single_corr`, `Modular/Correctness.lean:708`)
   proves full structural equality to the base `macroStateSeqσ` — degenerate for
   m=1 (no relocation / global-local split); the general case needs the
   per-tuple terminal-regime correspondence above.

### (b) DONE (2026-10-18): clean part `hcomp_toComponent_profile`

`hcomp_toComponent_profile` (`Modular/ProfileMono.lean`) now proves
`(hcomp nba ((comps i).toComponent …) (w n) (settledSpec …)).rankProfileOf q _
= ((finalComp … i).toRankTupleLocal).rankProfileOf q _`
via `RankTuple.rankProfileOf_cast_eq` with arity `(mergeNormSlice …).length =
(mergedSlices i).length`, sets from `normalize_get_s`/`getElem_congr_coll hmr`
(`hmr := mergedSlices_eq_map_relabel`), and rank values
`rankShift_map_eq_normalize` on the LHS and `finalComp_toPreSlice_ranks` +
`finalComp_rank_val` + `rankShift_map_of_monoOn` (with `ψ := rankShift allRanks ∘ φ`)
on the RHS.  Together with `hcomp_map_relabel_profile` this is the successor
correspondence.

**Decidable-instance wrinkle (resolved):** `hcomp`/`step_profile_mono_spec` bake
in the ambient `Classical.propDecidable`, while the modular pipeline threads an
explicit `dec`.  Since `Subsingleton (Decidable p)`, `settledSpec`'s return type
is annotated over the ambient instance and both `settledSpec` and the clean part
`subst` the explicit `dec` to `dec0 := fun s => Classical.propDecidable s.Nonempty`
(defeq).  The two declarations need `set_option maxHeartbeats 1000000` (documented
inline) because the defeq check crosses this boundary and the two rank scales.
FOLLOW-UP: once the modular pipeline is re-based on the ambient instance (or the
base chain is generalized over `dec`), the `maxHeartbeats` bumps can be removed.

### (b) DONE (2026-10-18): full successor correspondence

`Modular/ProfileMono.lean` now also has:
* `localDenseRelabel` + `step_rank_localRelabel_lt` (strict monotonicity of the
  global→local rank re-densification on `step` ranks; fresh `poolSize+n` fixed);
* `prune_slice_relabel_step` — `(prune (step toComponentLocal x)).slice` is the
  `toComponent` one relabelled by `localDenseRelabel`
  (`step_map_relabel` + `prune_slice_relabel`);
* `settledSpecLocal` — `settledSpec` pulled back along `localDenseRelabel`;
* `hcomp_toComponentLocal_profile` — the full correspondence
  `(hcomp (toComponentLocal) x (settledSpecLocal …)).rankProfileOf q _ =
   ((finalComp … i).toRankTupleLocal).rankProfileOf q _`,
  chaining `hcomp_map_relabel_profile` (local↔global) with
  `hcomp_toComponent_profile` (global↔modular).  It takes `hρ` (monotonicity of
  `localDenseRelabel` on `k ::` the global pruned ranks, to be supplied from the
  terminal regime); the `hqMid` bridge is derived internally from
  `hcomp_Qt_eq_of_mergeNormSlice_eq` (the `Qt`-equality brick, also added).

### DONE (2026-10-18): `hstep_mono` assembly brick

`Modular/TerminalRegime.lean` (leaf module) proves `profileLEk_finalComp`:
for a settled tuple `i` and `q` in `p`'s reduced successor,
`profileLEk K (((finalComp …).toRankTupleLocal).rankProfileOf q _)
 (rankProfile ((comps i).toComponentLocal …) p)` (the RHS is in `Soundness`
form; convert with `rankProfile_eq_rankTuple` + `toComponentLocal_toRankTuple`
at the use site).  It composes `step_profile_mono_spec` with
`hcomp_toComponentLocal_profile` via `profileLEk_congr_left` and the profile-API
bridges, at the **default** heartbeat limit.  Remaining: discharge its
terminal-regime hypotheses (`hsub`/`hSnew`/`hbig`/`hlen`/`κ`/`hmono`/`hρ`/`K`/
`hdom`/`hkt`/`hquiet`/`hdensity`) and wire it into `hmono_step`.

### NEXT

### Terminal-regime design (chosen from the thesis)

`optimizations.tex` (proof of the main theorem) splits into the two directions:
* **Soundness** (`w ∈ L(A) ⇒ w ∈ L(B)`): the accepting run `ρ` stays in some
  closed SCC `C ⊆ prt i` from time `j` on, so its states are in tuple `i` from
  then on; `relocate` "cannot make the rank-profile of states along the run worse
  after time j, as it only does this during transitions between different SCCs
  handled by different tuples"; then **apply `lem:nba_to_dpa` to the tuple
  sequence `t_{i,k}`**.
* **Completeness**: the most-important rank is green i.o. / red f.o., so it is
  carried by one tuple `i` from some `j`; then König + `lem:dpa_to_nba` on
  `t_{i,k}`.

**Chosen interface:** use *`PrtStable`* = "the run stays in `σ.prt i` from `N`
on" (the `C ⊆ prt i` settled-SCC condition), and reduce to the base
`lem:nba_to_dpa`/`hmono` applied to the suffix of the run starting at `N`
(re-indexed).  Do **not** use `QtClosedAt`/`SettledAt` for soundness (those are
the `r = 0` completeness predicates).  The remaining formal core is exactly the
thesis's "`relocate` cannot worsen the run's profile": the run's lineage lies in
tuple `i` and its states are never relocated out, while newly relocated sets get
fresh ranks (handled via `hbig`/`hρ`/the cut, i.e. they sit above the relevant
rank-profile prefix).  So `hsub`/`hSnew` in `settledSpec` should be derived from
`PrtStable` + the SCC-preserving partition, not assumed for the whole tuple.
DONE: `PrtStable` + `tracked_of_prtStable` (tracked in tuple `i` from `N`).
**Precise remaining gap:** `relocatedComp i` always appends the (possibly empty)
`Snew` set as the rightmost position with the *fresh* rank `t.poolSize + i`
(`Modular/State.lean:800–814`).  The current `settledSpec` assumes `hSnew = ∅`
so `prune` drops it; in a general SCC-preserving partition other tuples' states
can be relocated into `prt i` (`Snew ≠ ∅`).  The thesis handles this via "new
sets get fresh ranks above all current ranks", so they lie **above the cut `K`**
and do not affect the run's `K`-cut profile.  DONE so far: `PrtStable` + `tracked_of_prtStable`; `mPruneOf_slice_general`
(the settled prune bridge with `Snew` allowed); `pruneWalk_append_nonempty_sliceRev`
and `prune_snoc_nonempty_slice` (a non-empty trailing entry lands at the end of
the pruned slice).

DONE: `normalize_append_of_lt` (`normalize (ps ++ [e]) = normalize ps ++
[⟨e.s, |ps|⟩]` for `e.r` above all `ps` ranks, distinct `ps` ranks).

DONE (a): `RankTuple.snoc` + `snoc_parent` + `snoc_walkUp` + `snoc_rankProfile`
(appending a max-rank position leaves `parent`/`walkUp`/`rankProfile` of earlier
positions unchanged).

DONE (b): `MergeSpec.restrictPrefix` + `iUnion_fin_succ` + `mergedEntry_restrict`
(the appended entry never joins a group strictly below the last position's
group); `mergeSlice_restrict` (under `hsep : grpMax_prefix + 1 = grp last`,
`mergeSlice (ps ++ [e]) σ = mergeSlice ps (σ.restrictPrefix hne) ++ [lastGroup]`);
`mergedEntry_eq_of_single_group` + `mergedEntry_last_eq_e` (the last group is
exactly the appended entry); `mergeSlice_ranks_lt_of_big`; and the composition
`normalize_mergeSlice_restrict`:
`normalize (mergeSlice (ps ++ [e]) σ) =
 normalize (mergeSlice ps σr) ++ [⟨e.s, (mergeSlice ps σr).length⟩]`
(for distinct `ps` ranks, all `ps` ranks `< e.r`).

DONE (prune/merge decomposition with non-empty `Snew`):
`mPruneOf_slice_general_relabel`
(`(mPruneOf … i).slice = ((prune baseStep).slice).map φ ++ [⟨Snew, poolSize+i⟩]`
for `Snew.Nonempty`, no `hbig` needed); `mergeSlice_restrict_last`
(`mergeSlice (ps++[e]) σ = mergeSlice ps σr ++ [e]` under `hsep`);
`mergeSlice_restrict_unrelabel` (composes the former with
`mergeSlice_unrelabel_map_relabel`); and `rankShift_append_of_big`.

Remaining (c):
1. State/prove `mergedSlices_eq_map_relabel_general` by transporting
   `mPruneOf_slice_general_relabel` into
   `mergeSlice_restrict_unrelabel`, yielding
   `mergedSlices … i = (mergeSlice baseStep σr).map φ ++ [⟨Snew, poolSize+i⟩]`
   with `σr := ((σg).restrictPrefix hprefix).unrelabel hmono hκ`
   (needs `hsep` for the chosen spec, to be discharged from the rank order:
   `Snew.r = poolSize+i` is above all base ranks, so it starts a new top group).
2. Connect to `toRankTupleLocal` via `rankShift_map_eq_normalize` /
   `rankShift_append_of_lt` / `rankShift_append_of_big`.  DONE bridge:
   `toRankTupleLocal_rank_val_eq_normalize` (a local view's rank is
   `normalize`'s dense rank of the pre-slice).  **Canonical dense
   `RankTuple` builder:** `preSliceToRankTuple` (`ComponentOf.lean`) builds a
   `RankTuple Q ps.length` from a normalized pre-slice.  Plan: build
   `TS := preSliceToRankTuple (normalize (mergeSlice base σr))`,
   `TE := preSliceToRankTuple (normalize (mergeSlice ext σg))`; case (B) ⇒
   `TE = TS.snoc e.s ⟨|base|,_⟩` (`normalize_mergeSlice_restrict` +
   `eq_snoc_of_fields`) ⇒ `snoc_rankProfile`; case (A) ⇒ same ranks ⇒
   `rankProfile_cast_eq`; then bridge to `toRankTupleLocal (finalComp)` via
   `toRankTupleLocal_rank_val_eq_normalize`/`rankProfileOf_cast_eq`.
   DONE general tool:
   **DONE (dense case B):** `preSliceToRankTuple_profile_append` (`9d352f7`,
   raw form with explicit side conditions, using `getElem_congr_coll`,
   `snoc_rankProfile`, `rankProfile_cast_eq`) and its normalized bridge
   `preSliceToRankTupleNormalize_profile_append` (`1b024bd`).  With
   `normalize_append_of_lt`, appending a fresh above-all entry leaves every
   existing position's `rankProfile` unchanged.
   **Remaining concrete work (state-level bridges + assembly):**
   `hcomp_rankProfileOf_eq` (`b7ac059`) is DONE.  The analogous
   `finalComp_rankProfileOf_bridge` needs, for `rankProfileOf_cast_eq`:
   `har := (toRankTupleLocal).arity = (preSlice).arity` (via
   `MComponent.toRankTupleLocal_arity` + `preSliceToRankTupleNormalize_arity` +
   `normalize_length`); `hsets a` proved by `change`-unfolding
   `(toRankTupleLocal).sets a` to `(mergedSlices.get ⟨a.val, _⟩).s` and
   `(preSlice).sets (Fin.cast har a)` to `((normalize mergedSlices).get
   (Fin.cast har a)).s` then `normalize_get_s` + `Fin.ext`; `hrank a` via
   `toRankTupleLocal_rank_val_eq_normalize'` + `preSliceToRankTupleNormalize_rank_val`
   + `hnorm` (from `finalComp_toPreSlice_eq_map_relabel` + `normalize_map_relabel`)
   + `Fin.ext`.  Then concrete `σg'`/case-split assembly.
   **Resolution of the arity note:** the case lemmas already give *exact*
   profile equalities (at the appropriate indices), so the K-cut comparison is
   immediate via `profileLEk_of_eq` (`5f71351`) — no `kcut_append` needed.
   **KEY structural note for the final assembly:** case B (`hsep`) has
   `ext.arity = base.arity + 1` (new group), case A has `ext.arity = base.arity`
   (joined group).  There is no single position-index convention unifying them;
   the final statement must be the **`profileLEk` (K-cut)** comparison (which
   tolerates the extra max-rank position), matching `profileLEk_finalComp_general`.
   Both case lemmas already give the *exact* profile equality, so the K-cut
   follows by `profileLEk_of_eq`/congruence.
   **DONE (case-B merged profile):** `mergeSlice_append_profile_B` (`19776ec`):
   under `hsep`, the base merge's profile equals the extended merge's profile,
   via `preSliceToRankTupleNormalize_profile_append` + `rankProfile_congr`.
   **DONE (relabel invariance):** `normalize_mergeSlice_map_relabel` (`4f4c5b4`)
   and `mergeSlice_map_relabel_profile_eq` (`da9b5f6`): normalizing/merging the
   relabeled base slice equals the base merge's normalized profile.
   **Remaining concrete composition (mirrors `mergedSlices_eq_map_relabel`):**
   `mergedSlices = mergeSlice (base.map φ ++ [⟨Snew, poolSize+i⟩]) σg'`
   (`mergedSlices_eq_mergeSlice_general` `2d34b1b`), then case split:
   - **B** (`hsep : (σg'.restrictPrefix).grpMax + 1 = σg'.grp last`):
     `mergeSlice_restrict_last` gives `= mergeSlice (base.map φ) σr' ++ [e]`;
     `mergeSlice_append_profile_B` gives
     `mergeSlice (base.map φ) σr'.profile = mergedSlices.profile`.
   - **A** (`hjoin : σg'.grp last = (σg'.restrictPrefix).grpMax`):
     `mergeSlice_profile_of_join`.
   then `mergeSlice_map_relabel_profile_eq` (`σr'.unrelabel = settledSpecGeneral`)
   to reach `mergeSlice baseStep settledSpecGeneral`.
   Side conditions from `mergeSlice_pairwise_disjoint` (hdj_*),
   `mergeSlice_ranks_nodup` (hnodup), `Relocate.Snew` disjointness (hdisj),
   and `hbig`.
    **DONE (case-B decomposition):** `mergedSlices_eq_map_relabel_general`
    (`5471e47`): under `hsep`, `mergedSlices = mergeSlice (base.map φ) σr' ++
    [⟨Snew, poolSize+i⟩]` (via `mergedSlices_pos` + `mPruneOf_slice_general_relabel`
    + `mergeSlice_restrict_last`).
    **UPDATE (2026-10-20) — case-B composition done the *decomposed* way.**  The
    first attempt at a monolithic `mergedSlices_profile_of_general` (a dozen
    inlined side conditions) hit Lean parse errors and was reverted.  Replaced by
    small composed lemmas (per the "no proofs-from-hell" rule):
    - **DONE (side-condition extraction):** `normalize_pairwise_disjoint_of` /
      `normalize_rank_ne_of` / `normalize_rank_lt_of` — the three normalized side
      conditions, derived once from a single `hdj`; `preSliceToRankTupleNormalize`
      now *calls* them (def refactored, proof irrelevance keeps the `rfl`-based
      `preSliceToRankTupleNormalize_def` valid).  Callers now supply only `hdj`.
    - **DONE (generic case-B / B1):** `profile_append_right_of_eq` — from a
      decomposition `m = ps ++ [e]` (taken as a hypothesis, so the structural
      `mergedSlices_eq_map_relabel_general` hypotheses stay out of the signature)
      plus `hdj_*`/`hinj`/`hdisj`/`hbig`, conclude `profile(m) idx = profile(ps) j`
      for `(idx : ℕ) = (j : ℕ)` (the `hidx`-by-value interface; see the gotchas
      section).  Proof is `subst` + `preSliceToRankTupleNormalize_profile_append`.
    - **DONE (B2):** `profile_map_relabel_normalize` (`b2a8591`) — the
      `preSliceToRankTupleNormalize`-level wrapper of
      `mergeSlice_map_relabel_profile_eq` (via `change`-unfolding to the raw form
      + the extractors; the cast is `congrArg List.length
      (normalize_mergeSlice_map_relabel …)`, which typechecks because
      `preSliceToRankTupleNormalize_arity` is `rfl`).
    - **DONE (generic case-B composition):** `profile_of_decomp_map_relabel`
      (`b2a8591`) — `B1.trans B2`, fully generic in `m`/`base`/`φ`/`σr'`/`e` with
      the decomposition `m = mergeSlice (base.map φ) σr' ++ [e]` as a *hypothesis*
      (so the structural `mergedSlices_eq_map_relabel_general` hypotheses stay out
      of the signature).  **KEY: this subsumes the concrete
      `mergedSlices_profile_of_general`** — `settledSpecGeneral` is *defined* as
      `((… ▸ σs.choose …).restrictPrefix …).unrelabel hmono hκ`, so the generic
      RHS `mergeSlice base (σr'.unrelabel hmono hκ)` is already
      `mergeSlice base settledSpecGeneral` by definition.  No monolithic concrete
      lemma is needed.
    - **DONE (discharge helpers):** `pairwise_disjoint_fin` + `inj_ranks_of_nodup`
      (`c55d52e`, bridge the existing `mergedSlices_pairwise_disjoint` /
      `mergeSlice_ranks_nodup` facts to the `Fin`-indexed `hdj_*`/`hinj_*`
      hypotheses) and `pairwise_disjoint_map_relabel` (`c603e4d`, relabel
      preserves sets hence disjointness).
    - **Inputs vs internal side conditions (from the settled-case template
      `hcomp_toComponent_profile`):** `hbig`/`hmono`/`hκ`/`hsub`/`hsep` are
      terminal-regime *inputs* (already taken by `settledSpec`/`settledSpecGeneral`);
      the internal side conditions `hdj_ms`/`hinj_rel` are free
      (`mergedSlices_pairwise_disjoint`, `mergeSlice_ranks_nodup`),
      `hdj_rel`/`hdj_base` come from base pairwise-disjointness
      (`prune_slice_pairwise_disjoint` + `pairwise_disjoint_map_relabel`), and
      `hdisj` (Snew disjoint from merged sets) needs `Snew ⊆ Wi` + merged sets
      `⊆ ⋃` base sets `⊆ Wiᶜ`.
    - **DONE (case-A generic composition):** `profile_of_join_map_relabel`
      (`f98751d`) — `mergeSlice_profile_of_join` + B2, with the `hidx`-by-value
      interface (applying `mergeSlice_profile_of_join` at `idx` *directly* so its
      LHS matches the goal syntactically — no fragile `rw` on the cast index).
    - **DONE (state-level lifts):** `rankProfileOf_append_right` (`33d3292`,
      state-level B1), `rankProfileOf_map_relabel` (`080c216`, state-level B2),
      and `rankProfileOf_decomp_map_relabel` (`e53a22e`, state-level case-B
      composition `state-B1.trans state-B2`).  Each lifts the position-level
      lemma to `rankProfileOf q` via `RankTuple.rankProfileOf_eq_of_mem` (which
      takes the `RankTuple` *explicitly* as its first arg) plus the set-membership
      correspondence (`change`-unfolding `.sets` + `getElem_congr_coll` through
      `normalize_append_of_lt` / `normalize_mergeSlice_map_relabel`).
    - **Remaining (the general `hcomp_toComponent_profile`, `Snew ≠ ∅`):**
      state-level chain
      `(hcomp base settledSpecGeneral).rankProfileOf q`
      `= preSlice(mergeSlice base settledSpecGeneral).rankProfileOf q`
      (`hcomp_rankProfileOf_eq`) `= preSlice(mergedSlices).rankProfileOf q`
      (`(rankProfileOf_decomp_map_relabel …).symm`, with `m := mergedSlices`,
      `hdecomp := mergedSlices_eq_map_relabel_general …`;
      `σr'.unrelabel = settledSpecGeneral` by def) `= finalComp.rankProfileOf q`
      (`finalComp_rankProfileOf_bridge`).  **DONE (membership bricks):**
      `Qt_map_relabel_merge` (`58bca9c`, prefix `Qt` = base-merge `Qt`, so
      `hq_rel` follows from `hq_base` — *no* append/`Snew` `Qt` split needed) and
      `exists_sets_of_mem_Qt` (`f19d419`, position-finding: `q ∈ Qt → ∃ j, q ∈
      sets j`, giving `hqj`).  **Remaining discharge (modular-specific):**
      - `hbig` (`∀ e' ∈ mergeSlice (base.map φ) σr', e'.r < poolSize+i`): from
        the `settledSpec` `hbig` *input* (base-step relabeled ranks `< poolSize+i`)
        via prune-slice `⊆` step + `mergeSlice_ranks_lt_of_big`.
      - **DONE (`hdisj`, case B):** `Snew_disjoint_mergeSlice_baseRelabel`
        (`0f04471`) — the route is `Snew ⊆ (comps i).Qtᶜ` (`Snew_subset_compl_Qt`
        `981a687`, NOT `Wi`: both `Snew` and base sets sit in `Wiᶜ`, so `Wi` is
        the wrong complement) with merged sets `⊆ ⋃` base sets
        (`mergeSlice_get_s_subset_iUnion` `ddc0f75`) `⊆ ⋃` base-relabel sets
        `⊆ ⋃` step sets (`prune_slice_entry_s_subset`) `= ⋃ (mStep comps
        i).toPreSlice` sets (`mStep_comps_eq_relabel`) `= (mStep comps i).Qt`
        (`toPreSlice_Qt`), composed in `iUnion_baseRelabel_sets_subset_Qt`
        (`7a34f82`).
      - **DONE (`hbig`, case B):** `hbig_map_relabel_of_map_relabel` (`7e96ac2`)
        — the `settledSpec` `hbig` input (base-step relabeled ranks `< poolSize+i`)
        transfers across the prune-slice ranks subset (`prune_slice_ranks_subset`)
        to `base.map φ`, then `mergeSlice_ranks_lt_of_big` lifts to the merge.
      - **DONE (pairwise/nodup discharge):** `hdj_ms` from
        `mergedSlices_pairwise_disjoint` + `pairwise_disjoint_fin`; `hdj_rel` /
        `hdj_base` from `mergeSlice_pairwise_disjoint` + `prune_slice_pairwise_disjoint`
        (+ `pairwise_disjoint_map_relabel` for the relabeled one); `hinj_rel` from
        `mergeSlice_ranks_nodup` + `inj_ranks_of_nodup`.
      - **DONE (the general `hcomp_toComponent_profile`, case B):**
        `hcomp_toComponent_profile_of_sep` (`a98f763`) — the full chain
        `(hcomp base settledSpecGeneral).rankProfileOf q hq1`
        `= preSlice(base).rankProfileOf q hq_base` (`hcomp_rankProfileOf_eq`)
        `= preSlice(mergedSlices).rankProfileOf q hq_m`
        (`(rankProfileOf_decomp_map_relabel …).symm`) `= finalComp.rankProfileOf q`
        (`finalComp_rankProfileOf_bridge`), with all side conditions discharged
        (`hinj_rel` via `relabel_ranks_injective` + `prune_ranks_nodup` +
        `step_ranks_nodup_gen`; `hbig_merge` via `mergeSlice_ranks_lt_of_big` with
        explicit `e`; `hdisj`/`hbig`/pairwise as above) and the `Qt` transports
        (`hcomp_Qt_eq_preSlice` `3258de6`, `finalComp_Qt_eq_preSlice` `b9ed0a6`,
        `hq_rel` via `Qt_map_relabel_merge`, `⟨j, hqj⟩` via `exists_sets_of_mem_Qt`).
        The one hard blocker was the `rw [hsg]` whnf-timeout on the `▸`-transported
        spec — solved by using `σr'.unrelabel` uniformly + defeq bridging (see the
        gotchas section).
      - **DONE — case A state-level machinery (`Snew` joins the top prefix
        group, `hjoin`):** `mem_prefix_merge_of_mem_join` (`c431106`, the set
        correspondence: `q ∈ join-merge ∧ q ∉ Snew → q ∈ prefix-merge`, uniform via
        `mem_mergedEntry_s`), `rankProfileOf_join` (`69909d2`, state-level join
        invariance), `rankProfileOf_join_map_relabel` (`bb0b3ce`, `join.trans B2`),
        plus `get_singleton` + `ranks_injective_append_of_lt` (`346fd6c`, the
        ℕ-indexed append rank injectivity — used for the join's `hinj`).
      - **DONE — `hcomp_toComponent_profile_of_join` (the case-A assembly,
        mirror of `…_of_sep`):** (`3e2d29a`).  The `whnf` timeout was resolved by
        (i) simplifying the generic composition `rankProfileOf_join_map_relabel`
        to drop its redundant `hdj_join` (after `subst hdecomp`, `hdj_m` *is* the
        join merge's disjointness) and (ii) writing the appended list `bapp` as a
        single `let` reused in `hinj`/`hlen` (no fragile inline re-nesting, no
        `hdecomp ▸`).  Diagnostics had shown ~210k `MComponent.toComponent`
        unfolds from zeta-unifying an inline `(base.map φ)++[e]` against the
        `▸`-transported `σg`; the `let bapp` + dropped `hdj_join` avoid that.
        **Both case-A and case-B `hcomp_toComponent_profile` (`Snew ≠ ∅`) are now
        proven.**
      - **DONE — local-dense general bridges + K-cut bricks:**
        `settledSpecLocalGeneral` (`1f6a494`, the local-dense pull-back of
        `settledSpecGeneral`), `hcomp_toComponentLocal_profile_general_{sep,join}`
        (`858c026`, via `hcomp_map_relabel_profile` + `…_of_sep`/`…_of_join`,
        taking the case as an input — no internal split, avoiding the `▸`-whnf),
        and `profileLEk_finalComp_general_{sep,join}` (`0805341`, mirroring
        `profileLEk_finalComp` with `step_profile_mono_spec` +
        `settledSpecLocalGeneral` + the local bridges).
      - **DONE — per-step case-split enabler:** `grp_last_gap` (`288b976`):
        `σr'.grpMax ≤ σg.grp last ∧ σg.grp last ≤ σr'.grpMax + 1` for an
        *abstract* `MergeSpec`, via `mono` + `noSkip` (+ `grpMax`/`restrictPrefix`
        defs).  Combined with `omega` this yields `hjoin ∨ hsep` **without**
        reducing the `▸`-transported spec (`omega` treats `σg.grp last` as an ℕ
        atom).  Tactic gotcha in this lemma: the `Fin` index `⟨ps.length-1, ・⟩`
        makes `rw [hlen]` fail with "motive not type correct" — use `by change
        <val-form>; omega` instead (and `Nat.sub_add_cancel hne` for `(n-1)+1`).
      - **Then (final assembly) — `hstep_mono_general` recipe (bridges verified):**
        discharge `hmono_step`/`hmono`'s `hstep_mono` (per step `n`, `∀ p,
        u(n+1) ∈ reducedSucc c_n p (w n) → profileLEk k (profileAt (n+1))
        (rankProfile c_n.toRankTupleLocal p)`).  With `s := mRun … n`,
        `c_n := s.comps i`, `x := w n`, `dec := ambientDec Q`, `q := u(n+1)`:
        - LHS bridge: `profileAt (n+1) = finalComp.toRankTupleLocal.rankProfileOf
          q` via `MacroState.mRun_succ` + `mTransition.comps` (`= finalComp …`)
          (`Transition.lean:845`).
        - RHS bridge: `Soundness.rankProfile (c_n.toComponentLocal) p =
          RankTuple.rankProfile c_n.toRankTupleLocal p` via
          `rankProfile_eq_rankTuple` + `toComponentLocal_toRankTuple` (`rfl`,
          `Transition.lean:289`).
        - Case split: `have hgap := grp_last_gap σg hprefix; rcases (by omega :
          σg.grp last = grpMax ∨ σg.grp last = grpMax+1)`; dispatch to
          `profileLEk_finalComp_general_sep`/`_join` (σg abstract ⇒ no `▸`-whnf).
         - **DONE — `hq_qt` brick:** `reducedSucc_subset_hcomp_Qt` (`7236f45`):
           `q ∈ reducedSucc c p x ⟹ q ∈ (hcomp c x σ).Qt`, via
           `reducedSucc ⊆ ⋃ step` (leftChild/rightChild = reducedSucc) +
           `prune_preserves_union` (prune drops only empties) +
           `mergeSlice_union` + `normalize_preserves_union` +
           `RankTuple.Qt`/`hcomp_arity_eq`.  So the `hq_qt` input of
           `profileLEk_finalComp_general` is now dischargeable.
      - **DONE — modular densification (obligation #1):** `pruned_ranks_dense_of_lt_k_below`
        (`e50d520`) — a below-`k` variant of `pruned_ranks_dense_of_lt_k` (only
        density up to `k` needed, since `toComponentLocal` has a rank gap above
        the cut); `rankShift_surj` (`a44868e`) — `rankShift` is onto
        `0..length-1` on a `Nodup` rank list (injective-image/cardinality);
        `toComponentLocal_rank_surj` (`6afe9da`) — `toComponentLocal`'s ranks are
        exactly `0..arity-1`; and `hquiet_hdensity_of_domRank` (`fcc62fa`) —
        bundles `hquiet` and `hdensity` for the modular step.  **So the
        `hquiet`/`hdensity` inputs of the `profileLEk` bricks are now
        dischargeable (with `hdom` and `hk_arity` from the terminal regime).**
      - **Remaining — final wiring only (no new mathematics):** assemble
        `hstep_mono_general` from `reducedSucc_subset_hcomp_Qt` (`hq_qt`),
        `hquiet_hdensity_of_domRank` (`hquiet`/`hdensity`), `grp_last_gap` (case
        split), the `profileAt (n+1) = finalComp.toRankTupleLocal.rankProfileOf q`
        bridge (`MacroState.mRun_succ` + `mTransition.comps`) and the
        `Soundness.rankProfile = RankTuple.rankProfile` bridge
        (`rankProfile_eq_rankTuple` + `toComponentLocal_toRankTuple`), dispatching
        to `profileLEk_finalComp_general_{sep,join}`; then `hmono` → modular
        soundness (apply base `lem:nba_to_dpa` to the tuple sequence).

        **DONE (c2a225f):** `hstep_mono_general` is proved and quality-clean
        (0 warnings).  `grp_last_gap` was **generalized** to take the
        appended-entry index `i` and `(i:ℕ) = ps.length`, eliminating the
        `Fin`-proof-term mismatch that blocked `omega` (both the gap and the
        case split now share one index atom).  Assembly: `hq2` via
        `mRun_tracks`+`mRun_succ`; `hq_qt` via `reducedSucc_subset_hcomp_Qt`;
        `hquiet`/`hdensity` via `hquiet_hdensity_of_domRank`; case split via
        `grp_last_gap`; dispatch to `profileLEk_finalComp_general_{sep,join}`;
        RHS bridge via `rankProfile_eq_rankTuple`+`toComponentLocal_toRankTuple`.

        **DONE (170fbfa, 9988435, 1480f38):** `mState` abbrev (readable
        signatures); `StepRegime` bundle (union of both variants' per-step
        hypotheses, as a `Type` since it carries `ks`); `hstep_mono_of_regime`
        (case-splits `Snew = ∅` via `profileLEk_finalComp` vs `Snew ≠ ∅` via
        `hstep_mono_general`, using `Set.eq_empty_or_nonempty`); `hmono_general`
        (feeds it into `MacroState.hmono`).  `mState_comps_sets_nonempty`
        (`StepRegime.hne`, `n ≥ 1`, via `finalComp_sets_nonempty`).

        **DONE (c7b43e8): `exists_mK_event`** — first half of the event conjunct:
        `∃ k, k < rankBound Q σ ∧ (∀ᶠ n, k ≤ mK_n) ∧ (∃ᶠ n, mK_n = k)`, via the
        generic `Soundness.exists_smallest_io_of_bounded` applied to `mK_n`
        (bounded: `mK_run_le` + `rankBound`).  Also added imports
        `Modular.Scc` (for SCCPreserving/mRun_final_tuple) and
        `Correctness.Soundness.RoomBound` to `Correctness.lean`.
        **CORRECTED PLAN (local-dense was the bug):** `toRankTupleLocal` /
        `toComponentLocal` / `localDenseRelabel` / `settledSpecLocal` are a
        dense-on-slice view matching the *base* `normalize`/`hcomp` (correct for
        the base, one tuple).  The modular `normalize` is **global**:
        `finalComp.rank = rankShift (allRanks …)` — a total order over ALL
        tuples.  The modular soundness profile MUST be `finalComp.toRankTuple`
        (global), i.e. `profileAtGlobal`.  The base `step_profile_mono_spec`
        yields a LOCAL `hcomp` profile, so global Step-1 must be proven directly
        on `finalComp`'s global ranks with the thesis argument:
        `normalize = rankShift(allRanks)` only reassigns ranks smaller, `merge`
        cannot lengthen the `k`-cut, `step` only extends/keeps/moves-left.
        Rebuild the soundness path (drop the local-dense detour):
        1. `profileAtGlobal` (DONE);
        2. global Step-1 `profileLEk k (profileAtGlobal (n+1)) (c_n global profile)`
           (needs a global `step_profile_mono`/`finalComp` rank-order lemma —
           the base `step_profile_mono_spec` is the template, with `rankShift
           allRanks` as normalize);
        3. global Steps 2–4 ⇒ `k ∉ mRed` (red `k` in any tuple shifts the run's
           global ranks); then event conjunct ⇒ `modular_language_of_event`.
        The local-dense `hstep_mono_general`/`profileLEk_finalComp*` remain valid
        statements but are NOT on the soundness path.

        **COMPLICATION (local→global transfer, historical):** `profileAt n =
        profileAtGlobal n |>.map (localDenseRelabel c_n)` where
        `c_n = (mRun … n).comps i`, and `c_n ≠ c_{n+1}`, so the relabel DIFFERS
        per step.  Hence global `profileLEk k` monotonicity/stability is NOT a
        naive image of the proven local relation (which is already cross-step
        with `φ` baked in).  The clean route is to state the analogue of
        `profileLEk_finalComp_general` / `hstep_mono_general` on
        `toRankTuple` (global) instead of `toRankTupleLocal` — i.e. re-run the
        TerminalRegime chain with the global view.  That is the remaining large
        block; the base pipeline's *scale-coherence* is in local-dense, so the
        global monotonicity must come from `finalComp.rank = rankShift(allRanks)`
        being a monotone image of the same `merged.r` order, with the cross-step
        relabel factored correctly (the `hκ : φ ks = mK` bridge handles this at
        the statement level).

        **DONE (8a7c8c1): `profileAtGlobal`** + `profileAtGlobal_eq_rankProfile`
        (`TerminalRegime.lean`) — the global-dense soundness profile
        (`MComponent.toRankTuple`, rank = `finalComp.rank = rankShift (allRanks)`,
        total order over all tuples).  `toRankTupleLocal.rank =
        localDenseRelabel c (c.rank ·)`, and `localDenseRelabel` is strictly
        increasing on the tuple's injective ranks, so `profileLEk` in
        global-dense and local-dense agree up to the cut relabel `ks = φ k` —
        the proven local `hmono_from`/stabilization therefore transfer to the
        global scale, while only the GLOBAL profile is shifted by a red rank in
        another tuple (Step 4).  **Next:** port Steps 3/4 onto `profileAtGlobal`
        (+ global `hmono`/`profileAtGlobal_hbounded`/stabilization), giving
        `k ∉ mRed` globally; then `mem_mGreen_of_mK_eq` ⇒ event conjunct ⇒
        `modular_language_of_event`.

        **ROOT CAUSE of the soundness red-killing gap (from re-reading
        `optimizations.tex` §145–255):** the thesis ranks **all sets in the
        whole macrostate in one total order** ("a ranking that totally orders
        all the sets regardless of the tuple… less important sets move up
        whenever a more important rank has a bad event").  A red rank `k` in
        *any* tuple shifts all ranks `> k` — **including the run's tuple** — so
        the base Steps 3/4 apply globally.  BUT the Lean `profileAt` uses
        `toRankTupleLocal` = **local-dense** (`toComponentLocal.rank =
        toRankTupleLocal.rank`, ranks compressed to `0..arity-1`); the
        local-dense compression is invariant to a red in another tuple, which
        is exactly why the `j ≠ i` case looked impossible.  **Fix:** run the
        soundness profile in the **global-dense** scale (`finalComp.rank =
        rankShift (allRanks …)`, `allRanks` = union over all tuples), i.e.
        define `profileAtGlobal` from a `RankTuple` with `rank = c.rank`
        (global), and port Steps 1–4 there (Step-1 monotonicity and
        stabilization transfer from the proven local versions via
        `profileLEk_map_of_strictOn`/`localDenseRelabel` + the global rank
        order).  Then red `k` in `j` shifts the run's global profile ⇒
        stabilization contradiction ⇒ `k ∉ mRed` globally.

        **DONE (8a44553, 94fb7f3):** `modular_language_of_event` — the full
        m-general language theorem `Accepts (mDPA) w ↔ Accepts nba w`, assembled
        modulo exactly TWO hypotheses: (a) the `mK`/`mGreen` event conjunct, and
        (b) the two completeness obligations.  `hSoundAnalysis` is discharged by
        `tailSound_of_event`; transfer by `accepts_of_tailSound`.  `profileAt
        _stabilizes` added.  The SOLE remaining soundness gap is the event
        conjunct's `k ∉ mRed` (global): the base `k_never_redσ` run-position
        argument only covers the run's tuple `i`; when the min event rank `k`
        (globally unique by `rank_disjoint`) lives in a non-run tuple `j ≠ i`,
        there is no `profileAt(j)`/stabilization — needs the thesis's
        multi-tuple step (open: does red `k` in `j≠i` force `mK < k`, or is the
        min-event tuple eventually the run's tuple?).

        **DONE (94fb7f3): `profileAt_stabilizes` (`TerminalRegime.lean`) — the
        modular k-cut is bounded (`bound = max (k+1) (max σ.m |Q|)`), so
        `profile_stabilizes` (generic) now applies to `profileAt`.  Remaining:
        the Step-3/4 engine (`step3_4_combinedσ` + `k_never_redσ` ported to
        `mK`/`mRed`/`profileAt`) ⇒ `k ∉ mRed` ⇒ `mem_mGreen_of_mK_eq` ⇒ event
        conjunct ⇒ `hSoundAnalysis` ⇒ `modular_complete`.

        **`profileAt_hbounded` recipe (DONE — historical):** put in
        `TerminalRegime` (has `profileAt`); `bound := max (k+1) (max σ.m (|Q|))`.
        Via `profileAt_eq_rankProfile` (`pos : Fin c.arity`,
        `profileAt = RankTuple.rankProfile c.toRankTupleLocal pos`);
        `kcut_length_le_of_pairwise_lt (RankTuple.rankProfile_strictly_increasing …)`
        for the length bound; `kcut_elements_mem` +
        `RankTuple.rankProfile_elements_lt_poolSize` (`r < (mRun n).poolSize`)
        for the element bound; poolSize bound = `σ.m` (n=0, `mInit`) or
        `≤ |Q|` (n≥1, `mTransition_poolSize_le_card`).  Then
        `profile_stabilizes` (generic) gives k-cut stability, and the Step-3/4
        engine (`Soundness/Main.lean:830+`) gives `k ∉ mRed`.

        **Remaining event piece (the last one):** `∀ᶠ n, mK_n = k → k ∈ mGreen_n`, i.e.
        `k ∉ mRed_n` eventually.  This is the base engine
        `Soundness/Main.lean:754–830+` (`k_never_red_packσ`) ported to the
        modular `mK`/`mRed`: regime kill (`poolSize_ge_k_eventuallyσ`) +
        `frozen_of_arity_geσ` + `profileAt_hboundedσ` + `profile_stabilizes`
        + the k-never-red engine (base Steps 3/4).  `mK_run_le`/`mK_le`/the
        profile infra (`hmono_from`, `profileAt`, `profileLEk`) are ready; the
        port needs the modular `poolSize`/`arity`-≥-k eventual bounds (analogues
        of `poolSize_ge_k_eventuallyσ`).  Once done: `mem_mGreen_of_mK_eq`
        finishes the event conjunct; `tailSound_of_event` ⇒ `hSoundAnalysis`;
        then `modular_complete`.

        **DONE (163d229): `tailSound_of_event`** — `Accepts nba w → ∃ i N,
        TailSound` now REDUCES to `SCCPreserving nba σ` + the event conjunct
        `∃ k, k < rankBound Q σ ∧ (∀ᶠ k ≤ mK) ∧ (∃ᶠ mK = k) ∧
         (∀ᶠ, mK = k → k ∈ mGreen)`.  Tracking comes from `mRun_final_tuple`
        (added `public import …Modular.Scc` to `Correctness.lean`, no cycle).
        So the LAST remaining soundness obligation is exactly the event
        conjunct for the accepting run (the base `exists_k_never_redσ` analogue
        for the modular `mK`/`mRed`/`mGreen`), then `modular_complete`.

        **GENERAL-`m` `TailSound` PLAN (from `tailSound_single` template,
        `Correctness.lean:1269`):** `m=1` uses `single_k_conjunct`:
        `exists_k_never_redσ` on `singleBase` → `k ≤ mK` ev., `mK = k` i.o.,
        `mK = k → k ∉ mRed`; then `hgen` via `mEvents` nonempty + `mK = k`.
        For general `m`, `mK = minⱼ domRankⱼ`, so do it **per tuple**: for each
        tuple `j` relate the modular tuple sequence to the base pipeline on its
        region (the `mRun_single_corr`/`single_mK_base` general analogue; needs
        `Snew = ∅` or the relocate-profile-invariance `hstep_mono_general`),
        get each `kⱼ` with `domRankⱼ ≥ kⱼ` ev. + `= kⱼ` i.o. + `kⱼ ∉ redⱼ`;
        then `k := minⱼ kⱼ` gives `mK ≥ k` ev. (`min` of eventually-≥), `mK = k`
        i.o. (tuple achieving min), and green when `mK = k` (that tuple's
        `domRank = k`, `k ∉ red` ⇒ green). Combine with `mRun_final_tuple`
        (tracking) ⇒ `TailSound`.

        **CUT CORE progress (5df65de):** `hmono_hρ_of_mem_step` — `hmono`+`hρ`
        follow from `ks ∈ (step …).map (·.r)` via `MComponent.step_rank_relabel_lt`
        + `localDenseRelabel_lt_of_mem_step`.  `φ` is injective (`< poolSize`
        ↦ identity, `≥ poolSize` ↦ `+offset`, regions don't collide), so `ks`
        (the `φ`-preimage of `mK`) is unique.  **Remaining cut bridge:**
        `mK ∈ mEvents → mK ∈ φ(step ranks)` (so `ks` is a step rank).  Events
        are ranks of `mPruneOf i.slice` = `(step i.slice).map φ` (Snew=∅) or
        `… ++ [Snew]` (Snew≠∅); `hbig` puts Snew above all relabeled step ranks,
        so `mK` (= min event) is a `φ`-image of a step rank whenever the event
        set is nonempty (accepting run ⇒ nonempty eventually); sentinel only
        when no event.  Then `hκ : φ ks = mK` by injectivity; `hdom`/`hk_arity`/
        `hkt` are the eventual facts from base `exists_k_never_redσ` (fixed
        `K := k`, `ks := φ⁻¹(mK)` per step).

        **SOUNDNESS ANALYSIS (`Accepts nba w → ∃ i N, TailSound`):** `TailSound`
        = (tracked accepting run) ∧ (event conjunct
        `∀ᶠ k ≤ mK` / `mK = k` i.o. / `k ∈ mGreen` when `mK = k`).
        Tracking conjunct is DONE via `mRun_final_tuple` (`Scc.lean`, uses
        `eventually_mem_prt_of_scc` + `mRun_tracks`, under `SCCPreserving`).
        Event conjunct: the single-setup template is `single_k_conjunct`
        (`Correctness.lean:1120`) which applies BASE
        `Soundness.exists_k_never_redσ` to `singleBase` and converts via
        `single_mK_base`/`single_mRed_base` — `mK(single) = domRank(base)`.
        GENERAL `m` has no such closed form; instead use `hmono_from`
        (non-increasing `profileLEk k`) + a modular **`regkill`** brick:
        `mK < k` ⇒ *strict* `profileLEk k` decrease (base `regkill_m_lt_k`
        analogue), so infinite descent forces `∀ᶠ k ≤ mK`; then `mK = k` i.o.
        and green from the accepting-run/profile-stabilization argument.
        **This modular `regkill` + event-conjunct is the remaining large piece.**

        **PROGRESS (through d594767, 3473fd8):** 7/14 `StepRegime` fields done
        + **`stepRegimeOf` constructor** (all structural fields derived from
        closed-`prt i` + totality; cut fields supplied like the base's
        `k`/`hdomrank_ge_k`) + **`hmono_from`** (iterate `hmono_step` from `N`,
        per-step data only for `n ≥ N`).  `hbig` turned out **derivable**:
        it uses the *base* `step` (no offset), whose ranks are `< poolSize+arity`
        (`step_ranks_lt`), and `φ` adds `offset i` with
        `offset i + arity ≤ totalArity`, so relabelled ranks are
        `≤ poolSize + totalArity ≤ stepPool + i` (`stepRegime_hbig`).  So the
        earlier "hbig may be false" note was wrong — it was the offset-shifted
        `MComponent.step` that misled; `settledSpec`'s `hbig` is about the base
        `step`.

        **Where `hmono`/`StepRegime` plug in:** `TailSound`'s event conjunct
        (`∀ᶠ n, k ≤ mK …`, `mK = k` i.o., `k ∈ mGreen` when `mK = k`) — a
        `mK < k` step gives a *strict* `profileLEk k` decrease, contradicting
        `hmono_from` (non-increasing profile) + no infinite ℕ descent.  This is
        the modular port of the base `regkill_m_lt_k` argument; the remaining
        analysis is `Accepts nba w → ∃ i N, TailSound`, i.e. (a) the run settles
        in tuple `i` (SCC-preserving partition ⇒ `PrtStable`, done via
        `tracked_of_prtStable`), (b) the `k`/`mK`/`mGreen` event facts above.

        **PROGRESS (through 84ade54):** 6/14 `StepRegime` fields done —
        `hsub` (closed-`prt i` + `tracked_subset` + `step_Qt`),
        `hpos` (`arity_pos_of_Qt_nonempty`), `hne` (`n≥1`,
        `finalComp_sets_nonempty`), `hne'`/`hprefix`
        (`prune_step_slice_nonempty`), `hlen` (`mergedSlices` falls back to `[]`
        when `¬ 0 < slice.length`, contradicting the tracked successor).

        **REMAINING fields:** `hne` at `n=0` (`mInit` sets = `start ∩ prt i`;
        needs `N ≥ 1`); `hbig` — the "Snew rank `stepPool + i` above all
        relabelled step ranks" property; note `φ` adds `offset i` to any rank
        `≥ poolSize`, and left-child step ranks are already `poolSize + offset i
        + k`, so `hbig` wants `2·offset i + k < totalArity + i` — a genuine
        setup property (may need the concrete `offset`/arity bound or to be an
        explicit soundness hypothesis).  `K`/`ks` core: `mK` is
        `sInf (mEvents …)` (fallback `stepPool + m + 1`); `ks` must be the
        preimage of `mK` under `φ` (injective on the relevant ranks) — needs the
        `mEvents`/green-red event structure.

        **ORIGINAL PROGRESS NOTE (8f3d656, 3038c23):** `hsub` is fully
        discharged from the closed-SCC condition: `MacroState.tracked_subset`
        (`(comps i).Qt ⊆ prt i`, a structure field!) + `prt i`-successor-closure
        give `mStep`-`Qt ⊆ prt i` (`mStep_Qt_subset_prt`, via `step_Qt`), hence
        `Wi = Qt \ prt i = ∅` and `hsub` (`mStep_hsub_of_closed`).  Also done:
        `hpos` (`mState_comps_arity_pos`), `hne` for `n ≥ 1`
        (`mState_comps_sets_nonempty`), `hne'`/`hprefix`
        (`prune_step_slice_nonempty`).  Remaining fields: `hbig`
        (`hbig_map_relabel_of_map_relabel`), `hlen` (`mPruneOf` slice
        nonempty), and the cut-design core (`hdom`/`hk_arity` are terminal
        assumptions like base's `hdomrank_ge_k`; `ks`/`hκ`/`hmono`/`hρ`/`hkt`
        derive from `mK`/`φ`/`localDenseRelabel`).

        **ORIGINAL ROADMAP — derive `StepRegime` from the run (`hd : ∀ n, StepRegime …`):**
        key missing invariant is `(mState n).comps i).Qt ⊆ σ.prt i` (the
        SCC-preserving partition: tuple `i` only tracks states in its region).
        Given it, `hsub` follows from `iUnion_baseRelabel_sets_subset_Qt`
        (`e.s ⊆ Qt ⊆ prt i`, and `Wi = Qt \ prt i`); `hne`/`hpos` from
        `mState_comps_sets_nonempty`/`arity_pos_of_Qt_nonempty`; `hbig` from
        `hbig_map_relabel_of_map_relabel`; `hdom` from
        `mK_le_mPruneOf_domRank`; `hlen`/`hprefix`/`hne'` from nonemptiness of
        the pruned step slice; `ks`/`hκ`/`hmono`/`hρ`/`hkt` from `mK`/`green`’s
        rank-image (choose `ks` as the base preimage of `mK` under `φ`, with
        `hκ` by `φ`-injectivity).  Then apply base `lem:nba_to_dpa` to the
        suffix run at `N`.

        **Historical (superseded):**
        1. `hmono_general`: feed `hstep_mono_general` (with `k := K`) into
           `MacroState.hmono` — the per-step terminal-regime bundle
           (`hpos hne hsub hneed hbig hlen hprefix ks hκ hmono hρ K hdom
           hk_arity hkt hne'`) becomes `∀ n, …` hypotheses.
        2. Derive that per-step bundle from `PrtStable` (the DONE bricks:
           `Snew_subset_compl_Qt`/`iUnion_baseRelabel_sets_subset_Qt` for
           `hsub`, `hbig_map_relabel_of_map_relabel` for `hbig`,
           `Snew_disjoint_mergeSlice_baseRelabel` for the merge disjointness,
           `mK_le_mPruneOf_domRank` for `hdom`, etc.).
        3. Apply base `lem:nba_to_dpa` to the suffix run at `N` (re-indexed).

        **Status (26e17ed, historical):** `profileAt_succ_eq_finalComp` is committed
        (`profileAt … (n+1) = RankTuple.rankProfileOf (finalComp …).toRankTupleLocal (u(n+1))`,
        proved `rfl`; `rw [mRun_succ]` hits a dependent motive).  The
        `hstep_mono_general` assembly was drafted and compiles down to **one
        blocker**: `hcase : grp last = grpMax ∨ grpMax+1 = grp last` by `omega`
        fails because `grp_last_gap`'s internal `last` index
        `⟨ps.length, by simp⟩` and the hcase's `⟨(map(s.comps i)).length, by simp⟩`
        have **different Fin proof terms**, so omega treats `↑(σg.grp ·)` as two
        atoms.  Fix: bridge with `Fin.ext rfl` (or `set`/`generalize` the
        pre-slice `ps` before calling `grp_last_gap` so the indices share a
        proof term).  All other fixes are known: `reducedSucc_toComponentLocal ▸ hp`
        (not `rw`; target already shows the local form); wrap `c`-dependent args
        in `(by simpa [c] using …)` (the `let c := s.comps i` is not
        zeta-reduced by `exact`); `hR` via `(rankProfile_eq_rankTuple …).symm`.
   **DONE (state-level bridges):** `hcomp_rankProfileOf_eq` (`b7ac059`, hcomp
   side) and `finalComp_rankProfileOf_bridge` (`a7416e7`, finalComp side, via
   raw form `cc99f2b` + `preSliceToRankTupleNormalize_eq_raw`).  The key was the
   `rfl`-based `sets` reduction (`finalComp_toRankTupleLocal_sets_apply`
   `e8ccb5c`) and `getElem_congr_coll` for `hnorm` (avoiding `rw` on the
   `.arity`-sensitive slice).
   **DONE (finalComp bridge):** `finalComp_toRankTupleLocal_profile_bridge`
   (`6f05e9f`): `toRankTupleLocal (finalComp …)`'s profile at a position equals
   `preSliceToRankTupleNormalize (mergedSlices …)`'s profile (combining Step 1
   `27dd25e`, Step 2 `af7db49`, `finalComp_toPreSlice_eq_map_relabel` `bed2c94`,
   `normalize_map_relabel`; explicit `Fin.cast` ascriptions were the key).
   **DONE (case-A merged application):** `mergeSlice_profile_of_join` (`39edb26`):
   if the appended entry joins the top prefix group, the merged slices' profiles
   agree (instantiates `preSliceToRankTupleNormalize_profile_of_ranks_eq` with
   `mergeSlice_ranks_eq_of_join` + `mergeSlice_ranks_nodup`).  Both cases now
   hold at the `mergeSlice` level; remaining is the `finalComp` bridge and the
   general `hcomp_toComponent_profile` assembly.
   **DONE (generic equal-ranks profile lemma):**
   `preSliceToRankTuple_profile_of_ranks_eq` (`f06c160`) and its wrapper
   `preSliceToRankTupleNormalize_profile_of_ranks_eq` (`4c65a12`): equal
   (distinct) rank lists ⇒ equal normalized `rankProfile` at corresponding
   positions.  With `normalize_map_ranks_congr` (`144175e`) this closes case
   (A) at the profile level.  Both profile cases are now done:
   (B) append `9d352f7`/`1b024bd`; (A) equal-ranks `f06c160`/`4c65a12`.
   **DONE (case A, rank level):** `mergedEntry_rank_restrict` (`4f8fa4c`: merged
   rank of a prefix group unchanged by an appended max-rank entry, both cases,
   via `mergedEntry_rank_mem` + `sInf_insert_of_le`) and
   `mergeSlice_ranks_eq_of_join` (`34c8865`: if the appended entry joins the top
   prefix group, the whole merged rank list is unchanged).
   **Dense case-(B) lemma — attempted, observed cast fixes for resumption:**
   state `hrank` with `j : Fin (normalize (ps++[e])).length` (never `.arity`);
   for `Fin.cast hBar ⟨j, hj⟩` use `⟨j, by rw [← hBar]; exact hj⟩`; qualify
   `RankTuple.snoc_rank_castSucc`/`RankTuple.snoc_rank_last`; introduce
   `hsnocAr : (B.snoc …).arity = (normalize ps).length + 1` and
   `hlenT' := hlenT.trans hsnocAr.symm`, then use `Fin.cast hlenT'` (the `snoc`
   index is at `(B.snoc …).arity`, not `+1`); use `change` rather than `show`;
   the final `Fin.cast_cast`/`Fin.cast_eq_self` reassociation must be applied to
   the exact `Fin.cast (hEar.trans hlenT') (Fin.cast …)` form.
   `RankTuple.eq_snoc_of_fields` (+ `snoc_sets_last`, `snoc_rank_last`) turns
   value-level `arity`/`sets`/`rank` data (with `Fin.cast` through a
   propositional arity equality) into `T' = T.snoc …` via `Fin.heq_fun_iff`
   (no dependent elimination).  Remaining: instantiate it for the modular
   `toRankTupleLocal`s — prefix `sets`/`rank` unchanged
   (`mergeSlice_restrict` / `rankShift_append_of_lt` /
   `toRankTupleLocal_rank_val_eq_normalize`), last `sets = Snew`, last `rank`
   = the fresh max (`rankShift_append_of_big`) — giving
   `toRankTupleLocal (… ++ Snew) = (toRankTupleLocal …).snoc Snew.s fresh`;
   then `snoc_rankProfile` gives the `K`-cut profile invariance.
3. Re-prove `settledSpec`/`hcomp_toComponent_profile` with `Snew ≠ ∅` (only
   `K < poolSize + i`), and wire into `hstep_mono` via `profileLEk_finalComp`.
   **Important:** `hsep` (Snew forms its own *last* merged group) can FAIL when
   the base slice has quiet (`≥ mK`) positions that merge into the same top
   group as `Snew`.  Then `mergeSlice_restrict`/`normalize_mergeSlice_restrict`
   (full-profile tools) do not apply verbatim.  What always holds is that the
   run's `K`-cut groups are *strictly below* the `Snew` group (`j < σ.grp last`),
   so `mergedEntry_restrict` gives unchanged lower-group entries.  Hence the
   terminal-regime conclusion must be the **`K`-cut profile** (`profileLEk`,
   as in `profileLEk_finalComp`), not the full profile: the `Snew` group lies
   above `K` and cannot change the run's profile below the cut.  DONE:
   `mergeSlice_getElem_restrict` (lower merged groups `j < σ.grp last` are
   unchanged, no `hsep`).  Refined: the run's *full* profile is unchanged, not
   just its K-cut — lower-group entries (sets and ranks) are identical, and the
   `Snew` group has larger rank, hence is never an ancestor in `walkUp`.
   **Already available:** `RankTreeCore.lean` has `parent_cast_eq`,
   `walkUp_cast_eq`, `rankProfile_cast_eq` (position-level, needs only same
   arity + rank-value equality, *no sets*) and `rankProfileOf_cast_eq`
   (state-level, also needs matching sets).  So case (A)'s generic profile
   comparison is **free** once the same-arity/rank-value facts for the two
   `toRankTupleLocal`s are established — no new dependent-type lemma needed.
   Key fact simplifying this: `RankTuple.parent` depends **only on ranks and
   position indices**, never on `sets` (`if ∃ j, i < j ∧ rank j < rank i ∧ …`).
   So the lower group's entry change (its set can grow when `Snew` joins the top
   prefix group) is irrelevant; what matters is that lower `rank`s are unchanged
   and every new/higher-rank position has larger rank (hence is never a
   `parent`).  Next concrete lemma: a generic `RankTuple` "lower-rank profile
   invariance" (if `T'` agrees with `T` on the ranks of positions with
   `rank < R` and all new positions have rank `≥ R`, then a position of rank
   `< R` has the same `walkUp`/`rankProfile`), adapting `snoc_walkUp`; then the
   general `hcomp_toComponentLocal_profile` and `profileLEk_finalComp`.


0. **Profile-API de-duplication — POSTPONED** (after the modular machinery,
   before heuristics).  The two parallel `walkUp`/`rankProfile`/`rankProfileOf`
   implementations (`Soundness.*` in `Correctness/RankTree.lean`, `RankTuple.*`
   in `RankTuple.lean`) are bridged one-off by `walkUp_eq_rankTuple`,
   `rankProfile_eq_rankTuple`, `rankProfileOf_eq_rankTuple` in
   `Modular/ProfileMono.lean`.  These are sufficient for the terminal-regime
   assembly (so it does not block correctness work), but the duplicate
   definitions/lemmas should still be merged eventually: make `RankTuple.*`
   canonical and turn the `Soundness.*` names into transparent aliases, then
   de-duplicate the overlapping lemmas in `RankTreeCore.lean`/`RankTree.lean`.
   Do this **before implementing heuristics** (it keeps the profile interface
   single-sourced for that phase).

1. Discharge `MacroState.hmono_step`'s `hstep_mono` using
   `step_profile_mono_spec` with `c := toComponentLocal`, `σ := settledSpecLocal`,
   threshold `ρ k`; supply `hρ`, `hquiet`, `hdensity`, `har`, `hne` from the
   terminal regime.
2. Densification (obligation #1).






