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

## Modular language (general m) — WORK PLAN

### Status: what is reduced

`modular_language_of_not_mRed` (branch `global-soundness`) proves
`Accepts (mDPA nba σ dec σs) w ↔ Accepts nba w`, hole-free, **modulo**:

1. `SCCPreserving nba σ` (per-instance; discharged for `sccSetup`);
2. `hnred : ∀ᶠ n, mK_n ∉ mRed_n`            — Block A (soundness);
3. `hev   : ∀ᶠ n, (mEvents_n).Nonempty`      — Block A (sub-item A0′);
4. `hCompleteAnalysis : Accepts (mDPA) w → ∃ i j r, TailComplete …` — Block B;
5. `hCompleteTransfer : TailComplete … → Accepts nba w`             — Block C.

`hEvent_of_eventually_not_mRed` turns (2)+(3) into the `mK`/`mGreen` event
conjunct; `tailSound_of_event` / `accepts_of_tailSound` give the soundness
analysis/transfer.

### Block A — Soundness `hnred` (+ `hev`)

**Prerequisites are built and committed** (branch `global-soundness`):
*Full global ψ package* (`hpsiH`, `hpsiH_parent`, `hψ_rank`, `hψ_parent`) and
all scale bridges (arity `finalComp_arity_eq_normalize`, sets `hcomp_sets_eq_
finalComp_sets`, rank values `finalComp_rank_val_eq`/`hcomp_rank_val_eq`, parent
`hcomp_finalComp_parent`, survivor `mergeSlice_survivor_rank`/`mergeSlice_hpsi_
rank`, get `preSlice_get_eq_relabel{,_fin}`); *density toolkit* (`rankShift_mono`,
`rankShift_allRanks_le`, `rankShift_allRanks_eq_of_density`,
`rankShift_allRanks_lt_of_lt`, `rankShift_allRanks_ge_of_ge`,
`finalComp_rank_lt_k_iff`, `length_filter_lt_le`, `allRanks_nodup`); engine
`left_child_lt_k_step_global`; prelude `merged_prelude_of_lt_k_global`.

**Remaining crux: the global-dense `kcut`-based Step-1/2** (thesis
`determinization.tex:1444–1532`).  The base engine's Step-1 is at the
*local*-dense scale; the modular `normalize` is **global** (`rankShift
(allRanks)`), and there is no mechanical port:
* calling the base case engines / the rank-source-generic
  `gek_seam_profileLEk` at `D = finalComp.toPreSlice` is **unsound** — its
  `hD_le : D.get (ω m) ≤ prune[m].r` fails for fresh slots (`φ_i` shift + the
  `offset_i` fresh ranks of earlier tuples), see *Seam — CORRECTED*;
* Path B (Steps 3/4 on the cut max) is the same global `kcut` Step-2 core, not
  a way around it.

**Exact next.** Formalize the thesis's Step-1 (`p_i ⊇_{k_i} p_{i+1}`) and
Step-2 (stabilization of the `k`-cut) at the global-dense scale via
`kcut`/`profileLEk` monotonicity under `rankShift (allRanks)`, reusing the ψ
package and `profileAtGlobal_stabilizes`; then Steps 3/4 (the `kcutLast`/
red-killing argument) to `hnred`.

* **A0 — DONE (`1b16524`).** `mGreen_disjoint_mRed` (`mGreen ∩ mRed = ∅`, via
  green/red ⊆ per-tuple step ranks + `rank_disjoint`) + `not_mem_mRed_of_mem_
  mGreen`.
* **A0′ — `hev`.** For an *arbitrary* run events can be empty (both children
  nonempty ⇒ no green/red), so `hev` needs the accepting-run structure; keep it
  explicit until Steps 3/4 land.  `mK_eq_zero_of_zero_mem_mGreen` is committed.

### Block B — Completeness analysis: discharge `hsettled` → `hCompleteAnalysis`

Moderate; independent of the global rank order (works per tuple).
* `hsettled : ∀ i, (∃ᶠ n, 0 ∈ green_i) → ∀ᶠ n, SettledAt nba σ σs dec w i n`.
  Build on `Settled.settledAt_of_closed` / `settledAt_of_QtClosed`: the rank-`0`
  set is the tracked lineage of the run's SCC; green-`0` i.o. + `SCCPreserving`
  make the tuple `Qt`-closed eventually; `reducedSucc_zero_inter_prt_nonempty`
  + positive pool give `SettledAt`.
* **Done (reduction):** `settledAt_of_QtClosed_at` + `eventually_settled_of_
  eventually_QtClosed` (`GlobalProfileMono`) discharge all `SettledAt`
  conjuncts for `n ≥ 1` from eventual `QtClosedAt` (arity/sets/pool come from
  `mState_comps_arity_pos`, `mState_comps_sets_nonempty`,
  `mState_poolSize_add_offset_ne_zero`).  Remaining: eventual `Qt`-closure /
  `hΔ` of the terminal tuple.
* **Why `r = 0` is the real crux (confirmed):** DPA acceptance only fixes the
  smallest i.o. *priority*; for `r = 0`, `2r = 0` and there is no `2r − 1`
  below it, so acceptance permits rank `0` green **and** red both i.o.  Hence
  `red-0 f.o.` is not derivable from acceptance alone (unlike `r > 0` via
  `red_fin_of_no_smaller`) and genuinely needs the terminal-SCC/lineage
  argument.  New ingredient: `exists_hom_same_scc_of_ne` (`Scc`) — a state in a
  non-trivial SCC has an outgoing edge staying in it, so `sets 0 ⊆` a
  non-trivial SCC gives `hΔ`.
* **Done:** `reducedSucc_zero_inter_prt_nonempty_of_green_zero`
  (`Modular/GreenZeroSettled`) — if position `0` carries rank `0` and rank `0`
  survives the relocated prune, then `hΔ` (via the two-head contrapositive).
  Caveat: position `0` carrying rank `0` is **not automatic** (ranks are not
  position-sorted), so this is not the general handle for `hsettled`.
* **Chosen route (author): port `lem:dpa_to_nba` (good-pieces/ancestor) to the
  modular run.**  Foundation already in `Modular/Lineage.lean`: `mDagPiece`/
  `mDagEdge`/`mDagMarked`/`mBadPath`, `mDagPiece_predecessor`, `mSlot`,
  `mRankSet`, `mergedEntry_mSlot_rank`; `ancestor`/`konig_finite` are generic
  (`Prelim/Konig`).
* **`r = 0` reduced (no more `hsettled`/`hΔ` at position 0):**
  `mPruneOf_zero_not_red_of_settled` (rank `0` not red in the settled regime,
  unconditional via `mComponent_step_zero_not_red` + `mem_pruneR_snoc_empty`;
  no relocate-filtering hypothesis), and `eventually_zero_not_red_of_eventually_
  settled` (eventual settled regime + eventual non-empty ⟹ eventual rank-`0`
  non-red; **no NBA run needed**).  So the `r = 0` gap is now **exactly: the
  green-`0` tuple is eventually settled (`hsub`/`S_new = ∅`) and eventually
  non-empty** — the terminal-SCC/run-lineage step.
* **Restructured (author-approved):** `Modular/CompleteAnalysis.lean` —
  `tailComplete_of_accepts_of_settled_regime` replaces the unprovable universal
  `hzero_red` by: for each green-`0` tuple, it is **eventually settled**
  (`hsub`∧`S_new=∅`).  Rank-`0` non-redness follows from `eventually_zero_not_
  red_of_eventually_settled` (no run, no `hsettled`, no non-emptiness: the empty
  case is handled by `..._arity_zero`; step-pool positivity comes from
  `SCCPreserving` ⟹ buffer empty ⟹ `mRun_Qs_nonempty` gives a non-empty tuple,
  `mStep_poolSize_pos_of_scc`).  **Only remaining Block B obligation: eventual
  settledness of the green-`0` tuple** (terminal-SCC/lineage).
* **Port progress** (`Modular/AcceptingRun.lean`): `mRankSet_nonempty_of_green`;
  `mem_mDagPiece_of_mem_finalComp_settled` (run-DAG coverage in the settled
  regime, via `mergedSlices_eq_map_relabel` + `step_entry_shape`);
  `pred_of_mem_finalComp_settled` (modular `pred_of_mem_nextComp`);
  `mRankIdx`/`mBadFrom`/`mGoodLeftCand`/`mGoodLeft`/`mGoodSet` +
  `mGoodSet_nonempty` (modular good set).  Next: `mGood_pred` (uses
  `pred_of_mem_finalComp_settled` + the generic `MergeSpec.grp_lt_of_right`),
  then `mGood_reach`/`goodpieces` via `ancestor`, accepting-run assembly, and
  `hzero_red` for `r = 0`.
  Note: the base `rankIdx` relies on *dense* base ranks; the modular Regime
  must supply that the global rank `k` is present in the tuple (the "same
  tuple" property), so the modular `goodSet` needs that as a hypothesis/field.
* Then `hCompleteAnalysis = tailComplete_of_accepts_of_eventually_settled`
  (`Correctness.lean:1976`) with the `r = 0` / `r > 0` split (already proven).
* Bricks: `hzero_red_of_eventually_settled`, `mPruneOf_zero_not_red_of_settled`,
  `reducedSucc_zero_inter_prt_nonempty`, `RankZero.lean`.

### Block C — Completeness transfer: general `tailComplete_transfer`

Large; independent of Block A.
* `tailComplete_transfer : TailComplete … i j r → Accepts nba w` for general
  `σ, σs, m`.  Route: `exists_tracked_run_of_tailComplete` (`Correctness.lean:
  693`) gives a tracked run; reconstruct the accepting regime/good pieces in
  tuple `i` from the carried-rank green-i.o./red-f.o. (modular port of
  `Completeness.exists_accepting_runσ`, using `Lineage`/`RankPrune`/`RankZero`);
  `SCCPreserving` + `nba_scc_eventually_constant` keep the run in the SCC.
* Template: `tailComplete_transfer_single` (`Correctness.lean:1549`).

### Block D — Assembly

`mDPA_language` unconditionally for general `m` (with `SCCPreserving`,
`nba.start.Nonempty`, `htotal`): feed A5 (`hnred`, `hev`), B, C into
`modular_complete` / `modular_language_of_not_mRed`; then `sccSetup` from
`sccSetup_sccPreserving`.

### Recommended order

1. **Block B** (completeness analysis) — moderate, independent, reuses
   `Settled`/`RankZero`; closes half the reverse direction.
2. **Block C** (completeness transfer) — large, self-contained; with B makes
   `Accepts nba → Accepts (mDPA)` fully unconditional (one complete direction).
3. **Block A** (soundness global `kcut` engine) — largest/riskiest; dedicated
   effort after the completable direction lands (independent of it).
4. **Block D** (assembly) — wiring.
The `m = 1` theorem guards regressions throughout.

### Milestones (each: `lake build` green, `scripts/check-quality.sh` clean, commit)

- M-B: `hsettled` + unconditional `hCompleteAnalysis` (general `m`).
- M-C: `tailComplete_transfer` (general `m`) + `Accepts nba → Accepts (mDPA)`.
- M-A1: global Step-1 (`kcut` monotonicity under `rankShift allRanks`).
- M-A2/A3: global `hmono`, stabilization (Step-2).
- M-A4/A5: `hnred`, then `modular_language_of_not_mRed` soundness.
- M-D: unconditional `mDPA_language` (general `m`) + `sccSetup`.

### Progress log (condensed)

*2026-10 (branch `global-soundness`):* A0 (`1b16524`); A1.1 rank-relabel
equivariance (`a96b4f4`); `GlobalProfileMono.lean` + rank facts (`23f2744`,
`9b15efc`, `71528f2`); A3 `profileAtGlobal_stabilizes` (`7e0fd3d`); bridges
(`80527a5`, `c35eb84`, `2daf161`, `75ed31b`, `71dceae`); counting + density
(`a2d9b60`, `04cc75f`, `74079ef`, `1241bad`, `277f1bc`); survivor rank
(`7eb4d77`); `hψ_rank` (`abb697e`); `hpsiH`/`hψ_parent` (`691a8b1`, `32c8c2e`);
`left_child_lt_k_step_global` (`a1490ce`); prelude (`cdb68e5`).
*2026-10-24 (Block B start):* `mState_poolSize_pos` +
`mState_poolSize_add_offset_ne_zero` (`67b8688`); `settledAt_of_QtClosed_at` +
`eventually_settled_of_eventually_QtClosed` (`77d1ec8`).

### Seam — CORRECTED (master reuse is UNSOUND for fresh slots; do not use)

`gek_seam_profileLEk` is rank-source-generic in `D` with `hD_le : D.get (ω m).r
≤ prune[m].r`.  For `D := normalize(mergeSlice)` this holds (`normalize` dense
in-tuple, `≤ merged raw ≤ prune raw`).  For `D := finalComp.toPreSlice` it is
**FALSE**: at a fresh merged slot (`poolSize+p`) in tuple `i>0`, `φ_i` shifts it
to `poolSize+p+offset_i`, and `rankShift(allRanks)` counts all old ranks plus
the `offset_i` fresh ranks of earlier tuples below it, so the global rank can
exceed the raw prune rank.  The base seam's `hle₁ : rank u ≤ rank p` can fail
globally for fresh `u` — the `≥ k` seam is a genuinely different analysis, not
a mechanical port of `_σ`/`_spec`.

### Path B (Steps 3/4 on the CUT max; same global `kcut` core)

`m_i n := max (kcut k (profile_i n))` — the largest ancestor rank of the
run-state below the cut `k` (the thesis's `m_i = max c_i`), **not** the run's
own set rank (which jumps at accepting steps; the fresh left-child rank is
above `k`).  Step 3 (`k ≤ m_i` eventually) uses local `profileAt_stabilizes` +
left-visit growth; Step 4 (red `k < m_i` lowers `rankShift(allRanks)` of the
run's rank, bounded below ⇒ finitely red) gives `hnred`.  This is an
alternative *framing* of the same global `kcut` Step-2 core — it does **not**
avoid it.

### Risks / open

- **The global `kcut` Step-1 is a research-level derivation** (order-based
  normalize argument; neither the base seam's `hD_le` nor Path B bypasses it).
- **A0′ sentinel edge:** whether the eventual `mK = k` can equal the sentinel
  (`stepPool+m+1`) at empty-event times; keep `hev` explicit if so.
- **Block C regime port** is the bulk of C; `Lineage`/`RankZero` were built for
  it.
- Do **not** resume the local-dense soundness detour (off-path, see `cf5c059`).
  Profile-API de-duplication stays postponed until after these blocks.

---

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
