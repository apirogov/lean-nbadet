# LeanNbadet — Plan & Status

A Lean 4 formalization of the **NBA → DPA determinization** construction
(nondeterministic Büchi → deterministic parity) following Anton Pirogov's
PhD thesis *"Determinization and Ambiguity of Classical and Probabilistic
Büchi Automata"* (RWTH Aachen, 2020).

**Current state (Oct 2 2026):** `lake build` green, **0 errors, 0 sorries,
no project-specific axioms** (the main theorems depend only on
`propext` / `Classical.choice` / `Quot.sound`; the single demo theorem
`ex_reach_card` uses `native_decide`).  **The full determinization
correctness is proven** — soundness, completeness, and the automaton-level
iff — both as the σ-general abstract construction and as the executable
Finset mirror.  This file is the living status + road map; workflow rules
are in `AGENTS.md`.

---

## Theorem inventory (deliverables)

| Result | Where |
|---|---|
| σ-general soundness `nba_to_dpaσ` (k-free, arbitrary `MergeStrategy`) | `Soundness.lean:5633` (via `soundnessσ:5387`) |
| completeness `determinizeE_complete` (`lem:dpa_to_nba`) | `Completeness.lean:4083` |
| automaton-level iff `determinizeE_accepts_iff` | `Completeness.lean:4097` |
| executable DPA (identity) `determinizeE`, `determinizeE_accepts` | `Exec.lean` / `Packaging.lean:253` |
| executable DPA generic over `EMergeStrategy` `determinizeG` + spec | `Exec.lean:1430` (`determinizeG_spec`) |
| generic language theorem `determinizeG_accepts` (+ `StrategyCorr`) | `Packaging.lean:533` |
| `lem:goodpieces` (E2 packaging) | `Completeness.lean:3571` |
| E3 König finale `exists_accepting_run` | `Completeness.lean:3709` |

Support along the way: E0 `exists_rank_witness`; E1 run-DAG
(`S`/`dagEdge`/`dagMarked`/`BadPath`); E2 `left_no_entry:3011`,
`right_no_entry:2166`, `unmarked_length_bound:3258`, `good_reach:3467`;
the witness→regime bridge `green_lt_poolSize:2641`,
`arity_succ_gt_of:3951`, `regime_of_witness:4013`.

---

## Remaining work

### WP-R — `k_never_redσ` extraction (pure hygiene; no statement changes)

`Soundness.lean`.  **Progress Oct 2:** `k_never_redσ` is 105 lines (was 1411); the case
`k < poolSize` is `k_never_redσ_lt_pool` (1353 → 464 lines: setup + three
calls), and its pieces are extracted as `k_never_red_res` (721),
`k_never_red_case2` (96) and `k_never_red_tail` (246).  The key enabler is
the `kres*` abbrev family (`kresStep`/`kresSlice`/`kresSpec`/`kresMerged`/
`kresNorm`): binder types stay small (seconds instead of heartbeat
timeouts), and a `simp only [kresStep, …] at *` at the body start restores
the original syntactic atoms so `omega` still sees its hypotheses.  Earlier
blocks 1–6 are extracted:
- block 1 survivor floor → `k_never_red_survivor_gt`;
- block 2 RC rank → `k_never_red_rc_rank`;
- block 3 absorber → `k_never_red_absorb` + positional split
  `k_never_red_pos_split`;
- block 4a merged-group floor → `k_never_red_grp_gt`; 4b
  `k_never_red_merged_missing`; 4c dense-rerank drop → `k_never_red_dropσ`;
- block 5 `h_fact3` via `kcutLast_le_of_forall_le` + `rankProfile_elems_le`;
- block 6 landing engine → `k_never_red_landing`; block 7-partial generic
  slice lemma `exists_max_nonempty_le`.

Remaining over-budget declarations and their status:
- `k_never_red_tail` (246 → 161) — trimmed via `k_never_red_tail_ord`
  (extracted `n_s < v''`, 87-line sub-proof), DONE;
- `k_never_red_res` (721 → 585) — the >60-line sub-proofs `jz_gt_B` and
  `Mval` extracted (`k_never_red_res_jz_gt_B` 102, `k_never_red_res_Mval`
  84); the rest is a linear chain of ~70 steps (longest remaining step
  `huv_gt` ~71 lines).  Reviewed: the declaration span is long but no
  single proof is >~71 lines; a further split means bundling the chain into
  context structures (see the sweep below);
- `k_never_redσ_lt_pool` (464) — the setup is likewise a chain of ~50
  one-to-30-line facts ending in three short calls; same review;
- `k_never_red_case2` 96 and `k_never_red_res3` 125 are within budget.
- tail (4672–4863, ~190 lines): `h_res3` + the `hRCB` split (consumes
  `h_res` + `h_dropσ`).

**Measured closure (Oct 2, textual scan):** `h_case2` uses 14 setup facts,
`h_res` 24, the tail 26 — nearly nested, so a **flat context structure**
(`KNeverRedCtx`, globals as parameters, setup facts as fields) is the right
shape; the alternative is a ~26-parameter binder list repeated on three
lemmas.  Field types for the `obtain`ed facts (`pos_i`, `n_s`/`hn_s`,
`B`/`hB_rank`, `h_hat_not`) must be dumped from the tactic state
(`set_option pp.proofs false in trace_state` just before `h_case2`) or
re-ascribed at the source, per the `extract_goal` caveat above.

**`extract_goal` caveats (tried twice, Sep 28):** the printed statement
elides deep subterms (`pp.maxSteps`/`pp.deepTerms`/`pp.all` needed in 6/17
spots — all proof terms), and delaboration can CHANGE semantics (a
coercion-heavy `hrank_c` prints not-equivalent; `⟨…, hu_s_lt⟩` ascriptions
fail because `macroStateSeqσ (i+1)` does not reduce definitionally, and
`i+1` is not `Nat.succ i` without an explicit `rw [h_arityσ]`).  Do NOT
transcribe from `extract_goal`: transcribe from the SOURCE with its own
type ascriptions, or split along the internal numbered seams
(0)/(1)/(2σ)/(3σ)/(4σ)/(5σ)/(6σ)/(7)/(7')/(8σ), each with a 1–10-line
statement.

**Gotchas:** stack order (absorb before pos_split); getElem-hypothesis
lemmas need their bound proofs as explicit params; six-space indent in
in-proof replacements; docstrings stay adjacent to their decls; lemmas
mentioning a binder in their type need that binder first; use the
UNDERSCORED `_haccept`/`_hinit` names consistently; check for EXISTING
generic lemmas before adding (block 5 needed none).

### WP-EX (g) tail (features, optional)

- **`StrategyCorr maxCollapseEMergeStrategy (maxCollapseStrategy Q)`** —
  the executable greedy (`bannedAt`/`maxCollapseGrp`) vs the abstract
  `maxCollapseSpec` (noncomputable `Nat.findGreatest`/`maxEnds`): the
  coarsest-partition uniqueness.  Route: boundary characterization
  (a group boundary at `j` ⟺ `bannedAt ps k j`) via
  `groupEnd_spec`/`maxGrp_spec_ge`/`maxGrp_spec_lt`, then `mergeSlice`
  equality (it depends only on `grp`).  This gives the concrete
  non-identity instance of `determinizeG_accepts`.
- **Executable Safra — DONE (Oct 2).**  `safraStartE`/`safraCutE`/
  `safraCutEB`/`safraGrpFunE`/`safraGrpE`/`safraEMergeSpec`/
  `safraEMergeStrategy` (Exec.lean, all computable; `#eval`-checked on the
  worked example by `ex_safra_grp`/`ex_safra_merge`).  Cut/start bridges
  (`safraStartE_eq`, `safraCutE_iff`, `safraGrpFunE_eq`) connect them to the
  abstract `safraStart`/`safraCut`/`safraGrpFun`; `mergeSlice_congr_grp`
  (MergeTheory) then gives `StrategyCorr safraEMergeStrategy (safraStrategy
  Q)` (`strategyCorr_safra`, Packaging) and the language theorem
  `determinizeSafra_accepts`.
- **Differential testing** against an external reference implementation
  (a C++ transcription of det:389–429/1139–1155/434–443) as a second
  oracle — optional; the thesis example remains the primary check.

### Known intentional limits

- `Examples.lean`'s abstract `thesisPruned = expectedPruned` is not a
  `decide` theorem: `prune` is `noncomputable` (`Set.Nonempty` needs
  classical choice).  The computable `Exec.lean` mirror is the
  machine-checked oracle instead.

---

## Hygiene package — target state and plan

### Requirements (definition of done)

- **R1 — Layout.** One file per logical topic; target 400–1500 lines, hard
  cap ~2000.  A file over 2000 must be a single coherent unit whose split
  would create artificial seams, and its header must say why.  Every module
  header carries a `## Contents` list.
- **R2 — Declaration size.** No function/proof over ~200 lines; the
  120–200 band is reviewed case by case.  Split along the proof's own case
  seams; `maxHeartbeats` is not a fix.
- **R3 — No avoidable duplication.** One proof per fact.  Executable
  mirrors are thin definitions; their facts follow from the abstract ones
  through `*_bridge` lemmas.  Identity/max-collapse/Safra are derivations
  of the generic theorems, not parallel developments.  Where a mirror must
  re-prove (computability/definitional reduction — e.g. the `decide`
  oracles), the definition carries a one-line reason.
- **R4 — Docs.** Module headers and public declarations state purpose and
  map to the thesis (`det:<line>`, `lem:…`) whenever a counterpart exists.
  Lean-only lemmas say what plumbing they serve and why (e.g. "list
  plumbing for `takeWhile`; not in det").  No process narration in `.lean`
  docs (no "landed", "next step", "DONE", dated progress logs) — status
  text lives in this file only.
- **R5 — Guardrails.** Every phase ends with the root build green, 0
  sorries, 0 new warnings.  Deliverable theorem statements are unchanged
  (or replaced by derived equivalents).  Pure moves keep the declaration
  set identical and are reviewed as moves.

### Audit (Oct 2 2026)

**R1 — files over 2k.**  Soundness 5653, Completeness 4107, ProfileTheory
3236, StepCtx 2950, PruneFacts 2737, Normalize 2582, RankTree 2062.
Within budget: Hpsi 1930, Exec 1730, MergeTheory 1147, Pipeline 969,
ComponentOf 736, Packaging 583, Examples 285, MacroState 191.

| now | target tree (topic) |
|---|---|
| `Correctness/Soundness.lean` 5653 | `Correctness/Soundness/{Basic, RunContainment, ProfileMono, KNeverRed, RoomBound, Main}.lean` — one per proof step of det:1448–1532 |
| `Correctness/Completeness.lean` 4107 | `Correctness/Completeness/{E0, E1, E2, E2Transition, E3, Main}.lean` — det:1536–1953 |
| `Correctness/ProfileTheory.lean` 3236 | `Correctness/Profile/{Kcut, Order, Monotone, Measure, Boundaries, Level}.lean` |
| `Correctness/StepCtx.lean` 2950 | add `##` seams first; then `Correctness/StepCtx/{SlotMap, BoundaryFacts, LeftChild, Seam}.lean` |
| `PruneFacts.lean` 2737 | `Prune/{Invariants, Order, Helpers, Absorption}.lean` |
| `Normalize.lean` 2582 | `Normalize/{Defs, Ranks, TreeInvariants}.lean` |
| `Correctness/RankTree.lean` 2062 | `Correctness/RankTree/{Profile, Parent, Key}.lean` |

A file `X.lean` and a directory `X/` may coexist; keep the imported module
name stable where feasible (an aggregator file must say it is one).

**R2 — declarations over 200 lines.**

| decl | lines | split plan |
|---|---|---|
| `Soundness.k_never_redσ_lt_pool` | 1353 | WP-R: split into setup / `h_case2` / `h_res` / tail (see WP-R) |
| `Soundness.poolSize_ge_k_eventuallyσ` | 455 | regime / room-bound sub-lemmas |
| `Soundness.step_profile_monoσ` | 422 | case seams of the monotonicity step |
| `StepCtx.left_child_ge_k_stepσ` | 326 | k/≥k and left/right-child seams |
| `StepCtx.gek_regime_gap` | 318 | gap construction vs closure facts |
| `Hpsi.hpsiσ_parent` | 262 | per-constructor cases |
| `StepCtx.left_child_lt_k_stepσ` | 258 | as above |
| `StepCtx.gek_seam_profileLEk_σ` | 258 | seam decomposition |
| `StepCtx.boundary_facts_σ_of_survivor_slot` | 251 | one boundary fact per lemma |
| `Soundness.soundnessσ` | 246 | extract the step assembly |
| `Hpsi.hpsiσ_rankProfile_eq` | 242 | rank-profile half vs parent half |
| `Completeness.exists_accepting_run` | 242 | checkpoint vs König halves |
| `ProfileTheory.profileLT_rank` | 229 | lex cases |
| `Hpsi.hpsi_parent` | 227 | per-constructor cases |
| `PruneFacts.pruneWalk_union_backward` | 217 | walk cases |

Review band 120–200 (secondary): Completeness `left_no_entry` 193,
`k_lineage_step` 190, `exists_rank_witness` 152, `right_core` 146,
`pruneWalk_leading_rank_not_mem` 131, `zero_not_red` 130, `bad_step` 128;
Soundness `k_never_red_dropσ` 171, `step3_4_combinedσ` 169,
`step3_4_r_ge_k_contradictionσ` 144, `arity_doubles_of_red_emptyσ` 134,
`k_never_red_res3` 125; StepCtx `left_child_ge_k_step` 153,
`left_child_lt_k_step` 147, `survivor_slot_eq_grp_of_rightChildσ` 122;
ProfileTheory `profileLT_append_boundaries` 151,
`takeWhile_eq_of_agree_of_lt` 129, `cut_pos_eq_of_cut_eq` 199 (also on the
dead-code list); RankTree `normalize_profile_le` 148, `rp_idx` 146;
Normalize `step_pairwise_disjoint` 127; Pipeline `prune_survivor_index_lt`
155; PruneFacts `prune_slice_rank_ge_between` 156,
`consolidated_rank_tracking` 144, `consolidated_lt_original_in_ranksAtEmpty`
128, `prune_slice_pairwise_disjoint` 125, `prune_absorb_empty_rank_le` 123.

**R3 — duplication.**

1. `MergeSpec.grp_surj` (MergeTheory:66) and `EMergeSpec.grp_surj`
   (Exec:600) are the same 48-line proof.  Factor one lemma over the raw
   fields (`n`, `hne`, `grp`, `start0`, `noSkip`); both instantiate it.
2. `Normalize.normalize_rank_lt_length` (135) vs
   `Exec.normalizeE_rank_lt_length` (889) + `private
   filter_lt_add_filter_eq_le_E` (~90 lines): derive the executable one
   from the abstract via `normalize_bridge` + `map_toPre_r`; delete the
   mirror helper.
3. `Packaging` identity block (49–275: `componentCorr_transSliceM_identity`,
   `dpRun_corr`, `prioSeq_eq_pipeline`, `determinizeE_accepts`) vs the
   generic `*_G` (300–520): derive from the generic with
   `strategyCorr_identity` if the `nextSliceE` / `mergeSliceGE`-identity
   bridge is cheap; otherwise document the identity path as the
   definitional computational oracle (it feeds the `decide` demos).
4. `Exec` identity (`mergeSliceE` / `transitionE` / `nextSliceE` / `dtr` /
   `determinizeE`) vs the generic `*GE` / `*G`: same decision as (3); share
   bridge proofs (`transition_bridge` as the identity specialization of
   `transition_bridge_gen`) where it does not disturb the `decide` oracle.
5. `Examples.lean` re-declares the thesis example; keep one source (the
   computable `Exec` instance) and point the other at it.
6. Residual verbatim windows ≤16 lines: Hpsi↔Soundness, Hpsi↔StepCtx,
   Soundness↔StepCtx, Exec↔Pipeline, ComponentOf↔Completeness,
   PruneFacts↔Completeness — inspect during the sweep; share only when it
   does not cost a less natural statement.

**R4 — docs.**  Process narration in module headers ("WP-EX (g) tail",
"the bridge is the next step", dated "session" comments); one stale
`Plumbing guide` section (useful, but must match current definitions);
thesis mappings missing on several bridge lemmas.  Fix module-by-module as
files are touched, then sweep.

### Phases

- **P0 — Guardrails.** Fix the 7 warnings in `Completeness.lean`
  (`push_neg`→`push Not` ×3, unused simp arg, unused `hneE`, two style
  lints); record this audit.  [this edit]
- **P1 — Dedup (no moves).** DONE (08f8c62).  (1) `grp_surj_of`;
  (2) `normalizeE_rank_lt_length` derived via `normalize_bridge`, mirror
  helper deleted; (3)/(4) identity packaging derived from the generic
  theorems through the new Exec bridges (`toPre_inj`,
  `mergeSliceGE_identity`, `mergeSliceGEOpt_identity`,
  `nextSliceGE_identity`, `dtrG_identity`, `dprioG_identity`,
  `determinizeG_identity`); `componentCorr_transSliceM_identity` deleted;
  transition-bridge step/prune prefix factored into
  `prune_step_slice_bridge`.  Residual 8-line windows: import lists,
  def-vs-proof walk skeletons, and one 6-line `rcases` block in
  `ComponentOf`/`Completeness` (sharing would need an unnatural
  abstraction); no action.
- **P2 — Proof size, in place.** WP-R `k_never_redσ` first (the dominant
  item), then the rest of the >200 table, then the review band.  No file
  moves while a proof is being cut.
- **P3 — File splits (pure moves).** Order: Soundness, Completeness,
  ProfileTheory, StepCtx (add seams first), PruneFacts, Normalize,
  RankTree.  Declarations move unchanged; update `LeanNbadet.lean`,
  `README.md`, and the layout below.
- **P4 — Dead code.** The candidate list below, each verified by
  delete + root build; `Examples` consolidation; `ReducedSplitTree`
  documented-oracle or removed from the root import.
- **P5 — Docs + certification.** R4 sweep; final full build (0 errors /
  sorries / warnings) and a size report (files, >200-line decls, duplicate
  windows).

### Architectural sweep (Oct 2, after WP-R)

**Done**
- `prune` projection API (`prune_slice`/`prune_green`/`prune_red`/
  `prune_domRank`/`prune_priority`) plus named `pruneA`, `prune_domRank'`,
  `mem_pruneA`, `minD_mem_of_ne_nil` (Pipeline.lean): replaces the
  `simp only [prune]` + 8-line `set w := …` chain that occurred 17 times.
  Converted 6 sites (`PruneFacts.domRank_le_of_green/red`,
  `ComponentOf.not_mem_red_of_mem_green`,
  `ComponentOf.domRank_mem_green_or_red_of_red`,
  `Completeness.domRank_mem_green_or_red_of_nonempty` and
  `domRank_eq_default_of_no_active`).
- `sliceRev_subset_pruneWalk` moved to Pipeline.lean and reused for the
  three duplicated `h_preserve` inductions (`PruneFacts` ×2, `Normalize`
  ×1): ~72 lines removed.
- Deleted `Completeness.mergeSlice_ranks_nodup` (exact duplicate of the
  MergeTheory lemma; Completeness now resolves to it).
- `not_mem_green_of_mem_red` derived from `not_mem_red_of_mem_green`
  (one-liner).
- Stale "Extracted from `Pipeline.lean` (the WP-R split)" module headers
  replaced by `## Contents` maps (R4).

**Done (second pass)**
- The remaining 11 `set w := pruneWalk …` preambles are converted: the
  `prune*` API now has list-level `pruneG`/`pruneR`/`pruneA` abbrevs
  (so the `if`-conditions use concrete `Decidable` instances and the
  `prune_priority` projection is `rfl`), and `ComponentOf` is preamble-free
  (725 → 603 lines; 0 `set w := pruneWalk` left repo-wide).

**Attempted, reverted: `KNeverRedCtx`**
- A 44-field flat structure (globals as parameters, all setup facts as
  `kres*`-typed fields) was built and the four lemmas
  (`_case2`/`_res`/`_tail`/`_tail_ord`) converted to
  `(ctx : KNeverRedCtx …)` + one `rcases` — the declaration itself
  elaborated fine and gave a clean API.
- Reverted because of two blockers:
  1. occurrences of the `kres*` abbrevs in the rcases'd dependent fields
     normalize inconsistently (`simp only [kres*] at *` and `delta` unfold
     some, not others), so `omega` sees two atoms for the same term (e.g.
     `(kresNorm …)[pos_i1].r` vs `(normalize (mergeSlice …))[pos_i1].r`) and
     the previously-green priority/landing omegas fail;
  2. the value fields referenced by the lemma conclusions
     (`ctx.B`, `ctx.n_s`, `ctx.hB_slot_lt`) force the conclusions to be
     rewritten through projections, and `rcases` then eliminates `ctx`, so
     the inner `_tail → _tail_ord` call needs a saved alias.
  Full-term field types would avoid (1) but reintroduce the elaboration
  cost (heartbeat timeouts) that motivated the abbrevs.
- Net line saving was ~70, so the per-lemma telescopes are retained.  If
  this is revisited, prefer either a context parameterized by the *data*
  values (fields = proofs only) or splitting the chains into 2–3 bundle
  lemmas with explicit conjunctions.

**Domino pass (after the smaller lemmas)**
- New shared helpers in `Pipeline.lean`: `pruneG_eq_nil_of_green_eq_empty`,
  `pruneR_eq_nil_of_red_eq_empty`, `priority_eq_ite_of_ne_empty`.
- `ComponentOf`'s `three_le_priority_of_green_red_empty` and
  `priority_gt_double_poolSize_of_A_empty` now use the two nil helpers
  (~24 duplicated lines removed; `ComponentOf` 603 → 581).
- `Normalize.green_iff_in_slice_and_ranksAtEmpty` and `PruneFacts.red_iff`
  are now two-line `simp only [prune_green/red, …]` proofs.
- Final duplicate scan: W=5 → 17 windows, all reviewed (the
  `pruneWalkE`/`pruneWalk` mirror, the shared `pruneWalk` induction
  skeletons, and the dual accumulator inductions).

**Fresh-eyed full-surface pass (alpha-normalized clustering)**
- Statement/proof-body clustering (binder-renamed, constants preserved) over
  all files found the following real duplicates, now removed:
  * `kcut_mono_of_profileLT` — dead, identical statement to
    `profileLEk_of_profileLT`; deleted (the latter is used);
  * `profileLT_append_lt_last` — identical statement to
    `profileLT_append_last`; deleted, its one use points at
    `profileLT_append_last` (which now carries the 4-line
    `profileLT_of_lex_of_length_eq` proof);
  * `List.minD_le_of_mem_gen` — wrapper around `List.minD_le_of_mem`; deleted,
    2 uses inlined;
  * `dropWhile_head_ge` — unused alias of `head_dropWhile_not_lt`; deleted;
  * `URel` — identical definition to `BadRel`; deleted, both
    (`BadReach`/`UReach`) families now use `BadRel`.
- New shared lemma `ComponentOf.transSliceM_get_nonempty` packages the
  `prune_keeps_nonempty → mergeSlice_keeps_nonempty →
  normalize_keeps_nonempty` chain; `Soundness.macroTransition_Q_t_eq` uses it
  (`msComponentTransition` keeps its local chain: its explicit `dec` instance
  parameter does not unify with the lemma's attribute instance).
- Recorded, not done: a predicate-parameterized `Reach` inductive would
  unify `BadReach` (all path ranks `< k`) with `UReach` (no rank bound) and
  their parallel `eq_of_zero`/`bound`/`start` lemmas; ~60 lines, but it
  touches the E1/E3 inductions.  Also recorded: the dual
  `imgAlphaHat`/`ranksAtEmpty` inductions and `KNeverRedCtx` above.
- Post-pass re-scan: no new exact-statement or identical-body duplicates
  (inductive/structure bodies checked separately: none).
- Reviewed, not worth abstracting: the three `*_subset_pruneWalk`
  accumulator inductions (a generic field-tracker statement would be less
  natural than the three proofs).  After the preamble conversion the only
  substantive duplicate windows left (W=6) are: `pruneWalkE` vs `pruneWalk`
  (the intentional executable mirror, `Finset`/`Set`) and the dual
  `imgAlphaHat`/`ranksAtEmpty` accumulator inductions in
  `PruneFacts`/`Completeness`; plus one 5-line `head_dropWhile_not_lt`
  application pattern (`ProfileTheory`/`Soundness`).  No further action.

### Semantic review (subagent-assisted, Oct 2)

Five focused review agents read the full surface and produced evidence-backed
findings (exact/alpha scans miss these).  Status: [x] done, [ ] open.

**Pipeline / PruneFacts / Normalize**
- [x] `nonempty_entry_survives_prune` derived from `_rank_le` (~70 lines)
- [x] `pruneWalk_s_rev_reverse_eq_append` from `pruneWalk_sets_spec` (~40)
- [x] `pruneWalk_preserve` from `sliceRev_subset_pruneWalk` (~38)
- [x] unused `step_ranks_nodup` deleted (~31)
- [x] `pruneWalk_empties` from `pruneWalk_empties_fold` (~20)
- [ ] `prune_absorb_empty_rank_le` from Normalize's
  `prune_survivor_le_of_empty_between` (~100; `getElem?` transport)
- [ ] `rc_survives_position`/`_exact` dedup via `step_rank_eq_of_set_eq`
  (~45); `pruneWalk_trailing_absorbed` ← `_held_survives_rank_le_trailing`;
  `filter_count_mono` ← `filter_nonempty_position_mono`;
  `prune_slice_set_injective` ← `slice_set_injective`
- [ ] Normalize's tie/count sub-proofs (3-4 sites, ~60-90; extract
  `normalize_tie_eq_zero`, `normalize_below_count_le`)

**ComponentOf / Exec / Packaging**
- [x] dead `initialComponent`/`initialSlice` deleted (~25)
- [x] `domRank_le_poolSize_plus_arity` via `active_rank_lt_step` (~18)
- [x] `maxCollapseGrp_succ_of_banned` helper (2 of 3 blocks; ~10)
- [x] generic `filter_length_map_toPre` (~10)
- [ ] `prune_step_result_bridge` in Exec; Packaging's `dpRun_corr_G` /
  `prioSeq_eq_pipeline_G` re-derive its projections (~20)
- [ ] safra `lt_k_single`/`eq_k_right` helpers shared with `safraSpec`
  (~30; medium)
- [ ] priority bound lemmas via the equality lemmas (~10);
  `transition_bridge` as identity case of `transition_bridge_gen` (~15,
  medium; oracle-risk)

**ProfileTheory / RankTree**
- [x] `rankProfile_kcutLast_lt_of_rank_lt` one-liner (~31)
- [x] unused `normalize_profile_le` + `cross_component_profileLEk` deleted
  (~240)
- [x] three walkUp-membership inductions via `rankProfile_mem_pos` (~80)
- [x] `walkUp_extra_left` from `walkUp_stable_ge` (~38)
- [ ] local re-proofs in RankTree (`walkUp_rank_le_head`, takeWhile/drop
  idioms, `List.drop_pairwise`, ~45)
- [x] `takeWhile_append_ge`/`kcut_append_boundary` as `_cons` `rest := []`
  (~15); deduped `kcut_elements_mem` <- `kcut_subset_self`,
  `kcut_cons_ge` <- `kcut_cons_ge_of_le`, decide-forms <- `lt/le` forms
- [ ] `chain_split_of_bounded_candidate` from `chain_split_head_le`
  (~50, medium); private `kcut_eq_self_of_all_lt` is defined before the
  public `kcut_of_all_lt` (one use; needs a move to derive)

**Hpsi / StepCtx**
- [ ] one generic `rankProfile_eq_of_parent_rank` core for the two 79-line
  `hpsi_rankProfile_eq`/`hpsiσ_rankProfile_eq` inductions (~80; only the
  two parent-lemma calls differ)
- [ ] `hpsiσ_rankProfile_eq`'s `hrk` from `hpsiσ_trans_lt_k` (deletes
  `hMval`/`hM_inj`/`hpr_nodup`, ~130; medium)
- [ ] unreferenced identity Hpsi pipeline (`hpsi*` ~700 lines, only comments
  reference it) — delete or reduce to derivations from the σ family
- [ ] unreferenced identity StepCtx C-seam cluster
  (`left_child_ge_k_step` etc. ~700 lines, zero refs) — delete or
  instantiate the σ versions at the identity slot map
- [ ] `hB_win` twice → `Hpsi.stepWindow_rank_ge` (~40; resurrects a
  PLAN dead-list lemma)
- [ ] RC-survivor-count composition (~7 sites) → one helper next to
  `prune_slice_slot_eq_filter_count`
- [ ] ψ/ψσ order-reflection blocks (4×) → `lt_of_psi_lt` helper (~30)
- [ ] `merged_normalize_rank_le_of_group_le` dual of
  `merged_normalize_rank_ge_of_group_ge` (~60; medium)

**Soundness / Completeness / MergeTheory / König / MacroState**
- [x] `Reach` predicate-parameterized inductive; `BadReach`/`UReach` are
  now abbreviations (removed two near-identical inductives)
- [x] 4 inline `h_inj` blocks → `ranks_injective_of_map_nodup` (~100)
- [x] dead `sg_bdry`/`sg_bdry_at0` locals removed (~13)
- [x] Soundness inline `h_inj` sites (the hand-rolled ones were already
  replaced by `ranks_injective_of_map_nodup` during the WP-R extraction)
- [x] `hunique` in `step3_4_combinedσ` via `step_rank_eq_of_set_eq` (~55)
- [ ] `macroTransition_rank_eq_normalize_getElem` helper for the
  `h2c`/`h3c` triads (5-6 sites, ~100; medium)
- [ ] `nextComp_rank_kSlot_eq_k` extraction (~60-90; medium)
- [x] `idxOf_eq_some_of_mem` in MacroState (3 sites, ~30)
- [ ] `hsame2` in the two k-never-red lemmas via
  `prune_slice_pos_eq_of_set_eq`/`_of_mem` (~25)
- [ ] `leftBound_eq_some_spec` shared destructuring (~15)
- [ ] `regime_of_witness` duplicate `hpar` block (~6)
- [ ] maxCollapse third `hsucc` block (`l-1` index, ~8)
- [ ] König `extendable_exists`/`extendable_step` shared skeleton (~12,
  low value)

### Dead-code sweep (P4, executed Oct 2)

All candidates below were usage-verified (zero code references, comments
excluded) and deleted; each file rebuilt green afterwards.

- ProfileTheory (16): `kcutLast_singleton`, `profileLEk_singleton`,
  `kcutLast_members_below`, `kcut_append_ge_of_mem_ge`,
  `profileLT_cons_left`, `profileLT_extend_self`, `profileLT_neq`,
  `profileLEk_refl`, `profileEqk_refl`, `profileLEk_mono_level`,
  `profileLT_congr`, `takeWhile_eq_of_agree_of_lt`,
  `takeWhile_length_le_of_le`, `kcut_prefix_of_self`,
  `append_inj_of_length_eq`, `cut_pos_eq_of_cut_eq` (199 lines).
- Soundness (4): `kcut_append_singleton_pos/neg`, `kcut_eq_self_iff`,
  `lex_take_exists_pos` (plus `dropWhile_head_ge`, `kcut_mono_of_profileLT`
  earlier).
- Hpsi (4): `macroTransition_id_poolSize`, `macroTransition_id_arity`,
  `macroTransitionMS_rank_eq_r`, `hpsi_rank_gen`.  **`stepWindow_rank_ge`
  is NOT dead** — it is used by StepCtx's two `hB_win` blocks (D5).
- Normalize (6): `mapIdx_preserves_s` (private), `pruneWalk_append`,
  `pruneWalk_set_origin`, `pruneWalk_survivor_of_held_before_empties`,
  `filter_lt_length_ge_of_dense`,
  `normalize_dense_rank_strictly_lt_of_missing`.
- MergeTheory (3): `mergedEntry_rank_eq_k`, `safraGrpFun_zero`,
  `safraCovered_of_not_cut`.
- ComponentOf (4): `preSliceToComponent_rank_eq`,
  `preSliceToComponent_parent_def`, `three_le_priority_of_green_red_empty`,
  `all_nonempty_of_red_empty` (plus `initialComponent`).
- Completeness (4): `exists_nonempty_before_of_rank_k_empty`,
  `transSliceM_eq_mergeSlice`, `goodLeft_ge_leftBound`,
  `goodLeft_succ_some`.  **Kept**: `BadPath`/`successor_coverage` (E1 API,
  documented).
- Exec (1): `componentCorr_preSliceToComponent_mapToPre` (plus
  `initialSlice`).
- Misc (8): `MacroState.numComps`,
  `Pipeline.reducedSucc_pos_le_of_mem_image`,
  `PruneFacts.prune_slice_get_set_injective` (+`minD_le_of_mem_gen`),
  `RankTree.walkUp_later_right`/`rankProfile_suffix_bound`/
  `rankProfile_length_map`, Normalize's `step_ranks_nodup` (earlier).
- Deferred leftovers from the review agents (usage-verified dead but not yet
  swept): `pruneWalk_trailing_absorbed` (its general form
  `pruneWalk_held_survives_rank_le_trailing` is live),
  `filter_count_mono`, `prune_slice_set_injective`'s live alternative
  `slice_set_injective` (candidates for a re-check after the next batch).

Total source: 31758 → 27207 lines across the hygiene effort so far
(RankTree 2062→1498, ProfileTheory 3236→2422, Soundness 5997→5664,
Completeness 4064→3864, Normalize 2582→2149, PruneFacts 2737→2502, Hpsi
1930→1821, …).

### Cleanup status (Oct 2, end of session)

- **P0, P1: DONE.** 0 warnings, all recorded dedups implemented.
- **P2: WP-R family done** (σ 105, case2 96, tail 161, res 585,
  σ_lt_pool 464 — the last two are linear chains, documented); the other
  >200-line declarations are open (poolSize_ge_k_eventuallyσ 455,
  step_profile_monoσ 422, StepCtx's five 250–326, Hpsi's three 227–262,
  profileLT_rank 229, pruneWalk_union_backward 217, soundnessσ 246,
  exists_accepting_run 242) plus the 120–200 review band.
- **P3: OPEN** (file splits): after the sweep the >2k files are Soundness
  5664, Completeness 3864, StepCtx 2908, ProfileTheory 2422, PruneFacts
  2502, Normalize 2149; target trees in the audit table.
- **P4: DONE** (dead-code sweep above, ~50 lemmas; 31758 → 27207 lines).
- **P5: OPEN** (R4 docs sweep + final certification): module headers with
  `## Contents` + thesis maps, Lean-only notes, no narration; size report.
- **Semantic-review checklist: partially done** (see the checkboxes above);
  remaining open items are the Hpsi/StepCtx focused batch (generic
  parent-transport core, `hrk` from `hpsiσ_trans_lt_k`, unreferenced
  identity pipelines, RC-survivor helper, ψ order-reflection helper,
  `merged_normalize_rank_le_of_group_le`), the Pipeline items
  (`prune_absorb_empty_rank_le`, `rc_survives_position` dedup, Normalize
  tie/count helpers), the Exec/Packaging items (`prune_step_result_bridge`,
  safra field helpers, transition-bridge identity derivation), and the
  Soundness/Completeness items (`macroTransition_rank_eq_normalize_getElem`,
  `nextComp_rank_kSlot_eq_k`, `hsame2`, `leftBound_eq_some_spec`,
  `regime_of_witness` `hpar`, König skeleton).
- **WP-EX (g) tail: OPEN** (feature): `StrategyCorr maxCollapseEMergeStrategy
  (maxCollapseStrategy Q)` — the last concrete non-identity instance.

### Other

- 5 `maxHeartbeats` pragmas: `Soundness:734,761,762,5361`, `Hpsi:1214` —
  revisit after the WP-R extraction (R2 forbids them as a fix).

---

## Design reference

### The pipeline (det:1097–1102)

`step → prune → merge → normalize`.  `step` splits each component set
into the left child (`Δ ∩ F`, fresh up to the D6 distinct left ranks
`poolSize + n`) and the right child (`Δ \ F`, inheriting the rank);
`prune` drops empty sets and consolidates each empty block's ranks onto the
closest non-empty survivor to the LEFT (`minD`); `merge` groups adjacent
positions (the `MergeSpec` below); `normalize` keeps the tuple order and
reranks densely (`mapIdx` counting strictly-smaller/earlier equal ranks).

### Correctness architecture

- **Soundness (NBA ⇒ DPA)** (`Soundness.lean`): chain
  `macroStateSeqσ → run_containmentσ → profileAtσ → hmono_stepσ →
  step3_4_combinedσ → k_never_redσ → poolSize_ge_k_eventuallyσ →
  soundnessσ → nba_to_dpaσ`.  `nba_to_dpaσ` is k-free: the caller supplies
  only `nba / σs / w / haccept / ms0 / hinit / htrans`; `k` is extracted
  internally (det:1441) and the room bounds come from the regime kill
  (thesis step 3).  No positivity hypothesis on `k` (0-based engine).
- **Completeness (DPA ⇒ NBA)** (`Completeness.lean`):
  `exists_rank_witness` (E0) → `regime_of_witness`
  (`green_lt_poolSize`: fresh D6 ranks are never green; `arity_succ_gt_of`:
  the k-lineage keeps `k` a component rank) → E1 run-DAG → E2 `goodpieces`
  (`left_no_entry`/`right_no_entry` no-entry, `unmarked_length_bound`
  König, `good_reach` ancestor) → E3 `exists_accepting_run` (checkpoint DAG
  + `konig_finite`) → `determinizeE_complete` → `determinizeE_accepts_iff`.
- **Executable refinement** (`Exec.lean`): the same algorithm over
  `Finset Q`; bridges staged 1–4 (`normalizeE`, set ops, `pruneE`,
  `transitionE`) plus WP-EX (g) (`EMergeSpec`, `mergedEntryE`/
  `mergeSliceGE`, `transitionGE`, executable max-collapse, `determinizeG`).
  Language correctness in `Packaging.lean`: `dpRun_corr`/
  `prioSeq_eq_pipeline` (identity) and `dpRun_corr_G`/
  `prioSeq_eq_pipeline_G`/`determinizeG_accepts` (generic, parameterized by
  `StrategyCorr`).

### The merge specification (M.0 — authoritative, from determinization.tex)

The pruned pre-slice `(α̃, t̃)` carries its dominating rank `k`; `merge`
groups the tuple indices into non-overlapping adjacent intervals
`I_1,…,I_{n'}` (`min I_1 = 1`, `max I_{n'} = ñ`, contiguous).  For all
`j`, `l ∈ I_j`:
- **(C1)** if `α̃(l) < k` then `|I_j| = 1`;
- **(C2)** if `α̃(l) = k` then `max I_j = l`.

Result: `Ŝ_i := ⋃_{j∈I_i} S̃_j`, `α̌(i) := min{α̃(j) | j ∈ I_j}`.

**Strategies (det:1257–1281):** identity/Muller–Schupp
(`identityMergeStrategy`, all singletons); maximal collapse
(`maxCollapseStrategy`, the coarsest partition); Safra emulation
(`safraStrategy`, intervals spanning complete green-rank subtrees).
All three exist as abstract strategies; identity, executable max-collapse,
and executable Safra exist as `EMergeStrategy`s (identity and Safra have
their `StrategyCorr`; max-collapse's is open).

**Consequences consumed downstream:** entries stay pairwise disjoint /
nonempty; `< k` entries are singleton with same set/rank (C1); the slot map
`grp` is monotone/no-skip/right-anchored (the `SlotMap` bundle); the rank-`k`
slot is the rightmost member of its group (C2 + min-rank).

**Representation notes:** `MergeSpec` = monotone `grp` with
`mono/start0/noSkip` + C1/C2.  Density fails under merge; the
`sInf`-bridge (`mergedEntry_rank_le_of_grp'`,
`mergedEntry_rank_lt_iff_exists_lt`) replaces it.  Merged ranks are
distinct (`mergeSlice_ranks_nodup`), so normalize applies to the merged
slice.  The `< k` region is invariant (`mergeSlice_trans_lt_k_get`), so the
σ-component's `< k` region is the identity one reindexed by the slot map.

---

## Lean lessons — operational cheat-sheet (durable knowledge)

**Workflow:** edit `.lean` → `lake build 2>&1 | tee /tmp/build_check.log`
→ `grep -c "^error:"` → fix before writing new code.  Builds take 2+ min;
never re-run to inspect.  Never `lake clean`.  One lemma at a time; commit
only green states.  (Details in `AGENTS.md`.)

**`Fin` pitfalls:**
- `simp [Fin.lt_def]` hits recursion — use `rw [Fin.lt_def]`.
- `Fin.cast h` bridges `Fin n ↔ Fin m`; `(i.cast h).val = i.val` by `rfl`.
- `⟨c.arity - 1, by omega⟩` FAILS (omega can't see `0 < c.arity` from a
  structure field) — use `Nat.sub_lt c.arity_pos _`.
- `Fin.eq_of_val_eq` converts `(a:ℕ) = (b:ℕ)` to `a = b`; `Fin.ext`/`val_inj`
  the other way.
- `Fin.cast`/getElem index arithmetic: `(t+1)+s` is NOT defeq `t+(s+1)`
  (`i+1+n` IS defeq `(i+1)+n`); use `lt_of_lt_of_eq`/`Nat.add_sub_cancel`
  rather than dependent `rw`.

**omega is linear-only:** no products/exponents. Use `Nat.add_mul`,
`Nat.mul_le_mul_right`, `Nat.pow_succ`. Can't handle `(a ++ suffix).length`
— `simp only [List.length_append]` first. Can't see through `max` atoms —
introduce a plain fvar with linear facts. Does NOT identify
`f (m+1+1)` with `f (m+2)` — bridge with a `have`-ascription (accepted by
DEFEQ). Does not propagate an index-equality into an atom `f a` — rewrite
the goal first. Treats `ts (0+1)` vs `ts 1` and `segIdx n` vs
`Nat.find …` as DISTINCT atoms — supply facts in matching syntactic form.

**have-fvars are OPAQUE to defeq** — use the constructor literally when
unifying getElem-index proofs. `set`-fvars likewise: instantiate helper
lemmas with the EXPLICIT terms. Structure-instance field goals mention
earlier fields via INACCESSIBLE fvars — pass `_` and let unification
instantiate, or state a helper taking the value explicitly.

**Dependent-type `rw`:** fails with "motive is not type correct" when the
goal has `Fin n` terms and the rewrite changes `n` — avoid index-dependence
or use `simp only` (which generalizes proof terms; but `simp only [hj]` on
a getElem-index equation inserts `Eq.mpr` casts that BLOCK a subsequent
`exact` — "transport poison"; the working route is term-level: rfl-bridge
getElem↔List.get, then `congrArg (Fin.ext hj)`-style moves, then `rw` the
whole value via `congrArg (fun e : PreEntry Q => e.s)`).  `subst` only works
on free variables.  Parameterize getElem-lemmas by their bound-proof so
`rw` can match.  Keep ONE form (get vs getElem) per lemma statement.
Strict `<` is not defeq to `≤` — bridge with `Nat.le_of_lt`.  For time-index
transports, `rw … at h` fails on dependent Fin proofs — use
`lt_of_lt_of_eq`/explicit `simpa`/`Eq.mp` bridges or purpose-built
`*_reindex` lemmas (`dagEdge_reindex`); `convert` on large types times out.

**`Nat.find`/`Nat.find_min`/`Nat.findGreatest` take the PREDICATE as an
IMPLICIT** — a bare `Nat.find witness` fails to synthesize
`DecidablePred`; use `@Nat.find (fun n => …) _ witness` or pin the
predicate via the expected type.  A `have h := lemma …` whose implicit args
appear ONLY in the result type fails to infer them — annotate the have's
type.  `induction hab` where `hab : a ≤ b` GENERALIZES a and b and mangles
the IH-linkage — induct on the larger index with the smaller fixed, then
case-split.  `rw` auto-closes the refl-goal it produces.

**`Option`/`Classical.choose`:** `Option.ne_none_iff_exists.mp h` gives
`∃ r, some r = …` (backwards — use `.symm`).  `by_cases h : c.parent i`
FAILS — write `= none`.  For `parent i = some j`: `injection` + `subst` +
`Classical.choose_spec`.  A local `let`-bound `Nat.rec` breaks typeclass
search/defeq (e.g. `Set.toFinite`) — prefer `if`/`match` lambdas or
top-level defs.

**`Set` algebra:** `Set.mem_union` needs explicit args.  `Set.mem_iUnion`
rewrites all nested `iUnion`s at once.  `A ∪ B ∪ C` is LEFT-associative —
nested `rcases`.

**`profileLT` gotcha:** `unfold profileLT` creates `let m := min …`
bindings that BLOCK `rw` — use `change` to expand the `let` first.

**`Nat.strongRecOn` pattern** (walkUp/profile chains): state the predicate
as `∀ (d : ℕ) (k : Fin c.arity), measure(k) = d → goal(k)` — makes the IH
usable for recursing on DIFFERENT positions.

**`List.Lex` dependent matching:** `rcases` with 3 patterns FAILS on
`Lex R (a₀ :: …) (b₀ :: …)` — use a helper extracting `h₁ < h₂ ∨ h₁ = h₂`
via `cases h with | rel | cons`, then `omega`.

**List API gaps (verify before use):** `List.Pairwise.append`,
`List.Pairwise.disjoint`, `List.get_mapIdx`, `List.indexed`,
`List.mem_cons_self`, `List.take_of_length_le` — use `simp`/
`pairwise_iff_get`/manual induction or the `batteries` lemmas.  Useful:
`List.map_inj_right` (injectivity of `map`), `List.get_of_eq`,
`List.getElem_of_eq`, `List.length_filter_eq_length_iff`,
`Finset.coe_injective`, `Finset.min'_eq_iff`.

**`take`/`if_pos`:** `List.take (n+1) (x :: l) = x :: take n l` by `rfl`.
`if_pos hpx` needs `hpx : p x = true`. `dif_pos`/`dif_neg` for `dite`.
`takeWhile`: use `List.takeWhile_eq_take_findIdx_not` +
`List.getElem_take` (no direct getElem lemma); a `takeWhile` prefix index
needs `List.getElem_of_eq` to avoid dependent rewriting.

**Computability:** `Set.Nonempty` is NOT decidable for arbitrary `Set Q`
even with `Fintype Q` — `Classical.propDecidable` compiles but forces
`noncomputable`.  The executable layer is the `Finset` mirror (`Exec.lean`).

**Structure-design guardrails (the StepCtx/SlotMap experience):** FLAT
fields only; derived facts rebuilt INSIDE the consuming lemma from bundle
fields; the budget (~200 lines/lemma) is hard — split along the lemma's own
greek-letter seams instead of `maxHeartbeats` band-aids.  No blanket
renames; never weaken/delete existing theorem statements.

---

## Bug history (scar tissue — do not regress)

- **`walkUp` fuel-guard bug (session 5):** guard was `if (p:ℕ) < (j:ℕ)`
  but `parent_right_of` gives `j < p`, so it was always FALSE —
  `rankProfile` silently returned `[c.rank i]`.  Fixed to `if (j:ℕ) < (p:ℕ)`.
- **`prune` direction bug (session 3):** first version absorbed empty ranks
  to the RIGHT, contradicting det:402–404 ("closest non-empty set to the
  LEFT").  Fixed by the `pruneWalk` `held` + `trailing` restructure.
- **The flat-model `normalize` (Aug 5):** the original `mergeSort`-by-rank
  DESTROYED the rank tree (profiles collapsed; monotonicity FALSE).  The
  tuple order is load-bearing; only tie-breaking is free (det:438–439).
- **Phantom proofs incident (session 7):** 8 "proven" lemmas were never
  compiled.  Mitigation: mandatory build-after-every-edit (AGENTS.md).

---

## Module layout (current, pre-P3)

```
lean-nbadet/
├── lakefile.toml          # project + cslib git dep (pinned)
├── lean-toolchain         # leanprover/lean4:v4.31.0-rc2
├── LeanNbadet.lean        # library root (imports every module)
├── AGENTS.md              # build workflow rules (mandatory, root build)
├── PLAN.md                # THIS FILE (living status + road map)
├── README.md              # entry point
└── LeanNbadet/
    ├── Basic.lean
    ├── Automata/Dpa.lean              # DPA (min-even) + DBA→DPA calibration (121)
    ├── Prelim/
    │   ├── ReducedSplitTree.lean      # reduced split-trees (UNUSED oracle; 331)
    │   └── Konig.lean                 # König's lemma (250)
    └── Determinize/
        ├── MacroState.lean            # Component + derived notions (191)
        ├── Pipeline.lean              # PreSlice/step/prune/reducedSucc (969)
        ├── MergeTheory.lean           # MergeSpec/mergedEntry/mergeSlice/strategies (1147)
        ├── Normalize.lean             # tree-preserving normalize + dense ranks (2582)
        ├── PruneFacts.lean            # prune survival/absorption/order (2737)
        ├── ComponentOf.lean           # preSliceToComponent/transSliceM/priority (736)
        ├── Exec.lean                  # Finset mirror, bridges, strategies, determinizeE/G (1730)
        ├── Examples.lean              # thesis running example (abstract world; 285)
        └── Correctness/
            ├── ProfileTheory.lean     # k-cut, profileLT/LEk/Eqk (3236)
            ├── RankTree.lean          # rank-tree parent/chain/profile (2062)
            ├── Hpsi.lean              # macroTransition + ψ family (1930)
            ├── StepCtx.lean           # SlotMap bundle + B/C seam blocks (2950)
            ├── Soundness.lean         # nba_to_dpaσ (5653)
            ├── Packaging.lean         # run correspondence + language theorems (583)
            └── Completeness.lean      # dpa_to_nba + the iff (4107)
```

Build: `lake build` (root).  Test: the `decide`/`#eval` demos in
`Exec.lean`; the pre-commit hook guards the sorry count at 0.  The P3
target trees replace the seven >2k files with the subtrees listed in the
hygiene package above; this map is updated as splits land.

---

*Living document.  Oct 2 2026: hygiene package reset to the requirements +
phased plan (R1–R5, P0–P5); earlier surveys and the superseded W1–W4/WP-B
analyses are in git history.*
