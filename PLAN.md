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

`Soundness.lean`, 1515-line proof.  Blocks 1–6 are extracted:
- block 1 survivor floor → `k_never_red_survivor_gt`;
- block 2 RC rank → `k_never_red_rc_rank`;
- block 3 absorber → `k_never_red_absorb` + positional split
  `k_never_red_pos_split`;
- block 4a merged-group floor → `k_never_red_grp_gt`; 4b
  `k_never_red_merged_missing`; 4c dense-rerank drop → `k_never_red_dropσ`;
- block 5 `h_fact3` via `kcutLast_le_of_forall_le` + `rankProfile_elems_le`;
- block 6 landing engine → `k_never_red_landing`; block 7-partial generic
  slice lemma `exists_max_nonempty_le`.

Remaining:
- **(7) rank-provenance endgame + the residual kill `h_res`** (763-line
  body; its explicit ∀-statement is the extraction boundary; 33 enclosing
  fvars: `pos_i`, `pos_i1`, `n_s`/`hn_s`/`hn_s_eq`, `he_s_s`, `hne_star`,
  `h_hat_not`, `hlen_step`, `h_pr_nodup`, `hne`, `h_arityσ`, `hM_inj`,
  `hu_s_val`, `hfin_eq`, `hMk`, `h_dist`, `h_at`, `h_at_i1`, `h_fact3`,
  `h_meq`, `h_land_lt_k`, `h_mi_prof`, `B`, `hB_rank`, `hB_slot_lt`,
  `hB_r`, `hn_n`, `hrank_c`, `hpool_le`, `hklt`, `h_gt?`).
- **(8) the mᵢ-entry case split** (the final `by_cases hRCB`; consumes
  `h_res` + `h_dropσ`).
- (`h_res3` and `hdesc` are already extracted; the remaining tail is the
  `hRCB` split + the residual core.)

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

## Hygiene backlog (survey Oct 2 2026)

### Process/docs — FIXED in this pass

- `AGENTS.md` now mandates the **root** `lake build`: the old
  `…Correctness.Soundness` target did NOT import `Exec`/`Packaging`/
  `Completeness`, so those could break while the check passed.
- `README.md`: build section, module map, and the stale roadmap sentence
  updated.
- `Exec.lean`: stale "the bridge is the next WP-EX step" header replaced;
  duplicate §WP-EX (g) banner removed.
- `Soundness.lean`: duplicated `## hmono` section header renamed
  (`## hmono helper lemmas (kcut append)`).

### File structure (open)

Line counts: `Soundness 5653, Completeness 4107, ProfileTheory 3236,
StepCtx 2950, PruneFacts 2737, Normalize 2582, RankTree 2062, Hpsi 1930,
Exec 1477, MergeTheory 1106, Pipeline 969, ComponentOf 736, Packaging 558,
Examples 285, ReducedSplitTree 331, Konig 250, MacroState 191, Dpa 121`.

- **Split candidates** (pure moves, Pipeline-split style; verify decl
  counts in/out and no statement changes):
  - `Completeness.lean` → `Completeness/{E0,E1,E2,E3,Bridge,Main}.lean`;
  - `Soundness.lean` → construction/regime/monotonicity/soundness;
  - `StepCtx.lean` has NO top-level section headers (2950 lines) — add
    structure at minimum.
- **Packaging identity-vs-generic duplication:** lines 49–275
  (`componentCorr_transSliceM_identity`, `dpRun_corr`,
  `prioSeq_eq_pipeline`, `determinizeE_accepts`) are subsumed by the
  generic `*_gen`/`*_G` versions.  Either derive the identity theorems
  from the generic ones (needs `determinizeE = determinizeG identity` on
  nonempty slices) or explicitly mark one set as the specialization.
  ~150 lines.
- **Exec identity-vs-generic duplication:** `mergeSliceE`/`nextSliceE`/
  `dtr`/`determinizeE` vs `*GE`/`*G`; consider making identity a
  specialization.  Keep the `ex_*` demos as the machine-checked oracle.
- **`Prelim/ReducedSplitTree.lean`** (331 lines): imported by the root but
  referenced nowhere — dead module (or the documented alternate
  "Kahler" oracle).  Remove from the root import list or document it.
- **`Examples.lean`** duplicates the thesis example (abstract Set world);
  `thesisNormalized`/`normalize_of_expected` are unused.  Consolidate to
  the abstract definitions + a pointer to the Exec mirror.

### Dead-code candidates (heuristic scan; verify each by delete+build)

Intentional API/demos — do NOT delete: `safraStrategy`,
`determinizeG_accepts`, `determinizeE_accepts_iff`, `ex_*`,
`accepts_iff_leftPath`, `dba_to_dpa_language` (calibration).

- `ProfileTheory`: `kcutLast_singleton`, `profileLEk_singleton`,
  `kcutLast_members_below`, `kcut_mono_of_profileLT`,
  `kcut_append_ge_of_mem_ge`, `profileLT_cons_left`,
  `profileLT_extend_self`, `profileLT_neq`, `profileLEk_refl`,
  `profileEqk_refl`, `profileLEk_mono_level`, `profileLT_congr`,
  `takeWhile_eq_of_agree_of_lt`, `takeWhile_length_le_of_le`,
  `kcut_prefix_of_self`, `append_inj_of_length_eq`, `cut_pos_eq_of_cut_eq`.
- `Soundness`: `kcut_append_singleton_pos/neg`, `kcut_eq_self_iff`,
  `dropWhile_head_ge`, `profileLT_snoc_of_ascending`,
  `profileLT_append_right_of_lex`, `lex_take_exists_pos`.
- `Hpsi`: `macroTransition_id_poolSize`, `macroTransition_id_arity`,
  `macroTransitionMS_rank_eq_r`, `stepWindow_rank_ge`, `hpsi_rank_gen`.
- `Normalize`: `mapIdx_preserves_s` (**private — certainly dead**),
  `pruneWalk_append`, `pruneWalk_set_origin`,
  `pruneWalk_survivor_of_held_before_empties`,
  `pruneWalk_survives_rank_le_of_next_empty`,
  `filter_lt_length_ge_of_dense`,
  `normalize_dense_rank_strictly_lt_of_missing`.
- `MergeTheory`: `mergedEntry_rank_eq_k`, `safraGrpFun_zero`,
  `safraCovered_of_not_cut` (the latter two superseded by the executable
  `safraGrpFunE_zero`/`safraCutE_iff` routes).
- `ComponentOf`: `preSliceToComponent_rank_eq`,
  `preSliceToComponent_parent_def`, `three_le_priority_of_green_red_empty`,
  `all_nonempty_of_red_empty`.
- `Completeness`: `BadPath`, `successor_coverage`,
  `exists_nonempty_before_of_rank_k_empty`, `transSliceM_eq_mergeSlice`,
  `goodLeft_ge_leftBound`, `goodLeft_succ_some` (useful during E2 — keep if
  documented; `BadPath`/`successor_coverage` are E1 API).
- `Exec`: `componentCorr_preSliceToComponent_mapToPre`.
- Misc: `MacroState.numComps`, `Pipeline.reducedSucc_pos_le_of_mem_image`,
  `PruneFacts.prune_slice_get_set_injective` / `minD_le_of_mem_gen`,
  `RankTree.walkUp_later_right` / `rankProfile_suffix_bound` /
  `rankProfile_length_map`.
- Several `_refl`/`_mono_level`/`takeWhile_*` items may be
  documentation-valuable — decide during the sweep.

### Other

- 5 `maxHeartbeats` pragmas: `Soundness:734,761,762,5361`,
  `Hpsi:1214` — revisit after the WP-R extraction.
- Removed from this PLAN in the rewrite: the superseded W1–W4 analysis,
  WP-B, the duplicate E2/E3 status logs and long recipe sections (all
  recoverable from git history).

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

## Module layout (Oct 2 2026)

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
        ├── MergeTheory.lean           # MergeSpec/mergedEntry/mergeSlice/strategies (1106)
        ├── Normalize.lean             # tree-preserving normalize + dense ranks (2582)
        ├── PruneFacts.lean            # prune survival/absorption/order (2737)
        ├── ComponentOf.lean           # preSliceToComponent/transSliceM/priority (736)
        ├── Exec.lean                  # Finset mirror, bridges, determinizeE/G (1477)
        ├── Examples.lean              # thesis running example (abstract world; 285)
        └── Correctness/
            ├── ProfileTheory.lean     # k-cut, profileLT/LEk/Eqk (3236)
            ├── RankTree.lean          # rank-tree parent/chain/profile (2062)
            ├── Hpsi.lean              # macroTransition + ψ family (1930)
            ├── StepCtx.lean           # SlotMap bundle + B/C seam blocks (2950)
            ├── Soundness.lean         # nba_to_dpaσ (5653)
            ├── Packaging.lean         # run correspondence + language theorems (558)
            └── Completeness.lean      # dpa_to_nba + the iff (4107)
```

Build: `lake build` (root).  Test: the `decide`/`#eval` demos in
`Exec.lean`; the pre-commit hook guards the sorry count at 0.

---

*Living document.  Rewritten Oct 2 2026: compacted (~1000 → this) with the
superseded W1–W4/WP-B analyses and the duplicate E2/E3 logs moved to git
history; all remaining work and the hygiene survey are recorded above.*
