# Refactor Roadmap: Flat Model → Tree-Preserving Model

Companion to `HONEST_PLAN.md` (see the "BLOCKER" section for the diagnosis).
This is the concrete, phased plan to unblock `hmono` and complete soundness.

## Root cause (one paragraph)

The formalization's `normalize = mergeSort by rank · mapIdx rerank-to-id`
(Pipeline.lean:576) **reorders the tuple**, which `det:434–443` does NOT permit
(`t' := tilde{t}` is fixed; only `α'` is reranked to a compact order-respecting
bijection, tie-broken arbitrarily). Sorting places positions in increasing-rank
order, so `rank = id` is increasing and `parent i` (nearest `j > i` with
`rank j < rank i`) is **always none** → flat tree → singleton profiles
`[position]`. The thesis's Step-1 monotonicity needs the **structured rank tree**
(multi-element profiles; the accepting left-branch makes a profile *longer* =
*better* in lex order). In the flat model, `hmono` (position monotonicity) is
**false** (concrete arity-1 counterexample: accepting left-branch `0 → 1`).

## Inventory: what STAYS valid

Independent of `normalize`/`preSliceToComponent` (about `step`/`prune`/`reducedSucc`
or pure list/order theory) — keep, reuse:

- `reducedSucc_disjoint`, `reducedSucc_union_eq_image`, `reducedSucc_eq_leftChild_union_rightChild`
- `reducedSucc_pos_le_of_mem_image` (hmono core: leftmost reaching position `k ≤ p`;
  about `reducedSucc`/`setImage`, no `normalize` dependency)
- `rightChild_rank_eq_pos`, `leftChild_rank_eq_fresh` (step-output ranks; about `step`)
- `step_entries_normalized` (step output structure)
- `nonempty_entry_survives_prune`, `nonempty_entry_survives_prune_rank_le` (B1, B1-strengthened)
- `prune_preserves_union`, `prune_keeps_nonempty`
- `consolidated_rank_tracking`, `consolidated_lt_original_in_ranksAtEmpty`,
  `green_iff_in_slice_and_ranksAtEmpty`, `domRank_le_of_green`,
  `surviving_rank_below_domRank_from_nonempty`
- Profile/order theory: `profileLT`, `profileLEk`, `profileEqk`, `kcut`, `kcutLast`,
  `profileLT_singleton`, `profileLEk_singleton`, `kcut_singleton`, `kcutLast_singleton`,
  `profileLT_rank`, `profileRank_bound`, `profileLEk_of_profileLT`, `rp_idx`,
  `profile_monotone` (within-component), `profile_stabilizes` (takes `hmono` as hyp),
  `aux_anti_bounded_stabilizes`
- `soundness_conclusion` (pure arithmetic)
- `acceptingRun_*`, `macroStateSeq_succ`, `accepting_run_visits_leftChild_inf` (C1)
- `initialState`, `initialComponent` (single root, rank 0 — valid degenerate tree)
- `priority_even_iff_green`, `msPriority`
- `mapIdx_preserves_s`, `normalize'_preserves_s`, `normalize'_length` (just added)

## Inventory: what becomes OBSOLETE (flat-model, false-after-switch)

These are TRUE in the current flat model but FALSE once `msComponentTransition`
switches to `normalize'`. Remove at Phase R6 (not before — they're referenced).
Visually segregate NOW (Phase R0) so I don't build on them.

**False after switch (rank ≠ id, parent ≠ none, profiles ≠ singletons):**
- `preSliceToComponent_rank_eq_val` (Pipeline.lean:2401) — `rank i = i`. FALSE.
- `preSliceToComponent_parent_none` (Pipeline.lean:2410) — `parent = none`. FALSE.
- `preSliceToComponent_rankProfile_singleton` (Soundness.lean:2263) — `rankProfile = [i]`. FALSE.
- `macroStateSeq_rank_eq_val` (Soundness.lean:2307) — `rank i = i`. FALSE.
- `macroStateSeq_parent_none` (Soundness.lean:2321) — `parent = none`. FALSE.
- `profileAt_singleton` (Soundness.lean:2345) — `profileAt n = [p]`. FALSE.
- `kcutLast_profileAt_eq_of_idxOf` (Soundness.lean:2404) — uses `kcutLast_singleton`. FALSE.
- `profileAt_succ_eq_sortedIndex` (Soundness.lean:2459) — concludes `kcutLast = idx`. FALSE.

**True as list/step facts, but USE was the flat `hmono` engine (obsolete for tree hmono):**
- `sorted_nodup_pos_le_rank`, `step_ranks_nodup`, `prune_ranks_nodup`,
  `sorted_prune_ranks_nodup`, `step_rank_below_count` (counting via `sum_range_indicator`)
- `rightChild_sorted_index_le`, `leftChild_sorted_index_le_of_empty_right`
  (sorted-index ≤ p — the flat position argument; tree hmono uses "longer = better" instead)
- `normalize_preserves_s_with_index`, `normalize_sorts_by_rank`, `normalize_keeps_nonempty`,
  `normalize_preserves_union` (about the FLAT `normalize`; need `normalize'` analogs)

**Rework needed (statement OK, proof body assumes flat model):**
- `step3_4_combined` — takes `hsingleton` (now false) as hyp; body uses singleton
  position-tracking. Restate for general (multi-element) profiles.
- `run_containment` — uses `normalize_preserves_union`; rewire to `normalize'_preserves_union`.
- `soundness` (the `True` stub) — final assembly, depends on all of the above.

## Phased roadmap

### Phase R0 — Segregate obsolete lemmas (NOW, no breakage) ✅
Wrap the obsolete lemmas (inventory above) in a clearly-marked section header
`/-! ## OBSOLETE: flat-model infrastructure (pre-tree-refactor) — DO NOT BUILD ON -/`
so they're visually segregated. Build stays green. Prevents accidentally extending
the flat hmono infrastructure (the trap I fell into this session).

### Phase R1 — `normalize'` core properties (additive) ⏳
Prove `normalize'` (already defined, Pipeline.lean:647) is a valid `normalize`
per det:434–443:
- `normalize'_order_respecting`: `ps[j].r < ps[k].r → (normalize' ps)[j].r < (normalize' ps)[k].r`
  (the rank preorder is respected — the core det:436 requirement).
- `normalize'_rank_bijection`: `(normalize' ps).map (·.r)` is a permutation of
  `List.range ps.length` (α' is a bijection onto `[0..n-1]`, det:435).
- `normalize'_rank_lt_length`: `(normalize' ps)[i].r < ps.length` (ranks fit in `Fin n`).
- `normalize'_rank_injective`: positions with distinct new ranks (follows from bijection).
- `normalize'_keeps_nonempty`: `∀ e ∈ ps, e.s.Nonempty → ∀ e ∈ normalize' ps, e.s.Nonempty`
  (trivial from `normalize'_preserves_s`).
- `normalize'_preserves_union`: `⋃ e ∈ normalize' ps, e.s = ⋃ e ∈ ps, e.s` (from `_preserves_s`).
- `normalize'_preserves_pairwise_s`: `ps.Pairwise (disjoint on ·.s) → (normalize' ps).Pairwise ...`
  (trivial — order unchanged).

### Phase R2 — `preSliceToComponent'` (additive) ⏳
Define `preSliceToComponent'` taking the `.r` from the (tree-preserving) normalized
slice as the rank (NOT `id`):
- `preSliceToComponent' (ps) (hpos) (hne) (hdj) : Component Q ps.length` with
  `rank := fun i => ⟨(ps.get i).r, normalize'_rank_lt_length ...⟩`.
- Prove `rank_injective` (from `normalize'_rank_injective`), `disjoint`, `nonempty`.
- Characterize `parent` for the resulting component: `parent i = some j` iff `j` is
  the nearest position `> i` with `(ps.get j).r < (ps.get i).r` (this is just the
  `parent` definition unfolding with the real `.r` ranks — the rank tree is NON-trivial).

### Phase R3 — `msComponentTransition'` (additive) ⏳
Define `msComponentTransition'` = `msComponentTransition` but using `normalize'` +
`preSliceToComponent'`. Simplify the disjointness proof (no `mergeSort`/`mapIdx`
gymnastics — `normalize'` preserves order, so `normalize'_preserves_pairwise_s`
gives it directly). Additive alongside the flat `msComponentTransition`.

### Phase R4 — Tree-model rank-tree / profile lemmas (additive) ⏳
The replacement for the flat `macroStateSeq_rank_eq_val` / `_parent_none` /
`profileAt_singleton` family. For `c_{n+1} = msComponentTransition' ...`:
- `rankProfile` is a multi-element list (the rank-tree path from root to position).
- `rankProfile` elements are strictly decreasing? increasing? (check thesis: parent
  rank < child rank, walkUp collects from position up to root, then reverses —
  so `rankProfile` is increasing in rank from root to position). Characterize precisely.
- The "longer = better" fact: accepting left-branch → `ρ_{i+1}` lands in a left
  child → its rank-tree position is a CHILD (deeper) → `rankProfile` is longer by
  one element → `profileLT` (longer-on-tie is better). This is the tree-model hmono
  engine (replaces `rightChild_sorted_index_le`).
- The predecessor case: `ρ_{i+1} ∈ rightChild(k)` with `k ≤ p` (via
  `reducedSucc_pos_le_of_mem_image`) → its rank-tree position is at depth ≤
  position p's depth → `profileLEk`.

### Phase R5 — THE SWITCH (breaks flat lemmas) ⏳
Change `macroTransition` (Soundness.lean:2093) to call `msComponentTransition'`
instead of `msComponentTransition`. This makes `macroStateSeq` produce tree-structured
components. Build will break in: `run_containment`, `profileAt_singleton`,
`macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`, `step3_4_combined`, and
everything downstream.

### Phase R6 — Cleanup (remove obsolete, rewire) ⏳
- Remove the 8 false-after-switch lemmas (inventory above).
- Rewire `run_containment` to `normalize'_preserves_union` (mechanical: same proof
  shape, swap the preserve-union lemma + the `merge = id` defeq still holds).
- Remove the obsolete flat hmono lemmas OR keep them in the OBSOLETE section as
  dead code (decide per-lemma; `reducedSucc_pos_le_of_mem_image` STAYS — it's useful).
- Build green again with the tree model.

### Phase R7 — `step3_4` for general profiles ⏳
Rework `step3_4_combined` for multi-element profiles (the thesis's det:1508–1532
argument, not the singleton simplification). The k-cut `kcut k (profileAt i)` is
now a non-trivial prefix. Cases:
- `m_i < k` (last rank of k-cut < k): the accepting run visits a left child →
  either makes `m_i` green (right child empty) → priority `2 m_i < 2k` (contradicts
  minimality), OR extends the k-cut (right child non-empty) → violates stabilization.
- Needs `hstable` (k-cut stable) + `hmono` (k-cut non-increasing) + C1.
This is the deepest proof rework. May decompose into helper lemmas.

### Phase R8 — `hmono` (cross-step profile monotonicity) ⏳
Prove `∀ i ≥ i₀, profileLEk k (profileAt (i+1)) (profileAt i)` using Phase R4's
tree-model lemmas + `reducedSucc_pos_le_of_mem_image`. The two cases (right-child
predecessor with `k ≤ p`; accepting left-branch making profile longer) both give
`profileLEk`. This is the lemma that was FALSE in the flat model and is TRUE here.

### Phase R9 — `hstable` ⏳
Derive `hstable` from `hmono` + `profile_stabilizes` (already proven, takes `hmono`
as hyp). Plus `hbounded` (finitely many k-cuts — `profileRank_bound`).

### Phase R10 — `soundness` assembly ⏳
Replace the `True` stub: extract the priority sequence from `msPriority` along
`macroStateSeq`, apply `step3_4_combined` (Phase R7) + `soundness_conclusion`.
Wire `ms0`/`hinit`/`htrans`/`hi₀_pos` from `initialComponent` + pipeline.

## Verify strategy

- Build after every `.lean` edit (`lake build LeanNbadet.Determinize.Correctness.Soundness`,
  per AGENTS.md). 0 errors, 0 sorries before each commit.
- One phase = one commit (when green). Never commit broken.
- Phases R1–R4 are additive (no breakage) — low risk, commit each.
- Phase R5 (the switch) is the discontinuity — expect a cascade; fix in R6.
- R7–R10 are the real proof work; decompose per-lemma.

## Non-goals / open questions to resolve during R4

- **Step's left-child rank**: formalization uses distinct fresh `poolSize + p`
  (D6 decision); thesis MS variant uses `n+1` for ALL left children (det:398–400).
  Does `step` + `normalize'` produce a rank tree matching the thesis's intended
  structure? If `normalize'`'s order-respecting rerank of distinct fresh ranks
  gives a valid tree, fine. If not, may need to also fix `step` (left-child rank
  = `parent_rank + 1` per det:1991, the Safra-tree variant). Investigate in R4.
- **`parent` characterization**: `parent i = nearest j > i with rank j < rank i`
  (MacroState.lean:87). With real `.r` ranks, this is non-trivial — verify it
  matches the thesis's rank-tree parent (det:496).
