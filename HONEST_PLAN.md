# Soundness Proof — Honest Status

> **Soundness is BLOCKED on a model refactor.** See [`REFACTOR_PLAN.md`](./REFACTOR_PLAN.md)
> for the phased roadmap (R0–R10). This file records the diagnosis and the
> model-independent facts. The previous flat-model phase progress (Phases 1–4,
> the `[P2-*]` decomposition, "hmono tractable core DONE") has been removed — it
> was built on the broken flat `normalize` and is obsolete.

## Resolved questions (model-independent)

### What is k?
k is the smallest dominating rank (domRank) appearing infinitely often in the priority sequence. The domRank fluctuates per-step but its smallest i.o. value is k. After some i₀, domRank ≥ k always (can be larger, never smaller). Standard fact about ℕ-sequences. **Proven** as `frequently_le_min_eventually_ge` (Soundness.lean).

### What does "k-cut stabilizes" mean?
The k-cut at rank k stabilizes because the rank tree has parent rank < child rank, so all ranks below domRank form a prefix that is frozen — reorganization (step/prune/normalize) only affects sets with rank ≥ domRank. Since domRank ≥ k after i₀, all ranks < k are frozen, so the k-cut (which lives below k) is stable. This is a structural property of the rank tree, NOT pure combinatorics.

### Is the proof single-component or multi-component?
Single-component Muller-Schupp. The `Component` type is generalized (supports shared rank pools for the modular construction), but the soundness proof tracks a single `Component Q poolSize` through `macroStateSeq`. The multi-component version (Phase 7) reduces TO this proof.

### Does poolSize ≥ k hold?
Trivially yes in the single-component case: the frozen zone has entries with ranks 0..k-1, so arity (= poolSize after normalize) ≥ k.

## ⚠️ BLOCKER (discovered Aug 5 2026): `hmono` is FALSE in the current (flat) model

**Concrete counterexample to `hmono` (position monotonicity).** Take an arity-1
component `c_i` with `ρ_i` at position 0, and let `ρ_{i+1}` be an **accepting**
direct successor (`ρ_{i+1} ∈ leftChild(c_i, 0, w_i)`, right child non-empty).
`step` yields `[leftChild(0)@rank poolSize+0, rightChild(0)@rank 0]`; both
children survive `prune` (right child non-empty); the formalization's `normalize`
**sorts by rank**, giving `[rightChild(0)@0, leftChild(0)@1]` → `ρ_{i+1}` lands at
**position 1**. So `position(ρ_{i+1}) = 1 > 0 = position(ρ_i)`, and
`profileLEk k (profileAt (i+1)) (profileAt i)` (= `position_{i+1} ≤ position_i` on
singletons) is **false**. Universal `hmono` is therefore unprovable as stated.

**Root cause — model divergence from the thesis.**
- **Thesis (det:1978–1993, det:434–443):** `normalize` returns `(α', t')` with
  **`t' := tilde{t}`** (the post-prune tuple, **order unchanged**) and a bijective
  `α'` respecting the rank preorder (`tilde{α}(j) < tilde{α}(k) ⇒ α'(j) < α'(k)`,
  ties broken arbitrarily). The tuple order is NOT reordered, so the rank-tree
  parent (`↑(i) := min_{i<j} {j | rank j < rank i}`, det:496) is **preserved** →
  profiles are **multi-element** rank-tree paths → the accepting left-branch makes
  a profile **longer** (= *better* in lex order `⪯`), which is how Step-1
  monotonicity `p_i ⪰_{k_i} p_{i+1}` holds.
- **Formalization (broken):** `normalize = mergeSort by rank · mapIdx rerank-to-id`
  (Pipeline.lean:576) **reorders the tuple** (sorts it), which det:434–443 does NOT
  permit. Sorting places positions in increasing-rank order, so `rank = id` is
  increasing and `parent i` is **always none** → flat tree → singleton profiles
  `[position]`. The rank-tree depth structure that the thesis's monotonicity
  REQUIRES is destroyed.

### Literature-check result — flat model is NOT a known variant

The "any α' works" freedom in det:438–439 is ONLY in tie-breaking `α'` (among
equal `tilde{α}` ranks), NOT in reordering `t'`. The formalization's
`MASTER_PLAN.md` gloss "sort by rank, renumber 0..n−1" is a **misreading** of
det:434–443. It is not a known-correct Schewe/LAR variant either (Schewe orders by
*latest appearance*, not by rank). **Conclusion:** the flat model is wrong; the fix
is to make `normalize` preserve the tuple order and only rerank to a compact
order-respecting bijection (preserving the rank tree). See [`REFACTOR_PLAN.md`](./REFACTOR_PLAN.md).

## What still stands (proven, model-independent)

These remain valid after the refactor (they are about `step`/`prune`/`reducedSucc`
or pure profile/order theory, with no dependency on the flat `normalize`):

- **Profile/order theory:** `profileLT`, `profileLEk`, `profileEqk`, `kcut`,
  `kcutLast`, `profileLT_singleton`, `profileLEk_singleton`, `kcut_singleton`,
  `kcutLast_singleton`, `profileLT_rank`, `profileRank_bound`,
  `profileLEk_of_profileLT`, `rp_idx`, `profile_monotone` (within-component),
  `profile_stabilizes` (takes `hmono` as a *hypothesis*), `aux_anti_bounded_stabilizes`.
- **Run tracking:** `acceptingRun_*`, `macroStateSeq_succ`,
  `accepting_run_visits_leftChild_inf` (C1), `run_containment` (will need a
  one-line rewire to `normalize'_preserves_union` in R6).
- **Pipeline (step/prune/reducedSucc):** `reducedSucc_disjoint`,
  `reducedSucc_union_eq_image`, `reducedSucc_eq_leftChild_union_rightChild`,
  `reducedSucc_pos_le_of_mem_image` (the cross-step position-monotonicity CORE —
  about `reducedSucc`/`setImage`, no `normalize` dependency; reusable in the tree
  model), `rightChild_rank_eq_pos`, `leftChild_rank_eq_fresh`, `step_entries_normalized`,
  `nonempty_entry_survives_prune`, `nonempty_entry_survives_prune_rank_le` (B1),
  `prune_preserves_union`, `prune_keeps_nonempty`, `consolidated_rank_tracking`,
  `consolidated_lt_original_in_ranksAtEmpty`, `green_iff_in_slice_and_ranksAtEmpty`,
  `domRank_le_of_green`, `surviving_rank_below_domRank_from_nonempty`.
- **Arithmetic conclusion:** `soundness_conclusion` (pure arithmetic, no pipeline).
- **Init:** `initialState`, `initialComponent` (single root, rank 0 — valid
  degenerate tree). `priority_even_iff_green`, `msPriority`.
- **`hdomrank_ge_k`:** `frequently_le_min_eventually_ge` (Phase 3, still valid).

## What is OBSOLETE (flat-model, false or useless after refactor)

Marked `OBSOLETE` in source. Will be removed in REFACTOR_PLAN Phase R6.

- `preSliceToComponent_rank_eq_val`, `preSliceToComponent_parent_none`,
  `preSliceToComponent_rankProfile_singleton` — `rank = id` / `parent = none` /
  `rankProfile = [i]`. FALSE after the switch.
- `macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`, `profileAt_singleton`,
  `kcutLast_profileAt_eq_of_idxOf`, `profileAt_succ_eq_sortedIndex` — depend on the
  above. FALSE after the switch.
- `sorted_nodup_pos_le_rank`, `step_ranks_nodup`, `prune_ranks_nodup`,
  `sorted_prune_ranks_nodup`, `step_rank_below_count`, `rightChild_sorted_index_le`,
  `leftChild_sorted_index_le_of_empty_right` — the flat position-`≤ p` hmono
  engine. True as list/step facts but USELESS for tree-model hmono (which uses
  "longer profile = better", not position bounds).
- `normalize_preserves_s_with_index`, `normalize_sorts_by_rank`,
  `normalize_keeps_nonempty`, `normalize_preserves_union` — about the FLAT
  `normalize`; `normalize'` analogs needed (REFACTOR_PLAN R1).
- `step3_4_combined` — takes `hsingleton` (now false) as a hypothesis; body uses
  singleton position-tracking. Restate for general multi-element profiles (R7).
- `soundness` (the `True` stub) — final assembly, depends on all of the above (R10).

## The road forward

See [`REFACTOR_PLAN.md`](./REFACTOR_PLAN.md) for the full phased roadmap (R0–R10):
R0 segregate (✅ done) → R1 `normalize'` properties → R2 `preSliceToComponent'` →
R3 `msComponentTransition'` → R4 tree-model profile lemmas → R5 the switch →
R6 cleanup → R7 `step3_4` for general profiles → R8 `hmono` → R9 `hstable` →
R10 `soundness` assembly.
