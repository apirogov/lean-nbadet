# Plan to Complete the Soundness Proof

## Resolved questions

### What is k?

k is the smallest dominating rank (domRank) appearing infinitely often in the priority sequence. The domRank fluctuates per-step but its smallest i.o. value is k. After some i₀, domRank ≥ k always (can be larger, never smaller). This is a standard fact about ℕ-sequences.

### What does "k-cut stabilizes" mean?

The k-cut at rank k stabilizes because: the rank tree has parent rank < child rank, so all ranks below domRank form a prefix that is frozen — reorganization (step/prune/normalize) only affects sets with rank ≥ domRank. Since domRank ≥ k after i₀, all ranks < k are frozen, so the k-cut (which lives below k) is stable.

This is NOT pure combinatorics about finite sets of profiles. It's a structural property of the rank tree: parents are smaller, so the prefix below the domRank boundary doesn't change.

### With singleton profiles, what does kcutLast mean?

After normalize, rank = id and profiles are `[position]`. `kcutLast k [position] = position`. Step 3 says `position ≥ k`. This means: the accepting state's position in the component is ≥ k, i.e., there are at least k entries before it. This is the number of frozen entries (ranks 0..k-1) that survive and sort before the accepting state.

### What does "k-cut extends" mean (Step 3, Case 1)?

With singleton profiles, "extends" means the position CHANGES (increases). The left child introduces a fresh rank ≥ poolSize > k. After normalize, this fresh rank sorts after all frozen entries (ranks < k), so the accepting state's position increases. This violates stability (position was constant). The position can't decrease either (monotonicity), so any change contradicts stability.

### What does "k is never red" mean (Step 4)?

k is never in the red set R = imgAlphaHat \ imgAlphaTilde after i₀. This is because k is active (Step 3 gives position ≥ k, so the accepting state's rank ≥ k, so k is "active" in the profile). If k were red (disappeared), the k-cut boundary would change, contradicting stabilization. Step 4 follows from Step 3 + stabilization.

### Is the proof single-component or multi-component?

Single-component Muller-Schupp. The `Component` type is generalized (supports shared rank pools for the modular construction), but the soundness proof tracks a single `Component Q poolSize` through `macroStateSeq`. The multi-component version (Phase 7) reduces TO this proof.

### Does poolSize ≥ k hold?

Trivially yes in the single-component case: the frozen zone has entries with ranks 0..k-1, so arity (= poolSize after normalize) ≥ k. No separate argument needed.
## Current state

### Pipeline.lean — 0 sorries ✅

All plumbing lemmas proven: B1-B4, `consolidated_rank_tracking`, `consolidated_lt_original_in_ranksAtEmpty`,
`green_iff_in_slice_and_ranksAtEmpty`, `minD` lemmas, **`domRank_le_of_green`** (added: green → domRank ≤ r).

### Soundness.lean — `step3_4_combined` FULLY PROVEN ✅ (0 sorry)

All four cases closed:
- Case A (`r ∈ ranksAtEmpty`), `r < k`: green → `domRank_le_of_green` → domRank ≤ r < k, contradicting domRank ≥ k.
- Case A, `r ≥ k`: counting (`sorted_rank_count_below` + `hfrozen`) → idx ≥ k; position-tracking ([P2-e]) → kcutLast = idx; h_const → idx < k. Contradiction.
- Case B (`r` from non-empty entry), `r < k`: `consolidated_lt_original_in_ranksAtEmpty` → green → same contradiction as Case A.
- Case B, `r ≥ k`: same counting + position-tracking as Case A.

Key new lemma: **`walkUp_succ`** (Soundness.lean) — equation lemma for `walkUp` (succ case),
needed to unfold `rankProfile` without `simp` recursion.
Key technique: **`Eq.subst` with explicit motive** to handle `Fin c.arity` dependent type
(barred all `rw`/`simp`/`cases` approaches; `Eq.subst` threads the equality through manually).

Hypotheses (after correction):

| Hypothesis | Status | Derivation |
|---|---|---|
| `hstable` (Step 2: k-cut stable) | Not wired | Structural property of rank tree (frozen zone below domRank) |
| `hmono` (Step 1: cross-component monotonicity) | Not proven | Needs pipeline position tracking |
| `hsingleton` (profiles are `[position]`) | Not connected | `preSliceToComponent_rankProfile_singleton` proven, needs connecting to `macroStateSeq` |
| `hdomrank_ge_k` (domRank ≥ k after i₀) | Not derived | From k = smallest i.o. domRank → no smaller value i.o. → eventually all ≥ k |
| `hpool_ge_k` (arity ≥ k) | Not derived | Trivially true (frozen zone has entries 0..k-1) |
| `hi₀_pos` (1 ≤ i₀) | Not derived | From ms0 construction |

The 4 sorries:

1. **Case A, r < k**: green rank < k → domRank ≤ r < k → contradicts domRank ≥ k
2. **Case A, r ≥ k**: rank ≥ k in surviving slice → position ≥ k (counting frozen entries)
3. **Case B, r < k**: same as #1 (via `consolidated_lt_original_in_ranksAtEmpty`)
4. **Case B, r ≥ k**: same as #2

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
- **Thesis (det:1978–1993):** `normalize` assigns `rank = depth in the rank tree`
  (children rank = parent+1, siblings same rank); the left child gets rank
  `parent_rank + 1`. The rank-tree structure is **preserved**, profiles are
  **multi-element** rank-tree paths, and the accepting left-branch makes a profile
  **longer** (= *better* in the lex order `⪯`), which is how Step-1 monotonicity
  `p_i ⪰_{k_i} p_{i+1}` holds.
- **Formalization:** `leftChild_rank_eq_fresh` gives left children a **fresh rank
  `poolSize + k`**, and `normalize = mergeSort by rank · mapIdx rerank` **sorts by
  rank and reranks to `id`** (flat: `macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`,
  `profileAt_singleton`). This **collapses** profiles to singletons `[position]`,
  destroying the rank-tree depth structure that the thesis's monotonicity needs.

So the formalization's `step`/`normalize` implement a **flat** construction that
differs from the thesis's **depth-based** one. The tractable hmono pieces proven
this session (`rightChild_sorted_index_le`, `leftChild_sorted_index_le_of_empty_right`,
`reducedSucc_pos_le_of_mem_image`, `profileAt_succ_eq_sortedIndex`,
`kcutLast_profileAt_eq_of_idxOf`) correctly handle the right-child, predecessor,
and left-child-empty-right cases (position does not increase there), but the
**direct accepting left-branch with non-empty right child** genuinely increases the
position in the flat model, so no lemma can rescue universal `hmono` here.

**Implication.** `profile_stabilizes` (which derives `hstable` from universal
`hmono` + bounded) and `step3_4_combined` (which assumes `hmono ∀ i ≥ i₀`) both
need a true `hmono`. With the flat model, the planned route is **blocked**.

**Options to unblock (decision needed):**
- **A. Match the thesis:** redefine `step` (left-child rank = `parent_rank + 1`) and
  `normalize` (assign `rank = depth`, preserve tree; do NOT sort). Big refactor —
  invalidates `leftChild_rank_eq_fresh`, `rightChild_rank_eq_pos`,
  `step_entries_normalized`, `step_ranks_nodup`, `step_rank_below_count`,
  `rightChild_sorted_index_le`, `leftChild_sorted_index_le_of_empty_right`,
  `macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`, `profileAt_singleton`,
  the position-tracking lemmas, etc. Then `hmono` becomes provable via the thesis's
  "longer profile = better" argument.
- **B. Keep the flat model, find an alternative soundness route** that does not need
  universal position-monotonicity. Not obvious — the flat model's `hmono` is false,
  so `profile_stabilizes` cannot be applied as-is.
- **C. The flat model may be a known variant (e.g. Schewe-style fresh ranks) whose
  correct soundness argument differs from the thesis's** — needs literature check
  before refactoring.

### Literature-check result (option C) — flat model is NOT a known variant

The thesis's `normalize` (det:434–443, the Muller–Schupp version the formalization
implements with `merge = id`) is precise:

> `normalize` returns `(α', t')` with **`t' := tilde{t}`** (the post-prune tuple,
> **order unchanged**) and a bijective ranking `α' : [1..|t'|]→[1..|t'|]` such that
> `tilde{α}(j) < tilde{α}(k) ⇒ α'(j) < α'(k)` … "if there are several such `α'`,
> any of these works" (det:438–439).

So the thesis **reranks respecting the rank preorder but does NOT reorder the
tuple**. The rank-tree parent (`↑(i) := min_{i<j} {j | rank j < rank i}`, det:496) is
**preserved** — because the tuple order is unchanged, rank inversions remain
(`rank j < rank i` for some `j > i`), so `parent ≠ none`, profiles are
**multi-element** rank-tree paths, and Step-1 monotonicity works via the accepting
left-branch making a profile **longer** (= better). The freedom in det:438–439 is
ONLY in tie-breaking `α'` (among equal `tilde{α}` ranks), NOT in reordering `t'`.

The formalization's `normalize = mergeSort by rank · mapIdx (rerank to id)`
(`Pipeline.lean`, per `MASTER_PLAN.md:238`) **reorders the tuple** (sorts it),
which is **outside** the thesis's spec (`t' := tilde{t}` is fixed). Sorting places
positions in increasing-rank order, so `rank = id` is increasing and `parent i`
(nearest `j > i` with `rank j < rank i`) is **always none** → flat tree → singleton
profiles `[position]`. The rank tree — which the thesis's monotonicity REQUIRES —
is destroyed. (The "any α' works" freedom does not license reordering `t'`; it
only licenses tie-breaking among equal ranks.)

**Conclusion:** the flat model is a **misreading of det:434–443** (the
`MASTER_PLAN.md:238` gloss "sort by rank, renumber 0..n−1" is wrong — the thesis
keeps the tuple order and only reranks). It is not a known-correct Schewe/LAR
variant (Schewe orders by *latest appearance*, not by rank). The correct fix is
**option A, narrowly**: change `normalize` to **keep the post-prune tuple order**
and only **rerank to a compact order-respecting bijection** (preserving the rank
tree), instead of `mergeSort + mapIdx`. This invalidates the flat-model lemmas
(`macroStateSeq_rank_eq_val`, `macroStateSeq_parent_none`, `profileAt_singleton`,
`step_ranks_nodup`, `step_rank_below_count`, `rightChild_sorted_index_le`,
`leftChild_sorted_index_le_of_empty_right`, the position-tracking lemmas) — they
were built for the flat tree and must be rebuilt around the structured tree. The
3 lemmas added this session remain valid as *position-tracking scaffolding* but
their `hmono` application collapses (positions are no longer the whole profile).

## Phases

### Phase 1: Derive green < k → contradiction (closes sorries #1, #3) ✅ DONE

If `domRank ≥ k` and `r < k` and `r ∈ green`:
- `r ∈ G` → `r ∈ G ++ R` (G is prefix of G++R)
- `domRank = minD 1 (G ++ R) ≤ r < k`
- Contradiction with `domRank ≥ k`.

Closed via new lemma `domRank_le_of_green` (Pipeline.lean) + `hdomrank_ge_k` + omega.
The two `sorry`s at Soundness.lean (Case A & Case B, `r < k`) are gone.

### Phase 2: Derive rank ≥ k → position ≥ k (closes sorries #2, #4) — HARD, needs new infrastructure

If `domRank ≥ k`, `r ≥ k`, `r` in surviving slice, `ρ_{j+1} ∈ e_surv.s`:
- `domRank ≥ k` → no rank < k is red (red m < k → m ∈ R → domRank ≤ m < k, contradicting ≥ k)
- All entries with rank 0..k-1 survive (frozen zone: non-empty and not red)
- They all sort before the left child (rank r ≥ k > their ranks) in normalize
- There are k such entries (by hpool_ge_k, arity ≥ k)
- Position ≥ k → contradicts `h_const` (position = p < k)

**Investigation result (the two remaining `sorry`s are NOT provable with existing infrastructure).**
The following lemmas DO NOT exist and must be built (in this order):

- **[P2-a] `domRank_le_of_red`** — `r ∈ (prune ps).red → (prune ps).domRank ≤ r`.
  ✅ DONE (Pipeline.lean). Provable from `List.minD_le_of_mem` + `r ∈ R → r ∈ G++R`. Needed for "no rank < k is red".
- **[P2-b] Frozen-zone persistence** — ranks `0..k-1` are present, non-empty, and survive across steps
  (deep structural property of the rank tree; parent rank < child rank → prefix below domRank frozen).
  Currently: **partial** — see decomposition below. This is the deepest missing piece (the long pole).

  **Frozen-zone decomposition (uncovered this session):**
  - [P2-b-i] **DONE** `surviving_rank_below_domRank_from_nonempty` (Pipeline.lean):
    every surviving rank `r < domRank` comes from a non-empty entry of `ps` (NOT via empty
    consolidation). Proof: ranksAtEmpty → green → `domRank ≤ r` (contradicts `r < domRank`).
    Uses `consolidated_rank_tracking` + `domRank_le_of_green`. This is the key structural fact.
  - [P2-b-ii] **Key remaining gap — non-emptiness of right children at positions `< k`.**
    Since after `normalize` the component has `c.rank = id` (`preSliceToComponent_rank_eq_val`):
      * left children get fresh rank `poolSize + i ≥ k` (since `hpool_ge_k`: poolSize ≥ k),
      * right children inherit rank `c.rank i = i`.
    So ranks `< k` in `step c x` come ONLY from right children at positions `< k`.
    Surviving ranks `< k` ↔ non-empty right children at positions `< k` (via [P2-b-i]).
    **NEEDED and NOT FOUND**: a lemma that right children at positions `0..k-1` are non-empty
    (given `domRank ≥ k`, `hstable`, the frozen-zone stability). This is the genuine long pole:
    it requires the rank-tree stability argument (`parent_rank_lt`) showing the sets below
    rank `k` don't reorganize, so their non-accepting successor structure persists.
    No existing lemma or partial result. Multi-step effort.
  - [P2-b-iii] Counting: `arity ≥ k` (from `hpool_ge_k` + `poolSize = arity` after normalize) gives
    ≥ k positions `< k`; with [P2-b-ii] each contributes one surviving entry with rank `< k`.
- **[P2-c] `normalize_sorts_by_rank`** — sortedness via `List.pairwise_mergeSort'`.
  ✅ DONE (Pipeline.lean). `mergeSort` output is `Pairwise (·.r ≤ ·.r)` by original rank.
  Also added: `sorted_rank_count_below` — in a rank-sorted list, entry with rank `≥ k`
  at index `i` implies `count(rank < k) ≤ i`. Proved by induction on the list.
  These two together give: after `normalize`, entries with original rank `< k` sort
  before entries with original rank `≥ k`, and the count of frozen entries bounds
  the position of any rank-`≥k` entry.
- **[P2-d] `normalize_preserves_s_with_index`** — for `e ∈ ps`, `∃ i, ((normalize ps)[i]).s = e.s`.
  ✅ DONE (Pipeline.lean). Proved via `mergeSort_perm` + `Perm.map` + a `mapIdx`-only-renumbers-`.r` helper
  (`mapIdx_map_s_eq`). Combined with `.s` pairwise disjointness (`mapIdx_preserves_pairwise_s`, exists) this pins the unique index.
- **[P2-e] Position-tracking lemma (the crux)** —
  `kcutLast k (profileAt (j+1)) = e_surv's index in the sorted pruned slice`.
  Chain: e_surv ∈ prune_j.slice → (mergeSort_perm) → e_surv ∈ sorted → (mem_iff_getElem) → sorted[idx] = e_surv
  → (normalize = sorted.mapIdx) → (normalize)[idx].s = e_surv.s → (preSliceToComponent) → c_{j+1}.comp.sets idx = e_surv.s
  → ρ_{j+1} ∈ e_surv.s → ρ_{j+1} ∈ c_{j+1}.comp.sets idx → (idxOf_unique) → idxOf = some idx
  → (rankProfileOf) → rankProfile c_{j+1} idx → (preSliceToComponent_rankProfile_singleton) → [idx]
  → (profileAt) → [idx] → (kcutLast_singleton) → idx.
  Status: **NOT yet built** — the chain is clear, all ingredients exist, but threading through
  `macroStateSeq_succ` → `macroTransition` → `msComponentTransition` → `preSliceToComponent` requires
  careful unfolding (follow pattern from `run_containment` at Soundness.lean:2215-2222).
  The `hfrozen` hypothesis has been added to `step3_4_combined` to supply the frozen-zone count.
  The counting argument (sorted_rank_count_below + hfrozen) is proven inline; only [P2-e] remains as `sorry`.
- **[P2-f] Counting argument** — ✅ DONE (inline in step3_4_combined, Case A & B r ≥ k branches).
  `e_surv ∈ sorted` → `sorted[idx] = e_surv` → `sorted[idx].r ≥ k` → `sorted_rank_count_below` →
  `count(rank < k) ≤ idx`. `hfrozen` → `count ≥ k` → `idx ≥ k`. PROVEN.
  Only the position-tracking [P2-e] is needed to connect `idx` to `kcutLast k (profileAt (j+1))`.

Status of available plumbing (from investigation):
- `normalize` = `ps.mergeSort (·.r ≤ ·.r) |>.mapIdx fun i e => ⟨e.s, i⟩` (Pipeline.lean:538) — after normalize, `rank i = i`.
- `normalize_preserves_union` (Pipeline.lean:634) — gives union membership, NOT per-entry index.
- `preSliceToComponent_rank_eq_val` (Pipeline.lean:1449) — `(preSliceToComponent ps).rank i = i`.
- `idxOf_unique` (MacroState.lean:118) — `q ∈ c.sets i → q ∈ c.sets j → i = j`.
- `hpool_ge_k` is a HYPOTHESIS of `step3_4_combined` (not a derived lemma).

**Recommended next step:** build [P2-c] (normalize-sort, check mathlib `mergeSort` API) and
[P2-d] (per-entry `.s` preservation with index), since they are local to `normalize` and don't need
the deep frozen-zone property. [P2-b] (frozen-zone persistence) is the long pole and may require
reasoning about the full `macroStateSeq` rank-tree invariant, not a single slice.

### Phase 3: Derive `hdomrank_ge_k` ✅ DONE

`frequently_le_min_eventually_ge` (Soundness.lean): if `k` is the smallest value
appearing infinitely often in `f : ℕ → ℕ` (i.e., `∀ p < k, ¬ ∃ᶠ f = p`), then
`∃ i₀, ∀ i ≥ i₀, k ≤ f i`. Proof: `f i < k ↔ ∃ p ∈ Finset.range k, f i = p`;
commute `∃ᶠ` past finite `∃` (`frequently_exists_finset`); `not_frequently` +
`eventually_atTop`. Applied with `f = domRank sequence` → `hdomrank_ge_k`.

### Phase 4: Derive remaining hypotheses and wire up — IN PROGRESS

- `hsingleton`: ✅ DONE — `profileAt_singleton` (Soundness.lean). For `n ≥ 1`,
  `profileAt n = [position]` (from `macroStateSeq_rank_eq_val` (rank=id, rfl) +
  `macroStateSeq_parent_none` (parent=none from rank=id) + `walkUp_succ` +
  `Eq.subst` for Fin type).
- `hdomrank_ge_k`: ✅ DONE (Phase 3, `frequently_le_min_eventually_ge`).
- `hpool_ge_k`: follows from `hfrozen` (≥ k entries with rank < k → slice length ≥ k → poolSize ≥ k). Not yet proven independently.
- `hmono`: cross-component monotonicity (pipeline position tracking). **Tractable core DONE,
  long pole remaining** (see "Phase 4: `hmono` infrastructure" below for details).
  After normalize `rank = id`, so `profileAt n = [position(ρ_n)]` (singleton) and `hmono`
  reduces to `position(ρ_{i+1}) ≤ position(ρ_i)`. The right-child and left-child-empty-right
  cases are fully proven (`rightChild_sorted_index_le`, `leftChild_sorted_index_le_of_empty_right`,
  `reducedSucc_pos_le_of_mem_image`, `profileAt_succ_eq_sortedIndex`, `kcutLast_profileAt_eq_of_idxOf`).
  The left-child-NON-empty-right case + universal `hmono` need the frozen-zone invariant ([P2-b-ii]).
- `hstable`: from `profile_stabilizes` (needs `hmono` + `hbounded`). **Blocked on `hmono`.**
- `hfrozen`: frozen zone persistence ([P2-b-ii]). NOT proven (long pole).
- `ms0`, `hinit`, `htrans`, `hi₀_pos`: from `initialComponent` + pipeline. NOT yet wired.

### Phase 4: `hmono` infrastructure — IN PROGRESS (tractable core DONE)

**Proven (Pipeline.lean, all sorry-free):**
- `rightChild_rank_eq_pos` — right child of position `p` has rank `p` (normalized component).
- `leftChild_rank_eq_fresh` — left child of position `p` has rank `poolSize + p`.
- `step_entries_normalized` — step output structure: right children ranks `0..arity-1`,
  left children ranks `poolSize..poolSize+arity-1`. After normalize (sort by rank), all
  right children sort before all left children (since `i < poolSize` when `poolSize ≥ arity`).
- `step_ranks_nodup` — step output ranks are pairwise distinct (normalized component).
- `sorted_nodup_pos_le_rank` — in a rank-sorted, rank-distinct slice, index `≤ rank`.
- `prune_ranks_nodup` / `sorted_prune_ranks_nodup` — prune/normalize preserve rank-distinctness.
- `nonempty_entry_survives_prune_rank_le` (B1 strengthened) — surviving rank `≤` original.
- `step_rank_below_count` — **sorry CLOSED** ✅. Counting via indicator-sum = `min arity p`
  (`sum_range_indicator`): `filter(rank < p).length = Σ 1_{n<p} = min arity p ≤ p`. No
  `Finset`/`Sublist` API needed.
- `rightChild_sorted_index_le` — right child of position `p` (non-empty) sorts at sorted
  index `≤ p` (via `sorted_nodup_pos_le_rank` + surviving consolidated rank `≤ p`).
- `leftChild_sorted_index_le_of_empty_right` — left child of position `p` sorts at sorted
  index `≤ p` when the right child is empty (left child absorbs the empty right child's
  rank `p` into its trailing → consolidated rank `≤ p`).
- `reducedSucc_pos_le_of_mem_image` — **`hmono` core**: if `q' ∈ reducedSucc c k x`
  (`k` = leftmost position reaching `q'`) and `q' ∈ setImage(sets p, x)`, then `k ≤ p`.
  Engine of cross-step position monotonicity: the successor's reaching position `k` is `≤`
  `ρ_j`'s position `p` (since `ρ_j ∈ sets p` + `Tr` → `ρ_{j+1} ∈ setImage(sets p)`).

**Proven (Soundness.lean, all sorry-free):**
- `kcutLast_profileAt_eq_of_idxOf` — "current-position" half of `hmono`: if
  `idxOf (c_n) (ρ_n) = some p`, then `kcutLast k (profileAt n) = (p : ℕ)`. Strengthens
  `profileAt_singleton` (pins the singleton element to the specific `idxOf` position).
- `profileAt_succ_eq_sortedIndex` — "succ-position" half of `hmono` ([P2-e] extracted,
  reusable): if surviving entry `e_surv` is at sorted index `idx` of the pruned step slice
  and `ρ_{j+1} ∈ e_surv.s`, then `kcutLast k (profileAt (j+1)) = idx`. Extracts the chain
  inlined in `step3_4_combined`, replacing its `walkUp` tail with a call to
  `kcutLast_profileAt_eq_of_idxOf`.

**`hmono` case status** (chain: `kcutLast(profileAt(j+1)) = idx ≤ k ≤ p = kcutLast(profileAt j)`):
- **Right-child case**: `idx ≤ k` (`rightChild_sorted_index_le`) + `k ≤ p`
  (`reducedSucc_pos_le_of_mem_image`) + position-tracking
  (`profileAt_succ_eq_sortedIndex` + `kcutLast_profileAt_eq_of_idxOf`). **All ingredients proven.**
- **Left-child-with-empty-right case**: `idx ≤ k` (`leftChild_sorted_index_le_of_empty_right`)
  + same chain. **All ingredients proven.**
- **Left-child-with-NON-empty-right case (the long pole)**: the left child sorts at rank
  `poolSize + k` (after all right children), so its position can exceed `p`. Universal
  `hmono` (`∀ i, profileLEk k (profileAt(i+1)) (profileAt i)`) therefore requires the
  **frozen-zone / rank-tree stability invariant** ([P2-b-ii]) to rule out such position
  jumps after stabilization. No existing lemma or partial result. Multi-step effort.

**Remaining for `hmono`:**
- **Frozen-zone stability ([P2-b-ii])**: ranks `< k` are present, non-empty, and survive
  across steps (parent rank `<` child rank → prefix below domRank frozen). Genuine long pole.
- **Assemble `hmono` theorem**: wire the cases via `run_containment` + transition
  (`ρ_j ∈ sets p` + `Tr` → `ρ_{j+1} ∈ setImage(sets p)` → `reducedSucc_pos_le_of_mem_image`
  gives `k ≤ p`) + `reducedSucc_eq_leftChild_union_rightChild` (child split) + the bounds above.

### Phase 5: Prove `soundness` theorem (not `True`)

Extract priority sequence, apply `step3_4_combined` + `soundness_conclusion`.
