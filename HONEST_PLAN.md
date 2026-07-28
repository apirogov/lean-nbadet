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

All plumbing lemmas proven: B1-B4, `consolidated_rank_tracking`, `consolidated_lt_original_in_ranksAtEmpty`, `green_iff_in_slice_and_ranksAtEmpty`, `minD` lemmas.

### Soundness.lean — `step3_4_combined` with 4 sorries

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

## Phases

### Phase 1: Derive green < k → contradiction (closes sorries #1, #3)

If `domRank ≥ k` and `r < k` and `r ∈ green`:
- `r ∈ G` → `r ∈ G ++ R` (G is prefix of G++R)
- `domRank = minD 1 (G ++ R) ≤ r < k`
- Contradiction with `domRank ≥ k`.

Straightforward list membership + arithmetic. Uses `prune` definition structure.

### Phase 2: Derive rank ≥ k → position ≥ k (closes sorries #2, #4)

If `domRank ≥ k`, `r ≥ k`, `r` in surviving slice:
- `domRank ≥ k` → no rank < k is red (red m < k → m ∈ R → domRank ≤ m < k, contradicting ≥ k)
- All entries with rank 0..k-1 survive (frozen zone: non-empty and not red)
- They all sort before the left child (rank r ≥ k > their ranks) in normalize
- There are k such entries (by hpool_ge_k, arity ≥ k)
- Position ≥ k

Needs: B4 (`red_rank_not_in_surviving_slice`), step structure, normalize sorting. All available.

### Phase 3: Derive `hdomrank_ge_k`

k = smallest i.o. domRank → domRank < k only finitely often → domRank ≥ k eventually. Standard fact about ℕ-sequences.

### Phase 4: Derive remaining hypotheses and wire up

- `hmono`: cross-component monotonicity (pipeline position tracking)
- `hstable`: structural property of rank tree (frozen zone)
- `hsingleton`: connect to `macroStateSeq`
- `hpool_ge_k`: trivially true in single-component case
- `ms0`, `hinit`, `htrans`, `hi₀_pos`: from `initialComponent` + pipeline

### Phase 5: Prove `soundness` theorem (not `True`)

Extract priority sequence, apply `step3_4_combined` + `soundness_conclusion`.
