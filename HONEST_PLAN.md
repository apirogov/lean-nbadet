# Plan to Complete the Soundness Proof

## Current state

### Soundness.lean — 4 sorries in `step3_4_combined`

Hypotheses taken by `step3_4_combined`:

| Hypothesis | Status | Derivation |
|---|---|---|
| `hstable` (Step 2: k-cut stable) | Not wired | `profile_stabilizes` needs `hmono` + `hbounded` |
| `hmono` (Step 1: cross-component monotonicity) | Not proven | Needs pipeline position tracking |
| `hsingleton` (profiles are `[position]`) | Not connected | `preSliceToComponent_rankProfile_singleton` proven, needs connecting to `macroStateSeq` |
| `hk_domrank` (domRank = k) | Not derived | Needs connection between profile stabilization and domRank (Phase 3) |
| `hpool_ge_k` | Not derived | From step output size ≥ k (which follows from domRank = k) |
| `hi₀_pos` (1 ≤ i₀) | Not derived | From `ms0` construction |

The 4 sorries:

1. **Case A, r < k**: green rank < k contradicts domRank = k
2. **Case A, r ≥ k**: rank ≥ k in surviving slice → position ≥ k after normalize
3. **Case B, r < k**: same as #1 (via `consolidated_lt_original_in_ranksAtEmpty`)
4. **Case B, r ≥ k**: same as #2

### Pipeline.lean — 0 sorries ✅

All plumbing lemmas proven: B1-B4, `consolidated_rank_tracking`, `consolidated_lt_original_in_ranksAtEmpty`, `green_iff_in_slice_and_ranksAtEmpty`, `minD` lemmas.

## Phases

### Phase 1: Derive green < k → contradiction from domRank = k (closes sorries #1, #3)

If `domRank = k` and `r < k` and `r ∈ green`:
- `r ∈ G` → `r ∈ G ++ R` (G is prefix of G++R)
- `domRank = minD 1 (G ++ R) ≤ r < k`
- Contradiction with `domRank = k`.

Straightforward list membership + arithmetic.

### Phase 2: Derive rank ≥ k → position ≥ k (closes sorries #2, #4)

If `domRank = k`, `r ≥ k`, `r` in surviving slice, `poolSize ≥ k`:
- `domRank = k` → no rank < k is red (red rank m < k → m ∈ R → domRank ≤ m < k)
- All right children with rank 0, ..., k-1 are non-empty (else their rank is red < k)
- They all survive → they all sort before left child (rank r ≥ k > their ranks)
- At least k entries sort before → position ≥ k

Needs: B4, step structure, normalize sorting. All available.

### Phase 3: Derive `hk_domrank` from stabilization

After profile stabilization at k, show `domRank = k` for all steps ≥ i₀.

Key question: **is k (the k-cut threshold where stabilization occurs) the same k as domRank?** If yes, this follows from the definition of stabilization. If no, a separate argument is needed.

### Phase 4: Derive remaining hypotheses

- `hmono`: cross-component monotonicity from `profile_monotone` + pipeline
- `hstable`: from `profile_stabilizes` (needs `hmono` + `hbounded`)
- `hsingleton`: connect `preSliceToComponent_rankProfile_singleton` to `macroStateSeq`
- `hpool_ge_k`: from step output size (domRank = k implies G++R non-empty implies entries exist)
- `hi₀_pos`, `ms0`, `hinit`, `htrans`: from `initialComponent` + pipeline

### Phase 5: Prove `soundness` theorem (not `True`)

Construct priority sequence, apply `step3_4_combined` + `soundness_conclusion`.

## Questions

1. Is the k in "k-cut stabilizes at rank k" the same as `domRank = min(G ++ R)`?

2. With singleton profiles, `kcutLast k [position] = position`. Step 3 says `mᵢ ≥ k`. Is this `position ≥ domRank`?

3. "k is never red" (Step 4): does this mean `k ∉ R`? Is this because `domRank = k` → k is green?

4. Cross-component monotonicity: is `q ≤ p` because `ρ_{i+1} ∈ leftChild(m)` with `m ≤ p` and the left child sorts at position ≤ p after normalize?

5. Does `poolSize ≥ k` follow from `domRank = k`?
