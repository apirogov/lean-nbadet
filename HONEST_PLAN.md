# Honest Plan to Complete the Soundness Proof

## Current state (committed)

### Soundness.lean — 4 sorries in `step3_4_combined`

The lemma `step3_4_combined` takes these hypotheses:

| Hypothesis | Status | Can it be derived? |
|---|---|---|
| `hstable` (Step 2: k-cut stable) | Needs `hmono` + `hbounded` to apply `profile_stabilizes` | Yes (Step 1 + Step 2 are proven) |
| `hmono` (Step 1: cross-component monotonicity) | NOT proven (only within-component) | Unclear |
| `hsingleton` (profiles are `[position]`) | Proven for `preSliceToComponent`, not connected to `macroStateSeq` | Should be straightforward |
| `hk_domrank` (domRank = k) | NOT derived | Needs connection between profile stabilization and domRank |
| `hpool_ge_k` | NOT derived | From `hcount_k(i-1)` for `i > i₀` |
| `hi₀_pos` (1 ≤ i₀) | Needs `ms0` construction | Should be straightforward |

The 4 sorries in the proof body:

1. **Line 2547** (Case A, r < k): `simp only [prune, hk] at *; sorry`
   - Need to show: green r < k contradicts domRank = k
   - Derivation: r ∈ G → r ∈ G++R → domRank = minD 1 (G++R) ≤ r < k. But domRank = k. Contradiction.

2. **Line 2549** (Case A, r ≥ k): `sorry`
   - Need to show: rank r ≥ k in surviving slice → position ≥ k after normalize
   - Derivation: domRank = k → no rank < k is red (red = imgAlphaHat \ imgAlphaTilde, and red < k would give domRank ≤ red < k). So all right children with rank < k survive. There are min(poolSize, k) ≥ k such (by hpool_ge_k). They all sort before the left child (rank r ≥ k > their ranks). So position ≥ k.

3. **Line 2625** (Case B, r < k): `sorry`
   - Need to show: green r < k (derived via `consolidated_lt_original_in_ranksAtEmpty`) contradicts domRank = k
   - Same derivation as sorry #1.

4. **Line 2627** (Case B, r ≥ k): `sorry`
   - Same as sorry #2.

### Pipeline.lean — 0 sorries ✅

All plumbing lemmas proven.

## The plan

### Phase 1: Derive `hno_green_below_k` from `hk_domrank` (closes sorries #1 and #3)

**Lemma to prove:** if `domRank = k` and `r < k` and `r ∈ green`, then contradiction.

Proof:
- `domRank = List.minD 1 (G ++ R)` (from `prune` definition)
- `r ∈ green` means `r ∈ {n | n ∈ G}` (from `prune` definition, `green := {n | n ∈ G}`)
- `G = imgAlphaTilde.filter(· ∈ ranksAtEmpty)` (from `prune` definition)
- `r ∈ G` means `r ∈ G ++ R` (since `G` is a prefix of `G ++ R`)
- `List.minD 1 (G ++ R)` is the minimum of `G ++ R` (with default 1 for empty)
- If `r ∈ G ++ R` and `r < k`, then `minD 1 (G ++ R) ≤ r < k`
- But `domRank = minD 1 (G ++ R) = k ≥ k > r`. Contradiction.

This is straightforward arithmetic + list membership reasoning. Should close both sorries #1 and #3.

### Phase 2: Derive position ≥ k for rank r ≥ k (closes sorries #2 and #4)

**Lemma to prove:** if `domRank = k`, `r ≥ k`, `r` in surviving slice, `poolSize ≥ k`, then `kcutLast k (profileAt (i+1)) ≥ k`.

Proof:
- `domRank = k` → no rank < k is red (if rank m < k is red, m ∈ R, so m ∈ G++R, domRank ≤ m < k, contradiction)
- By B4 (`red_rank_not_in_surviving_slice`): red ranks not in surviving slice
- Contrapositive: ranks in surviving slice are NOT red
- Right children have ranks 0, 1, ..., poolSize-1 (all < poolSize)
- Ranks < k that are in the step output (imgAlphaHat) AND survive (imgAlphaTilde):
  - Right children with rank m < k: if they're non-empty, they survive. We need to show they're not red.
  - Actually: if a right child with rank m < k is EMPTY, its rank m goes to ranksAtEmpty but NOT to imgAlphaTilde (dropped). So m ∈ R (red). But red < k → domRank ≤ m < k. Contradiction.
  - So ALL right children with rank m < k that exist in the step output MUST be non-empty (otherwise rank m is red < k, contradiction).
  - Therefore ALL right children with rank 0, ..., min(k, poolSize)-1 are non-empty → they all survive → they're all in the surviving slice.
- After normalize (mergeSort by rank, renumber 0..n-1):
  - All these surviving right children have rank < k ≤ r (left child's rank)
  - They sort before the left child in the sorted list
  - There are min(k, poolSize) ≥ k of them
  - So the left child's position ≥ k
- `profileAt (i+1)` = `[position]` (singleton), `kcutLast k [position] = position` ≥ k

This is the key argument. Needs:
- B4 (`red_rank_not_in_surviving_slice`) ✅ proven
- Step output structure (right children have ranks 0..poolSize-1) — from `step` definition ✅
- `normalize` sorts by rank — from `normalize` definition ✅
- Position = number of entries sorting before — from `normalize = mergeSort + mapIdx` ✅

### Phase 3: Derive `hk_domrank` from stabilization

**This is the hardest part.** Need to show: after profile stabilization at k, `domRank = k` for all subsequent steps.

Thesis argument: k is the smallest dominating rank that appears infinitely often. The profile stabilizes at k because the k-cut stops changing. The dominating rank IS the rank at which the k-cut boundary sits — it's `kcutLast k (profile)` = `mᵢ`. After stabilization, `mᵢ` is constant, so the dominating rank is constant at `mᵢ = k`.

Wait — is `k = domRank` or `k = kcutLast k (profile)`? These are different:
- `domRank = minD 1 (G ++ R)` — from the priority computation
- `kcutLast k (profile) = position` — from the profile

In the thesis, k is chosen as "the smallest rank that dominates i.o." — this IS `domRank`. The k-cut is `cut_k(profile)` where this k is used as the threshold. After stabilization, `kcutLast k (profile)` = constant `m`. Step 3 proves `m ≥ k`.

So `hk_domrank` means `domRank = k` at every step ≥ i₀. This is NOT directly about the profile — it's about the PRIORITY sequence. The profile stabilizes (hstable), and separately the dominating rank stabilizes.

Actually, the thesis's Step 2 says "the k-cut stabilizes at rank k". This means: there exists k such that `cut_k(p_i) = cut_k(p_{i+1})` for all i ≥ i₀. The thesis then uses this k for Steps 3+4.

But `domRank` is computed per-step from `prune`. The connection: `domRank = k` iff `k = min(G ++ R)`. This is about green/red sets, not profiles.

**Question for thesis reader:** Is the k in "k-cut stabilizes at rank k" the same k as `domRank`? Or is k any parameter, and the thesis happens to pick k = domRank?

If k is arbitrary: we need a separate argument that domRank stabilizes.
If k = domRank: we need to prove domRank is the k where stabilization happens.

### Phase 4: Wire up the soundness theorem

- Construct `ms0` from `nba.start` + `initialComponent`
- Construct `hinit` from `acceptingRun_start`
- Construct `htrans` from pipeline invariants (non-empty normalized slices)
- Derive `hsingleton` from `macroStateSeq` always producing `preSliceToComponent` components
- Derive `hmono` from `profile_monotone` (within-component) + pipeline position tracking
- Derive `hstable` from `profile_stabilizes` (needs `hmono` + `hbounded`)
- Derive `hk_domrank` (Phase 3)
- Extract priority sequence: `priority i = (prune (step nba (macroStateSeq ... i).comp (w i))).priority`
- Apply `soundness_conclusion`

### Phase 5: Prove the `soundness` theorem (not `True`)

Replace `True` with the actual DPA acceptance statement and prove it using `step3_4_combined` + `soundness_conclusion`.

## Questions for the thesis reader

1. **Is k = domRank?** In the thesis, is the k in "k-cut stabilizes at rank k" the same as `domRank = min(G ++ R)`? Or is k any parameter and the thesis happens to pick it?

2. **How does domRank relate to the profile?** With singleton profiles `[position]`, `kcutLast k [position] = position`. The thesis says `mᵢ ≥ k` (Step 3). But `mᵢ = kcutLast k (profile) = position`. So Step 3 says `position ≥ k = domRank`? Is this the right reading?

3. **Step 4 says "k is never red".** Does this mean `k ∉ R` (k not in the red set), or `domRank ≠ k` when k would be red? If `k ∉ R`, is this because `domRank = k` → k ∈ G → k is green → k ∉ R?

4. **Cross-component monotonicity (Step 1):** The within-component version is proven (`profile_monotone`). The cross-component version needs: if `ρ_i` is at position `p` in `c_i`, and `ρ_{i+1}` is at position `q` in `c_{i+1}`, then `profileLEk k [q] [p]` i.e. `q ≤ p`. Is this because `ρ_{i+1} ∈ leftChild(m)` with `m ≤ p` (from `reducedSucc` ordering), and after normalize, the left child sorts at position ≤ p?

5. **Does poolSize ≥ k follow from domRank = k?** If `domRank = k ≥ 1`, then `G ++ R` is non-empty, meaning there are green or red ranks. Green ranks are in `imgAlphaTilde` (surviving), red ranks are in `imgAlphaHat` (step output). So the step output has at least 1 entry with rank ≤ k. But poolSize ≥ k needs poolSize to be large enough. Is this guaranteed?
