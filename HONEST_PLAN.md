# Plan to Complete the Soundness Proof

## Key definitions (confirmed by thesis author)

- **k** = the smallest dominating rank appearing infinitely often. NOT the per-step `domRank`. The per-step `domRank = min(G ++ R)` fluctuates; k is its smallest i.o. value.
- **Step 2**: the k-cut at rank k stabilizes: `profileEqk k p_i p_{i+1}` for all i ≥ i₀.
- **Step 3**: `kcutLast k p_i ≥ k` for all i ≥ i₀.
- **Step 4**: rank k is never red after i₀ (k ∉ R at any step ≥ i₀).

## What this means for the proof

**`hk_domrank` is WRONG and must be removed.** domRank is not constant at k. The contradiction in Steps 3+4 is NOT "domRank = k → green r < k impossible" per single step. It's:

- Assume position < k (for contradiction with Step 3).
- Left-child visits happen i.o. (C1).
- At EACH such visit, either:
  - Case 1 (right child non-empty): fresh rank → position changes → contradicts stability.
  - Case 2 (right child empty): inherited rank r < k → r is green → domRank ≤ r < k at that step.
- Case 2 produces domRank < k at infinitely many steps (since left-child visits are i.o.).
- But k is the smallest i.o. domRank. A smaller rank appearing i.o. contradicts minimality.
- Both cases contradict → position ≥ k.

**This is an INFINITE argument, not single-step.** The proof can't close at one left-child visit — it needs to show domRank < k i.o.

## Current state

### Soundness.lean — `step3_4_combined` needs restructuring

The lemma currently takes `hk_domrank` (wrong) and tries to derive a single-step contradiction. It should instead:

1. Assume position < k.
2. Show left-child visits i.o. produce domRank < k i.o. (via green rank < k).
3. This contradicts k being the smallest i.o. domRank.

Alternatively: keep the single-step structure but derive the contradiction from:
- k is the smallest i.o. domRank → domRank ≥ k for all sufficiently large steps (not domRank = k).
- Left-child visit at step j ≥ i₀ produces green r < k → domRank ≤ r < k at step j.
- Since left-child visits are i.o., domRank < k i.o. → contradicts domRank ≥ k eventually.

Actually, "k is smallest i.o." means domRank = k i.o. and domRank ≥ k eventually (no smaller rank i.o.). So the hypothesis should be:

`hmin_domrank : ∃ᶠ j in atTop, domRank_j = k ∧ ∀ r < k, ¬(r ∈ domRank i.o.)`

More concretely: `∀ r < k, ∀ᶠ j in atTop, domRank_j ≠ r` (no smaller rank appears i.o.).

Or even simpler: `∀ᶠ j in atTop, k ≤ domRank_j` (domRank ≥ k eventually).

### Revised hypotheses for `step3_4_combined`

Replace `hk_domrank` with:

```
hdomrank_ge_k : ∀ i ≥ i₀, k ≤ (prune (step ...)).domRank
```

This says: after stabilization, domRank ≥ k at every step. This follows from k being the smallest i.o. domRank (if domRank < k i.o., some rank < k is i.o., contradicting minimality).

With this:
- **Case A, r < k**: green r < k → domRank ≤ r < k. Contradicts `domRank ≥ k` at step j.
- **Case A, r ≥ k**: position ≥ k (derivation from `domRank ≥ k` → no red < k → right children survive).
- **Case B, r < k**: same as A.
- **Case B, r ≥ k**: same as A.

This is a SINGLE-STEP contradiction, which is what the current proof structure expects. The key: `domRank ≥ k` (not `domRank = k`) is the right hypothesis.

### Pipeline.lean — 0 sorries ✅

## Phases

### Phase 1: Replace `hk_domrank` with `hdomrank_ge_k`, derive green < k → contradiction

Hypothesis: `domRank ≥ k` at step j. Green r < k → r ∈ G → r ∈ G++R → domRank ≤ r < k. Contradiction. Closes sorries #1, #3.

### Phase 2: Derive rank ≥ k → position ≥ k from `domRank ≥ k`

If `domRank ≥ k`:
- No rank < k is red (red m < k → m ∈ R → domRank ≤ m < k, contradicting domRank ≥ k).
- All right children with rank 0,...,k-1 are non-empty (else their rank is red < k).
- They survive → sort before left child (rank r ≥ k) → position ≥ k.
- Needs hpool_ge_k for there to be ≥ k such right children.

Closes sorries #2, #4.

### Phase 3: Derive `hdomrank_ge_k` from "k is smallest i.o. domRank"

k is smallest i.o. domRank → domRank < k only finitely often → domRank ≥ k eventually. This is a standard fact about ℕ-sequences: if the smallest i.o. value is k, then values < k appear only finitely often, so eventually all values ≥ k.

### Phase 4: Derive remaining hypotheses

- `hmono`: cross-component monotonicity (needs pipeline tracking)
- `hstable`: from `profile_stabilizes` (needs `hmono` + `hbounded`)
- `hsingleton`: connect singleton lemma to `macroStateSeq`
- `hpool_ge_k`: from component having enough entries
- `ms0`, `hinit`, `htrans`, `hi₀_pos`: from `initialComponent` + pipeline

### Phase 5: Prove `soundness` theorem (not `True`)

Extract priority sequence, apply `step3_4_combined` + `soundness_conclusion`.

## Question answered

1. **k is the smallest dominating rank appearing i.o.** domRank fluctuates per-step. k is the limit. → `hk_domrank` is wrong, use `hdomrank_ge_k` (domRank ≥ k eventually).
