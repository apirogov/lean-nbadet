# Implementation Plan: Soundness Steps 3 & 4

## Context

The `soundness` theorem (Soundness.lean:2270) currently has type `True` (placeholder).
Steps 1 (profile monotonicity) and 2 (profile stabilization) are PROVEN.
The conclusion (`soundness_conclusion`) is PROVED.
Steps 3 and 4 are the missing "pipeline semantics" arguments connecting the
abstract profile theory to the concrete `step`/`prune`/`normalize` behavior.

**Thesis references:** det:1508–1516 (Step 3), det:1518–1532 (Step 4),
det:1534–1536 (conclusion assembly).

---

## Overview of the argument

```
Step 1 (PROVEN): pᵢ ⪰_{kᵢ} pᵢ₊₁     (profile monotonicity)
Step 2 (PROVEN): k-cut stabilizes at k  (finiteness + non-increasing)
Step 3 (MISSING): mᵢ ≥ k after i₀       (accepting run forces k-cut boundary)
Step 4 (MISSING): k never red after i₀  (red would shrink k-cut → contradiction)
Conclusion (PROVEN): smallest i.o. priority is 2k (even) → DPA accepts
```

---

## Data flow and existing infrastructure

### Run tracking (all PROVEN)
- `acceptingRun nba w haccept : ℕ → Q` — the accepting NBA run.
- `acceptingRun_start` ✅, `acceptingRun_trans` ✅, `acceptingRun_inf_accept` ✅.
- `macroStateSeq nba ms0 w htrans : ℕ → MacroStateAt Q` — macro-state sequence.
- `run_containment` ✅: `ρ_i ∈ (c_i).Q_t` for all `i`.
- `profileAt nba w haccept ms0 hinit htrans n : List ℕ` — rank-profile of `ρ_n` in `c_n`.

### Pipeline (all PROVEN, no sorries)
- `step nba c x : PreSlice Q` — splits each `S_i` into leftChild (accepting) / rightChild (non-accepting).
  - Left child rank: `poolSize + i` (fresh).
  - Right child rank: `c.rank i` (inherited).
- `prune ps : PruneResult Q` — drops empties, consolidates ranks, computes:
  - `slice` = surviving entries with consolidated ranks.
  - `green : Set ℕ` = surviving ranks that were at empty positions (`img(α̃) ∩ ranksAtEmpty`).
  - `red : Set ℕ` = disappeared ranks (`img(α̂) \ img(α̃)`).
  - `domRank` = `min(green ∪ red)` (or 1 if empty).
  - `priority` = `2*domRank` if `domRank ∈ green` (even), else `2*max 1 domRank - 1` (odd).
- `msPriority nba c x : ℕ` = `(prune (step nba c x)).priority`.
- `priority_even_iff_green` ✅: `Even(priority) ↔ domRank ∈ green`.

### Profile theory (all PROVEN)
- `kcut k p` — prefix up to and including first rank ≥ k.
- `kcutLast k p : ℕ` — last element of the k-cut (= `mᵢ` in thesis).
- `profileLEk`, `profileEqk`, `profileLT` — ordering relations.
- `profile_stabilizes` ✅: from `hmono` + `hbounded`, ∃ `i₀`, k-cuts equal after `i₀`.

---

## What Step 3 proves (det:1508–1516)

**Informal claim:** After the k-cut stabilizes at some rank `k` (Step 2), the
last rank `mᵢ := kcutLast k (profileAt n)` stays `≥ k` for all `i ≥ i₀`.

**Why:** The accepting run `ρ` visits `q_F` (accepting state) infinitely often.
When `ρ_i = q_F`:
- `q_F ∈ nba.accept`, so `q_F` goes to a **left child** in `step`.
- If the left child is non-empty (it is, since `q_F` is in it), it survives `prune`.
- The left child has rank `poolSize + i` (fresh rank, which is > all existing ranks
  after normalize, so > k).
- This means there's always a rank ≥ k active at the tracked position —
  equivalently, `mᵢ ≥ k` (the k-cut boundary is at position with rank ≥ k).

**Contradiction if `mᵢ < k`:** If the last rank of the k-cut were `< k`, it means
ALL ranks in the profile are < k. But the accepting run visits q_F i.o., and q_F
goes to a left child with a fresh rank > k (after normalize). This fresh rank
appears in the profile, contradicting "all ranks < k".

### Lemma 3.1: `accepting_state_goes_left`

```lean
lemma accepting_state_goes_left
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (i : Fin c.arity) (x : Symbol)
    (qF : Q) (hqF : qF ∈ nba.accept)
    (hq : qF ∈ c.sets i) :
    qF ∈ leftChild nba c i x := by
  -- Proof: qF ∈ reducedSucc(c, i, x) ∩ nba.accept = leftChild.
  -- qF ∈ reducedSucc: qF is a successor of some q ∈ c.sets i (via Tr).
  --   But we need Tr(q, x, qF) for some q ∈ c.sets i. This is NOT given
  --   in the hypothesis! We need: qF ∈ nba.setImage (c.sets i) x.
  sorry
```

**ISSUE:** `leftChild = reducedSucc ∩ accept`. `reducedSucc(S_i)` = successors of
`S_i` not reached from left positions. If `qF` is the accepting state that `ρ` visits
at time `i`, then `qF = ρ_i`, and we know `Tr(ρ_{i-1}, w_{i-1}, ρ_i)`. So `qF` is a
successor of `ρ_{i-1} ∈ c_{i-1}.Q_t`, not necessarily of `c_i.sets i`.

**CORRECTION:** The argument is about the TRANSITION, not the current state. At
time `i`, `ρ_i` is in `c_i`. At time `i+1`, `ρ_{i+1}` is the successor. If
`ρ_{i+1} ∈ nba.accept`, then `ρ_{i+1}` goes to a LEFT CHILD of position `i` in
the step from `c_i` to `c_{i+1}`.

So the correct setup:
- `ρ_{i+1} ∈ nba.accept` (from `acceptingRun_inf_accept`, ρ visits accept i.o.).
- `ρ_i ∈ c_i.sets j` for some `j` (from `run_containment`).
- `Tr(ρ_i, w_i, ρ_{i+1})` (from `acceptingRun_trans`).
- Then `ρ_{i+1} ∈ reducedSucc(c_i, j, w_i)` (since ρ_{i+1} is a successor of ρ_i ∈ S_j,
  and not reached from left positions — **NEEDS PROOF**: not from left positions).
- `ρ_{i+1} ∈ nba.accept` → `ρ_{i+1} ∈ leftChild(c_i, j, w_i)`.
- Left child has fresh rank `poolSize + j` (after normalize, this becomes some position
  in `c_{i+1}`).
- The fresh rank > k (since fresh ranks are `poolSize + j ≥ poolSize > k` after
  stabilization — **NEEDS PROOF**: poolSize > k).

### Lemma 3.2: `reducedSucc_membership`

```lean
lemma reducedSucc_membership
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (j : Fin c.arity) (x : Symbol)
    (q q' : Q) (hq : q ∈ c.sets j) (htrans : nba.Tr q x q') :
    q' ∈ reducedSucc nba c j x := by
  -- q' ∈ nba.setImage (c.sets j) x (from Tr).
  -- q' ∉ nba.setImage (leftUnion c j) x (need to show: no position to the
  --   LEFT of j reaches q'). This is NOT automatically true! q' could be
  --   a successor of some q'' in a left position.
  sorry
```

**BLOCKER:** `reducedSucc(S_j)` = successors of `S_j` NOT reached from any `S_l` with
`l < j`. But `q'` could be a successor of both `S_j` (via `q`) AND some `S_l` (via
another state). In that case, `q' ∉ reducedSucc(S_j)` — it was "absorbed" by the
left position.

**RESOLUTION (thesis-specific):** The thesis argument doesn't need `q' ∈ reducedSucc(S_j)`
specifically. It needs: `q'` is in SOME left/right child that survives prune. Since
`q' ∈ setImage(Q_t, x)` (from the transition), and `reducedSucc_union_eq_image`
gives `∪_j reducedSucc(S_j) = setImage(Q_t, x)`, `q'` is in some `reducedSucc(S_k)`
for some `k`. If `q' ∈ nba.accept`, it's in the leftChild of that `k`.

But the KEY point for Step 3 is: if `q' ∈ nba.accept`, then `q'` goes to a LEFT
CHILD. The left child has a FRESH rank (from `step`: `poolSize + k`). After
normalize, this fresh rank becomes a position. Since the left child is non-empty
(`q'` is in it), it survives prune. So the fresh rank appears in the pruned slice.

### Lemma 3.3: `accepting_run_in_left_child`

```lean
lemma accepting_run_in_left_child
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    (q' : Q) (hq' : q' ∈ nba.accept)
    (himg : q' ∈ nba.setImage c.Q_t x) :
    ∃ k : Fin c.arity, q' ∈ leftChild nba c k x ∧ (leftChild nba c k x).Nonempty := by
  -- From reducedSucc_union_eq_image: q' ∈ ∪_k reducedSucc(S_k).
  -- So ∃ k, q' ∈ reducedSucc(S_k). Since q' ∈ accept, q' ∈ leftChild(S_k).
  -- And leftChild is nonempty (q' is a witness).
  sorry
```

**STATUS:** Should be provable from `reducedSucc_union_eq_image` ✅ + definition
of `leftChild`. Needs `Set.mem_iUnion` decomposition.

### Lemma 3.4: `left_child_has_fresh_rank`

```lean
lemma left_child_has_fresh_rank
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (k : Fin c.arity) (x : Symbol)
    (hlc : (leftChild nba c k x).Nonempty) :
    -- The left child of position k appears in `step nba c x` at position 2*k
    -- with rank `poolSize + k.val`.
    -- After prune (keeps non-empty), it survives with some consolidated rank.
    -- After normalize, this rank becomes a position.
    -- The key: the fresh rank poolSize + k.val is > poolSize > all original ranks.
    sorry
```

**STATUS:** UNCERTAIN. The `step` function assigns `poolSize + k.val` to the left
child. But `prune` consolidates ranks (takes min of trailing empties). The
consolidated rank could be SMALLER than `poolSize + k.val` if there are trailing
empty positions with smaller ranks. However, the thesis structure (det:1407-1416)
ensures that fresh ranks are distinct and larger than existing ones.

**MARKED UNCERTAIN:** Need to verify whether `prune`'s rank consolidation can
reduce a fresh rank below `poolSize`. The thesis says "fresh ranks are
pairwise distinct" (D6), but consolidation absorbs EMPTY position ranks into
the nearest non-empty to the left. So if the left child has rank `poolSize + k`
and there are trailing empties with ranks < `poolSize + k`, the consolidated
rank would be `min(poolSize + k, trailing ranks)`. If a trailing empty has a
small rank, this could be < `poolSize`.

**RESOLUTION:** After `normalize`, ranks are reassigned to `0, 1, ..., n-1`
(positions). The KEY is not the numerical value but the RELATIVE ORDER.
The left child's rank (after normalize) is some position `j` in the new
component. The claim is that `j` is "large enough" (rank ≥ k after stabilization).

Actually, re-reading the thesis (det:1508-1516), the argument is:
- `mᵢ` = last rank of the k-cut = `kcutLast k (profileAt i)`.
- If `mᵢ < k`: ALL ranks in the profile are < k. No rank ≥ k is active.
- But the accepting run visits q_F i.o., and q_F goes to a LEFT CHILD.
- The left child has a FRESH rank (original `poolSize + j`, after normalize
  some position). After normalize, fresh ranks are LARGER than inherited ranks
  (they sort to the right). So the position of the left child in the normalized
  component is to the RIGHT of all inherited-rank positions.
- The k-cut of the tracked state includes this fresh rank position if the
  tracked state IS the left child, or extends past it if the tracked state is
  in a right child further right.
- Either way, the profile includes a rank that was originally `poolSize + j`
  (a large value > k after stabilization).

**MARKED UNCERTAIN:** The exact chain from "left child has fresh rank" to
"mᵢ ≥ k" requires careful analysis of how normalize assigns positions and
how the k-cut interacts with the position structure. This is the core thesis
argument and may require several intermediate lemmas.

---

## What Step 4 proves (det:1518–1532)

**Informal claim:** After stabilization, rank `k` is never RED (i.e., `k ∉ red`
in `prune`'s output).

**Why:** If `k` were red:
1. `k ∈ red = img(α̂) \ img(α̃)` — rank `k` was in the original slice but
   disappeared after prune.
2. `k` disappeared means: every position with (consolidated) rank `k` had an
   empty set, so it was dropped by prune.
3. But the tracked run-state `ρ_i` is in some set of `c_i` (by run_containment).
   If all sets with rank `k` are empty, `ρ_i` must be in a set with rank ≠ k.
4. By the k-cut structure, `ρ_i`'s position is to the RIGHT of the k-cut
   boundary (since `mᵢ ≥ k` from Step 3, the k-cut includes a rank ≥ k, meaning
   the tracked state is at or past the k-th position).
5. If `k` is removed (red), all ranks > k must shrink — meaning the k-cut
   becomes shorter, contradicting stabilization (k-cut is constant).

### Lemma 4.1: `red_implies_all_empty_with_rank`

```lean
lemma red_implies_all_empty_with_rank
    (ps : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).red) :
    -- Every entry in `ps` with rank `r` has an empty set.
    ∀ e ∈ ps, e.r = r → e.s = (∅ : Set Q) := by
  -- red = img(α̂) \ img(α̃). So r was in the original slice but NOT in the
  -- pruned slice. This means: all entries with rank r were empty (dropped by
  -- prune). If any entry with rank r were non-empty, it would survive prune,
  -- and r would be in img(α̃), contradicting r ∈ red.
  sorry
```

**STATUS:** Should be provable from the definition of `prune` and `red`. The key
fact: `red = imgAlphaHat.filter (· ∉ imgAlphaTilde)` where `imgAlphaTilde` = ranks
of the SURVIVING slice. If `r ∉ imgAlphaTilde`, no surviving entry has rank `r`.
Since prune keeps all non-empty entries, any entry with rank `r` must be empty.

**UNCERTAIN:** The consolidation step (min of trailing empties) means an entry
with rank `r` could be absorbed into an adjacent entry's consolidated rank.
If the entry is non-empty, it would emit a consolidated rank (possibly ≠ r),
and `r` might still be in `img(α̂)` but not in `img(α̃)`. So `r ∈ red` doesn't
directly mean "all entries with rank r were empty" — it could mean "rank r
was overwritten by consolidation". Need to verify this carefully.

### Lemma 4.2: `red_contradicts_stabilization`

```lean
lemma red_contradicts_stabilization
    (profiles : ℕ → List ℕ) (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀, profileEqk k (profiles i) (profiles (i+1)))
    (hred : k ∈ (prune (step ...)).red) :
    False := by
  -- If k is red, the k-cut changes (shrinks or extends), contradicting hstable.
  sorry
```

**STATUS:** UNCERTAIN. This is the core contradiction argument. Needs the
k-cut to change when a rank becomes red. The k-cut includes the first rank ≥ k.
If that rank disappears (red), the k-cut must either extend (find the next
rank ≥ k) or shrink (no rank ≥ k remains). Either way, the k-cut changes,
contradicting stabilization.

---

## Implementation phases

### Phase A: Strengthen the theorem statement (prerequisite)

The current `soundness` theorem has type `True`. To prove Steps 3+4, we need
a REAL statement with the actual DPA priority sequence. But this requires
connecting the `msPriority` function to the DPA's transition priorities.

**Option 1 (recommended):** Keep `soundness : True` as the final theorem but
prove Steps 3+4 as STANDALONE lemmas with explicit hypotheses:

```lean
-- Step 3
lemma step3_last_rank_ge_k
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol) (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q) (hinit : ...) (htrans : ...)
    (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀, profileEqk k (profileAt ... i) (profileAt ... (i+1)))
    (hbound : ...) :
    ∀ i ≥ i₀, k ≤ kcutLast k (profileAt ... i) := by sorry

-- Step 4
lemma step4_k_never_red
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : Cslib.ωSequence Symbol) (haccept : ...)
    (ms0 : MacroStateAt Q) (hinit : ...) (htrans : ...)
    (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀, profileEqk k (profileAt ... i) (profileAt ... (i+1)))
    (hstep3 : ∀ i ≥ i₀, k ≤ kcutLast k (profileAt ... i)) :
    ∀ i ≥ i₀, k ∉ (prune (step nba (macroStateSeq ... i).comp (w i))).red := by sorry
```

These are standalone lemmas that don't change `soundness : True`.
They can be proven independently by different agents.

### Phase B: Utility lemmas (shared between Steps 3 and 4)

These are general-purpose lemmas about the pipeline that both steps need.

**B1. `nonempty_leftChild_survives_prune`**
```lean
lemma nonempty_leftChild_survives_prune
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (k : Fin c.arity) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : (leftChild nba c k x).Nonempty) :
    -- ∃ entry in (prune (step nba c x)).slice with set ⊇ leftChild nonempty
    -- (the left child survives prune because it's non-empty)
    ∃ e ∈ (prune (step nba c x)).slice, leftChild nba c k x ⊆ e.s := by
  sorry
```

**B2. `accepting_successor_in_some_leftChild`**
```lean
lemma accepting_successor_in_some_leftChild
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    (q' : Q) (hq' : q' ∈ nba.accept)
    (himg : q' ∈ nba.setImage c.Q_t x) :
    ∃ k : Fin c.arity, q' ∈ leftChild nba c k x := by
  -- reducedSucc_union_eq_image gives ∃ k, q' ∈ reducedSucc(c, k, x).
  -- q' ∈ accept ∩ reducedSucc = leftChild.
  sorry
```

**B3. `leftChild_rank_is_fresh`** (UNCERTAIN — see discussion above)
```lean
lemma leftChild_rank_is_fresh
    (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (k : Fin c.arity) (x : Symbol) :
    -- In `step nba c x`, the left child of position k has rank `poolSize + k.val`.
    -- This rank is > all ranks in `c` (which are `< poolSize`).
    (step nba c x).get ⟨2 * k.val, by sorry⟩ = ⟨leftChild nba c k x, poolSize + k.val⟩ := by
  sorry
```

**B4. `red_rank_not_in_surviving_slice`**
```lean
lemma red_rank_not_in_surviving_slice
    (ps : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).red) :
    r ∉ (prune ps).slice.map (·.r) := by
  -- red = imgAlphaHat \ imgAlphaTilde, imgAlphaTilde = slice.map (·.r).
  sorry
```

### Phase C: Step 3 implementation

**C1. `accepting_run_visits_left_child_i.o.`** (uses B2)
```lean
lemma accepting_run_visits_leftChild_i.o.
    (... run-containment hypotheses ...) :
    ∀ᵐ k in Filter.atTop, ∃ j : Fin c.arity,
      (acceptingRun nba w haccept) (k+1) ∈ leftChild nba (c k).comp j (w k) := by
  -- ρ_{k+1} ∈ accept i.o. (acceptingRun_inf_accept)
  -- ρ_{k+1} ∈ setImage(Q_t, w_k) (from Tr(ρ_k, w_k, ρ_{k+1}) + ρ_k ∈ Q_t)
  -- By B2: ρ_{k+1} ∈ some leftChild.
  sorry
```

**C2. `leftChild_implies_high_rank_in_profile`** (uses B1, B3 — UNCERTAIN)
```lean
lemma leftChild_implies_high_rank_in_profile
    (... pipeline hypotheses ...) :
    -- If ρ_{i+1} is in a left child of some position in step(c_i, w_i),
    -- and the left child survives prune, then profileAt (i+1) includes
    -- a rank that is "high" (> k after stabilization).
    k ≤ kcutLast k (profileAt ... (i+1)) := by
  sorry
```

**C3. Assemble Step 3** (uses C1, C2)
```lean
lemma step3_last_rank_ge_k
    (... all hypotheses ...) :
    ∀ i ≥ i₀, k ≤ kcutLast k (profileAt ... i) := by
  -- For i ≥ i₀: k-cut is stable (hstable).
  -- ρ visits accept i.o. → left child → high rank in profile → mᵢ ≥ k.
  sorry
```

### Phase D: Step 4 implementation

**D1. `red_rank_implies_empty_sets`** (uses B4 — UNCERTAIN)
```lean
lemma red_rank_implies_empty_sets
    (ps : PreSlice Q) [dec : ...]
    (r : ℕ) (hr : r ∈ (prune ps).red)
    (hne : ∀ e ∈ ps, e.s.Nonempty → e.r = r → False) :
    -- rank r being in red means: after consolidation, no surviving entry
    -- has rank r. This means all original entries with rank r were empty
    -- OR their rank was absorbed into a different consolidated rank.
    sorry
```

**D2. `k_red_implies_kcut_changes`** (uses D1, Step 3 — UNCERTAIN)
```lean
lemma k_red_implies_kcut_changes
    (... hypotheses including hstable, hstep3 ...) :
    k ∈ (prune (step ...)).red →
    ¬ profileEqk k (profileAt ... i) (profileAt ... (i+1)) := by
  -- If k is red: k's set is empty (from D1).
  -- By Step 3: mᵢ ≥ k, so tracked state is at/past k-cut boundary.
  -- k's removal forces k-cut to change → contradicts hstable.
  sorry
```

**D3. Assemble Step 4** (uses D2)
```lean
lemma step4_k_never_red
    (... all hypotheses ...) :
    ∀ i ≥ i₀, k ∉ (prune (step nba (macroStateSeq ... i).comp (w i))).red := by
  -- Suppose k ∈ red at some i ≥ i₀.
  -- By D2: k-cut changes → contradicts hstable.
  sorry
```

### Phase E: Wire into soundness

After Steps 3+4 are proven as standalone lemmas, wire them into the `soundness`
theorem (replacing `by trivial` placeholders). This requires:
1. Extracting the priority sequence from the macro-state chain.
2. Applying `soundness_conclusion` with the right `k`, `priority`, `i₀`.

This phase is LOWER priority — the standalone lemmas (C3, D3) are the
mathematical content. Phase E is just assembly.

---

## Dependency graph

```
B1 (leftChild survives prune) ──┐
B2 (accepting succ in leftChild) ─┤
B3 (leftChild rank is fresh) ─────┤──── C1 (ρ visits leftChild i.o.) ──┐
                                   │      C2 (leftChild → high rank)  ──┤── C3 (Step 3) ──┐
                                   │                                      │                  │
B4 (red rank not in slice) ────────┤── D1 (red → empty sets) ────────────┤                  ├── E (soundness)
                                   │      D2 (k red → kcut changes) ─────┤── D3 (Step 4) ──┘
                                   │      (needs Step 3/C3)              │
                                   │                                      │
run_containment ✅ ────────────────┤                                      │
reducedSucc_union_eq_image ✅ ─────┘                                      │
profile_stabilizes ✅ ────────────────────────────────────────────────────┘
```

## Items marked UNCERTAIN

1. **B3 (`leftChild_rank_is_fresh`):** Whether `prune`'s rank consolidation can
   reduce a fresh rank below `poolSize`. The thesis says fresh ranks are distinct,
   but consolidation takes `min` of trailing empties. If a trailing empty has a
   small rank, the consolidated rank could be small. Need to analyze whether
   the thesis structure prevents this.

2. **C2 (`leftChild_implies_high_rank_in_profile`):** The chain from "left child
   has fresh rank" to "mᵢ ≥ k" requires understanding how normalize assigns
   positions and how kcutLast interacts with the position structure. This is
   the core thesis argument (det:1508-1516) and may need several sub-lemmas
   about normalize preserving relative order.

3. **D1 (`red_rank_implies_empty_sets`):** Whether `r ∈ red` means all entries
   with rank `r` were empty, or whether consolidation could cause `r` to
   disappear even from non-empty entries. The consolidation step takes `min`
   of trailing empty ranks, which shouldn't affect the non-empty entry's own
   rank — but need to verify.

4. **D2 (`k_red_implies_kcut_changes`):** The exact contradiction argument needs
   careful analysis of what "k-cut changes" means when rank k is red. If all
   sets with rank k are empty (dropped), the k-cut boundary must move, which
   changes the k-cut (contradicting stabilization).

## Build strategy for subagents

Each lemma can be tackled independently by a focused subagent:

1. **B1** (agent "leftChild-survives"): Read `prune_preserves_union` proof,
   specialize to left child case. Self-contained, only needs Pipeline.lean.

2. **B2** (agent "accepting-succ-leftChild"): Use `reducedSucc_union_eq_image` +
   `leftChild` definition. Self-contained.

3. **B3** (agent "fresh-rank"): Study `step` definition carefully. UNCERTAIN —
   may need to reformulate if consolidation breaks the "fresh" property.

4. **B4** (agent "red-not-in-slice"): Study `prune` definition, `red` computation.
   Should be straightforward from definitions.

5. **C3** (agent "step3"): Depends on B1, B2, B3, C1, C2. Most complex.

6. **D3** (agent "step4"): Depends on B4, D1, D2, C3. Most complex.

Each agent should:
- Read the relevant source files first.
- Build after EVERY edit (per AGENTS.md).
- Use `grep` to find existing lemmas before proving new ones.
- Add imports if needed (`Mathlib.Data.List.TakeWhile` was needed in session 11).
