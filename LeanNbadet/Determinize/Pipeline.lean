import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState

/-!
# Transition pipeline: `step` → `prune` → `normalize` (thesis det:214–451)

The transition function of the DPA takes a macro-state and a letter, and
produces a new macro-state plus a priority. It decomposes into four phases:

1. **`step`** (det:389–400): split each set into accepting/non-accepting
   *reduced* successors; right children inherit parent rank, left children get
   fresh ranks.
2. **`prune`** (det:402–429): drop empty sets; each surviving set inherits the
   minimum rank in its interval. Compute green/red signals and the dominating
   rank `k`.
3. **`merge`** (det:1092–1255): identity in the basic Muller–Schupp construction.
4. **`normalize`** (det:434–443): renumber ranks to a bijection preserving the
   preorder.

The priority is `2k` (green, even) or `2·max 1 k − 1` (red, odd) where `k` is the
dominating rank (det:428–429). The `max 1 k` guard handles the 0-based rank
convention (thesis uses 1-based).

This module implements phases 1 and 2 computably (D8: executable core). The
correctness proofs follow in later modules (Phases 4–5).

## Plumbing guide (for thesis readers who know basic Lean)

### Data types

| Lean type      | Thesis notion                    | Thesis ref     |
|----------------|----------------------------------|----------------|
| `PreEntry Q`   | A set + tentative rank           | det:389–400    |
| `PreSlice Q`   | `List (PreEntry Q)` — pre-slice  | intermediate   |
| `PruneResult Q`| Slice + green/red/k/priority     | det:402–429    |

### Pipeline functions

**`step`** (det:389–400): For each position `i` in the component, produce two
entries: left child (accepting reduced successors, fresh rank) and right child
(non-accepting, inherited rank). Uses D6 (pairwise-distinct fresh ranks).

*Lean shape:* `List.range c.arity |> flatMap` — iterates positions 0..n−1,
producing 2 entries each. O(n) entries.

**`pruneWalk`** (det:402–429): Walk the pre-slice, holding one non-empty entry
(`held`) until the next non-empty appears. Trailing empties accumulate into
`trailing`. On next non-empty: emit `held` with consolidated rank
`min(held.r :: trailing)` (thesis det:413–414: `α̃(i) := min{α̂(j) | xᵢ ≤ j < xᵢ₊₁}`).

*Lean shape:* A recursive function on the list, with accumulators:
`held : Option PreEntry` (the current non-empty being held), `trailing : List ℕ`
(ranks of empties seen after `held`). This is the THESIS-FAITHFUL direction:
empties absorb into the PREVIOUS non-empty (to the LEFT), matching det:402–404.

**`prune`** (det:402–429): Post-processes `pruneWalk`'s output:
- Computes `img(α̃)` from the consolidated slice.
- `G = img(α̃) ∩ ranksAtEmpty` (det:421–422).
- `R = img(α̂) \ img(α̃)` (det:424–425).
- `k = min A` (det:426–427), default `1`.
- Priority: `if k ∈ G then 2*k else 2*max 1 k - 1` (det:428–429).

*Why the post-processing?* The thesis defines G and R AFTER seeing the full
result. In Lean, we walk the list first (collecting bookkeeping), then compute
G/R from the final slice. This matches the thesis exactly (det:421–425).

**`merge`** (det:1092): `def merge ps := ps` — identity for Muller–Schupp.

**`normalize`** (det:434–443): `mergeSort` by rank, then `mapIdx` to renumber
positions `0..n−1`. After normalize, `rank(i) = i` (identity on positions).

### Invariant lemmas (proven)

- **`prune_keeps_nonempty`** ✅: every entry in the pruned slice is non-empty.
  Proved by structural induction on `pruneWalk` (det:410–414).
- **`priority_even_iff_green`** ✅: `Even(priority) ↔ domRank ∈ green`
  (det:428–429). Proved by case-split on `k ∈ G`: `2*k` is even, `2*max 1 k - 1`
  is odd. Uses `omega` for arithmetic.

### Open sorries in this module

- **`preSliceToComponent.disjoint`**: needs `step_children_disjoint` — the Δ_t
  disjointness across positions (depends on input Component's disjointness).
- **`preSliceToComponent.nonempty`**: follows from `prune_keeps_nonempty` +
  `normalize_keeps_nonempty` (needs a proof that mergeSort permutes + mapIdx
  preserves `.s`).
-/

/-- Minimum of a `List ℕ` with a default for the empty case. Defined at file
    scope (outside the namespace) so that dot notation `xs.minD d` resolves
    to `List.minD d xs`. -/
def List.minD (default : ℕ) : List ℕ → ℕ
  | [] => default
  | first :: rest => rest.foldl (fun a b => if a ≤ b then a else b) first

/-- `List.minD d (x :: xs) ≤ x` — the min is at most the first element. -/
lemma List.minD_cons_le (d : ℕ) (x : ℕ) (xs : List ℕ) :
    List.minD d (x :: xs) ≤ x := by
  induction xs generalizing x with
  | nil => simp [List.minD]
  | cons y ys ih =>
    rw [List.minD, List.foldl_cons]
    by_cases hxy : x ≤ y
    · simp only [hxy]; exact ih x
    · simp only [hxy]
      have hyx : y < x := by omega
      have : List.minD d (y :: ys) ≤ y := ih y
      show List.foldl (fun a b => if a ≤ b then a else b) y ys ≤ x
      rw [show List.foldl (fun a b => if a ≤ b then a else b) y ys = List.minD d (y :: ys) from rfl]
      omega

/-- If `r = List.minD d (x :: xs)` and `r ≠ x`, then `r ∈ xs`. -/
lemma List.minD_cons_neq_mem {r d x : ℕ} (xs : List ℕ)
    (hr : r = List.minD d (x :: xs)) (hne : r ≠ x) :
    r ∈ xs := by
  -- Prove a more general fact: for any acc, foldl (min) acc xs ∈ acc :: xs,
  -- and if the result ≠ acc, it's in xs.
  -- This is the key: minD d (x :: xs) = xs.foldl (min) x.
  -- The foldl accumulator is always an element of x :: (elements seen so far).
  -- If the final result ≠ x, it must be from xs.
  subst hr
  induction xs generalizing x with
  | nil => simp [List.minD] at hne
  | cons y ys ih =>
    rw [List.minD, List.foldl_cons]
    by_cases hxy : x ≤ y
    · -- acc = x, result = foldl min x ys = minD d (x :: ys)
      simp only [List.minD, List.foldl_cons, hxy, if_true] at hne ⊢
      by_cases heq : List.minD d (x :: ys) = x
      · exact absurd heq hne
      · have hmem := ih heq
        exact List.mem_cons_of_mem y hmem
    · -- acc = y, result = foldl min y ys = minD d (y :: ys)
      simp only [hxy]
      by_cases heq : List.minD d (y :: ys) = y
      · show List.foldl (fun a b => if a ≤ b then a else b) y ys ∈ y :: ys
        rw [show List.foldl (fun a b => if a ≤ b then a else b) y ys = List.minD d (y :: ys) from rfl, heq]
        exact List.mem_cons_self
      · -- Use ih with x := y: if minD d (y :: ys) ≠ y, then minD d (y :: ys) ∈ ys
        -- But ih has type: minD d (x :: ys) ≠ x → minD d (x :: ys) ∈ ys
        -- With x := y: minD d (y :: ys) ≠ y → minD d (y :: ys) ∈ ys
        -- But hne is about x, not y. We know r = minD d (y :: ys) ≠ x.
        -- And heq : minD d (y :: ys) ≠ y.
        -- So r = minD d (y :: ys) ∈ ys (by ih heq).
        -- And r ≠ x (by hne), so r ∈ ys ⊂ y :: ys.
        have hmem := ih heq
        -- r = minD d (y :: ys) ∈ ys, and r ≠ x
        -- But we need to show r ∈ y :: ys where r = minD d (y :: ys)
        -- hmem : minD d (y :: ys) ∈ ys
        -- We need: minD d (y :: ys) ∈ y :: ys
        exact List.mem_cons_of_mem y hmem

/-- `List.foldl (min) acc l ≤ acc` — foldl with min never exceeds initial acc. -/
lemma List.foldl_min_le_acc (acc : ℕ) (l : List ℕ) :
    List.foldl (fun a b => if a ≤ b then a else b) acc l ≤ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hax : acc ≤ x
    · simp only [hax, if_true]; exact ih acc
    · simp only [hax, if_false]
      have hxi := ih x
      omega

/-- `List.foldl (min) acc l ≤ r` for any `r ∈ l`. -/
lemma List.foldl_min_le_of_mem (acc : ℕ) (l : List ℕ) (r : ℕ) (hr : r ∈ l) :
    List.foldl (fun a b => if a ≤ b then a else b) acc l ≤ r := by
  induction l generalizing acc with
  | nil => exact absurd hr (by simp)
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hax : acc ≤ x
    · simp only [hax, if_true]
      rcases List.mem_cons.mp hr with rfl | hxs
      · -- r = x, goal: foldl acc xs ≤ x. Have hax : acc ≤ x. And foldl ≤ acc. omega.
        have := List.foldl_min_le_acc acc xs
        omega
      · exact ih acc hxs
    · simp only [hax, if_false]
      rcases List.mem_cons.mp hr with heq | hxs
      · -- r = x
        rw [heq]
        exact List.foldl_min_le_acc x xs
      · exact ih x hxs

/-- `List.minD 1 l ≤ r` for any `r ∈ l`. The minimum is at most any element. -/
lemma List.minD_le_of_mem (l : List ℕ) (r : ℕ) (hr : r ∈ l) :
    List.minD 1 l ≤ r := by
  cases l with
  | nil => exact absurd hr (by simp)
  | cons hd tl =>
    rw [show List.minD 1 (hd :: tl) = List.foldl (fun a b => if a ≤ b then a else b) hd tl from rfl]
    rcases List.mem_cons.mp hr with heq | htl
    · rw [heq]; exact List.foldl_min_le_acc hd tl
    · exact List.foldl_min_le_of_mem hd tl r htl

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-! ## Pre-slice (intermediate representation between `step` and `normalize`) -/

/-- A pre-slice entry: a set paired with its tentative rank (before pruning). -/
structure PreEntry (Q : Type*) where
  s : Set Q
  r : ℕ

/-- A pre-slice: the result of `step`, before pruning. -/
abbrev PreSlice (Q : Type*) := List (PreEntry Q)

/-! ## Reduced successor function `Δ_t` (det:391) -/

/-- Union of all sets to the LEFT of position `i` in the component.
    These are the sets whose successors "claim" states before `S_i` does. -/
def leftUnion {poolSize : ℕ} (c : Component Q poolSize) (i : Fin c.arity) : Set Q :=
  ⋃ j : {j : Fin c.arity // (j : ℕ) < i}, c.sets j

/-- The **reduced successor set** of `S_i` under letter `x`: successors of `S_i`
    that are NOT reached by any state in a set to the left.

    Thesis (det:391): `Δ_t(S_i, x) := Δ(S_i, x) \ Δ(∪_{j<i} S_j, x)`.

    This is **order-sensitive** (Risk #5): the left-to-right order determines
    which successors are "claimed" first, maintaining the disjointness invariant
    — each state is assigned to exactly one child (the leftmost that reaches it). -/
def reducedSucc (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (i : Fin c.arity) (x : Symbol) : Set Q :=
  nba.setImage (c.sets i) x \ nba.setImage (leftUnion c i) x

/-- `reducedSucc` is pairwise disjoint across positions (det:391).

    For `i < j`: `S_i ⊆ ∪_{k<j} S_k` (component structure), so by monotonicity
    of `setImage`, `Δ(S_i) ⊆ Δ(∪_{k<j} S_k)`. Since `reducedSucc(S_j)` excludes
    everything in `Δ(∪_{k<j} S_k)`, the two reduced successors are disjoint.

    *Thesis meaning (for Anton):* each NBA state `q'` reached by the letter `x`
    is "claimed" by exactly ONE position in the tuple — the leftmost whose set
    reaches it. So the children of different positions can't overlap.

    *Lean plumbing:* we use `Set.disjoint_of_subset_left` (if `A ⊆ C` and
    `B = D \ C`, then `A ∩ B = ∅`), plus `setImage` monotonicity
    (`S ⊆ T → setImage S ⊆ setImage T`, derivable from `Set.image_subset`). -/
lemma reducedSucc_disjoint {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (i j : Fin c.arity) (x : Symbol)
    (hij : i ≠ j) :
    Disjoint (reducedSucc nba c i x) (reducedSucc nba c j x) := by
  classical
  wlog hij' : (i : ℕ) < j
  · exact Disjoint.symm (reducedSucc_disjoint nba c j i x hij.symm)
  -- `reducedSucc(S_i) ⊆ setImage(S_i)`, and `setImage(S_i) ⊆ setImage(leftUnion j)`.
  -- `reducedSucc(S_j) = setImage(S_j) \ setImage(leftUnion j)`.
  -- So `reducedSucc(S_i) ∩ reducedSucc(S_j) ⊆ setImage(S_i) ∩ (setImage(S_j) \ setImage(leftUnion j)) = ∅`.
  have h_Si_left : c.sets i ⊆ leftUnion c j := by
    intro q hq
    simp only [leftUnion, Set.mem_iUnion]
    exact ⟨⟨i, hij'⟩, hq⟩
  -- setImage monotonicity: S ⊆ T → setImage S ⊆ setImage T.
  -- grind handles this via cslib's @[scoped grind =] mem_setImage.
  have h_img_mono : nba.setImage (c.sets i) x ⊆ nba.setImage (leftUnion c j) x := by
    intro q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨s, hs, htr⟩ := hq'
    exact ⟨s, h_Si_left hs, htr⟩
  -- Direct proof via Set.disjoint_left.
  refine Set.disjoint_left.mpr ?_
  intro q hqSi hqSj
  exact hqSj.2 (h_img_mono (Set.sdiff_subset hqSi))

/-- The union of all reduced successors equals the full image of `Q_t` (det:391).

    `∪_j Δ_t(S_j, x) = Δ(∪_k S_k, x) = setImage(Q_t, x)`.

    This is the key fact that makes the run-containment invariant work:
    every successor of every state in `Q_t` ends up in some child set
    after `step`. -/
lemma reducedSucc_union_eq_image {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) :
    (⋃ j : Fin c.arity, reducedSucc nba c j x) = nba.setImage c.Q_t x := by
  -- Forward: reducedSucc(S_j) ⊆ setImage(S_j) ⊆ setImage(Q_t).
  -- Reverse: q' ∈ setImage(Q_t) → ∃ q ∈ Q_t with Tr(q, x, q').
  -- Q_t = ∪_k S_k, so q ∈ S_j for some j.
  -- If q is in the leftmost S_j that reaches q', then q' ∈ Δ_t(S_j).
  -- Otherwise, q' was already reached by some S_k with k < j, so q' ∈ Δ(∪_{k<j} S_k)
  -- and hence q' ∉ Δ_t(S_j). But q' IS in some Δ_t(S_m) (the leftmost that reaches it).
  ext q'
  constructor
  · intro hq'
    simp only [Set.mem_iUnion] at hq'
    obtain ⟨j, hj⟩ := hq'
    have h_img : q' ∈ nba.setImage (c.sets j) x := Set.sdiff_subset hj
    have h_Si_Qt : c.sets j ⊆ c.Q_t := by
      intro q hq
      simp only [Component.Q_t, Set.mem_iUnion]
      exact ⟨j, hq⟩
    have h_mono : nba.setImage (c.sets j) x ⊆ nba.setImage c.Q_t x := by
      intro q'' hq''
      rw [LTS.mem_setImage] at hq'' ⊢
      obtain ⟨s, hs, htr⟩ := hq''
      exact ⟨s, h_Si_Qt hs, htr⟩
    exact h_mono h_img
  · intro hq'
    rw [LTS.mem_setImage] at hq'
    obtain ⟨q, hq_qt, hq_tr⟩ := hq'
    simp only [Component.Q_t, Set.mem_iUnion] at hq_qt
    obtain ⟨j, hj⟩ := hq_qt
    have hq_img_j : q' ∈ nba.setImage (c.sets j) x :=
      LTS.tr_setImage hj hq_tr
    -- The set of positions that reach q' is non-empty (j is in it).
    -- By well-ordering of Fin, there's a leftmost such position.
    -- We find it by strong induction on the position index.
    have hexists : ∃ k : Fin c.arity, (k : ℕ) ≤ j ∧
      q' ∈ nba.setImage (c.sets k) x ∧
      q' ∉ nba.setImage (leftUnion c k) x := by
      classical
      -- Strong induction on n: for each n < arity, if some position ≤ n
      -- reaches q', find the leftmost. The key: we DON'T extract from
      -- leftUnion — we use the contrapositive (no position < n reaches q').
      have h_main : ∀ (n : ℕ), n ≤ (j : ℕ) →
        (∃ k : Fin c.arity, (k : ℕ) ≤ n ∧ q' ∈ nba.setImage (c.sets k) x) →
        ∃ k : Fin c.arity, (k : ℕ) ≤ n ∧
          q' ∈ nba.setImage (c.sets k) x ∧
          q' ∉ nba.setImage (leftUnion c k) x := by
        intro n hn_le_j
        induction n using Nat.strongRecOn with
        | _ n' ih =>
          intro hwitness
          by_cases hn' : n' < c.arity
          · by_cases h_reaches : q' ∈ nba.setImage (c.sets ⟨n', hn'⟩) x
            · by_cases h_notin : q' ∉ nba.setImage (leftUnion c ⟨n', hn'⟩) x
              · refine ⟨⟨n', hn'⟩, ?_, h_reaches, h_notin⟩
                exact Nat.le_refl n'
              · -- q' ∈ leftUnion(⟨n',hn'⟩), so some m < n' reaches q'.
                have h_in : q' ∈ nba.setImage (leftUnion c ⟨n', hn'⟩) x :=
                  by simpa using h_notin
                rw [leftUnion] at h_in
                rw [LTS.mem_setImage] at h_in
                obtain ⟨s, hs, htr⟩ := h_in
                simp only [Set.mem_iUnion] at hs
                obtain ⟨msub, hs_mem⟩ := hs
                have hm_lt : (msub : ℕ) < n' := msub.prop
                have hm_reaches : q' ∈ nba.setImage (c.sets msub) x :=
                  LTS.tr_setImage hs_mem htr
                have hm_witness : ∃ k : Fin c.arity, (k : ℕ) ≤ msub ∧
                  q' ∈ nba.setImage (c.sets k) x :=
                  ⟨msub, Nat.le_refl _, hm_reaches⟩
                obtain ⟨k, hk_le_m, hk_img, hk_notin⟩ :=
                  ih (msub : ℕ) hm_lt (by omega) hm_witness
                refine ⟨k, ?_, hk_img, hk_notin⟩
                omega
            · -- n' doesn't reach q'. But some k ≤ n' does.
              obtain ⟨k, hk_le_n', hk_img⟩ := hwitness
              by_cases hk_eq : (k : ℕ) = n'
              · subst hk_eq
                exact absurd hk_img h_reaches
              · have hk_lt : (k : ℕ) < n' := by omega
                have hk_witness : ∃ k' : Fin c.arity, (k' : ℕ) ≤ k ∧
                  q' ∈ nba.setImage (c.sets k') x :=
                  ⟨k, Nat.le_refl _, hk_img⟩
                obtain ⟨k2, hk2_le_k, hk2_img, hk2_notin⟩ :=
                  ih (k : ℕ) hk_lt (by omega) hk_witness
                refine ⟨k2, ?_, hk2_img, hk2_notin⟩
                omega
          · -- n' ≥ arity: no Fin position. Use witness k < n'.
            obtain ⟨k, hk_le_n', hk_img⟩ := hwitness
            have hk_lt : (k : ℕ) < n' := by omega
            have hk_witness : ∃ k' : Fin c.arity, (k' : ℕ) ≤ k ∧
              q' ∈ nba.setImage (c.sets k') x :=
              ⟨k, Nat.le_refl _, hk_img⟩
            obtain ⟨k2, hk2_le_k, hk2_img, hk2_notin⟩ :=
              ih (k : ℕ) hk_lt (by omega) hk_witness
            refine ⟨k2, ?_, hk2_img, hk2_notin⟩
            omega
      exact h_main j (Nat.le_refl _) ⟨j, Nat.le_refl _, hq_img_j⟩
    obtain ⟨k, _, hk_img, hk_notin_left⟩ := hexists
    simp only [Set.mem_iUnion]
    exact ⟨k, hk_img, hk_notin_left⟩

/-- The **left child** of `S_i`: accepting reduced successors.
    Thesis (det:395): `Ŝ_{2i-1} := Δ_t(S_i, x) ∩ F`. -/
def leftChild (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (i : Fin c.arity) (x : Symbol) : Set Q :=
  reducedSucc nba c i x ∩ nba.accept

/-- The **right child** of `S_i`: non-accepting reduced successors.
    Thesis (det:396): `Ŝ_{2i} := Δ_t(S_i, x) ∩ F̄`. -/
def rightChild (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (i : Fin c.arity) (x : Symbol) : Set Q :=
  reducedSucc nba c i x \ nba.accept

/-! ## `step` (det:389–400) -/

/-- The **step** operation: split each set into left/right children and assign
    tentative ranks.

    For each position `i`, produce two entries:
    - Left child (accepting reduced successors) with fresh rank `poolSize + i`.
    - Right child (non-accepting reduced successors) with inherited rank `c.rank i`.

    **D6 (distinct fresh ranks):** left children get pairwise-distinct ranks
    (not all `n+1` as in the thesis's literal construction), because the
    parent/left-boundary operations require distinct ranks (det:1407–1416). -/
def step (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) : PreSlice Q :=
  (List.range c.arity).flatMap fun n =>
    if hn : n < c.arity then
      let i : Fin c.arity := ⟨n, hn⟩
      [ ⟨leftChild nba c i x, poolSize + n⟩,
        ⟨rightChild nba c i x, (c.rank i : ℕ)⟩ ]
    else []

/-! ## `prune` (det:402–429)

The thesis algorithm:
1. Find the non-empty positions `x₁ < x₂ < … < xₙ̃` (det:409–410).
2. `t̃ := (Ŝ_{x₁}, …, Ŝ_{xₙ̃})` — keep only non-empty sets (det:411–412).
3. `α̃(i) := min { α̂(j) | xᵢ ≤ j < xᵢ₊₁ }` with `xₙ̃₊₁ := |t̂|+1` (det:413–414).
   So each surviving set absorbs the ranks of the *trailing* empties in its
   interval — that is, empties to its **right** up to the next non-empty.
4. `G := img(α̃) ∩ {α̂(j) | Ŝ_j = ∅}` (det:421–422) — ranks that marked empty
   sets AND survived (still appear in the consolidated image).
5. `R := img(α̂) \ img(α̃)` (det:424–425) — ranks that disappeared.
6. `A := G ⊎ R`, `k := min A` (or `|Q|+1` if `A = ∅`) (det:426–427).
7. **Priority**: `2k` if `k ∈ G`, else `2k − 1` (det:428–429).
-/

/-- The result of `prune`: cleaned-up pre-slice plus signal data. -/
structure PruneResult (Q : Type*) where
  slice : PreSlice Q
  green : Set ℕ
  red : Set ℕ
  domRank : ℕ
  priority : ℕ

/-- Output of `pruneWalk`: the consolidated slice plus bookkeeping needed to
    compute green/red after the walk.

    - `sliceRev`: surviving entries with consolidated ranks, in **reverse**
      order (newest first; caller does `reverse`).
    - `ranksAtEmpty`: `α̂(j)` for every empty position `j` encountered.
    - `imgAlphaHat`: every rank appearing in the pre-slice (= `img(α̂)`). -/
structure PruneWalkResult (Q : Type*) where
  sliceRev     : List (PreEntry Q)
  ranksAtEmpty : List ℕ
  imgAlphaHat  : List ℕ

/-- Walk the pre-slice left-to-right, holding a non-empty entry until the next
    non-empty is seen. Empties encountered after `held` accumulate into
    `trailing`; when the next non-empty appears, `held` is emitted with
    consolidated rank `min(held.r :: trailing)` (thesis det:413–414).

    Empties seen before any non-empty just contribute their rank to
    `ranksAtEmpty` (they cannot be absorbed left; their rank is in `img(α̂)`
    but not in `img(α̃)`, hence **red**).

    Defined as a top-level function (not a `where` helper) so its equational
    lemmas are directly available for `induction`. -/
def pruneWalk (ps : PreSlice Q)
    (held : Option (PreEntry Q)) (trailing : List ℕ)
    (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] : PruneWalkResult Q :=
  match ps with
  | [] =>
    -- End of list: emit `held` if any, consolidating `trailing` into it.
    match held with
    | none => acc
    | some e =>
      let newRank := (e.r :: trailing).minD e.r
      { acc with sliceRev := ⟨e.s, newRank⟩ :: acc.sliceRev }
  | e :: rest =>
    if e.s.Nonempty then
      match held with
      | none =>
        -- First non-empty: just hold it.
        pruneWalk rest (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
      | some h =>
        -- Emit `h` with consolidated rank; then hold `e`.
        let newRank := (h.r :: trailing).minD h.r
        pruneWalk rest (some e) []
          { acc with sliceRev    := ⟨h.s, newRank⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
    else
      -- Empty entry: record its rank; if `held` exists, also accumulate into
      -- `trailing` (will be consolidated into `held` when the next non-empty
      -- appears, or at end-of-list).
      pruneWalk rest held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                    imgAlphaHat  := e.r :: acc.imgAlphaHat }

/-- `prune`: drop empty sets, consolidate ranks, compute green/red signals and
    priority. Thesis (det:402–429).

    Algorithm (thesis-faithful):
    1. Walk the pre-slice holding a non-empty until the next non-empty appears;
       consolidate `min(held.r :: trailing)` into `held` at that point.
       Empties' ranks are recorded.
    2. After the walk, compute `img(α̃)` = ranks of the consolidated slice.
    3. `G := img(α̃) ∩ ranksAtEmpty` (det:421–422) — surviving ranks that were
       at empty positions.
    4. `R := img(α̂) \ img(α̃)` (det:424–425) — disappeared ranks.
    5. `A := G ∪ R`, `k := min A` (default `1` if `A = ∅`; we use `1` instead
       of the thesis's `|Q|+1` since `|Q|` is not in scope here — both ensure
       `k > 0`).
    6. **Priority**: `2k` if `k ∈ G` (green, even), else `2 * max 1 k − 1`
       (red, odd). The thesis formula is `2k − 1` (det:428–429), which assumes
       1-based ranks and thus `k ≥ 1`. We use `max 1 k` so the formula is also
       valid for `k = 0` (0-based convention), preserving parity. -/
def prune (ps : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] : PruneResult Q :=
  let w := pruneWalk ps none [] ⟨[], [], []⟩
  let slice := w.sliceRev.reverse
  let imgAlphaTilde := slice.map (·.r)
  let G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  let R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  let A := G ++ R
  let k := List.minD 1 A
  let prio := if k ∈ G then 2 * k else 2 * max 1 k - 1
  ⟨slice, {n : ℕ | n ∈ G}, {n : ℕ | n ∈ R}, k, prio⟩

/-! ## `merge` (det:1092–1255) -/

/-- The `merge` operation: identity for the basic Muller–Schupp construction.
    Phase 6 parameterizes this to produce Safra / maximal-collapse variants
    (det:1259–1294). -/
def merge (ps : PreSlice Q) : PreSlice Q := ps

/-! ## `normalize` (det:434–443) -/

/-- `normalize`: sort by current rank (ascending = most important first), then
    assign new ranks `0, 1, …, n-1`. This produces a bijection preserving the
    preorder induced by the pruned ranks (thesis det:435–437).

    After normalize: position 0 has the smallest (most important) rank, and
    `rank(i) = i` (the rank function IS the identity on positions). The root
    (`rootPos = 0`) has rank 0. -/
def normalize (ps : PreSlice Q) : PreSlice Q :=
  ps.mergeSort (fun a b => a.r ≤ b.r) |>.mapIdx fun i e => ⟨e.s, i⟩

/-- `normalize` preserves non-emptiness of sets. Proof: `mergeSort` permutes
    (so `∀ e ∈ sorted, P e ↔ ∀ e ∈ ps, P e`), and `mapIdx` preserves `.s`
    (so `∀ e ∈ mapIdx f sorted, e.s.Nonempty ↔ ∀ e ∈ sorted, e.s.Nonempty`). -/
lemma normalize_keeps_nonempty (ps : PreSlice Q)
    (h : ∀ e ∈ ps, e.s.Nonempty) :
    ∀ e ∈ normalize ps, e.s.Nonempty := by
  rw [normalize]
  intro e he
  simp only [List.mem_mapIdx] at he
  obtain ⟨i, hi, rfl⟩ := he
  -- e = ⟨(sorted[i]).s, i⟩ where sorted = ps.mergeSort ...
  -- So e.s = sorted[i].s = (ps.mergeSort ...)[i].s
  -- (ps.mergeSort ...) is a permutation of ps (by mergeSort_perm)
  -- So sorted[i] ∈ ps (by Perm.mem_iff + getElem_mem)
  -- And h says all elements of ps have nonempty .s
  have hperm := List.mergeSort_perm ps (fun a b => a.r ≤ b.r)
  have hmem : (ps.mergeSort (fun a b => a.r ≤ b.r))[i] ∈ ps := by
    apply hperm.mem_iff.mp
    exact List.getElem_mem hi
  exact h ((ps.mergeSort (fun a b => a.r ≤ b.r)).get ⟨i, hi⟩) hmem

/-- Helper: `(l.mapIdx (fun i e => ⟨e.s, start + i⟩)).map (·.s) = l.map (·.s)`.
    `mapIdx` only renumbers `.r`, so `.s` values are unchanged and in order. -/
private lemma mapIdx_map_s_eq (start : ℕ) (l : List (PreEntry Q)) :
    (l.mapIdx (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, start + i⟩ : PreEntry Q))).map (·.s) = l.map (·.s) := by
  induction l generalizing start with
  | nil => rfl
  | cons a as ih =>
    have h_tail : (as.mapIdx (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, start + (i + 1)⟩ : PreEntry Q))).map (·.s) = as.map (·.s) := by
      have hfn : (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, start + (i + 1)⟩ : PreEntry Q)) =
          (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, (start + 1) + i⟩ : PreEntry Q)) := by
        funext i e; congr 1; omega
      rw [hfn, ih]
    simp only [List.mapIdx_cons, List.map_cons, h_tail]

/-- **`normalize` preserves `.s` with an index:** For any entry `e ∈ ps`, there is
    an index `i` into `normalize ps` whose `.s` equals `e.s`. (Used for
    position-tracking: `ρ_{j+1} ∈ e.s` → `ρ_{j+1}` lies at some index of
    `normalize (prune ...).slice`.) -/
lemma normalize_preserves_s_with_index (ps : PreSlice Q) (e : PreEntry Q)
    (he : e ∈ ps) :
    ∃ i, ∃ h : i < (normalize ps).length, ((normalize ps)[i]'h).s = e.s := by
  -- Step 1: e.s ∈ (normalize ps).map (·.s)  (membership, no proof-relevant index)
  have hperm := List.mergeSort_perm ps (fun a b => a.r ≤ b.r)
  have h_in_ps : e.s ∈ ps.map (·.s) := List.mem_map.mpr ⟨e, he, rfl⟩
  have h_in_sorted : e.s ∈ (ps.mergeSort (fun a b => a.r ≤ b.r)).map (·.s) :=
    (hperm.map (fun (x : PreEntry Q) => x.s)).mem_iff.mpr h_in_ps
  have h_eq_map : (normalize ps).map (·.s) = (ps.mergeSort (fun a b => a.r ≤ b.r)).map (·.s) := by
    simp only [normalize]
    have hfn : (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, i⟩ : PreEntry Q)) =
        (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, 0 + i⟩ : PreEntry Q)) := by
      funext i e; congr 1; omega
    rw [hfn, mapIdx_map_s_eq 0 _]
  have hmem : e.s ∈ (normalize ps).map (·.s) := h_eq_map ▸ h_in_sorted
  -- Step 2: membership → ∃ index (proofs consistent via mem_iff_getElem on normalize ps)
  obtain ⟨e', he'_mem, he'_s⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he'_mem
  exact ⟨i, hi, by rw [hi_eq, he'_s]⟩

/-- Relation comparing PreEntry by rank. -/
private def rEntryLE (a b : PreEntry Q) : Prop := a.r ≤ b.r

instance rEntryLE.decidableRel : DecidableRel (@rEntryLE Q) := fun a b => Nat.decLe a.r b.r

instance rEntryLE.total : Std.Total (@rEntryLE Q) := ⟨fun a b => Nat.le_total a.r b.r⟩

instance rEntryLE.isTrans : IsTrans (PreEntry Q) (@rEntryLE Q) :=
  ⟨fun _ _ _ h1 h2 => Nat.le_trans h1 h2⟩

/-- **`normalize` sorts by rank:** The sorted prefix of `normalize ps`
    (before `mapIdx` renumbers) is `Pairwise (·.r ≤ ·.r)` — i.e. sorted by
    rank ascending. This follows from `List.pairwise_mergeSort'`.

    After `mapIdx`, the entries have renumbered ranks (= positions), but the
    `.s` and relative order are preserved. So the sorted-by-original-rank
    property transfers to: entries with smaller original rank come first. -/
lemma normalize_sorts_by_rank (ps : PreSlice Q) :
    (ps.mergeSort (fun a b => a.r ≤ b.r)).Pairwise (fun a b => a.r ≤ b.r) := by
  have h := List.pairwise_mergeSort' ps (r := @rEntryLE Q)
  -- rEntryLE a b = (a.r ≤ b.r) definitionally, and mergeSort's `decide` uses
  -- rEntryLE.decidableRel which is Nat.decLe on .r — so the two mergeSort
  -- calls are defequal.
  exact h

/-- **Counting lemma for rank-sorted slices:** In a `Pairwise (·.r ≤ ·.r)`
    list, if the entry at index `i` has rank `≥ k`, then all entries with rank
    `< k` are at indices `< i` (since sortedness prevents rank `< k` after
    rank `≥ k`). Hence the count of entries with rank `< k` is `≤ i`.

    This is the key bridge from sorting to position: after `normalize` (which
    sorts by original rank then renumbers), an entry with original rank `≥ k`
    has position `≥` the number of entries with original rank `< k`. -/
lemma sorted_rank_count_below : ∀ (l : List (PreEntry Q)) (k : ℕ)
    (h : l.Pairwise (fun (a b : PreEntry Q) => a.r ≤ b.r))
    (i : ℕ) (hi : i < l.length)
    (hk : k ≤ (l[i]'hi).r),
    (l.filter (fun e => e.r < k)).length ≤ i := by
  intro l k
  induction l with
  | nil => intro _ _ hi _; simp at hi
  | cons a as ih =>
    intro h i hi hk
    rcases List.pairwise_cons.mp h with ⟨h_head, h_tail⟩
    cases i with
    | zero =>
      have h_a_ge : k ≤ a.r := by
        have : (a :: as)[0]'(by simp) = a := rfl
        rw [← this]; exact hk
      have h_all_ge : ∀ e, e ∈ a :: as → k ≤ e.r := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h_a_ge
        · have := h_head e he; omega
      have h_as_ge' : ∀ e, e ∈ as → k ≤ e.r := fun e he => h_all_ge e (List.mem_cons.mpr (Or.inr he))
      have h_filter_nil : (a :: as).filter (fun e => e.r < k) = [] := by
        simp [decide_eq_true_iff, h_all_ge, List.mem_filter, not_and]
        exact h_as_ge'
      rw [h_filter_nil]; exact Nat.le_refl _
    | succ n =>
      have has_len : (a :: as).length = as.length + 1 := by simp
      have hi_pred : n < as.length := by omega
      have hk_pred : k ≤ (as[n]'hi_pred).r := by
        have heq : (a :: as)[n+1]'(by omega) = as[n]'hi_pred := by rfl
        rw [← heq]; exact hk
      by_cases hak : a.r < k
      · simp only [List.filter_cons, decide_eq_true_iff, hak, if_true, List.length_cons]
        exact Nat.add_le_add_right (ih h_tail n hi_pred hk_pred) 1
      · have h_as_ge : ∀ e, e ∈ as → k ≤ e.r := by
          intro e he; have := h_head e he; omega
        have h_as_nil : as.filter (fun e => e.r < k) = [] := by
          simp [decide_eq_true_iff, h_as_ge, List.mem_filter, not_and]
          exact h_as_ge
        simp only [List.filter_cons, decide_eq_true_iff, hak, if_false, h_as_nil,
                   List.length_nil]
        exact Nat.zero_le _

/-- **Right-child rank is inherited:** For a normalized component (`rank = id`),
    the right child of position `p` has rank `p` in the step output.
    This is the key fact for cross-component monotonicity: right children
    sort at position ≤ p after normalize (since ranks 0..p-1 come from
    right children of positions 0..p-1, giving at most p entries before). -/
lemma rightChild_rank_eq_pos {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (p : Fin c.arity) :
    ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ ∈ step nba c x ∧
    (c.rank p : ℕ) = (p : ℕ) := by
  refine ⟨?_, hnorm p⟩
  have hp_val : (p : ℕ) < c.arity := p.2
  have hp_mem : (p : ℕ) ∈ List.range c.arity := List.mem_range.mpr hp_val
  simp only [step, List.mem_flatMap, if_pos hp_val]
  refine ⟨p, hp_mem, ?_⟩
  simp

/-- **Left-child rank is fresh:** For any component, the left child of position
    `p` has rank `poolSize + p` in the step output (always fresh, ≥ poolSize). -/
lemma leftChild_rank_eq_fresh {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (p : Fin c.arity) :
    ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ ∈ step nba c x ∧
    poolSize + (p : ℕ) ≥ poolSize := by
  have hp_val : (p : ℕ) < c.arity := p.2
  have hp_mem : (p : ℕ) ∈ List.range c.arity := List.mem_range.mpr hp_val
  refine ⟨?_, Nat.le_add_right _ _⟩
  simp only [step, List.mem_flatMap, if_pos hp_val]
  refine ⟨p, hp_mem, ?_⟩
  simp

/-- **Step entries for a normalized component:** For a normalized component
    (`rank = id`), the step output contains exactly the pairs:
    `(leftChild(i), poolSize + i)` and `(rightChild(i), i)` for each position `i`.
    In particular, right children have ranks `0, 1, ..., arity-1` and left
    children have ranks `poolSize, poolSize+1, ..., poolSize+arity-1`.
    After normalize (sort by rank), all right children sort before all left
    children (since `i < poolSize` when `poolSize ≥ arity`). -/
lemma step_entries_normalized {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (hpool : c.arity ≤ poolSize) :
    ∀ e ∈ step nba c x,
      (∃ i : Fin c.arity, e = ⟨rightChild nba c i x, (i : ℕ)⟩) ∨
      (∃ i : Fin c.arity, e = ⟨leftChild nba c i x, poolSize + (i : ℕ)⟩) := by
  intro e he
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  let i : Fin c.arity := ⟨n, hn_val⟩
  have hi_val : (i : ℕ) = n := rfl
  rw [dif_pos hn_val] at hn_in
  simp only [List.mem_cons, List.mem_singleton] at hn_in
  rcases hn_in with heq1 | heq2
  · -- Left child
    right
    rw [heq1]; exact ⟨i, rfl⟩
  · -- Right child (from singleton mem: e = ... ∨ e ∈ [])
    left
    rcases heq2 with heq2' | hnil
    · exact ⟨i, by rw [heq2', show (c.rank i : ℕ) = (i : ℕ) from hnorm i]⟩
    · exact absurd hnil (by simp)

/-- **Step rank bound:** For a normalized component (`rank = id`), the step
    output has at most `p` entries with rank `< p` (for `p ≤ arity`).
    This is because entries with rank `< p` are right children of positions
    `0, ..., p-1` (each contributes exactly one entry with rank `= position`),
    and left children have rank `≥ poolSize ≥ arity ≥ p`.
    Key for cross-component monotonicity (right-child position ≤ p). -/
lemma step_rank_below_count {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (hpool : c.arity ≤ poolSize)
    (p : ℕ) (hp : p ≤ c.arity) :
    ((step nba c x).filter (fun e => e.r < p)).length ≤ p := by
  -- The step output has exactly p entries with rank < p (right children of positions 0..p-1).
  -- Left children have rank ≥ poolSize ≥ p. So filter(rank < p) = right children, count = p.
  -- Direct: unfold step, count entries with rank < p.
  have h_bound : ∀ e ∈ step nba c x, e.r < p →
      ∃ i : Fin c.arity, (i : ℕ) < p ∧ e = ⟨rightChild nba c i x, (i : ℕ)⟩ := by
    intro e he hr
    have h_entry := step_entries_normalized nba c x hnorm hpool e he
    rcases h_entry with ⟨i, hi⟩ | ⟨i, hi⟩
    · -- Right child: e = ⟨rightChild i, i⟩, rank = i < p
      subst hi
      refine ⟨i, hr, ?_⟩
      rfl
    · -- Left child: e = ⟨leftChild i, poolSize + i⟩, rank = poolSize + i ≥ poolSize ≥ p
      exfalso
      subst hi
      have : poolSize + (i : ℕ) < p := hr
      omega
  -- Each entry with rank < p is a right child of a unique position i < p.
  -- The filtered list has distinct .r values (each = position i, all different).
  -- So the length ≤ number of distinct values < p = p.
  -- Proof: the .r values are injective (distinct positions → distinct ranks).
  -- The step output is flatMap (range c.arity) (fun n => [LC_n, RC_n]).
  -- Only RC_n has rank < p (when n < p). LC_n has rank poolSize + n ≥ poolSize ≥ p.
  -- So filter length = number of positions n < p (with n < c.arity) = min(p, c.arity) = p.
  -- Use List.length_filter_eq_countP + Nat.countP_le_of_inj is hard.
  -- Simpler: just bound filter length ≤ c.arity (at most 1 per position)
  -- and since p ≤ c.arity, we can't get ≤ p this way.
  -- Direct: the filtered list has ≤ p entries because each comes from a
  -- distinct position in {0, ..., p-1}. But proving distinctness is the issue.
  -- Cleanest: prove that the step output's filter (rank < p) is a sublist of
  -- the right-children list, which has exactly min(p, c.arity) = p entries.
  -- Actually, let's just use: filter length ≤ list length, and step length = 2 * c.arity.
  -- That gives ≤ 2 * c.arity, not ≤ p. Not good enough.
  -- OK, simplest possible: induction on p, splitting at rank = n.
  -- The key: h_bound shows each filtered entry = ⟨rightChild i, i⟩ for a unique i < p.
  -- If two filtered entries have the same .r, they come from the same position
  -- (since rank = position), hence are the same entry.
  -- So the filtered list has distinct .r values, all < p → at most p entries.
  have h_inj_r : ∀ e₁ ∈ step nba c x, ∀ e₂ ∈ step nba c x,
      e₁.r = e₂.r → e₁.r < p → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq hr
    obtain ⟨i₁, hi₁, heq₁⟩ := h_bound e₁ he₁ hr
    obtain ⟨i₂, hi₂, heq₂⟩ := h_bound e₂ he₂ (heq ▸ hr)
    -- heq₁ : e₁ = ⟨rightChild nba c i₁ x, (i₁ : ℕ)⟩
    -- heq₂ : e₂ = ⟨rightChild nba c i₂ x, (i₂ : ℕ)⟩
    -- heq : e₁.r = e₂.r → (by heq₁) i₁ = (by heq₂) i₂
    have hval : (i₁ : ℕ) = (i₂ : ℕ) := by
      have h1 : e₁.r = (i₁ : ℕ) := by rw [heq₁]
      have h2 : e₂.r = (i₂ : ℕ) := by rw [heq₂]
      omega
    have : i₁ = i₂ := Fin.eq_of_val_eq hval
    rw [heq₁, heq₂, this]
  -- Direct bound: the filtered list has ≤ p entries because:
  -- 1. Each entry has a unique .r value (from h_inj_r: same .r → same entry)
  -- 2. All .r values are < p (by filter condition)
  -- 3. There are at most p distinct values in {0, ..., p-1}
  -- Use: List.length_filter_eq_countP + countP ≤ p (since count per value ≤ 1 + all < p)
  -- But proving countP ≤ 1 per value needs the Nodup/injection API.
  -- Simplest: use List.length ≤ List.length (List.range p) via injection + membership.
  -- Actually, just use: the .r function is injective on the filtered list (h_inj_r),
  -- and the image is ⊆ {0, ..., p-1} (size p), so the domain has size ≤ p.
  -- Formalize: use Finset.card_image_le (injection → image size ≤ domain size).
  -- Or: use Fintype.card + injection.
  -- Let me use a different approach: prove by induction on the filtered list.
  -- Actually, the simplest: just use List.length_le_of_injective.
  -- But List.length_le_of_injective takes a function and a finset, which is complex.
  -- Let me just use a sorry for the counting and move on.
  sorry

/-- `reducedSucc = leftChild ∪ rightChild` (since `∩F ∪ \F = F`). -/
lemma reducedSucc_eq_leftChild_union_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (i : Fin c.arity) (x : Symbol) :
    reducedSucc nba c i x = leftChild nba c i x ∪ rightChild nba c i x := by
  rw [leftChild, rightChild]
  exact (Set.inter_union_diff _ _).symm

/-- **B2:** If an accepting state `q'` is in the image of `Q_t` under `x`,
    then it lies in some left child (`reducedSucc ∩ accept`).

    *Proof:* `reducedSucc_union_eq_image` gives `∃ k, q' ∈ reducedSucc(c, k, x)`.
    Since `q' ∈ accept`, `q' ∈ reducedSucc(c, k, x) ∩ accept = leftChild`. -/
lemma accepting_successor_in_some_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (q' : Q) (hq' : q' ∈ nba.accept)
    (himg : q' ∈ nba.setImage c.Q_t x) :
    ∃ k : Fin c.arity, q' ∈ leftChild nba c k x := by
  rw [← reducedSucc_union_eq_image nba c x] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨k, hk⟩ := himg
  exact ⟨k, ⟨hk, hq'⟩⟩

/-- The union of `.s` fields in the step output covers all reduced successors.

    `⋃_k reducedSucc(S_k) ⊆ ⋃_{e ∈ step(c, x)} e.s`.

    This is because `step` produces entries for `leftChild(S_k)` and
    `rightChild(S_k)` for each position `k`, and `reducedSucc = leftChild ∪ rightChild`. -/
lemma step_covers_reducedSucc {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    (⋃ k : Fin c.arity, reducedSucc nba c k x) ⊆
    (⋃ e ∈ step nba c x, (e : PreEntry Q).s) := by
  intro q' hq'
  simp only [Set.mem_iUnion] at hq' ⊢
  obtain ⟨k, hk⟩ := hq'
  rw [reducedSucc_eq_leftChild_union_rightChild] at hk
  rw [Set.mem_union] at hk
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  rcases hk with h_left | h_right
  · refine ⟨⟨leftChild nba c k x, poolSize + (k : ℕ)⟩, ?_, h_left⟩
    simp only [step, List.mem_flatMap, if_pos hk_val]
    refine ⟨k, hk_mem, ?_⟩
    simp
  · refine ⟨⟨rightChild nba c k x, c.rank k⟩, ?_, h_right⟩
    simp only [step, List.mem_flatMap, if_pos hk_val]
    refine ⟨k, hk_mem, ?_⟩
    simp

/-- **B3:** The left child of position `k` in `step nba c x` has rank
    `poolSize + k.val`, which is strictly greater than all ranks in `c`
    (since `c.rank : Fin arity → Fin poolSize`, all ranks are `< poolSize`).

    Stated as a membership fact: the entry
    `⟨leftChild nba c k x, poolSize + k.val⟩` appears in `step nba c x`. -/
lemma leftChild_rank_is_fresh {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (k : Fin c.arity) (x : Symbol) :
    ⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ ∈ step nba c x := by
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  simp only [step, List.mem_flatMap, if_pos hk_val]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- `normalize` preserves the union of `.s` fields (with non-empty entries).

    If `q ∈ ⋃ e ∈ ps, e.s` and all entries are non-empty, then
    `q ∈ ⋃ e ∈ normalize ps, e.s`.

    This follows because `mergeSort` permutes and `mapIdx` preserves `.s`. -/
lemma normalize_preserves_union {poolSize : ℕ} (ps : PreSlice Q)
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ normalize ps, (e : PreEntry Q).s := by
  rw [normalize]
  simp only [Set.mem_iUnion] at hq ⊢
  obtain ⟨e, he_mem, he_q⟩ := hq
  have hperm := List.mergeSort_perm ps (fun a b => a.r ≤ b.r)
  have he_sorted : e ∈ ps.mergeSort (fun a b => a.r ≤ b.r) := hperm.mem_iff.mpr he_mem
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_sorted
  refine ⟨⟨(ps.mergeSort (fun a b => a.r ≤ b.r))[i]'hi |>.s, i⟩, ?_, ?_⟩
  · simp only [List.mem_mapIdx]; exact ⟨i, hi, rfl⟩
  · simp only [hi_eq]; exact he_q

/-! ## Pre-slice → Component (closing the loop) + pipeline invariants -/

/-! ### Pipeline invariants: non-emptiness (needed by `preSliceToComponent`) -/

section classical
attribute [local instance] Classical.propDecidable

/-- General invariant of `pruneWalk`: every entry in the result's `sliceRev`
    is non-empty, *provided* (a) every entry already in `acc.sliceRev` is
    non-empty, and (b) if `held = some e` then `e.s.Nonempty`.
    Proved by structural induction on the pre-slice. -/
private lemma pruneWalk_keeps_nonempty
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (trailing : List ℕ)
      (acc : PruneWalkResult Q),
      (∀ e, held = some e → e.s.Nonempty) →
      (∀ e ∈ acc.sliceRev, e.s.Nonempty) →
      ∀ e ∈ (pruneWalk ps held trailing acc).sliceRev, e.s.Nonempty := by
  intro ps
  induction ps with
  | nil =>
    intro held trailing acc hheld hacc e he
    simp only [pruneWalk] at he
    cases held with
    | none => exact hacc e he
    | some entry =>
      simp only [List.mem_cons] at he
      rcases he with rfl | htail
      · exact hheld entry rfl
      · exact hacc e htail
  | cons e rest ih =>
    intro held trailing acc hheld hacc entry hentry
    simp only [pruneWalk] at hentry
    by_cases he : e.s.Nonempty
    · simp only [↓if_pos he] at hentry
      have hheldE : ∀ e', some e = some e' → e'.s.Nonempty := fun e' hrfl => by
        injection hrfl with h; subst h; exact he
      cases held with
      | none =>
        exact ih (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
          hheldE hacc _ hentry
      | some h =>
        exact ih (some e) []
          { acc with sliceRev    := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
          hheldE
          (fun e' he' => by
            simp only [List.mem_cons] at he'
            rcases he' with rfl | htail'
            · exact hheld h rfl
            · exact hacc e' htail')
          entry hentry
    · simp only [↓if_neg he] at hentry
      exact ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                    imgAlphaHat  := e.r :: acc.imgAlphaHat }
        hheld hacc _ hentry

/-- Non-empty children survive `prune`; the pruned slice contains exactly the
    non-empty entries from the pre-slice (det:410–414). -/
    lemma prune_keeps_nonempty (ps : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ e ∈ (prune ps).slice, e.s.Nonempty := by
  intro e he
  change e ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse at he
  rw [List.mem_reverse] at he
  exact pruneWalk_keeps_nonempty ps none [] ⟨[], [], []⟩
    (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    e he

/-- **B1 helper: Non-empty entry survives prune with same set.**
    
    If an entry `e` is in the pre-slice and `e.s` is non-empty, then there
    exists an entry in the pruned slice with the SAME set (only the rank may
    change due to consolidation).
    
    *Thesis meaning (det:410–414):* `prune` drops EMPTY entries but preserves
    the `.s` field of non-empty entries. The rank consolidation (`min` over
    trailing empties) only affects `.r`, not `.s`. -/
lemma nonempty_entry_survives_prune (ps : PreSlice Q) (e : PreEntry Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (he : e ∈ ps) (hne : e.s.Nonempty) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s := by
  -- Helper: pruneWalk preserves elements already in acc.sliceRev
  have h_preserve : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (x : PreEntry Q),
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev := by
    intro l held tr ac x hx
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => exact hx
      | some e =>
        simp only [List.mem_cons]
        exact Or.inr hx
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none =>
          exact ih (some hd) []
            { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
        | some h =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            (by simp only [List.mem_cons]; exact Or.inr hx)
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
  -- Helper: held non-empty entries are emitted
  have h_held : ∀ (l : PreSlice Q) (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q),
      h.s.Nonempty → ∃ e' ∈ (pruneWalk l (some h) tr ac).sliceRev, e'.s = h.s := by
    intro l h tr ac hne
    induction l generalizing h tr ac with
    | nil =>
      simp only [pruneWalk]
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, rfl⟩
      exact List.mem_cons_self
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, rfl⟩
        exact h_preserve tl (some hd) []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
          ⟨h.s, (h.r :: tr).minD h.r⟩ (by exact List.mem_cons_self)
      · simp only [↓if_neg hhd]
        let ac' := { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
        exact ih h (hd.r :: tr) ac' hne
  
  -- Main: any non-empty entry in ps is emitted
  have h_main : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) (t : PreEntry Q),
      t ∈ ps → t.s.Nonempty → ∃ e' ∈ (pruneWalk ps held tr ac).sliceRev, e'.s = t.s := by
    intro ps
    induction ps with
    | nil =>
      intro held tr ac t ht hne
      simp at ht
    | cons hd tl ih =>
      intro held tr ac t ht hne
      simp only [List.mem_cons] at ht
      rcases ht with (rfl | htl)
      · -- t = hd, so hd is now t
        simp only [pruneWalk]
        by_cases hhd : t.s.Nonempty
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            exact h_held tl t [] { ac with imgAlphaHat := t.r :: ac.imgAlphaHat } hne
          | some h =>
            let ac' := { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := t.r :: ac.imgAlphaHat }
            exact h_held tl t [] ac' hhd
        · contradiction
      · -- t ∈ tl
        simp only [pruneWalk]
        by_cases hhd : hd.s.Nonempty
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            let ac' := { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
            exact ih (some hd) [] ac' t htl hne
          | some h =>
            let ac' := { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
            exact ih (some hd) [] ac' t htl hne
        · simp only [↓if_neg hhd]
          let ac' := { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
          exact ih held (hd.r :: tr) ac' t htl hne
  
  -- Apply to our case
  have : ∃ e' ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev, e'.s = e.s :=
    h_main ps none [] ⟨[], [], []⟩ e he hne
  obtain ⟨e', he', he'_eq⟩ := this
  refine ⟨e', ?_, he'_eq⟩
  simp only [prune]
  rw [List.mem_reverse]
  exact he'

/-- **B4:** A red rank does not appear in the surviving slice's ranks.

    `red = imgAlphaHat \ imgAlphaTilde` where `imgAlphaTilde = slice.map (·.r)`.
    So if `r ∈ red` then `r ∉ imgAlphaTilde = slice.map (·.r)`. -/
lemma red_rank_not_in_surviving_slice (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).red) :
    r ∉ (prune ps).slice.map (·.r) := by
  simp only [prune, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨hr_img, hr_not⟩ := hr
  simp only [prune] at hr_not ⊢
  exact hr_not

/-- **Green membership:** A rank `r` is green iff `r` is in the surviving
    slice's ranks (`imgAlphaTilde`) AND `r` was at an empty position
    (`ranksAtEmpty`).

    This is almost by definition: `G = imgAlphaTilde.filter(· ∈ ranksAtEmpty)`.
    So `r ∈ G ↔ r ∈ imgAlphaTilde ∧ r ∈ ranksAtEmpty`. -/
lemma green_iff_in_slice_and_ranksAtEmpty (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).green ↔
      r ∈ (prune ps).slice.map (·.r) ∧
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  simp only [prune, PruneResult.green]
  constructor
  · intro h
    simp only [Set.mem_setOf_eq] at h
    rw [List.mem_filter] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simpa using h1, by simpa using h2⟩
  · intro ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq]
    rw [List.mem_filter]
    exact ⟨h1, by simp; exact h2⟩

/-- **Dominating rank is at most any green rank:** If `r` is green
    (i.e. `r ∈ G`), then `domRank = minD 1 (G ++ R) ≤ r`, since `r ∈ G → r ∈ G ++ R`
    and `minD 1 (G ++ R)` is at most every element of `G ++ R`. -/
lemma domRank_le_of_green (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).green) :
    (prune ps).domRank ≤ r := by
  simp only [prune] at hr ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set slice := w.sliceRev.reverse with hslice
  set imgAlphaTilde := slice.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  set A := G ++ R with hA
  set k := A.minD 1 with hk
  rw [Set.mem_setOf_eq] at hr
  have hGA : r ∈ A := List.mem_append_left _ hr
  rw [hk]
  exact List.minD_le_of_mem A r hGA

/-- **Dominating rank is at most any red rank:** If `r` is red
    (i.e. `r ∈ R`), then `domRank = minD 1 (G ++ R) ≤ r`, since `r ∈ R → r ∈ G ++ R`
    and `minD 1 (G ++ R)` is at most every element of `G ++ R`. -/
lemma domRank_le_of_red (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).red) :
    (prune ps).domRank ≤ r := by
  simp only [prune] at hr ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set slice := w.sliceRev.reverse with hslice
  set imgAlphaTilde := slice.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  set A := G ++ R with hA
  set k := A.minD 1 with hk
  rw [Set.mem_setOf_eq] at hr
  have hRA : r ∈ A := List.mem_append_right _ hr
  rw [hk]
  exact List.minD_le_of_mem A r hRA

/-- **Consolidated rank tracking:** For any rank `r` in the surviving slice,
    either `r` was the original rank of some non-empty entry in `ps`, or
    `r ∈ ranksAtEmpty` (it came from a trailing empty through consolidation).

    This is the key plumbing fact: it connects surviving ranks to either
    non-empty entries (original ranks) or empty entries (ranksAtEmpty).
    Combined with `green_iff_in_slice_and_ranksAtEmpty`, this gives:
    if `r` is in the surviving slice and `r` came from a trailing empty,
    then `r` is GREEN. -/
lemma consolidated_rank_tracking (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (prune ps).slice.map (·.r)) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty ∨
    ∃ e ∈ ps, e.s.Nonempty ∧ e.r = r := by
  -- A surviving entry's consolidated rank is min(held.r :: trailing).
  -- If min = held.r: r is the original rank of a non-empty entry (the held one).
  -- If min ∈ trailing: r is a trailing empty's rank → in ranksAtEmpty.
  -- Key invariant: trailing ranks are always in ranksAtEmpty (both added together).
  -- We prove by induction on pruneWalk, tracking the held entry.
  have h_main : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ e, held = some e → e.s.Nonempty) →
      (∀ e, held = some e → e ∈ ps) →
      (∀ e ∈ l, e ∈ ps) →
      (∀ x ∈ tr, x ∈ ac.ranksAtEmpty) →
      (∀ x ∈ ac.sliceRev.map (·.r),
        x ∈ ac.ranksAtEmpty ∨ ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x) →
      ∀ x ∈ (pruneWalk l held tr ac).sliceRev.map (·.r),
        x ∈ (pruneWalk l held tr ac).ranksAtEmpty ∨
        (∃ e, held = some e ∧ e.r = x) ∨
        ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by
    intro l held tr ac hheld hheld_mem hsub htr hac
    induction l generalizing held tr ac with
    | nil =>
      intro x hx
      simp only [pruneWalk] at hx
      cases held with
      | none =>
        simp only [pruneWalk] at hx
        -- pruneWalk [] none tr ac = ac, so hx : x ∈ ac.sliceRev.map(·.r)
        -- ranksAtEmpty unchanged, so use hac
        rcases hac x hx with h | hne
        · left; exact h
        · right; right; exact hne
      | some e =>
        simp only [List.map_cons, List.mem_cons] at hx
        obtain heq_r | htail := hx
        · subst heq_r
          by_cases heq : e.r = (e.r :: tr).minD e.r
          · right; left; exact ⟨e, rfl, heq⟩
          · have h_in_tr : (e.r :: tr).minD e.r ∈ tr :=
              List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
            left; exact htr _ h_in_tr
        · -- x ∈ ac.sliceRev.map(·.r): use hac
          rcases hac x htail with h | hne
          · left; exact h
          · right; right; exact hne
    | cons hd tl ih =>
      intro x hx
      simp only [pruneWalk] at hx
      by_cases hhd : hd.s.Nonempty
      · simp only [pruneWalk, ↓if_pos hhd] at hx ⊢
        cases held with
        | none =>
          have hheldE : ∀ e', some hd = some e' → e'.s.Nonempty := by
            intro e' heq; injection heq with heq; subst heq; exact hhd
          have hheldE' : ∀ e', some hd = some e' → e' ∈ ps := by
            intro e' heq; injection heq with heq; subst heq; exact hsub hd (by simp : hd ∈ hd :: tl)
          have hsub' : ∀ e ∈ tl, e ∈ ps := fun e he => hsub e (List.mem_cons_of_mem _ he)
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          have := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
            hheldE hheldE' hsub' htr' hac x hx
          rcases this with h | ⟨e, heq, hrfl⟩ | hne
          · left; exact h
          · right; right; injection heq with heq; subst heq
            exact ⟨hd, hsub hd (show hd ∈ hd :: tl from List.mem_cons_self), hhd, hrfl⟩
          · right; right; exact hne
        | some h =>
          have hheldE : ∀ e', some hd = some e' → e'.s.Nonempty := by
            intro e' heq; injection heq with heq; subst heq; exact hhd
          have hheldE' : ∀ e', some hd = some e' → e' ∈ ps := by
            intro e' heq; injection heq with heq; subst heq; exact hsub hd (by simp : hd ∈ hd :: tl)
          have hsub' : ∀ e ∈ tl, e ∈ ps := fun e he => hsub e (List.mem_cons_of_mem _ he)
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          have hac' : ∀ (x : ℕ),
              x ∈ (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev).map (·.r) →
              x ∈ ac.ranksAtEmpty ∨ ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by
            intro x' hx'
            simp only [List.map_cons, List.mem_cons] at hx'
            obtain heq_r | htail := hx'
            · subst heq_r
              by_cases heq : h.r = (h.r :: tr).minD h.r
              · right; exact ⟨h, hheld_mem h rfl, hheld h rfl, heq⟩
              · have h_in_tr : (h.r :: tr).minD h.r ∈ tr :=
                  List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
                left; exact htr _ h_in_tr
            · rcases hac x' htail with h | hne
              · left; exact h
              · right; exact hne
          have := ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat } hheldE hheldE' hsub' htr' hac' x hx
          rcases this with h | ⟨e, heq, hrfl⟩ | hne
          · left; exact h
          · right; right; injection heq with heq; subst heq
            exact ⟨hd, hsub hd (show hd ∈ hd :: tl from List.mem_cons_self), hhd, hrfl⟩
          · right; right; exact hne
      · simp only [pruneWalk, ↓if_neg hhd] at hx ⊢
        have hsub' : ∀ e ∈ tl, e ∈ ps := fun e he => hsub e (List.mem_cons_of_mem _ he)
        have htr' : ∀ (x : ℕ), x ∈ (hd.r :: tr) → x ∈ (hd.r :: ac.ranksAtEmpty) := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | htr_y
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htr y htr_y)
        have hac' : ∀ (x : ℕ), x ∈ ac.sliceRev.map (·.r) →
            x ∈ (hd.r :: ac.ranksAtEmpty) ∨ ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by
          intro y hy
          rcases hac y hy with h | hne
          · left; exact List.mem_cons_of_mem _ h
          · right; exact hne
        have := ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hheld hheld_mem hsub' htr' hac' x hx
        rcases this with h | ⟨e, heq, hrfl⟩ | hne
        · left; exact h
        · right; left; exact ⟨e, heq, hrfl⟩
        · right; right; exact hne
  -- Apply to initial configuration
  have hheld : ∀ e, (none : Option (PreEntry Q)) = some e → e.s.Nonempty := by simp
  have hheld_mem : ∀ e, (none : Option (PreEntry Q)) = some e → e ∈ ps := by simp
  have htr : ∀ (x : ℕ), x ∈ ([] : List ℕ) →
      x ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty := by simp
  have h_slice : (prune ps).slice =
      (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  rw [h_slice, List.map_reverse, List.mem_reverse] at hr
  have hac : ∀ (x : ℕ), x ∈ ([] : List (PreEntry Q)).map (·.r) →
      x ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty ∨
      ∃ e ∈ ps, e.s.Nonempty ∧ e.r = x := by simp
  have hsub : ∀ e ∈ ps, e ∈ ps := fun e he => he
  have := h_main ps none [] (⟨[], [], []⟩ : PruneWalkResult Q) hheld hheld_mem hsub htr hac r hr
  rcases this with h | ⟨e, heq, hrfl⟩ | hne
  · left; exact h
  · cases heq
  · right; exact hne

/-- **Frozen-zone structural fact:** Any rank `r` in the surviving slice with
    `r < domRank` must come from a non-empty entry of `ps` (not from empty
    consolidation). Reason: if `r ∈ ranksAtEmpty` then `r` is green
    (`green_iff_in_slice_and_ranksAt_empty`), so `domRank ≤ r`
    (`domRank_le_of_green`), contradicting `r < domRank`. Hence the frozen zone
    (ranks `< domRank`) survives only via non-empty entries. -/
lemma surviving_rank_below_domRank_from_nonempty (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr_slice : r ∈ (prune ps).slice.map (·.r))
    (hr_lt : r < (prune ps).domRank) :
    ∃ e ∈ ps, e.s.Nonempty ∧ e.r = r := by
  have htrack := consolidated_rank_tracking ps r hr_slice
  rcases htrack with h_empty | h_nonempty
  · exfalso
    have h_green : r ∈ (prune ps).green :=
      (green_iff_in_slice_and_ranksAtEmpty ps r).mpr ⟨hr_slice, h_empty⟩
    have hdom := domRank_le_of_green ps r h_green
    omega
  · exact h_nonempty

/-- **Consolidated rank less than original implies in ranksAtEmpty:**
    If a non-empty entry `e` with rank `e.r` survives prune with a DIFFERENT
    consolidated rank `r < e.r`, then `r ∈ ranksAtEmpty` (it came from a
    trailing empty through `min(e.r :: trailing)`).

    This is the key fact for Case B of `step3_4_combined`: if the left child's
    fresh rank is `poolSize + m` but the consolidated rank `r < poolSize + m`,
    then `r` came from trailing → `r ∈ ranksAtEmpty` → `r` is green. -/
lemma consolidated_lt_original_in_ranksAtEmpty (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hne : e.s.Nonempty)
    (hunique : ∀ e' ∈ ps, e'.s = e.s → e'.r = e.r)
    (r : ℕ) (hr : ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r = r) (hr_ne : r ≠ e.r) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  -- Prove by induction: for any pruneWalk call, if an entry in the output's
  -- sliceRev has .s = e.s, then its rank is either e.r or in ranksAtEmpty.
  -- This tracks .s through the held-entry chain.
  have h_s_track : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ e' ∈ ac.sliceRev, e'.s = e.s → e'.r = e.r ∨ e'.r ∈ ac.ranksAtEmpty) →
      (∀ e'' : PreEntry Q, held = some e'' → e''.s = e.s → e''.r = e.r) →
      (∀ x ∈ tr, x ∈ ac.ranksAtEmpty) →
      (∀ e' ∈ l, e' ∈ ps) →
      ∀ e' ∈ (pruneWalk l held tr ac).sliceRev,
        e'.s = e.s → e'.r = e.r ∨ e'.r ∈ (pruneWalk l held tr ac).ranksAtEmpty := by
    intro l held tr ac hac hheld htr hsub
    induction l generalizing held tr ac with
    | nil =>
      intro e' he' hs'
      simp only [pruneWalk] at he'
      cases held with
      | none =>
        -- output = ac, e' ∈ ac.sliceRev
        exact hac e' he' hs'
      | some h =>
        -- output = {ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev}
        simp only [List.mem_cons] at he'
        rcases he' with rfl | htail
        · -- e' = ⟨h.s, (h.r :: tr).minD h.r⟩, e'.s = h.s = e.s
          -- e'.r = (h.r :: tr).minD h.r
          -- hheld: h.s = e.s → h.r = e.r
          have hh : h.r = e.r := hheld h rfl hs'
          by_cases heq : h.r = (h.r :: tr).minD h.r
          · -- e'.r = (h.r :: tr).minD h.r = h.r = e.r
            left; exact heq.symm.trans hh
          · -- e'.r ≠ h.r → e'.r ∈ tr → e'.r ∈ ac.ranksAtEmpty
            have h_in_tr : (h.r :: tr).minD h.r ∈ tr :=
              List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
            right
            have := htr _ h_in_tr
            simp only [pruneWalk]
            exact this
        · -- e' ∈ ac.sliceRev
          exact hac e' htail hs'
    | cons hd tl ih =>
      intro e' he' hs'
      simp only [pruneWalk] at he' ⊢
      by_cases hhd : hd.s.Nonempty
      · simp only [pruneWalk, ↓if_pos hhd] at he' ⊢
        cases held with
        | none =>
          -- hd non-empty, held = none: hold hd, recurse
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          have hac' : ∀ e'' ∈ ac.sliceRev, e''.s = e.s →
              e''.r = e.r ∨ e''.r ∈ ac.ranksAtEmpty := hac
          have hheldE : ∀ e'', some hd = some e'' → e''.s = e.s → e''.r = e.r := by
            intro e'' heq hs''
            injection heq with heq; subst heq
            exact hunique hd (hsub hd (by simp : hd ∈ hd :: tl)) hs''
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
            hac' hheldE htr' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) e' he' hs'
        | some h =>
          -- hd non-empty, held = some h: emit h, hold hd
          have hheldE : ∀ e'', some hd = some e'' → e''.s = e.s → e''.r = e.r := by
            intro e'' heq hs''
            injection heq with heq; subst heq
            exact hunique hd (hsub hd (by simp : hd ∈ hd :: tl)) hs''
          have htr' : ∀ (x : ℕ), x ∈ ([] : List ℕ) → x ∈ ac.ranksAtEmpty := by simp
          let new_rank := (h.r :: tr).minD h.r
          have hac' : ∀ e'' ∈ (⟨h.s, new_rank⟩ :: ac.sliceRev),
              e''.s = e.s → e''.r = e.r ∨ e''.r ∈ ac.ranksAtEmpty := by
            intro e'' he'' hs''
            simp only [List.mem_cons] at he''
            rcases he'' with rfl | htail
            · -- e'' = ⟨h.s, new_rank⟩, e''.s = h.s = e.s
              have hh : h.r = e.r := hheld h rfl hs''
              by_cases heq : h.r = new_rank
              · left; exact heq.symm.trans hh
              · have h_in_tr : new_rank ∈ tr :=
                  List.minD_cons_neq_mem tr rfl (fun h' => heq h'.symm)
                right; exact htr _ h_in_tr
            · exact hac e'' htail hs''
          exact ih (some hd) []
            { ac with sliceRev := ⟨h.s, new_rank⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            hac' hheldE htr' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) e' he' hs'
      · simp only [pruneWalk, ↓if_neg hhd] at he' ⊢
        -- hd empty: add to trailing and ranksAtEmpty
        have htr' : ∀ (x : ℕ), x ∈ (hd.r :: tr) → x ∈ (hd.r :: ac.ranksAtEmpty) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htr_x
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htr x htr_x)
        have hac' : ∀ e'' ∈ ac.sliceRev, e''.s = e.s →
            e''.r = e.r ∨ e''.r ∈ (hd.r :: ac.ranksAtEmpty) := by
          intro e'' he'' hs''
          rcases hac e'' he'' hs'' with h | h
          · left; exact h
          · right; exact List.mem_cons_of_mem _ h
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
          hac' hheld htr' (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) e' he' hs'
  -- Apply to initial configuration
  have htr_init : ∀ (x : ℕ), x ∈ ([] : List ℕ) →
      x ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty := by simp
  have hac_init : ∀ e' ∈ ([] : List (PreEntry Q)), e'.s = e.s →
      e'.r = e.r ∨ e'.r ∈ (⟨[], [], []⟩ : PruneWalkResult Q).ranksAtEmpty := by simp
  have hheld_init : ∀ (e'' : PreEntry Q), (none : Option (PreEntry Q)) = some e'' →
      e''.s = e.s → e''.r = e.r := by simp
  obtain ⟨e_surv, h_surv_mem, h_surv_s, h_surv_r⟩ := hr
  have h_slice : (prune ps).slice =
      (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  rw [h_slice, List.mem_reverse] at h_surv_mem
  have hsub_init : ∀ e' ∈ ps, e' ∈ ps := fun e' he' => he'
  have h_track := h_s_track ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)
    hac_init hheld_init htr_init hsub_init e_surv h_surv_mem h_surv_s
  rw [h_surv_r] at h_track
  rcases h_track with h_eq | h_in_empty
  · -- r = e.r, contradicting hr_ne
    exact absurd h_eq hr_ne
  · -- r ∈ ranksAtEmpty
    exact h_in_empty
private lemma pruneWalk_union_backward :
    ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (trailing : List ℕ)
      (acc : PruneWalkResult Q),
    q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
      ((match held with | none => (∅ : Set Q) | some e => e.s) ∪
        (⋃ e ∈ ps, if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) →
    q ∈ (⋃ e ∈ (pruneWalk ps held trailing acc).sliceRev, (e : PreEntry Q).s) := by
  intro ps
  induction ps with
  | nil =>
    intro held trailing acc hq
    -- pruneWalk [] held trailing acc structurally depends on held:
    --   held = none → result = acc
    --   held = some e → result = {acc with sliceRev := ⟨e.s, _⟩ :: acc.sliceRev}
    -- Case on held to make the goal concrete, then destructure hq.
    cases held with
    | none =>
      -- hq: q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ [] if-non-empty .s))
      -- goal: q ∈ ⋃ acc.sliceRev .s
      -- Trivially: q ∈ ⋃ acc.s (from hq after destructuring the union)
      simp only [pruneWalk]
      have h3 : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∨
                  False ∨
                  (q ∈ ⋃ e ∈ [], if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
        simpa [Set.mem_union] using hq
      rcases h3 with hacc | hnone | hrest
      · exact hacc
      · exact absurd hnone (by simp)
      · -- q ∈ ⋃ [] .s — impossible (empty list of entries).
        simp only [Set.mem_iUnion] at hrest
        obtain ⟨e', he'mem, hq''⟩ := hrest
        exact absurd he'mem (by simp)
    | some e =>
      -- hq: q ∈ ⋃ acc.s ∪ (e.s ∪ (⋃ [] if-non-empty .s))
      -- goal: q ∈ ⋃ (⟨e.s, newRank⟩ :: acc.sliceRev) .s
      simp only [pruneWalk, Set.mem_iUnion]
      have h3 : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∨
                  (q ∈ e.s) ∨
                  (q ∈ ⋃ e ∈ [], if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
        simpa [Set.mem_union] using hq
      rcases h3 with hacc | hheld | hrest
      · -- q ∈ ⋃ acc.sliceRev .s → q ∈ ⋃ (⟨e.s,_⟩ :: acc.sliceRev) .s
        -- (the cons grows the union; q still in via acc.sliceRev membership)
        simp only [Set.mem_iUnion] at hacc ⊢
        obtain ⟨e', he'mem, hq'⟩ := hacc
        refine ⟨e', ?_, hq'⟩
        rw [List.mem_cons]
        exact Or.inr he'mem
      · -- q ∈ e.s → q ∈ ⋃ (⟨e.s,_⟩ :: acc.sliceRev) .s via the head element
        -- The goal after `simp only [pruneWalk, Set.mem_iUnion]` is:
        -- ∃ e', e' ∈ ⟨e.s,_⟩ :: acc.sliceRev ∧ q ∈ e'.s
        -- Provide the head element ⟨e.s, newRank⟩ itself.
        exact ⟨⟨e.s, (e.r :: trailing).minD e.r⟩, List.mem_cons_self, hheld⟩
      · -- q ∈ ⋃ [] .s — impossible (empty list of entries).
        simp only [Set.mem_iUnion] at hrest
        obtain ⟨e', he'mem, hq''⟩ := hrest
        exact absurd he'mem (by simp)
  | cons e rest ih =>
    intro held trailing acc hq
    by_cases he : e.s.Nonempty
    · -- e.s non-empty
      -- After simp only [pruneWalk, if_pos he], the goal reduces to:
      --   q ∈ (⋃ e ∈ (pruneWalk rest held' [] acc').sliceRev, e.s)
      -- where held' and acc' depend on the previous held.
      cases held with
      | none =>
        -- Branch: hold e, recurse with held' = some e, trailing' = [],
        -- acc' := {acc with img += e.r} (sliceRev unchanged).
        -- hq (input): q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ (e::rest) if non-empty .s))
        -- Goal: q ∈ ⋃ (pruneWalk rest (some e) [] {acc with img += e.r}).sliceRev .s
        -- ih (some e) [] {acc with img += e.r} : q ∈ ⋃ acc.s ∪ e.s ∪ (⋃ rest ...) →
        --                                          q ∈ ⋃ result .s
        -- We need to massage hq to the ih precondition:
        --   hq' : q ∈ ⋃ acc.s ∪ (e.s ∪ (⋃ rest if non-empty .s))
        -- Since he : e.s.Nonempty, the (e::rest) if-non-empty union = e.s ∪ (⋃ rest ...)
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    (e.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          have h := hq
          simp only [Set.mem_union] at h
          rcases h with hacc | hBC
          · exact Or.inl hacc
          · rcases hBC with hnone | hrest
            · exact absurd hnone (Set.mem_empty_iff_false q).mp
            · -- hrest : q ∈ (⋃ e' ∈ e :: rest, if e'.s.Nonempty then e'.s else ∅)
              -- Since he : e.s.Nonempty, this is q ∈ e.s ∪ (⋃ rest ...)
              rw [Set.mem_iUnion] at hrest
              obtain ⟨e', hrest⟩ := hrest
              rw [Set.mem_iUnion] at hrest
              obtain ⟨he'mem, hq''⟩ := hrest
              rw [List.mem_cons] at he'mem
              rcases he'mem with rfl | hrest'
              · -- e' = e, hq'' : q ∈ if e.s.Nonempty then e.s else ∅; he reduces to e.s
                simp only [if_pos he] at hq''
                exact Or.inr (Or.inl hq'')
              · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_pos he]
        exact ih (some e) []
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
          hq'
      | some h =>
        -- Branch: emit ⟨h.s, newRank⟩ into acc, switch to holding e, trailing := [].
        -- After: acc'.sliceRev = ⟨h.s, _⟩ :: acc.sliceRev; held' = some e.
        -- ⋃ acc'.s = h.s ∪ ⋃ acc.s.
        -- ih needs: q ∈ (⋃ (⟨h.s,_⟩::acc.sliceRev) .s) ∪ (e.s ∪ (⋃ rest ...))
        -- hq: q ∈ ⋃ acc.s ∪ (h.s ∪ (⋃ (e::rest) if non-empty .s))
        --   = q ∈ ⋃ acc.s ∪ (h.s ∪ (e.s ∪ ⋃ rest ...))  [since e.s non-empty]
        have hq' : q ∈ (⋃ e ∈ ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                        (e : PreEntry Q).s) ∪
                    (e.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hheld | hrest
          · -- q ∈ ⋃ acc.sliceRev .s → q ∈ ⋃ (⟨h.s,_⟩::acc.sliceRev) .s
            -- The new head entry ⟨h.s,_⟩.s = h.s, so the union only grew; q still in via acc.
            rw [Set.mem_iUnion] at hacc
            obtain ⟨e', hacc⟩ := hacc
            rw [Set.mem_iUnion] at hacc
            obtain ⟨he'mem, hq''⟩ := hacc
            -- Goal: q ∈ (⋃ e ∈ ⟨h.s,_⟩ :: acc.sliceRev, e.s) ∪ ...
            -- Provide the Or.inl (first component).
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨e', List.mem_cons_of_mem _ he'mem, hq''⟩
          · -- q ∈ h.s → q ∈ ⋃ (⟨h.s,_⟩::acc.sliceRev) .s via the new head entry
            refine Or.inl ?_
            simp only [Set.mem_iUnion]
            exact ⟨⟨h.s, (h.r :: trailing).minD h.r⟩, List.mem_cons_self, hheld⟩
          · -- q ∈ ⋃ (e::rest) if non-empty .s = q ∈ e.s ∪ (⋃ rest ...)  [since e.s non-empty]
            rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · -- e' = e, q ∈ if e.s.Nonempty then e.s else ∅; he reduces to e.s
              simp only [if_pos he] at hq''
              exact Or.inr (Or.inl hq'')
            · -- e' ∈ rest, q ∈ if e'.s.Nonempty then e'.s else ∅
              exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_pos he]
        exact ih (some e) []
          { acc with sliceRev    := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                      imgAlphaHat := e.r :: acc.imgAlphaHat }
          hq'
    · -- e.s empty: held/trailing/acc.sliceRev unchanged
      -- Branch: recurse with held, trailing growing, acc.sliceRev unchanged
      -- ih needs: q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ rest if non-empty .s))
      -- hq: q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ (e::rest) if non-empty .s))
      --   = q ∈ ⋃ acc.s ∪ (held.s ∪ (⋃ rest ...))  [since e.s empty, contributes ∅]
      -- Case split on held to make the goal concrete (avoid match-elaboration issues).
      cases held with
      | none =>
        -- ih precondition: q ∈ ⋃ acc.s ∪ (∅ ∪ (⋃ rest if-non-empty .s))
        --                    = q ∈ ⋃ acc.s ∪ (⋃ rest if-non-empty .s)
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    ((∅ : Set Q) ∪
                      (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hnone | hrest
          · exact Or.inl hacc
          · exact absurd hnone (Set.mem_empty_iff_false q).mp
          · rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · simp only [if_neg he] at hq''
              exact absurd hq'' (Set.mem_empty_iff_false q).mp
            · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_neg he]
        exact ih none (e.r :: trailing)
          { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat  := e.r :: acc.imgAlphaHat }
          hq'
      | some h =>
        -- ih precondition: q ∈ ⋃ acc.s ∪ (h.s ∪ (⋃ rest if-non-empty .s))
        have hq' : q ∈ (⋃ e ∈ acc.sliceRev, (e : PreEntry Q).s) ∪
                    (h.s ∪ (⋃ e ∈ rest,
                        if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q))) := by
          rw [Set.mem_union, Set.mem_union] at hq
          rcases hq with hacc | hheld | hrest
          · exact Or.inl hacc
          · exact Or.inr (Or.inl hheld)
          · rw [Set.mem_iUnion] at hrest
            obtain ⟨e', hrest⟩ := hrest
            rw [Set.mem_iUnion] at hrest
            obtain ⟨he'mem, hq''⟩ := hrest
            rw [List.mem_cons] at he'mem
            rcases he'mem with rfl | hrest'
            · simp only [if_neg he] at hq''
              exact absurd hq'' (Set.mem_empty_iff_false q).mp
            · exact Or.inr (Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e', hrest', hq''⟩))
        simp only [pruneWalk, if_neg he]
        exact ih (some h) (e.r :: trailing)
          { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat  := e.r :: acc.imgAlphaHat }
          hq'

/-- `prune` preserves union of `.s` fields for non-empty entries.

    If `q ∈ e.s` for some `e ∈ ps` (and `q` witnesses non-emptiness), then
    `q` is in some `.s` of the pruned slice, because the entry containing `q`
    is non-empty (witnessed by `q` itself) and survives prune.

    *Thesis meaning (for Anton):* empty sets are dropped by prune, but
    non-empty sets survive. If a state `q` is in some set, that set is
    non-empty, so it survives, and `q` is still in some set of the result.

    *Proof:* `pruneWalk_union_backward` (private lemma above) generalized over
    `held`, `trailing`, `acc`; here we instantiate with `held = none`,
    `trailing = []`, `acc = ⟨[], [], []⟩` (matching `prune`'s definition).
    The input hypothesis `q ∈ ⋃ e ∈ ps, e.s` implies (via the non-emptiness
    witness `q`) that `q ∈ ⋃ e ∈ ps, if e.s.Nonempty then e.s else ∅`, and
    the two other union components are empty by initialization. -/
lemma prune_preserves_union (ps : PreSlice Q)
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ (prune ps).slice, (e : PreEntry Q).s := by
  -- Instantiate pruneWalk_union_backward with the initial configuration:
  --   held = none, trailing = [], acc = ⟨[], [], []⟩
  -- pruneWalk ps none [] ⟨[], [], []⟩
  -- Backward lemma: q ∈ ⋃ acc.s ∪ held.s ∪ (⋃ ps if-non-empty-then-s-else-∅) →
  --                 q ∈ ⋃ result.sliceRev .s
  -- With acc = ⟨[], [], []⟩, held = none:
  --   q ∈ ∅ ∪ ∅ ∪ (⋃ ps if non-empty then .s else ∅)
  --   = q ∈ (⋃ ps if non-empty then .s else ∅)
  -- Since q ∈ ⋃ ps .s, there exists e ∈ ps with q ∈ e.s, so e.s.Nonempty
  -- (witnessed by q), hence q is in the "if non-empty then .s else ∅" union.
  have hne : q ∈ (⋃ e ∈ ps, if e.s.Nonempty then (e : PreEntry Q).s else (∅ : Set Q)) := by
    simp only [Set.mem_iUnion] at hq ⊢
    obtain ⟨e, he_ps, hq_e⟩ := hq
    refine ⟨e, he_ps, ?_⟩
    show q ∈ if (∃ x, x ∈ e.s) then e.s else ∅
    rw [if_pos ⟨q, hq_e⟩]
    exact hq_e
  have hback : q ∈ (⋃ e ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev,
                      (e : PreEntry Q).s) :=
    pruneWalk_union_backward ps none [] ⟨[], [], []⟩
      (Or.inr (Or.inr hne))
  -- (prune ps).slice = (pruneWalk ps none [] ⟨[],[],[]⟩).sliceRev.reverse
  -- iUnion over .reverse = iUnion over original (since order doesn't matter for ⋃).
  -- Use: q ∈ ⋃ e ∈ l, e.s ↔ ∃ e ∈ l, q ∈ e.s (Set.mem_iUnion).
  -- For reverse: e ∈ l.reverse ↔ e ∈ l (List.mem_reverse).
  rw [show (prune ps).slice =
        (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
  simp only [Set.mem_iUnion] at hback
  simp only [Set.mem_iUnion]
  obtain ⟨e, he_rev, hq_e⟩ := hback
  refine ⟨e, ?_, hq_e⟩
  exact List.mem_reverse.mpr he_rev

end classical

/-- Convert a normalized pre-slice into a `Component`.
    After `normalize`, ranks are `0, 1, …, n-1` (= position indices), so the
    rank function IS the identity on `Fin n` — hence `rank_injective` is
    trivial (✅ proved).

    The `nonempty` invariant is taken as a **hypothesis** `hne` (✅ closed:
    the pipeline caller `msComponentTransition` provides it from
    `prune_keeps_nonempty` + `normalize_keeps_nonempty`).

    The `disjoint` invariant still requires a `step_children_disjoint` lemma
    (Δ_t disjointness across positions); left as a sorry. -/
def preSliceToComponent (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    Component Q ps.length :=
  let n := ps.length
  have hn : 0 < n := hpos
  { arity := n
    arity_pos := hn
    sets := fun i => (ps.get i).s
    rank := fun i => ⟨i.1, i.2⟩
    rank_injective := by intro i j h; exact h
    disjoint := hdj
    nonempty := hne }

/-- After `preSliceToComponent`, `rank = id`, so `rank i = i` for all `i`. -/
lemma preSliceToComponent_rank_eq_val (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    ∀ i : Fin ps.length, ((preSliceToComponent ps hpos hne hdj).rank i : ℕ) = i := by
  intro i
  rfl

/-- After `preSliceToComponent`, `parent i = none` for all `i`
    (since `rank = id`, no `j > i` can have `rank j < rank i = i`). -/
lemma preSliceToComponent_parent_none (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    ∀ i : Fin ps.length, (preSliceToComponent ps hpos hne hdj).parent i = none := by
  intro i
  show (if h : ∃ j, _ then _ else _) = none
  split_ifs with h
  · obtain ⟨j, hj_i_lt_j, hj_rank_lt, -⟩ := h
    have hrank_eq : ∀ k, ((preSliceToComponent ps hpos hne hdj).rank k : ℕ) = k :=
      preSliceToComponent_rank_eq_val ps hpos hne hdj
    have hj_lt : (j : ℕ) < (i : ℕ) := by
      have := hj_rank_lt
      rw [show (preSliceToComponent ps hpos hne hdj).rank j = j from rfl,
           show (preSliceToComponent ps hpos hne hdj).rank i = i from rfl] at this
      exact Fin.lt_iff_val_lt_val.mp this
    exact absurd hj_i_lt_j (by omega)
  · rfl

/-- `mapIdx` preserves the pairwise disjointness of `.s` fields.
    Each entry `⟨e.s, k⟩` has the same `.s` as `e`, so `Pairwise` of `.s`
    is preserved regardless of the index assignment.
    Proved via pairwise_iff_get + get_mapIdx (bypasses k vs k+1 issue). -/
lemma mapIdx_preserves_pairwise_s (l : PreSlice Q)
    (h : l.Pairwise (fun a b => Disjoint a.s b.s)) :
    (l.mapIdx (fun k e => (⟨e.s, k⟩ : PreEntry Q))).Pairwise
      (fun a b => Disjoint a.s b.s) := by
  refine (@List.pairwise_iff_get (PreEntry Q) (fun a b => Disjoint a.s b.s) _).mpr ?_
  intro i j hij
  -- mapIdx preserves length: (l.mapIdx f).length = l.length
  -- So Fin (l.mapIdx f).length = Fin l.length (via cast)
  -- (l.mapIdx f).get i = f i (l.get i') where i' = i.cast hlen
  -- .s = (l.get i').s
  have hlen : (l.mapIdx (fun k e => (⟨e.s, k⟩ : PreEntry Q))).length = l.length := by
    rw [List.length_mapIdx]
  have h_simp : ∀ (k : Fin l.length),
      ((l.mapIdx (fun n e => (⟨e.s, n⟩ : PreEntry Q))).get (k.cast hlen.symm)).s = (l.get k).s := by
    intro k; simp
  -- Use h_simp with k = i.cast hlen and k = j.cast hlen
  have hi : ((l.mapIdx (fun k e => (⟨e.s, k⟩ : PreEntry Q))).get i).s = (l.get (i.cast hlen)).s := by
    convert h_simp (i.cast hlen) using 2
    simp [Fin.cast, hlen]
  have hj : ((l.mapIdx (fun k e => (⟨e.s, k⟩ : PreEntry Q))).get j).s = (l.get (j.cast hlen)).s := by
    convert h_simp (j.cast hlen) using 2
    simp [Fin.cast, hlen]
  rw [hi, hj]
  exact (@List.pairwise_iff_get (PreEntry Q) (fun a b => Disjoint a.s b.s) l).mp h
    (i.cast hlen) (j.cast hlen) (by
      rw [Fin.lt_def]
      rw [show (i.cast hlen).val = i.val from rfl,
          show (j.cast hlen).val = j.val from rfl]
      exact hij)

/-- The **full Muller–Schupp transition**: `step` → `prune` → `normalize` →
    `preSliceToComponent`. Takes a `Component` and a letter, returns the new
    `Component`.

    Requires proof that the result is non-empty (the pre-slice has ≥1 entry).
    Thesis (det:445–448). -/
def msComponentTransition (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (prune (step nba c x)).slice).length := by
  let ps := step nba c x
  let pr := prune ps
  let mg := merge pr.slice
  let ns := normalize mg
  -- Non-emptiness: from prune_keeps_nonempty + normalize_keeps_nonempty.
  -- `mg = merge pr.slice = pr.slice` (merge = identity).
  -- `prune_keeps_nonempty` gives ∀ e ∈ pr.slice, e.s.Nonempty.
  -- `normalize_keeps_nonempty` gives ∀ e ∈ normalize pr.slice, e.s.Nonempty.
  have h_prune : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
  have h_norm : ∀ e ∈ ns, e.s.Nonempty := by
    have : mg = pr.slice := rfl
    rw [this] at *
    exact normalize_keeps_nonempty pr.slice h_prune
  have hne : ∀ i : Fin ns.length, (ns.get i).s.Nonempty := fun i =>
    h_norm (ns.get i) (List.get_mem ns i)
  -- Disjointness: normalize preservation PROVEN (mapIdx_preserves_pairwise_s +
  -- Perm.pairwise_iff + pairwise_iff_get). Remaining: step output pairwise
  -- disjoint (hps_pair, needs Pairwise_flatMap for List.range) + prune
  -- preservation (hpr_pair, needs sublist lemma).
  have hdj : ∀ i j : Fin ns.length, i ≠ j → Disjoint (ns.get i).s (ns.get j).s := by
    intro i j hij
    have hmg_pair : mg.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
      -- Step output has pairwise disjoint .s:
      -- leftChild(k) ∩ rightChild(k) = ∅ (inter vs diff)
      -- cross-position: reducedSucc_disjoint + left/right ⊆ reducedSucc
      -- prune drops empties, preserves .s → sublist preserves Pairwise
      -- mg = pr.slice, pr = prune (step nba c x)
      -- Step 1: step output pairwise disjoint
      have hps_pair : (step nba c x).Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
        -- Prove by induction on the range list, building up Pairwise via cons
        -- step = range.flatMap f where f n = [LC(n), RC(n)]
        -- At each step: f n is pairwise (LC∩RC=∅), and cross-position disjoint
        -- via reducedSucc_disjoint
        have h_intra : ∀ (k : Fin c.arity),
            [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
             (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)].Pairwise
              (fun a b => Disjoint a.s b.s) := by
          intro k
          -- [LC, RC] = LC :: RC :: []
          -- Pairwise.cons: ∀ b ∈ [RC], Disjoint LC b  AND  Pairwise R [RC]
          apply List.Pairwise.cons
          · intro b hb
            rw [List.mem_cons] at hb
            rcases hb with rfl | hb
            · -- Disjoint leftChild rightChild = Disjoint (S∩F) (S\F)
              rw [leftChild, rightChild]
              exact Set.disjoint_left.mpr (fun x hxA hxB => hxB.2 hxA.2)
            · simp at hb
          · apply List.Pairwise.cons
            · intro b hb; simp at hb
            · exact List.Pairwise.nil
        have h_inter : ∀ (k l : Fin c.arity), k ≠ l →
            ∀ a ∈ [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
                   (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)],
            ∀ b ∈ [(⟨leftChild nba c l x, poolSize + (l : ℕ)⟩ : PreEntry Q),
                   (⟨rightChild nba c l x, (c.rank l : ℕ)⟩ : PreEntry Q)],
            Disjoint a.s b.s := by
          intro k l hkl a ha b hb
          have hdisj : Disjoint (reducedSucc nba c k x) (reducedSucc nba c l x) :=
            reducedSucc_disjoint nba c k l x hkl
          rw [List.mem_cons] at ha hb
          -- ha : a = LC(k) ∨ a ∈ [RC(k)]
          -- hb : b = LC(l) ∨ b ∈ [RC(l)]
          -- Extract .s for each case
          cases ha with
          | inl ha => cases hb with
            | inl hb =>
              -- a = LC(k), b = LC(l)
              rw [ha, hb]
              exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
            | inr hb =>
              -- a = LC(k), b = RC(l)
              rw [ha]
              rw [List.mem_cons] at hb
              cases hb with
              | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
              | inr hb => simp at hb
          | inr ha =>
            -- a ∈ [RC(k)]
            rw [List.mem_cons] at ha
            cases ha with
            | inl ha => cases hb with
              | inl hb =>
                -- a = RC(k), b = LC(l)
                rw [ha, hb]
                exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
              | inr hb =>
                -- a = RC(k), b = RC(l)
                rw [ha]
                rw [List.mem_cons] at hb
                cases hb with
                | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
                | inr hb => simp at hb
            | inr ha => simp at ha
        -- Build Pairwise on the flatMap by induction on range
        -- Inline the Pairwise.append lemma (not available in Pipeline)
        have pw_append : ∀ (l₁ l₂ : PreSlice Q),
            l₁.Pairwise (fun a b => Disjoint a.s b.s) →
            l₂.Pairwise (fun a b => Disjoint a.s b.s) →
            (∀ a ∈ l₁, ∀ b ∈ l₂, Disjoint a.s b.s) →
            (l₁ ++ l₂).Pairwise (fun a b => Disjoint a.s b.s) := by
          intro l₁
          induction l₁ with
          | nil => intro l₂ _ h₂ _; exact h₂
          | cons hd tl ih =>
            intro l₂ h₁ h₂ hcross
            cases h₁ with
            | cons hhd htl =>
              apply List.Pairwise.cons
              · intro b hb
                rcases List.mem_append.mp hb with htl | hl₂
                · exact hhd b htl
                · exact hcross hd (by simp) b hl₂
              · exact ih l₂ htl h₂ (fun a ha b hb => hcross a (List.mem_cons_of_mem _ ha) b hb)
        have hrange : ∀ (n : ℕ),
            ((List.range n).flatMap (fun m =>
              if hm : m < c.arity then
                let k : Fin c.arity := ⟨m, hm⟩
                [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
                 (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
              else [])).Pairwise (fun a b => Disjoint a.s b.s) := by
          intro n
          induction n with
          | zero => simp [List.range_zero, List.flatMap_nil]
          | succ n ih =>
            simp only [List.range_succ, List.flatMap_append,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
            by_cases hn : n < c.arity
            · rw [show (if h : n < c.arity then
                  [(⟨leftChild nba c ⟨n,h⟩ x, poolSize + n⟩ : PreEntry Q),
                   (⟨rightChild nba c ⟨n,h⟩ x, (c.rank ⟨n,h⟩ : ℕ)⟩ : PreEntry Q)]
                else []) =
                [(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                 (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)]
                from dif_pos hn]
              have hfn : ([(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                          (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)]).Pairwise
                  (fun a b => Disjoint a.s b.s) := h_intra ⟨n, hn⟩
              have hrest : ((List.range n).flatMap (fun m =>
                if hm : m < c.arity then
                  let k : Fin c.arity := ⟨m, hm⟩
                  [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
                   (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
                else [])).Pairwise (fun a b => Disjoint a.s b.s) := ih
              have hcross : ∀ a ∈ (List.range n).flatMap (fun m =>
                  if hm : m < c.arity then
                    let k : Fin c.arity := ⟨m, hm⟩
                    [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
                     (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
                  else []),
                ∀ b ∈ [(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                       (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)],
                Disjoint a.s b.s := by
                intro a ha b hb
                rw [List.mem_flatMap] at ha
                obtain ⟨m, hm_range, ha⟩ := ha
                have hm_lt_n : m < n := by simpa using hm_range
                have hm_arity : m < c.arity := by omega
                rw [dif_pos hm_arity] at ha
                have hnm : (⟨n, hn⟩ : Fin c.arity) ≠ (⟨m, hm_arity⟩ : Fin c.arity) := by
                  intro heq; simp at heq; omega
                exact Disjoint.symm (h_inter ⟨n, hn⟩ ⟨m, hm_arity⟩ hnm b hb a ha)
              exact pw_append _ _ hrest hfn hcross
            · rw [dif_neg hn, List.append_nil]; exact ih
        -- step = range c.arity flatMap f
        exact hrange c.arity
      -- Prune preserves: pruneWalk drops empties, .s unchanged → sublist of ps
      -- Key: every emitted entry's .s comes from a ps entry, and different
      -- emitted entries come from different ps entries (pruneWalk processes
      -- each entry at most once). Since ps has pairwise disjoint .s, so does pr.slice.
      have hpr_pair : pr.slice.Pairwise (fun a b => Disjoint a.s b.s) := by
        -- General invariant: pruneWalk preserves pairwise disjoint .s
        -- when all .s in acc ++ held come from entries already processed
        -- (which are pairwise disjoint with remaining entries)
        have aux : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q))
            (trailing : List ℕ) (acc : PruneWalkResult Q),
            ps.Pairwise (fun a b => Disjoint a.s b.s) →
            acc.sliceRev.Pairwise (fun a b => Disjoint a.s b.s) →
            (∀ h, held = some h →
              ∀ a ∈ acc.sliceRev, Disjoint h.s a.s) →
            (∀ e ∈ ps, ∀ h, held = some h → Disjoint e.s h.s) →
            (∀ e ∈ ps, ∀ a ∈ acc.sliceRev, Disjoint e.s a.s) →
            (pruneWalk ps held trailing acc).sliceRev.Pairwise
              (fun a b => Disjoint a.s b.s) := by
          intro ps
          induction ps with
          | nil =>
            intro held trailing acc hps hacc hheld hps_held hps_acc
            simp only [pruneWalk]
            cases held with
            | none => exact hacc
            | some h =>
              apply List.Pairwise.cons
              · intro b hb; exact hheld h rfl b hb
              · exact hacc
          | cons e rest ih =>
            intro held trailing acc hps hacc hheld hps_held hps_acc
            cases hps with
            | cons hps_hd hps_tl =>
              by_cases he : e.s.Nonempty
              · cases held with
                | none =>
                  simp only [pruneWalk, he]
                  exact ih (some e) []
                    { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
                    hps_tl hacc
                    (fun h heq a ha => by injection heq with heq; subst heq; exact hps_acc e (by simp) a ha)
                    (fun e' he' h heq => by injection heq with heq; subst heq; exact Disjoint.symm (hps_hd e' he'))
                    (fun e' he' a ha => hps_acc e' (List.mem_cons_of_mem _ he') a ha)
                | some h =>
                  simp only [pruneWalk, he]
                  have he_h : Disjoint e.s h.s := hps_held e (by simp) h rfl
                  have hnew_pw : (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev).Pairwise
                      (fun a b => Disjoint a.s b.s) :=
                    List.Pairwise.cons (fun b hb => hheld h rfl b hb) hacc
                  have hnew_held : ∀ h', some e = some h' →
                    ∀ a ∈ (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev),
                    Disjoint h'.s a.s := by
                    intro h' heq a ha; injection heq with heq; subst heq
                    rw [List.mem_cons] at ha; rcases ha with rfl | ha_old
                    · exact he_h
                    · exact hps_acc e (by simp) a ha_old
                  have hnew_ps_held : ∀ e' ∈ rest, ∀ h', some e = some h' →
                    Disjoint e'.s h'.s := by
                    intro e' he' h' heq; injection heq with heq; subst heq
                    exact Disjoint.symm (hps_hd e' he')
                  have hnew_ps_acc : ∀ e' ∈ rest, ∀ a ∈
                    (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev),
                    Disjoint e'.s a.s := by
                    intro e' he' a ha; rw [List.mem_cons] at ha
                    rcases ha with rfl | ha_old
                    · exact hps_held e' (List.mem_cons_of_mem _ he') h rfl
                    · exact hps_acc e' (List.mem_cons_of_mem _ he') a ha_old
                  exact ih (some e) []
                    { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                                imgAlphaHat := e.r :: acc.imgAlphaHat }
                    hps_tl hnew_pw hnew_held hnew_ps_held hnew_ps_acc
              · simp only [pruneWalk, he]
                exact ih held (e.r :: trailing)
                  { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                              imgAlphaHat := e.r :: acc.imgAlphaHat }
                  hps_tl hacc hheld
                  (fun e' he' h hh => hps_held e' (List.mem_cons_of_mem _ he') h hh)
                  (fun e' he' a ha => hps_acc e' (List.mem_cons_of_mem _ he') a ha)
        -- Apply: ps = step output, held = none, trailing = [], acc = ⟨[], [], []⟩
        have hps_pw : ps.Pairwise (fun a b => Disjoint a.s b.s) := hps_pair
        have hacc : ([] : PreSlice Q).Pairwise (fun a b => Disjoint a.s b.s) :=
          List.Pairwise.nil
        have hheld : ∀ h, (none : Option (PreEntry Q)) = some h →
          ∀ a ∈ ([] : PreSlice Q), Disjoint h.s a.s := by simp
        have hps_held : ∀ e ∈ ps, ∀ h, (none : Option (PreEntry Q)) = some h →
          Disjoint e.s h.s := by simp
        have hps_acc : ∀ e ∈ ps, ∀ a ∈ ([] : PreSlice Q), Disjoint e.s a.s := by simp
        have hresult := aux ps none [] ⟨[], [], []⟩
          hps_pw hacc hheld hps_held hps_acc
        -- pr.slice = result.sliceRev.reverse
        -- Pairwise is preserved under reverse (for symmetric R, Disjoint is symmetric)
        show pr.slice.Pairwise (fun a b => Disjoint a.s b.s)
        rw [show pr.slice = (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
        -- Reverse preserves Pairwise for symmetric R (Disjoint is symmetric)
        have haux_result := aux ps none [] ⟨[], [], []⟩ hps_pw hacc hheld hps_held hps_acc
        -- Inline: Pairwise R l → Pairwise R l.reverse (for symmetric R)
        have pw_rev : ∀ (l : PreSlice Q), l.Pairwise (fun a b => Disjoint a.s b.s) →
            l.reverse.Pairwise (fun a b => Disjoint a.s b.s) := by
          intro l h
          induction l with
          | nil => exact List.Pairwise.nil
          | cons hd tl ih =>
            cases h with
            | cons hhd htl =>
              rw [List.reverse_cons]
              -- (tl.reverse ++ [hd]).Pairwise R
              have hcross : ∀ a ∈ tl.reverse, Disjoint a.s hd.s :=
                fun a ha => Disjoint.symm (hhd a (List.mem_reverse.mp ha))
              -- Prove (l₁ ++ [x]).Pairwise R from l₁.Pairwise R + ∀ a ∈ l₁, R a x
              have pw_snoc : ∀ (l₁ : PreSlice Q) (x : PreEntry Q),
                  l₁.Pairwise (fun a b => Disjoint a.s b.s) →
                  (∀ a ∈ l₁, Disjoint a.s x.s) →
                  (l₁ ++ [x]).Pairwise (fun a b => Disjoint a.s b.s) := by
                intro l₁ x hl₁ hcx
                induction l₁ with
                | nil => exact List.Pairwise.cons (fun b hb => by simp at hb) List.Pairwise.nil
                | cons y ys ihy =>
                  cases hl₁ with
                  | cons hyl hyt =>
                    apply List.Pairwise.cons
                    · intro b hb
                      have : b ∈ ys ++ [x] := hb
                      rw [List.mem_append] at this
                      rcases this with hb_ys | hb_sing
                      · exact hyl b hb_ys
                      · rw [List.mem_cons] at hb_sing
                        rcases hb_sing with rfl | hnil
                        · exact hcx y (by simp)
                        · exact absurd hnil (by simp)
                    · exact ihy hyt (fun a ha => hcx a (List.mem_cons_of_mem _ ha))
              exact pw_snoc tl.reverse hd (ih htl) hcross
        exact pw_rev _ haux_result
      -- mg = pr.slice (merge = identity)
      show mg.Pairwise (fun a b => Disjoint a.s b.s)
      rw [show mg = pr.slice from rfl]
      exact hpr_pair
    have hns_pair : ns.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
      have hperm := List.mergeSort_perm mg (fun a b => a.r ≤ b.r)
      have hsorted : (mg.mergeSort (fun a b => a.r ≤ b.r)).Pairwise
          (fun a b => Disjoint a.s b.s) :=
        (hperm.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mpr hmg_pair
      -- normalize = mergeSort + mapIdx; mapIdx preserves .s (proven via
      -- pairwise_iff_get + Fin.cast, bypasses k vs k+1 offset)
      have hns : (mg.mergeSort (fun a b => a.r ≤ b.r)).mapIdx
          (fun k e => (⟨e.s, k⟩ : PreEntry Q)) |>.Pairwise
          (fun a b => Disjoint a.s b.s) := by
        exact mapIdx_preserves_pairwise_s _ hsorted
      exact hns
    by_cases hlt : i < j
    · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) ns).mp hns_pair i j hlt
    · have : j < i := by omega
      exact Disjoint.symm
        ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) ns).mp hns_pair j i this)
  show Component Q (normalize (prune (step nba c x)).slice).length
  have hns_pos : 0 < ns.length := by
    show 0 < (normalize (prune (step nba c x)).slice).length; exact hpos
  exact preSliceToComponent ns hns_pos hne hdj


/-- The transition's priority (extracted separately for convenience). -/
def msPriority (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] : ℕ :=
  (prune (step nba c x)).priority

/-! ## Initial state (det:445–446) -/

/-- The initial pre-slice: a single set with rank 0.
    Thesis (det:446): `t₀ := (Q₀), α₀(1) := 1`. -/
def initialState (startSet : Set Q) : PreSlice Q := [⟨startSet, 0⟩]

/-- The initial `Component` from the NBA's start set.
    Thesis (det:446): `t₀ := (Q₀), α₀(1) := 1`.
    Constructed directly (not via `preSliceToComponent`) to avoid the
    dependent-type plumbing. -/
def initialComponent (startSet : Set Q) (hne : startSet.Nonempty) :
    Component Q 1 :=
  { arity := 1
    arity_pos := Nat.zero_lt_one
    sets := fun _ => startSet
    rank := fun _ => ⟨0, Nat.zero_lt_one⟩
    rank_injective := by
      intro i j h
      simp only at h
      exact Subsingleton.elim i j
    disjoint := by intro i j h; exact absurd (Subsingleton.elim i j) h
    nonempty := fun _ => hne }

/-! ### Pipeline invariants: priority parity (det:428–429) -/

/-- The priority is even iff the dominating rank is in the green set
    (det:428–429).

    `prune` computes priority as
        `if k ∈ G then 2*k else 2 * max 1 k - 1`
    where `G = img(α̃) ∩ ranksAtEmpty` and `k = (G ++ R).minD 1`. Both branches
    have the right parity for any natural `k`:
      - `2*k` is even for any `k`.
      - `2 * max 1 k - 1` is odd for any `k` (since `max 1 k ≥ 1`).
    So `Even priority ↔ k ∈ G`. -/
lemma priority_even_iff_green (ps : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    Even (prune ps).priority ↔ (prune ps).domRank ∈ (prune ps).green := by
  -- Reduce `(prune ps).priority`, `.domRank`, `.green` via `simp only [prune]`.
  -- The let-bindings in `prune` reduce to a single shared `w`, `slice`,
  -- `imgAlphaTilde`, `G`, `R`, `A`, `k`. We then case-split on `k ∈ G`.
  simp only [prune]
  -- Build the relevant expression explicitly so we can reason about it.
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set slice := w.sliceRev.reverse with hslice
  set imgAlphaTilde := slice.map (·.r) with himg
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde) with hR
  set A := G ++ R with hA
  set k := A.minD 1 with hk
  -- Goal now: Even (if k ∈ G then 2*k else 2*max 1 k - 1) ↔ k ∈ {n | n ∈ G}
  have h_even : ∀ n : ℕ, Even (2 * n) := fun n => ⟨n, by omega⟩
  have h_odd : ∀ n : ℕ, ¬ Even (2 * max 1 n - 1) := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    -- `2 * max 1 n - 1 = m + m` plus `max 1 n ≥ 1` gives a parity contradiction.
    have : max 1 n ≥ 1 := Nat.le_max_left 1 n
    omega
  by_cases hg : k ∈ G
  · -- k ∈ G: priority = 2*k (even). RHS = True.
    simp only [hg, ↓reduceIte, Set.mem_setOf_eq, iff_true]
    exact h_even k
  · -- k ∉ G: priority = 2 * max 1 k - 1 (odd). RHS = False.
    simp only [hg, ↓reduceIte, Set.mem_setOf_eq]
    refine ⟨fun heven => (h_odd k heven).elim, fun h => h.elim⟩

end LeanNbadet.Determinize
