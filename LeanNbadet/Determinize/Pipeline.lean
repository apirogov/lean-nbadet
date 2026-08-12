import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState

/-!
# Transition pipeline: `step` → `prune` → `normalize_broken` (thesis det:214–451)

The transition function of the DPA takes a macro-state and a letter, and
produces a new macro-state plus a priority. It decomposes into four phases:

1. **`step`** (det:389–400): split each set into accepting/non-accepting
   *reduced* successors; right children inherit parent rank, left children get
   fresh ranks.
2. **`prune`** (det:402–429): drop empty sets; each surviving set inherits the
   minimum rank in its interval. Compute green/red signals and the dominating
   rank `k`.
3. **`merge`** (det:1092–1255): identity in the basic Muller–Schupp construction.
4. **`normalize_broken`** (det:434–443): renumber ranks to a bijection preserving the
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

**`normalize_broken`** (det:434–443): `mergeSort` by rank, then `mapIdx` to renumber
positions `0..n−1`. After normalize_broken, `rank(i) = i` (identity on positions).

### Invariant lemmas (proven)

- **`prune_keeps_nonempty`** ✅: every entry in the pruned slice is non-empty.
  Proved by structural induction on `pruneWalk` (det:410–414).
- **`priority_even_iff_green`** ✅: `Even(priority) ↔ domRank ∈ green`
  (det:428–429). Proved by case-split on `k ∈ G`: `2*k` is even, `2*max 1 k - 1`
  is odd. Uses `omega` for arithmetic.

### Open sorries in this module

- **`preSliceToComponent_broken.disjoint`**: needs `step_children_disjoint` — the Δ_t
  disjointness across positions (depends on input Component's disjointness).
- **`preSliceToComponent_broken.nonempty`**: follows from `prune_keeps_nonempty` +
  `normalize_broken_keeps_nonempty` (needs a proof that mergeSort permutes + mapIdx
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

/-! ## Pre-slice (intermediate representation between `step` and `normalize_broken`) -/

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

/-- **Position monotonicity across a transition (hmono core):** If `q'` is a
    reduced successor of position `k` (`q' ∈ reducedSucc c k x`, i.e. `k` is the
    leftmost position reaching `q'`), and `q'` is also reached from position `p`
    (`q' ∈ setImage (c.sets p) x`), then `(k : ℕ) ≤ (p : ℕ)`.

    Intuition: `reducedSucc c k x = setImage(sets k) \ setImage(leftUnion k)`, so
    `q' ∈ reducedSucc c k x` means `q'` is NOT reached by any position `< k`. If
    `p < k`, then `sets p ⊆ leftUnion k`, so `setImage(sets p) ⊆ setImage(leftUnion k)`,
    hence `q' ∈ setImage(leftUnion k)` — contradicting `q' ∉ setImage(leftUnion k)`.
    So `k ≤ p`.

    This is the engine of cross-component monotonicity (`hmono`): the successor
    `ρ_{j+1}` lands at the leftmost position `k` reaching it, which is `≤` every
    position reaching it — in particular `≤` the position `p` of `ρ_j`, since
    `ρ_j ∈ sets p` and `Tr(ρ_j, w_j, ρ_{j+1})` puts `ρ_{j+1} ∈ setImage(sets p)`.
    Combined with `rightChild_sorted_index_le` / `leftChild_sorted_index_le_of_empty_right`
    (succ sorted index `≤ k`) and the position-tracking lemmas in `Soundness.lean`,
    this yields `kcutLast k (profileAt (j+1)) ≤ (p : ℕ) = kcutLast k (profileAt j)`. -/
lemma reducedSucc_pos_le_of_mem_image {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (q' : Q)
    (k p : Fin c.arity)
    (hk : q' ∈ reducedSucc nba c k x)
    (hp : q' ∈ nba.setImage (c.sets p) x) :
    (k : ℕ) ≤ (p : ℕ) := by
  have h_not_left : q' ∉ nba.setImage (leftUnion c k) x := hk.2
  by_contra h_not_le
  have hp_lt : (p : ℕ) < k := by omega
  have h_sets_p_sub : c.sets p ⊆ leftUnion c k := by
    intro q hq
    simp only [leftUnion, Set.mem_iUnion]
    exact ⟨⟨p, hp_lt⟩, hq⟩
  have h_img_mono : nba.setImage (c.sets p) x ⊆ nba.setImage (leftUnion c k) x := by
    intro q'' hq''
    rw [LTS.mem_setImage] at hq'' ⊢
    obtain ⟨s, hs, htr⟩ := hq''
    exact ⟨s, h_sets_p_sub hs, htr⟩
  exact h_not_left (h_img_mono hp)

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

/-! ## `normalize_broken` (det:434–443) -/

/-- `normalize_broken`: sort by current rank (ascending = most important first), then
    assign new ranks `0, 1, …, n-1`. This produces a bijection preserving the
    preorder induced by the pruned ranks (thesis det:435–437).

    After normalize_broken: position 0 has the smallest (most important) rank, and
    `rank(i) = i` (the rank function IS the identity on positions). The root
    (`rootPos = 0`) has rank 0. -/
def normalize_broken (ps : PreSlice Q) : PreSlice Q :=
  ps.mergeSort (fun a b => a.r ≤ b.r) |>.mapIdx fun i e => ⟨e.s, i⟩

/-- `normalize_broken` preserves non-emptiness of sets. Proof: `mergeSort` permutes
    (so `∀ e ∈ sorted, P e ↔ ∀ e ∈ ps, P e`), and `mapIdx` preserves `.s`
    (so `∀ e ∈ mapIdx f sorted, e.s.Nonempty ↔ ∀ e ∈ sorted, e.s.Nonempty`). -/
lemma normalize_broken_keeps_nonempty (ps : PreSlice Q)
    (h : ∀ e ∈ ps, e.s.Nonempty) :
    ∀ e ∈ normalize_broken ps, e.s.Nonempty := by
  rw [normalize_broken]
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

/-- General `.s`-preservation for `mapIdx`-based reranking: for ANY rank function
    `f`, `(l.mapIdx (fun i e => ⟨e.s, f i e⟩)).map (·.s) = l.map (·.s)`. Generalises
    `mapIdx_map_s_eq` (which fixes `f i e = start + i`). -/
private lemma mapIdx_preserves_s (l : List (PreEntry Q)) (f : ℕ → PreEntry Q → ℕ) :
    (l.mapIdx (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, f i e⟩ : PreEntry Q))).map (·.s) = l.map (·.s) := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih =>
    have h_tail : (as.mapIdx (fun (i : ℕ) (e : PreEntry Q) =>
        (⟨e.s, f (i + 1) e⟩ : PreEntry Q))).map (·.s) = as.map (·.s) :=
      ih (fun (i : ℕ) (e : PreEntry Q) => f (i + 1) e)
    simp only [List.mapIdx_cons, List.map_cons, h_tail]

/-! ## Tree-preserving `normalize_broken` (det:434–443, the CORRECT reading) — refactor in progress

The flat `normalize_broken = mergeSort by rank · mapIdx rerank-to-id` REORDERS the tuple,
which det:434–443 does NOT permit (`t' := tilde{t}` is fixed; only `α'` is reranked
to a compact order-respecting bijection). Sorting flattens the rank tree
(`parent = none` → singleton profiles), which breaks `hmono` (see PLAN.md
BLOCKER). `normalize` below is the tree-preserving variant: it KEEPS the
post-prune tuple order and only reranks to a dense, order-respecting bijection
(ties broken by position), preserving the rank tree. It is additive for now;
once its properties are in place, `macroTransition` will switch to it and the
flat-model lemmas will be rebuilt around the structured tree. -/

/-- **Tree-preserving `normalize_broken`** (det:434–443): keep the tuple order
    (`t' := tilde{t}`, NOT reordered) and rerank to a compact order-respecting
    bijection `α'`, ties broken by position. The new rank of position `i` is
    `(# entries with rank < ps[i].r) + (# entries at positions < i with rank = ps[i].r)`
    — the 0-indexed dense rank with position tie-break, a bijection `0..n-1`
    respecting the post-prune rank preorder. This PRESERVES the rank tree (parent
    `↑(i) = nearest j>i with rank j < rank i` stays non-trivial → multi-element
    rank-profiles), unlike the flat `normalize_broken`. -/
def normalize (ps : PreSlice Q) : PreSlice Q :=
  ps.mapIdx fun (i : ℕ) (e : PreEntry Q) =>
    ⟨e.s, (ps.filter (fun e' => e'.r < e.r)).length
        + ((ps.take i).filter (fun e' => e'.r = e.r)).length⟩

/-- `normalize` keeps the tuple order: it only reranks, so `.s` values are
    unchanged and in the same positions (unlike the flat `normalize_broken`, which
    `mergeSort`s the tuple). -/
lemma normalize_preserves_s (ps : PreSlice Q) :
    (normalize ps).map (·.s) = ps.map (·.s) := by
  rw [normalize]
  exact mapIdx_preserves_s ps (fun (i : ℕ) (e : PreEntry Q) =>
    (ps.filter (fun e' => e'.r < e.r)).length
      + ((ps.take i).filter (fun e' => e'.r = e.r)).length)

/-- `normalize` preserves the slice length. -/
lemma normalize_length (ps : PreSlice Q) : (normalize ps).length = ps.length := by
  simp only [normalize, List.length_mapIdx]

/-- `normalize` keeps each position's `.s` (only reranks): position `i` of
    `normalize ps` has the same `.s` as position `i` of `ps`. -/
lemma normalize_get_s (ps : PreSlice Q) (i : ℕ) (h : i < ps.length) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).s = (ps[i]'h).s := by
  simp only [normalize, List.getElem_mapIdx]

/-- `normalize` preserves non-emptiness of sets (corollary of `normalize_get_s`). -/
lemma normalize_keeps_nonempty (ps : PreSlice Q)
    (h : ∀ e ∈ ps, e.s.Nonempty) :
    ∀ e ∈ normalize ps, e.s.Nonempty := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have h' : i < ps.length := (normalize_length ps) ▸ hi
  rw [normalize_get_s ps i h']
  exact h _ (List.getElem_mem h')

/-- `normalize` preserves the union of sets (membership direction; matches the
    flat `normalize_broken_preserves_union` signature used by `run_containment`). -/
lemma normalize_preserves_union (ps : PreSlice Q) (q : Q)
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ normalize ps, (e : PreEntry Q).s := by
  simp only [Set.mem_iUnion] at hq ⊢
  obtain ⟨e, he_mem, he_q⟩ := hq
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
  have hi'' : i < (normalize ps).length := by rw [normalize_length ps]; exact hi
  refine ⟨(normalize ps)[i]'hi'', List.getElem_mem hi'', ?_⟩
  rw [normalize_get_s ps i hi, hi_eq]; exact he_q

/-- `normalize` preserves pairwise-disjointness of `.s` (order unchanged →
    `Pairwise` on `.s` transfers directly). -/
lemma normalize_preserves_pairwise_s (ps : PreSlice Q)
    (h : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    (normalize ps).Pairwise (fun a b => Disjoint a.s b.s) := by
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < ps.length := hlen ▸ hi
  have hj' : j < ps.length := hlen ▸ hj
  rw [normalize_get_s ps i hi', normalize_get_s ps j hj']
  exact (List.pairwise_iff_getElem.mp h) i j hi' hj' hij

/-- Helper: the `< r`-filter and `= r`-filter on a list are disjoint (per
    element: `<` and `=` are mutually exclusive on `ℕ`), so their lengths sum to
    at most the list length. -/
private lemma filter_lt_add_filter_eq_le (l : List (PreEntry Q)) (r : ℕ) :
    (l.filter (fun e => e.r < r)).length + (l.filter (fun e => e.r = r)).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hlt : hd.r < r
    · have heq : ¬ hd.r = r := by omega
      have h1 : (hd :: tl).filter (fun e => e.r < r) = hd :: tl.filter (fun e => e.r < r) := by
        simp [List.filter_cons, decide_eq_true_iff, hlt]
      have h2 : (hd :: tl).filter (fun e => e.r = r) = tl.filter (fun e => e.r = r) := by
        simp [List.filter_cons, decide_eq_true_iff, heq]
      rw [h1, h2, List.length_cons, List.length_cons]
      omega
    · by_cases heq : hd.r = r
      · have h1 : (hd :: tl).filter (fun e => e.r < r) = tl.filter (fun e => e.r < r) := by
          simp [List.filter_cons, decide_eq_true_iff, hlt]
        have h2 : (hd :: tl).filter (fun e => e.r = r) = hd :: tl.filter (fun e => e.r = r) := by
          simp [List.filter_cons, decide_eq_true_iff, heq]
        rw [h1, h2, List.length_cons, List.length_cons]
        omega
      · have h1 : (hd :: tl).filter (fun e => e.r < r) = tl.filter (fun e => e.r < r) := by
          simp [List.filter_cons, decide_eq_true_iff, hlt]
        have h2 : (hd :: tl).filter (fun e => e.r = r) = tl.filter (fun e => e.r = r) := by
          simp [List.filter_cons, decide_eq_true_iff, heq]
        rw [h1, h2, List.length_cons]
        omega

/-- `normalize` reranks into `Fin ps.length`: the new rank of position `i` is
    `< ps.length`. The new rank counts `#{j : .r_j < .r_i} + #{j < i : .r_j = .r_i}`,
    a set not containing position `i` itself (since `.r_i < .r_i` is false and
    `i < i` is false), so its size is `< ps.length`. Concretely: split
    `ps.filter (= r)` into `(take i)` and `(drop i)` parts via `List.filter_append`;
    the `(drop i)` part contains position `i` (length `≥ 1`); together with the
    `(< r)`-vs-`(= r)` disjointness helper, `new_rank + 1 ≤ ps.length`. -/
lemma normalize_rank_lt_length (ps : PreSlice Q) (i : ℕ) (h : i < ps.length) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).r < ps.length := by
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  have hi' : i < (normalize ps).length := hlen.symm ▸ h
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'h).r
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  have h_filter_app : ps.filter (fun e' => e'.r = r) =
      (ps.take i).filter (fun e' => e'.r = r) ++ (ps.drop i).filter (fun e' => e'.r = r) := by
    rw [← List.filter_append, List.take_append_drop]
  have h_i_in_drop : ps[i]'h ∈ (ps.drop i).filter (fun e' => e'.r = r) := by
    have h_drop_len : (ps.drop i).length = ps.length - i := by exact List.length_drop
    have h_drop_pos : 0 < (ps.drop i).length := by rw [h_drop_len]; omega
    have h0 : (ps.drop i)[0]'h_drop_pos = ps[i]'h := by
      simp only [List.getElem_drop, add_zero]
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true_iff.mpr rfl⟩
    rw [← h0]
    exact List.getElem_mem h_drop_pos
  have h_drop_ne : (ps.drop i).filter (fun e' => e'.r = r) ≠ [] := List.ne_nil_of_mem h_i_in_drop
  have h_drop_len : 1 ≤ ((ps.drop i).filter (fun e' => e'.r = r)).length := by
    by_contra hgt; rw [not_le] at hgt
    have hzero : ((ps.drop i).filter (fun e' => e'.r = r)).length = 0 := by omega
    rw [← List.eq_nil_iff_length_eq_zero] at hzero
    exact h_drop_ne hzero
  have h_partition := filter_lt_add_filter_eq_le ps r
  rw [h_filter_app, List.length_append] at h_partition
  omega

/-- **Dense rank ≤ original rank (hmono building block):** `normalize` maps
    original rank `r` to dense rank `r'` with `r' ≤ r`, **when the pre-slice's
    ranks are injective**. The dense rank is `#{<r} + #{<i, =r}`. With injectivity,
    `#{<r} ≤ r` (at most `r` distinct values in `{0, ..., r-1}`), and `#{<i, =r} ≤ 1`
    (at most one entry with rank `= r` before position `i`). So `r' ≤ r + 1`... actually
    `r' = #{<r} + #{<i, =r} ≤ r + 1`. But with the tie-break, position `i` itself has
    rank `r`, so `#{<i, =r}` counts entries before `i` with rank `r`, which is 0 (by
    injectivity, no other entry has rank `r`). So `r' = #{<r} ≤ r`.
    This is the key fact for `normalize` monotonicity: dense ranks are
    lex-smaller than original ranks, making profiles lex-smaller. -/
lemma normalize_dense_rank_le (ps : PreSlice Q) (i : ℕ) (h : i < ps.length)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).r ≤ (ps[i]'h).r := by
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'h).r
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  have h_b_eq_zero : b = 0 := by
    by_contra hne
    -- b > 0 means ∃ entry in ps.take i with .r = r.
    -- But by injectivity, only ps[i] has rank r, and ps[i] ∉ ps.take i.
    -- Contradiction.
    have h_pos : 0 < b := by omega
    -- Get an element from the filter (b = length of filter > 0 → filter ≠ [])
    have h_filter_nonempty : (ps.take i).filter (fun e' => e'.r = r) ≠ [] := by
      by_contra h_nil
      have : ((ps.take i).filter (fun e' => e'.r = r)).length = 0 := by
        rw [h_nil]; simp
      omega
    cases h_filter : (ps.take i).filter (fun e' => e'.r = r) with
    | nil => exact absurd h_filter h_filter_nonempty
    | cons e' _ =>
    have he'_filter_mem : e' ∈ (ps.take i).filter (fun e' => e'.r = r) := by
      rw [h_filter]; exact .head _
    have he'_mem : e' ∈ ps.take i := (List.mem_filter.mp he'_filter_mem).1
    have he'_r : e'.r = r := by
      have h_decide := (List.mem_filter.mp he'_filter_mem).2
      exact decide_eq_true_iff.mp h_decide
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_mem
    have hj_lt_ps : j < ps.length := by
      have : j < (ps.take i).length := hj_lt
      rw [List.length_take] at this
      omega
    have h_j_r : (ps[j]'hj_lt_ps).r = r := by
      have h_take_eq : (ps.take i)[j]'hj_lt = ps[j]'hj_lt_ps := by
        simp [List.getElem_take]
      rw [← h_take_eq, hj_eq]; exact he'_r
    have h_j_lt_i : j < i := by
      have h_take_len : (ps.take i).length = min i ps.length := List.length_take
      have : j < min i ps.length := h_take_len ▸ hj_lt
      omega
    have h_j_ne_i : j ≠ i := by omega
    exact h_inj j i hj_lt_ps h h_j_ne_i (by rw [h_j_r])
  rw [h_b_eq_zero]
  have h_a_le : a ≤ r := by
    -- Pigeonhole: with injective ranks, at most r entries have rank < r.
    -- (ps.map (·.r)).Nodup from h_inj; filter is a sublist → nodup;
    -- toFinset ⊆ range r → card ≤ r; nodup → card = length.
    have hlen : (ps.map (·.r)).length = ps.length := by simp
    have h_rank_nodup : (ps.map (·.r)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j h_eq
      have h_i_lt : ↑i < ps.length := by rw [← hlen]; exact i.is_lt
      have h_j_lt : ↑j < ps.length := by rw [← hlen]; exact j.is_lt
      have h_ranks : (ps[↑i]'h_i_lt).r = (ps[↑j]'h_j_lt).r := by
        have h1 : (ps.map (·.r))[↑i]'(i.is_lt) = (ps[↑i]'h_i_lt).r := by simp
        have h2 : (ps.map (·.r))[↑j]'(j.is_lt) = (ps[↑j]'h_j_lt).r := by simp
        rw [← h1, ← h2]; exact h_eq
      by_contra h_ne
      have h_val_ne : (↑i : ℕ) ≠ ↑j := fun h => h_ne (Fin.eq_of_val_eq h)
      exact absurd h_ranks (h_inj ↑i ↑j h_i_lt h_j_lt h_val_ne)
    have h_filter_sublist : (ps.filter (fun e' => e'.r < r)).Sublist ps := List.filter_sublist
    have h_filter_rank_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
      h_rank_nodup.sublist (List.Sublist.map (·.r) h_filter_sublist)
    have h_card : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset.card =
        ((ps.filter (fun e' => e'.r < r)).map (·.r)).length :=
      List.toFinset_card_of_nodup h_filter_rank_nodup
    have h_sub : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset ⊆ Finset.range r := by
      intro r' hr'
      rw [List.mem_toFinset] at hr'
      obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hr'
      rw [Finset.mem_range, ← he_r]
      exact decide_eq_true_iff.mp (List.mem_filter.mp he_mem).2
    have h_cardle := Finset.card_le_card h_sub
    rw [h_card, Finset.card_range] at h_cardle
    rw [List.length_map] at h_cardle
    exact h_cardle
  omega

/-- Dense rank lower bound: if `ps[i].r ≥ k` and there are `≥ k` entries with
    `.r < k`, then the dense rank of `ps[i]` after `normalize` is `≥ k`.
    Key for tree-model `step3_4_combined`: fresh entries (`.r ≥ k`) get
    dense rank `≥ k` from `hfrozen`. -/
lemma normalize_dense_rank_ge_of_frozen (ps : PreSlice Q) (k : ℕ) (i : ℕ) (h : i < ps.length)
    (hk : k ≤ (ps[i]'h).r)
    (hfrozen : k ≤ (ps.filter (fun e => e.r < k)).length) :
    k ≤ ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).r := by
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'h).r
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  -- a ≥ (ps.filter (·.r < k)).length (since k ≤ r → .r < k → .r < r)
  have h_a_ge : (ps.filter (fun e' => e'.r < k)).length ≤ a := by
    unfold a
    have hsub : List.Sublist
        (ps.filter (fun e' => decide (e'.r < k)))
        (ps.filter (fun e' => decide (e'.r < r))) :=
      List.monotone_filter_right ps (fun e hp => by
        have : e.r < k := decide_eq_true_iff.mp hp
        exact decide_eq_true_iff.mpr (Nat.lt_of_lt_of_le this hk))
    exact hsub.length_le
  omega

/-- Helper: position `i` is in `(ps.drop i).filter(= r)` when `ps[i].r = r`
    (so the latter's length is `≥ 1`). -/
private lemma drop_filter_pos (ps : PreSlice Q) (r : ℕ) (i : ℕ)
    (h : i < ps.length) (hir : (ps[i]'h).r = r) :
    1 ≤ ((ps.drop i).filter (fun e' => e'.r = r)).length := by
  have h_drop_len : (ps.drop i).length = ps.length - i := by exact List.length_drop
  have h_drop_pos : 0 < (ps.drop i).length := by rw [h_drop_len]; omega
  have h0 : (ps.drop i)[0]'h_drop_pos = ps[i]'h := by
    simp only [List.getElem_drop, add_zero]
  have h_in_filter : ps[i]'h ∈ (ps.drop i).filter (fun e' => e'.r = r) := by
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true_iff.mpr hir⟩
    rw [← h0]; exact List.getElem_mem h_drop_pos
  have h_ne : (ps.drop i).filter (fun e' => e'.r = r) ≠ [] := List.ne_nil_of_mem h_in_filter
  by_contra hgt; rw [not_le] at hgt
  have hzero : ((ps.drop i).filter (fun e' => e'.r = r)).length = 0 := by omega
  rw [← List.eq_nil_iff_length_eq_zero] at hzero
  exact h_ne hzero

/-- Helper: for `rj < rk`, the `(< rj)`-filter and `(= rj)`-filter lengths sum to
    at most the `(< rk)`-filter length (every `< rj` and `= rj` element is `< rk`;
    trichotomy on each element's rank vs `rj`, `rk`). -/
private lemma filter_lt_add_filter_eq_le_of_lt (l : List (PreEntry Q)) (rj rk : ℕ) (h : rj < rk) :
    (l.filter (fun e => e.r < rj)).length + (l.filter (fun e => e.r = rj)).length ≤
      (l.filter (fun e => e.r < rk)).length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.r < rj
    · have h2 : (hd :: tl).filter (fun e => e.r < rj) = hd :: tl.filter (fun e => e.r < rj) := by
        simp [List.filter_cons, decide_eq_true_iff, h1]
      have h_in : hd.r < rk := by omega
      have h3 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
        simp [List.filter_cons, decide_eq_true_iff, h_in]
      have hne : ¬ hd.r = rj := by omega
      have h4 : (hd :: tl).filter (fun e => e.r = rj) = tl.filter (fun e => e.r = rj) := by
        simp [List.filter_cons, decide_eq_true_iff, hne]
      rw [h2, h3, h4, List.length_cons, List.length_cons]; omega
    · by_cases h2 : hd.r = rj
      · have h_in : hd.r < rk := by omega
        have h3 : (hd :: tl).filter (fun e => e.r < rj) = tl.filter (fun e => e.r < rj) := by
          simp [List.filter_cons, decide_eq_true_iff, h1]
        have h4 : (hd :: tl).filter (fun e => e.r = rj) = hd :: tl.filter (fun e => e.r = rj) := by
          simp [List.filter_cons, decide_eq_true_iff, h2]
        have h5 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
          simp [List.filter_cons, decide_eq_true_iff, h_in]
        rw [h3, h4, h5, List.length_cons, List.length_cons]; omega
      · have h3 : (hd :: tl).filter (fun e => e.r < rj) = tl.filter (fun e => e.r < rj) := by
          simp [List.filter_cons, decide_eq_true_iff, h1]
        have h4 : (hd :: tl).filter (fun e => e.r = rj) = tl.filter (fun e => e.r = rj) := by
          simp [List.filter_cons, decide_eq_true_iff, h2]
        by_cases h5 : hd.r < rk
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
            simp [List.filter_cons, decide_eq_true_iff, h5]
          rw [h3, h4, h6, List.length_cons]; omega
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = tl.filter (fun e => e.r < rk) := by
            simp [List.filter_cons, decide_eq_true_iff, h5]
          rw [h3, h4, h6]; omega

/-- **`normalize` respects the rank preorder (det:436):** if `ps[j].r < ps[k].r`
    then the new rank of `j` is strictly less than the new rank of `k`.

    Key: `new_rank(j) = #{< rj} + #{< j, = rj}`. The `= rj` filter splits at `j`
    into `(take j)` (counted in `new_rank(j)`) and `(drop j)` (containing
    position `j` itself, length `≥ 1`); so `#{< j, = rj} + 1 ≤ #{= rj}`, hence
    `new_rank(j) + 1 ≤ #{< rj} + #{= rj} ≤ #{< rk}` (helper, since `rj < rk`), and
    `#{< rk} ≤ new_rank(k)`. So `new_rank(j) < new_rank(k)`. -/
lemma normalize_order_respecting (ps : PreSlice Q) (j k : ℕ)
    (hj : j < ps.length) (hk : k < ps.length)
    (h : (ps[j]'hj).r < (ps[k]'hk).r) :
    ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r <
      ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r := by
  have hj' : j < (normalize ps).length := (normalize_length ps) ▸ hj
  have hk' : k < (normalize ps).length := (normalize_length ps) ▸ hk
  simp only [normalize, List.getElem_mapIdx]
  set rj := (ps[j]'hj).r
  set rk := (ps[k]'hk).r
  -- #{= rj} = #{< j, = rj} + (drop j).filter(= rj).length  ≥  #{< j, = rj} + 1
  have h_split : ps.filter (fun e' => e'.r = rj) =
      (ps.take j).filter (fun e' => e'.r = rj) ++ (ps.drop j).filter (fun e' => e'.r = rj) := by
    rw [← List.filter_append, List.take_append_drop]
  have h_drop_pos : 1 ≤ ((ps.drop j).filter (fun e' => e'.r = rj)).length :=
    drop_filter_pos ps rj j hj rfl
  -- From h_split: #{= rj} = #{< j, = rj} + (drop j).filter(= rj).length ≥ #{< j, = rj} + 1
  have h_eq_split_len : (ps.filter (fun e' => e'.r = rj)).length =
      ((ps.take j).filter (fun e' => e'.r = rj)).length +
      ((ps.drop j).filter (fun e' => e'.r = rj)).length := by
    rw [h_split, List.length_append]
  have h_eq_ge : ((ps.take j).filter (fun e' => e'.r = rj)).length + 1 ≤
      (ps.filter (fun e' => e'.r = rj)).length := by
    rw [h_eq_split_len]; omega
  -- new_rank(j) + 1 = #{< rj} + #{< j, = rj} + 1 ≤ #{< rj} + #{= rj} ≤ #{< rk}
  have h_part := filter_lt_add_filter_eq_le_of_lt ps rj rk h
  -- new_rank(k) = #{< rk} + #{< k, = rk} ≥ #{< rk}
  omega

/-- Helper: for `i < j` with `ps[i].r = r`, the `(= r)`-filter count of
    `ps.take i` is strictly less than that of `ps.take j` (position `i`
    contributes to the latter but not the former). Proved via the single step
    `take (i+1) = take i ++ [ps[i]]` (filter length `+1`) and `take (i+1) <+ take j`. -/
private lemma take_filter_eq_strict (ps : PreSlice Q) (r : ℕ) (i j : ℕ)
    (hij : i < j) (hj : j ≤ ps.length) (hir : (ps[i]'(by omega : i < ps.length)).r = r) :
    ((ps.take i).filter (fun e' => e'.r = r)).length <
      ((ps.take j).filter (fun e' => e'.r = r)).length := by
  have hi : i < ps.length := by omega
  have h_take_succ : ps.take (i + 1) = ps.take i ++ [ps[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h_filter_cons : [ps[i]'hi].filter (fun e' => e'.r = r) = [ps[i]'hi] := by
    simp [List.filter_cons, decide_eq_true_iff, hir]
  have h_len_succ : ((ps.take (i + 1)).filter (fun e' => e'.r = r)).length =
      ((ps.take i).filter (fun e' => e'.r = r)).length + 1 := by
    rw [h_take_succ, List.filter_append, h_filter_cons, List.length_append, List.length_singleton]
  have h_take_le : i + 1 ≤ j := by omega
  have h_eq_take : ps.take (i + 1) = (ps.take j).take (i + 1) := by
    rw [List.take_take, min_eq_left h_take_le]
  have h_sub : List.Sublist (ps.take (i + 1)) (ps.take j) := by
    rw [h_eq_take]; exact List.take_sublist (i + 1) (ps.take j)
  have h_len_le : ((ps.take (i + 1)).filter (fun e' => e'.r = r)).length ≤
      ((ps.take j).filter (fun e' => e'.r = r)).length :=
    (h_sub.filter _).length_le
  omega

/-- Helper: for `i < j`, `new_rank(i) ≠ new_rank(j)` (the `i < j` case of
    `normalize_rank_injective`). -/
private lemma normalize_rank_injective_lt (ps : PreSlice Q) (i j : ℕ)
    (hi : i < ps.length) (hj : j < ps.length) (hlt : i < j) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≠
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  intro h_eq
  by_cases h_lt : (ps[i]'hi).r < (ps[j]'hj).r
  · have := normalize_order_respecting ps i j hi hj h_lt; omega
  · by_cases h_gt : (ps[j]'hj).r < (ps[i]'hi).r
    · have := normalize_order_respecting ps j i hj hi h_gt; omega
    · have h_eq_r : (ps[i]'hi).r = (ps[j]'hj).r := by omega
      have h_strict := take_filter_eq_strict ps (ps[i]'hi).r i j hlt (by omega) rfl
      have hi' : i < (normalize ps).length := (normalize_length ps) ▸ hi
      have hj' : j < (normalize ps).length := (normalize_length ps) ▸ hj
      simp only [normalize, List.getElem_mapIdx] at h_eq
      set ri := (ps[i]'hi).r
      set rj := (ps[j]'hj).r
      have h_rj_eq : rj = ri := h_eq_r.symm
      have h_a_eq : (ps.filter (fun e' => e'.r < ri)).length =
          (ps.filter (fun e' => e'.r < rj)).length := by rw [h_rj_eq]
      have h_bj_eq : ((ps.take j).filter (fun e' => e'.r = rj)).length =
          ((ps.take j).filter (fun e' => e'.r = ri)).length := by rw [h_rj_eq]
      omega

/-- **`normalize` reranks injectively (det:435):** distinct positions get
    distinct new ranks. Case-split on `i < j` vs `j < i`, applying the `_lt`
    helper (the `j < i` case swaps roles and uses `h_eq.symm`). -/
lemma normalize_rank_injective (ps : PreSlice Q) (i j : ℕ)
    (hi : i < ps.length) (hj : j < ps.length) (hij : i ≠ j) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≠
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  by_cases h : i < j
  · exact normalize_rank_injective_lt ps i j hi hj h
  · have hlt : j < i := by omega
    have := normalize_rank_injective_lt ps j i hj hi hlt
    intro h_eq; exact this h_eq.symm

/-- **Order isomorphism (hmono building block):** with injective ranks,
    `(ps[j]).r < (ps[k]).r ↔ ((normalize ps)[j]).r < ((normalize ps)[k]).r`.
    Forward: `normalize_order_respecting`. Backward: contrapositive of forward
    (swapped j,k) + injectivity (to rule out equality).
    This gives a full order isomorphism, preserving the rank tree parent structure. -/
lemma normalize_rank_lt_iff (ps : PreSlice Q) (j k : ℕ)
    (hj : j < ps.length) (hk : k < ps.length)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    (ps[j]'hj).r < (ps[k]'hk).r ↔
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r <
        ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r := by
  refine ⟨fun h => normalize_order_respecting ps j k hj hk h, fun h => ?_⟩
  by_cases h_jk : j = k
  · subst h_jk; omega
  have h_r_ne : (ps[j]'hj).r ≠ (ps[k]'hk).r := h_inj j k hj hk h_jk
  have h_fwd_swap : (ps[k]'hk).r < (ps[j]'hj).r →
      ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r <
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r :=
    normalize_order_respecting ps k j hk hj
  have h_ge_imp : (ps[k]'hk).r ≤ (ps[j]'hj).r →
      ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r ≤
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
    intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Nat.le_of_lt (h_fwd_swap hlt)
    · exact absurd heq h_r_ne.symm
  by_contra h_not
  have h_ge : (ps[k]'hk).r ≤ (ps[j]'hj).r := by omega
  have h_norm_ge := h_ge_imp h_ge
  omega

/-- **Order isomorphism (≤ version):** with injective ranks,
    `(ps[j]).r ≤ (ps[k]).r ↔ ((normalize ps)[j]).r ≤ ((normalize ps)[k]).r`.
    Contrapositive of `normalize_rank_lt_iff` (with j,k swapped). -/
lemma normalize_rank_le_iff (ps : PreSlice Q) (j k : ℕ)
    (hj : j < ps.length) (hk : k < ps.length)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    (ps[j]'hj).r ≤ (ps[k]'hk).r ↔
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r ≤
        ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r := by
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · by_contra hnot
    have hnorm_lt : ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r <
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by omega
    have hps_lt : (ps[k]'hk).r < (ps[j]'hj).r :=
      (normalize_rank_lt_iff ps k j hk hj h_inj).mpr hnorm_lt
    omega
  · by_contra hnot
    have hps_lt : (ps[k]'hk).r < (ps[j]'hj).r := by omega
    have hnorm_lt : ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r <
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r :=
      (normalize_rank_lt_iff ps k j hk hj h_inj).mp hps_lt
    omega

/-- **`normalize_broken` preserves `.s` with an index:** For any entry `e ∈ ps`, there is
    an index `i` into `normalize_broken ps` whose `.s` equals `e.s`. (Used for
    position-tracking: `ρ_{j+1} ∈ e.s` → `ρ_{j+1}` lies at some index of
    `normalize_broken (prune ...).slice`.) -/
lemma normalize_broken_preserves_s_with_index (ps : PreSlice Q) (e : PreEntry Q)
    (he : e ∈ ps) :
    ∃ i, ∃ h : i < (normalize_broken ps).length, ((normalize_broken ps)[i]'h).s = e.s := by
  -- Step 1: e.s ∈ (normalize_broken ps).map (·.s)  (membership, no proof-relevant index)
  have hperm := List.mergeSort_perm ps (fun a b => a.r ≤ b.r)
  have h_in_ps : e.s ∈ ps.map (·.s) := List.mem_map.mpr ⟨e, he, rfl⟩
  have h_in_sorted : e.s ∈ (ps.mergeSort (fun a b => a.r ≤ b.r)).map (·.s) :=
    (hperm.map (fun (x : PreEntry Q) => x.s)).mem_iff.mpr h_in_ps
  have h_eq_map : (normalize_broken ps).map (·.s) = (ps.mergeSort (fun a b => a.r ≤ b.r)).map (·.s) := by
    simp only [normalize_broken]
    have hfn : (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, i⟩ : PreEntry Q)) =
        (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, 0 + i⟩ : PreEntry Q)) := by
      funext i e; congr 1; omega
    rw [hfn, mapIdx_map_s_eq 0 _]
  have hmem : e.s ∈ (normalize_broken ps).map (·.s) := h_eq_map ▸ h_in_sorted
  -- Step 2: membership → ∃ index (proofs consistent via mem_iff_getElem on normalize_broken ps)
  obtain ⟨e', he'_mem, he'_s⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he'_mem
  exact ⟨i, hi, by rw [hi_eq, he'_s]⟩

/-- Relation comparing PreEntry by rank. -/
private def rEntryLE (a b : PreEntry Q) : Prop := a.r ≤ b.r

instance rEntryLE.decidableRel : DecidableRel (@rEntryLE Q) := fun a b => Nat.decLe a.r b.r

instance rEntryLE.total : Std.Total (@rEntryLE Q) := ⟨fun a b => Nat.le_total a.r b.r⟩

instance rEntryLE.isTrans : IsTrans (PreEntry Q) (@rEntryLE Q) :=
  ⟨fun _ _ _ h1 h2 => Nat.le_trans h1 h2⟩

/-- **`normalize_broken` sorts by rank:** The sorted prefix of `normalize_broken ps`
    (before `mapIdx` renumbers) is `Pairwise (·.r ≤ ·.r)` — i.e. sorted by
    rank ascending. This follows from `List.pairwise_mergeSort'`.

    After `mapIdx`, the entries have renumbered ranks (= positions), but the
    `.s` and relative order are preserved. So the sorted-by-original-rank
    property transfers to: entries with smaller original rank come first. -/
lemma normalize_broken_sorts_by_rank (ps : PreSlice Q) :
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

    This is the key bridge from sorting to position: after `normalize_broken` (which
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

/-- **Position ≤ rank in a rank-sorted, rank-distinct slice:** If `l` is sorted
    by rank (`Pairwise (·.r ≤ ·.r)`) and all ranks are distinct
    (`(l.map (·.r)).Nodup`), then the index of any entry is `≤` its rank.
    (Positions `0 … i-1` have distinct ranks all `< l[i].r`, so they inject into
    `Finset.range (l[i].r)`, giving `i ≤ l[i].r`.)

    This is the counting bridge from sorting+distinctness to a position bound,
    used for cross-component monotonicity (right-child case). -/
/- OBSOLETE (flat-model hmono engine, pre-refactor): see PLAN.md. Do not extend. -/
lemma sorted_nodup_pos_le_rank (l : List (PreEntry Q))
    (hsorted : l.Pairwise (fun a b => a.r ≤ b.r))
    (hnodup : (l.map (·.r)).Nodup)
    (i : ℕ) (hi : i < l.length) :
    i ≤ (l[i]'hi).r := by
  have hlen_map : (l.map (·.r)).length = l.length := by simp
  -- Strict rank increase with index (sorted + distinct ranks).
  have hstrict : ∀ j k : ℕ, (hj : j < l.length) → (hk : k < l.length) →
      j < k → (l[j]'hj).r < (l[k]'hk).r := by
    intro j k hj hk hjk
    have hle : (l[j]'hj).r ≤ (l[k]'hk).r :=
      (List.pairwise_iff_getElem.mp hsorted) j k hj hk hjk
    have hne : (l[j]'hj).r ≠ (l[k]'hk).r := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hjlen : j < (l.map (·.r)).length := by rw [hlen_map]; exact hj
      have hklen : k < (l.map (·.r)).length := by rw [hlen_map]; exact hk
      have heqm : (l.map (·.r))[j]'hjlen = (l.map (·.r))[k]'hklen := by
        rw [List.getElem_map, List.getElem_map]; exact heq
      have hfin : (⟨j, hjlen⟩ : Fin (l.map (·.r)).length) = ⟨k, hklen⟩ := hinj heqm
      have hjk_eq : j = k := Fin.val_inj.mpr hfin
      omega
    omega
  -- The first i entries form a Nodup rank list of length i, all < l[i].r.
  have htake_len : (l.take i).length = i := by rw [List.length_take]; omega
  have hnodup_take : ((l.take i).map (·.r)).Nodup :=
    hnodup.sublist (List.Sublist.map (·.r) (List.take_sublist i l))
  have hcard : (((l.take i).map (·.r)).toFinset).card = ((l.take i).map (·.r)).length :=
    List.toFinset_card_of_nodup hnodup_take
  have hsub : ((l.take i).map (·.r)).toFinset ⊆ Finset.range ((l[i]'hi).r) := by
    intro r hr
    rw [List.mem_toFinset] at hr
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hr
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he_mem
    have hj_i : j < i := by rw [htake_len] at hj; exact hj
    have hj_l : j < l.length := by omega
    rw [Finset.mem_range]
    have hentry : e = l[j]'hj_l := by rw [← hj_eq]; exact List.getElem_take
    have her : r = (l[j]'hj_l).r := by rw [← he_r, hentry]
    rw [her]
    exact hstrict j i hj_l hi hj_i
  have hcardle := Finset.card_le_card hsub
  rw [hcard, Finset.card_range, List.length_map, htake_len] at hcardle
  exact hcardle

/-- **`pruneWalk` produces distinct ranks:** If all the "live" ranks (already
    emitted `sliceRev` ranks, the held entry's rank, the accumulated trailing
    empty ranks, and the remaining input ranks) are pairwise distinct, then the
    final `sliceRev` ranks are distinct.

    The invariant is preserved because the consolidated rank `min(held.r ::
    trailing)` is always drawn from the consumed region `{held.r} ∪ trailing`,
    which is disjoint from the surviving ranks, the new held rank, and the
    remaining input ranks. -/
lemma pruneWalk_ranks_nodup (ps : PreSlice Q)
    (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++ (trailing ++
          ps.map (·.r)))).Nodup) :
    ((pruneWalk ps held trailing acc).sliceRev.map (·.r)).Nodup := by
  -- Auxiliary: `minD` of a non-empty list is one of its elements.
  have hminD_mem : ∀ (x : ℕ) (xs : List ℕ), (x :: xs).minD x ∈ x :: xs := by
    intro x xs
    by_cases hm : (x :: xs).minD x = x
    · rw [hm]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.minD_cons_neq_mem xs rfl hm)
  induction ps generalizing held trailing acc with
  | nil =>
    cases held with
    | none =>
      -- pruneWalk [] none trailing acc = acc.
      simp only [Option.toList_none, List.map_nil, List.nil_append, List.append_nil,
                 List.append_assoc] at h
      -- h : (acc.sliceRev.map (·.r) ++ trailing).Nodup
      exact h.of_append_left
    | some e =>
      -- pruneWalk [] (some e) trailing acc emits ⟨e.s, minD⟩.
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.nil_append,
                 List.append_nil, List.singleton_append, List.append_assoc] at h
      -- h : (acc.sliceRev.map (·.r) ++ e.r :: trailing).Nodup
      have hA : (acc.sliceRev.map (·.r)).Nodup := h.of_append_left
      have hdisj := List.disjoint_of_nodup_append h
      have hmem := hminD_mem e.r trailing
      -- Goal is defeq to ((e.r :: trailing).minD e.r :: acc.sliceRev.map (·.r)).Nodup.
      exact List.nodup_cons.mpr ⟨fun hin => hdisj hin hmem, hA⟩
  | cons e rest ih =>
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [pruneWalk, ↓if_pos hne]
        apply ih
        simp only [Option.toList_none, List.map_nil, List.nil_append, List.map_cons,
                   List.append_assoc] at h
        -- h : (acc.sliceRev.map (·.r) ++ trailing ++ e.r :: rest.map).Nodup
        show (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup
        exact h.sublist (List.Sublist.append_left
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)) _)
      | some hd =>
        simp only [pruneWalk, ↓if_pos hne]
        apply ih
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.nil_append,
                   List.append_nil, List.singleton_append, List.map_cons,
                   List.append_assoc] at h
        -- h : (acc.sliceRev.map (·.r) ++ hd.r :: trailing ++ e.r :: rest.map).Nodup
        show ((⟨hd.s, (hd.r :: trailing).minD hd.r⟩ :: acc.sliceRev).map (·.r) ++
              e.r :: rest.map (·.r)).Nodup
        rw [List.map_cons, List.cons_append]
        -- goal : ((hd.r :: trailing).minD hd.r ::
        --         (acc.sliceRev.map (·.r) ++ e.r :: rest.map)).Nodup
        rw [List.nodup_append] at h
        obtain ⟨hA, hBC, hdisj⟩ := h
        rw [List.nodup_cons] at hBC
        obtain ⟨hhd_notin, hBC'⟩ := hBC
        rw [List.nodup_append] at hBC'
        obtain ⟨hT, hX, hdisjTX⟩ := hBC'
        have hmem := hminD_mem hd.r trailing
        -- The tail (acc.sliceRev.map ++ e.r :: rest.map) is nodup (sublist of h's tail).
        have htail : (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup := by
          rw [List.nodup_append]
          refine ⟨hA, hX, fun a ha b hb =>
            hdisj a ha b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))⟩
        refine List.nodup_cons.mpr ⟨?_, htail⟩
        intro hin
        rcases List.mem_append.mp hin with hinA | hinX
        · -- m ∈ acc.sliceRev.map, but m ∈ hd.r :: trailing ⊆ hd.r :: (trailing ++ ...)
          have hm_in : (hd.r :: trailing).minD hd.r ∈
              hd.r :: (trailing ++ e.r :: rest.map (·.r)) := by
            rcases List.mem_cons.mp hmem with heq | hmT
            · rw [heq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmT)
          exact (hdisj _ hinA _ hm_in) rfl
        · -- m ∈ e.r :: rest.map; but m ∈ hd.r :: trailing, disjoint from rest
          rcases List.mem_cons.mp hmem with heq | hmT
          · rw [heq] at hinX; exact hhd_notin (List.mem_append_right _ hinX)
          · exact (hdisjTX _ hmT _ hinX) rfl
    · -- Empty entry: accumulate into trailing.
      simp only [pruneWalk, ↓if_neg hne]
      apply ih
      simp only [List.map_cons, List.append_assoc] at h
      -- h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --      (trailing ++ e.r :: rest.map))).Nodup  (right-nested)
      -- goal : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --         ((e.r :: trailing) ++ rest.map))).Nodup  — a permutation.
      refine (List.Perm.nodup_iff ?_).mpr h
      repeat' apply List.Perm.append_left
      exact List.perm_middle.symm

/-- **`prune` produces distinct ranks:** If the input pre-slice has distinct
    ranks, then the pruned slice has distinct ranks. This is the key invariant
    making the surviving slice a valid ranked slice, and it feeds
    `sorted_nodup_pos_le_rank` for cross-component monotonicity. -/
lemma prune_ranks_nodup (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (ps.map (·.r)).Nodup) :
    ((prune ps).slice.map (·.r)).Nodup := by
  show (((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse).map (·.r)).Nodup
  rw [List.map_reverse, List.nodup_reverse]
  apply pruneWalk_ranks_nodup
  simpa using h

/-- **Sorted prune ranks are distinct:** The rank-sorting performed by
    `normalize_broken` is a permutation, so distinctness of the prune slice's ranks
    transfers to the sorted slice. Together with `normalize_broken_sorts_by_rank`
    (sortedness) and `step_ranks_nodup` (distinct step ranks), this gives the
    two hypotheses of `sorted_nodup_pos_le_rank` for the pipeline output. -/
lemma sorted_prune_ranks_nodup (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (ps.map (·.r)).Nodup) :
    (((prune ps).slice.mergeSort (fun a b => a.r ≤ b.r)).map (·.r)).Nodup := by
  have hperm := List.mergeSort_perm (prune ps).slice (fun a b => a.r ≤ b.r)
  exact (List.Perm.nodup_iff (List.Perm.map (·.r) hperm)).mpr (prune_ranks_nodup ps h)

/-- **Held entry absorbs trailing ranks:** If a non-empty entry `h` is held with
    trailing list `tr`, and `r₀ ∈ tr`, then the surviving entry for `h` has
    consolidated rank `≤ r₀` (the trailing only grows, so `r₀` stays in the
    trailing until `h` is emitted, and `min(h.r :: trailing) ≤ r₀`).

    Key for Case 2 (left child with empty right child): the right child's rank
    `m` enters the left child's trailing, so the left child's consolidated rank
    is `≤ m`. -/
lemma pruneWalk_held_survives_rank_le_trailing (ps : PreSlice Q)
    (h : PreEntry Q) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : h.s.Nonempty) (r₀ : ℕ) (hr₀ : r₀ ∈ trailing) :
    ∃ e' ∈ (pruneWalk ps (some h) trailing acc).sliceRev,
      e'.s = h.s ∧ e'.r ≤ r₀ := by
  -- Membership preservation: entries already in acc.sliceRev stay in the result.
  have h_preserve : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (x : PreEntry Q),
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev := by
    intro l held tr ac x hx
    induction l generalizing held tr ac with
    | nil =>
      cases held with
      | none => simp only [pruneWalk]; exact hx
      | some e => simp only [pruneWalk]; exact List.mem_cons_of_mem _ hx
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
        | some e =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨e.s, (e.r :: tr).minD e.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            (by simp only [List.mem_cons]; exact Or.inr hx)
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
  -- The consolidated rank `min(h.r :: trailing)` is `≤ r₀` whenever `r₀ ∈ trailing`.
  have hminD_le : ∀ (tr : List ℕ), r₀ ∈ tr → (h.r :: tr).minD h.r ≤ r₀ := by
    intro tr hr
    show List.foldl (fun a b => if a ≤ b then a else b) h.r tr ≤ r₀
    exact List.foldl_min_le_of_mem _ _ _ hr
  induction ps generalizing trailing acc with
  | nil =>
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: trailing).minD h.r⟩, List.mem_cons_self, rfl, hminD_le _ hr₀⟩
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · -- hd non-empty: emit h with consolidated rank, hold hd.
      simp only [↓if_pos hhd]
      refine ⟨⟨h.s, (h.r :: trailing).minD h.r⟩,
        h_preserve tl (some hd) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
          ⟨h.s, (h.r :: trailing).minD h.r⟩ List.mem_cons_self,
        rfl, hminD_le _ hr₀⟩
    · -- hd empty: trailing grows, recurse.
      simp only [↓if_neg hhd]
      exact ih (hd.r :: trailing)
        { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }
        (List.mem_cons_of_mem _ hr₀)

/-- **Surviving rank absorbs an immediately-following empty entry's rank:**
    If `e` (non-empty) is immediately followed by `e₀` (empty) in the pre-slice,
    then `e`'s surviving entry has consolidated rank `≤ e₀.r` (because `e₀.r`
    enters `e`'s trailing when `e₀` is processed while `e` is held).

    Key for Case 2 (left child with empty right child): the left child `e` is
    immediately followed by the empty right child `e₀` (rank `p`), so the left
    child's consolidated rank is `≤ p`. -/
lemma pruneWalk_survives_rank_le_of_next_empty (l₁ l₂ : PreSlice Q)
    (e e₀ : PreEntry Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : e.s.Nonempty) (hempty : ¬ e₀.s.Nonempty) :
    ∃ e' ∈ (pruneWalk (l₁ ++ e :: e₀ :: l₂) held tr acc).sliceRev,
      e'.s = e.s ∧ e'.r ≤ e₀.r := by
  induction l₁ generalizing held tr acc with
  | nil =>
    simp only [List.nil_append, pruneWalk, ↓if_pos hne]
    cases held with
    | none =>
      simp only [pruneWalk, ↓if_neg hempty]
      refine pruneWalk_held_survives_rank_le_trailing _ _ _ _ hne e₀.r
        (List.mem_cons_self)
    | some h =>
      simp only [pruneWalk, ↓if_neg hempty]
      refine pruneWalk_held_survives_rank_le_trailing _ _ _ _ hne e₀.r
        (List.mem_cons_self)
  | cons hd l₁' ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · simp only [↓if_pos hhd]
      cases held with
      | none =>
        exact ih (some hd) [] { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat }
      | some h =>
        exact ih (some hd) []
          { acc with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
    · simp only [↓if_neg hhd]
      exact ih held (hd.r :: tr)
        { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }

/-- **`prune` version of `pruneWalk_survives_rank_le_of_next_empty`** (reverses
    the walk's `sliceRev`). -/
lemma nonempty_entry_survives_prune_rank_le_of_next_empty (l₁ l₂ : PreSlice Q)
    (e e₀ : PreEntry Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : e.s.Nonempty) (hempty : ¬ e₀.s.Nonempty) :
    ∃ e' ∈ (prune (l₁ ++ e :: e₀ :: l₂)).slice, e'.s = e.s ∧ e'.r ≤ e₀.r := by
  have := pruneWalk_survives_rank_le_of_next_empty l₁ l₂ e e₀ none [] ⟨[], [], []⟩ hne hempty
  obtain ⟨e', he', he'_s, he'_le⟩ := this
  refine ⟨e', ?_, he'_s, he'_le⟩
  simp only [prune]
  rw [List.mem_reverse]
  exact he'

/-- **Right-child rank is inherited:** For a normalized component (`rank = id`),
    the right child of position `p` has rank `p` in the step output.
    This is the key fact for cross-component monotonicity: right children
    sort at position ≤ p after normalize_broken (since ranks 0..p-1 come from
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
    After normalize_broken (sort by rank), all right children sort before all left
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

/-- **Step ranks are distinct:** For a normalized component (`rank = id`) with
    `arity ≤ poolSize`, the step output's ranks are pairwise distinct. The
    ranks are the interleaved sequence `poolSize+0, 0, poolSize+1, 1, …`, and
    the left-child ranks `poolSize + n` are all `≥ poolSize ≥ arity > n` (the
    right-child ranks), so no collision occurs. This feeds `prune_ranks_nodup`
    for cross-component monotonicity. -/
lemma step_ranks_nodup {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (hpool : c.arity ≤ poolSize) :
    ((step nba c x).map (·.r)).Nodup := by
  rw [step, List.map_flatMap, List.nodup_flatMap]
  constructor
  · -- Each position's rank-pair `[poolSize + n, rank n]` is nodup.
    intro n hn
    have hn_lt : n < c.arity := List.mem_range.mp hn
    have hrank : (c.rank ⟨n, hn_lt⟩ : ℕ) = n := hnorm ⟨n, hn_lt⟩
    rw [dif_pos hn_lt]
    -- Reduce map+projections and eliminate the `let` via defeq `show`.
    show List.Nodup [poolSize + n, (c.rank ⟨n, hn_lt⟩ : ℕ)]
    -- `poolSize + n ≥ poolSize ≥ arity > n = rank n`, so the pair is nodup.
    have hne : poolSize + n ≠ (c.rank ⟨n, hn_lt⟩ : ℕ) := by
      have h := hnorm ⟨n, hn_lt⟩
      omega
    exact List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton _⟩
  · -- Distinct positions give disjoint rank-pairs.
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range hi, List.getElem_range hj]
    have hi_lt : i < c.arity := by rw [List.length_range] at hi; exact hi
    have hj_lt : j < c.arity := by rw [List.length_range] at hj; exact hj
    have hri : (c.rank ⟨i, hi_lt⟩ : ℕ) = i := hnorm ⟨i, hi_lt⟩
    have hrj : (c.rank ⟨j, hj_lt⟩ : ℕ) = j := hnorm ⟨j, hj_lt⟩
    simp only [Function.onFun, dif_pos hi_lt, dif_pos hj_lt]
    -- Reduce map+projections and eliminate the `let` via defeq `show`.
    show List.Disjoint [poolSize + i, (c.rank ⟨i, hi_lt⟩ : ℕ)]
           [poolSize + j, (c.rank ⟨j, hj_lt⟩ : ℕ)]
    rw [hri, hrj]
    -- goal: `List.Disjoint [poolSize + i, i] [poolSize + j, j]`
    intro v hv1 hv2
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv1 hv2
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega

/-- Auxiliary: the sum of the `< p` indicator over `List.range a` is `min a p`. -/
lemma sum_range_indicator (a p : ℕ) :
    ((List.range a).map (fun n => if n < p then 1 else 0)).sum = min a p := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih]
    by_cases ha : a < p
    · rw [if_pos ha]; omega
    · rw [if_neg ha]; omega

/-- **Step rank bound:** For a normalized component (`rank = id`), the step
    output has at most `p` entries with rank `< p` (for `p ≤ arity`).
    This is because entries with rank `< p` are right children of positions
    `0, ..., p-1` (each contributes exactly one entry with rank `= position`),
    and left children have rank `≥ poolSize ≥ arity ≥ p`.
    Key for cross-component monotonicity (right-child position ≤ p). -/
/- OBSOLETE (flat-model hmono engine, pre-refactor): see PLAN.md. Do not extend. -/
lemma step_rank_below_count {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (hpool : c.arity ≤ poolSize)
    (p : ℕ) (hp : p ≤ c.arity) :
    ((step nba c x).filter (fun e => e.r < p)).length ≤ p := by
  have key : ((step nba c x).filter (fun e => e.r < p)).length
      = ((List.range c.arity).map (fun n => if n < p then 1 else 0)).sum := by
    simp only [step, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro n hn
    have hn_val : n < c.arity := List.mem_range.mp hn
    have hrank : (c.rank ⟨n, hn_val⟩ : ℕ) = n := hnorm ⟨n, hn_val⟩
    rw [dif_pos hn_val]
    by_cases hnp : n < p
    · rw [if_pos hnp]
      have h1 : ¬(poolSize + n < p) := by omega
      simp [h1, hrank, hnp]
    · rw [if_neg hnp]
      have h1 : ¬(poolSize + n < p) := by omega
      simp [h1, hrank, hnp]
  rw [key, sum_range_indicator]
  exact min_le_right _ _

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

/-- `normalize_broken` preserves the union of `.s` fields (with non-empty entries).

    If `q ∈ ⋃ e ∈ ps, e.s` and all entries are non-empty, then
    `q ∈ ⋃ e ∈ normalize_broken ps, e.s`.

    This follows because `mergeSort` permutes and `mapIdx` preserves `.s`. -/
lemma normalize_broken_preserves_union {poolSize : ℕ} (ps : PreSlice Q)
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ normalize_broken ps, (e : PreEntry Q).s := by
  rw [normalize_broken]
  simp only [Set.mem_iUnion] at hq ⊢
  obtain ⟨e, he_mem, he_q⟩ := hq
  have hperm := List.mergeSort_perm ps (fun a b => a.r ≤ b.r)
  have he_sorted : e ∈ ps.mergeSort (fun a b => a.r ≤ b.r) := hperm.mem_iff.mpr he_mem
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_sorted
  refine ⟨⟨(ps.mergeSort (fun a b => a.r ≤ b.r))[i]'hi |>.s, i⟩, ?_, ?_⟩
  · simp only [List.mem_mapIdx]; exact ⟨i, hi, rfl⟩
  · simp only [hi_eq]; exact he_q

/-! ## Pre-slice → Component (closing the loop) + pipeline invariants -/

/-! ### Pipeline invariants: non-emptiness (needed by `preSliceToComponent_broken`) -/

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

/-- **B1 helper (strengthened): Non-empty entry survives prune with same set
    AND rank `≤` the original rank.**

    Rank consolidation (`min` over trailing empties) can only *decrease* a rank
    (det:413–414), so the surviving entry `e'` satisfies `e'.r ≤ e.r`. This is
    the key bound for cross-component monotonicity (right-child case). -/
lemma nonempty_entry_survives_prune_rank_le (ps : PreSlice Q) (e : PreEntry Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (he : e ∈ ps) (hne : e.s.Nonempty) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r ≤ e.r := by
  -- Helper: pruneWalk preserves elements already in acc.sliceRev (rank unchanged).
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
  -- Helper: held non-empty entries are emitted with rank ≤ held.r.
  have h_held : ∀ (l : PreSlice Q) (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q),
      h.s.Nonempty → ∃ e' ∈ (pruneWalk l (some h) tr ac).sliceRev,
        e'.s = h.s ∧ e'.r ≤ h.r := by
    intro l h tr ac hne
    induction l generalizing h tr ac with
    | nil =>
      simp only [pruneWalk]
      exact ⟨⟨h.s, (h.r :: tr).minD h.r⟩, List.mem_cons_self, rfl,
             List.minD_cons_le h.r h.r tr⟩
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        exact ⟨⟨h.s, (h.r :: tr).minD h.r⟩,
          h_preserve tl (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            ⟨h.s, (h.r :: tr).minD h.r⟩ List.mem_cons_self,
          rfl, List.minD_cons_le h.r h.r tr⟩
      · simp only [↓if_neg hhd]
        exact ih h (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hne
  -- Main: any non-empty entry in ps is emitted with rank ≤ its original rank.
  have h_main : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (t : PreEntry Q),
      t ∈ ps → t.s.Nonempty → ∃ e' ∈ (pruneWalk ps held tr ac).sliceRev,
        e'.s = t.s ∧ e'.r ≤ t.r := by
    intro ps
    induction ps with
    | nil =>
      intro held tr ac t ht hne
      simp at ht
    | cons hd tl ih =>
      intro held tr ac t ht hne
      simp only [List.mem_cons] at ht
      rcases ht with (rfl | htl)
      · simp only [pruneWalk]
        by_cases hhd : t.s.Nonempty
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            exact h_held tl t [] { ac with imgAlphaHat := t.r :: ac.imgAlphaHat } hne
          | some h =>
            exact h_held tl t []
              { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                         imgAlphaHat := t.r :: ac.imgAlphaHat } hhd
        · contradiction
      · simp only [pruneWalk]
        by_cases hhd : hd.s.Nonempty
        · simp only [↓if_pos hhd]
          cases held with
          | none =>
            exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
              t htl hne
          | some h =>
            exact ih (some hd) []
              { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                         imgAlphaHat := hd.r :: ac.imgAlphaHat } t htl hne
        · simp only [↓if_neg hhd]
          exact ih held (hd.r :: tr)
            { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat } t htl hne
  -- Apply to our case
  have : ∃ e' ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev, e'.s = e.s ∧ e'.r ≤ e.r :=
    h_main ps none [] ⟨[], [], []⟩ e he hne
  obtain ⟨e', he', he'_eq, he'_le⟩ := this
  refine ⟨e', ?_, he'_eq, he'_le⟩
  simp only [prune]
  rw [List.mem_reverse]
  exact he'

/-- **Right-child position bound (Case A of cross-component monotonicity):**
    For a normalized component, a non-empty right child of position `p` lands
    at index `≤ p` in the rank-sorted prune slice (i.e. at position `≤ p` after
    `normalize_broken`).

    Chain: the step right child `⟨rightChild p, p⟩` (rank `p` via `hnorm`) is
    non-empty → survives `prune` with consolidated rank `≤ p` (L3) → its
    surviving entry lies in the sorted slice (perm) at some index `idx` →
    `idx ≤ e_surv.r ≤ p` (L2, using sortedness + distinct ranks from the
    step→prune→sorted chain). -/
/- OBSOLETE (flat-model hmono engine, pre-refactor): see PLAN.md. Do not extend. -/
lemma rightChild_sorted_index_le {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (hpool : c.arity ≤ poolSize)
    (p : Fin c.arity)
    (h_nonempty : (rightChild nba c p x).Nonempty) :
    ∃ (idx : ℕ) (hidx : idx <
        ((prune (step nba c x)).slice.mergeSort (fun a b => a.r ≤ b.r)).length),
      (((prune (step nba c x)).slice.mergeSort (fun a b => a.r ≤ b.r))[idx]'hidx).s =
        rightChild nba c p x ∧
      idx ≤ (p : ℕ) := by
  set sorted := (prune (step nba c x)).slice.mergeSort (fun a b => a.r ≤ b.r) with hsorted_def
  -- Step right-child entry: ⟨rightChild p, c.rank p⟩ ∈ step, with rank = p.
  have h_step_mem : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ ∈ step nba c x :=
    (rightChild_rank_eq_pos nba c x hnorm p).1
  have h_rank_p : (c.rank p : ℕ) = (p : ℕ) := hnorm p
  -- It survives prune with set = rightChild and consolidated rank ≤ p.
  obtain ⟨e_surv, h_surv_mem, h_surv_s, h_surv_le⟩ :=
    nonempty_entry_survives_prune_rank_le (step nba c x)
      ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ h_step_mem h_nonempty
  rw [h_rank_p] at h_surv_le
  -- e_surv ∈ sorted (mergeSort permutes prune.slice).
  have hperm := List.mergeSort_perm (prune (step nba c x)).slice (fun a b => a.r ≤ b.r)
  have h_surv_sorted : e_surv ∈ sorted := hperm.mem_iff.mpr h_surv_mem
  -- Find its index in sorted.
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp h_surv_sorted
  refine ⟨idx, hidx, ?_, ?_⟩
  · rw [hidx_eq]; exact h_surv_s
  · -- idx ≤ e_surv.r ≤ p, by L2 (sorted + nodup ranks).
    have h_sorted : sorted.Pairwise (fun a b => a.r ≤ b.r) :=
      normalize_broken_sorts_by_rank (prune (step nba c x)).slice
    have h_nodup : (sorted.map (·.r)).Nodup :=
      sorted_prune_ranks_nodup (step nba c x) (step_ranks_nodup nba c x hnorm hpool)
    have h_idx_le_rank : idx ≤ (sorted[idx]'hidx).r :=
      sorted_nodup_pos_le_rank sorted h_sorted h_nodup idx hidx
    rw [hidx_eq] at h_idx_le_rank
    exact Nat.le_trans h_idx_le_rank h_surv_le

/-- **Left-child position bound (Case 2 of cross-component monotonicity):**
    For a normalized component, if `rightChild p` is **empty** and `leftChild p`
    is non-empty, the left child lands at sorted index `≤ p`.

    Chain: `leftChild p` is immediately followed by the empty `rightChild p`
    (rank `p`) in the step output → the left child absorbs `rightChild p`'s rank
    `p` into its trailing → surviving consolidated rank `≤ p` → sorted index
    `≤ rank ≤ p` (L2). -/
/- OBSOLETE (flat-model hmono engine, pre-refactor): see PLAN.md. Do not extend. -/
lemma leftChild_sorted_index_le_of_empty_right {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (hpool : c.arity ≤ poolSize)
    (p : Fin c.arity)
    (h_right_empty : ¬ (rightChild nba c p x).Nonempty)
    (h_left_nonempty : (leftChild nba c p x).Nonempty) :
    ∃ (idx : ℕ) (hidx : idx <
        ((prune (step nba c x)).slice.mergeSort (fun a b => a.r ≤ b.r)).length),
      (((prune (step nba c x)).slice.mergeSort (fun a b => a.r ≤ b.r))[idx]'hidx).s =
        leftChild nba c p x ∧
      idx ≤ (p : ℕ) := by
  set sorted := (prune (step nba c x)).slice.mergeSort (fun a b => a.r ≤ b.r)
  have hp_val : (p : ℕ) < c.arity := p.2
  -- The step inner function (matching `step`'s definition).
  let F : ℕ → PreSlice Q := fun n => if hn : n < c.arity then
    let i : Fin c.arity := ⟨n, hn⟩
    [⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩]
    else []
  have hF_step : step nba c x = (List.range c.arity).flatMap F := by unfold step; rfl
  have hF_p : F (p : ℕ) =
      [(⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ : PreEntry Q),
       (⟨rightChild nba c p x, (c.rank p : ℕ)⟩ : PreEntry Q)] := by
    show (if hp : (p : ℕ) < c.arity then
        let i : Fin c.arity := ⟨(p : ℕ), hp⟩
        [(⟨leftChild nba c i x, poolSize + (p : ℕ)⟩ : PreEntry Q),
         (⟨rightChild nba c i x, (c.rank i : ℕ)⟩ : PreEntry Q)]
        else []) = _
    rw [dif_pos hp_val]
  -- Split `range arity = range p ++ [p] ++ drop (p+1) (range arity)`.
  have h_split : List.range c.arity =
      List.range (p : ℕ) ++ [(p : ℕ)] ++ (List.range c.arity).drop ((p : ℕ) + 1) := by
    have h_take := List.take_append_drop ((p : ℕ) + 1) (List.range c.arity)
    have h_take_add : List.take ((p : ℕ) + 1) (List.range c.arity) =
        List.take (p : ℕ) (List.range c.arity) ++
          (List.range c.arity)[(p : ℕ)]?.toList := by
      rw [List.take_add_one]
    have h_take_p : List.take (p : ℕ) (List.range c.arity) = List.range (p : ℕ) := by
      rw [List.take_range, Nat.min_eq_left (by omega)]
    have h_get : (List.range c.arity)[(p : ℕ)]? = some (p : ℕ) :=
      List.getElem?_range hp_val
    rw [h_take_add, h_take_p, h_get, Option.toList_some] at h_take
    exact h_take.symm
  -- Rewrite the split into `hF_step` (so the goal's RHS keeps `drop (range arity)`).
  rw [h_split] at hF_step
  -- `step = (range p).flatMap F ++ F p ++ (drop (p+1)).flatMap F`.
  have h_step_split : step nba c x =
      List.flatMap F (List.range (p : ℕ)) ++ F (p : ℕ) ++
        List.flatMap F ((List.range c.arity).drop ((p : ℕ) + 1)) := by
    rw [hF_step, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  -- `step = l₁ ++ [leftChild p, rightChild p] ++ l₂` (with the two entries adjacent).
  have h_step_eq : step nba c x =
      List.flatMap F (List.range (p : ℕ)) ++
        (⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ : PreEntry Q) ::
        (⟨rightChild nba c p x, (c.rank p : ℕ)⟩ : PreEntry Q) ::
        List.flatMap F ((List.range c.arity).drop ((p : ℕ) + 1)) := by
    rw [h_step_split, hF_p]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h_rank_p : (c.rank p : ℕ) = (p : ℕ) := hnorm p
  obtain ⟨e_surv, h_surv_mem, h_surv_s, h_surv_le⟩ :=
    nonempty_entry_survives_prune_rank_le_of_next_empty
      (List.flatMap F (List.range (p : ℕ)))
      (List.flatMap F ((List.range c.arity).drop ((p : ℕ) + 1)))
      (⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ : PreEntry Q)
      (⟨rightChild nba c p x, (c.rank p : ℕ)⟩ : PreEntry Q)
      h_left_nonempty h_right_empty
  rw [← h_step_eq] at h_surv_mem
  have he₀r : (⟨rightChild nba c p x, (c.rank p : ℕ)⟩ : PreEntry Q).r = (c.rank p : ℕ) := rfl
  rw [he₀r, h_rank_p] at h_surv_le
  -- e_surv ∈ sorted (mergeSort permutes prune.slice), and e_surv.s = leftChild.
  have hperm := List.mergeSort_perm (prune (step nba c x)).slice (fun a b => a.r ≤ b.r)
  have h_surv_sorted : e_surv ∈ sorted := hperm.mem_iff.mpr h_surv_mem
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp h_surv_sorted
  refine ⟨idx, hidx, ?_, ?_⟩
  · rw [hidx_eq]; exact h_surv_s
  · have h_sorted : sorted.Pairwise (fun a b => a.r ≤ b.r) :=
      normalize_broken_sorts_by_rank (prune (step nba c x)).slice
    have h_nodup : (sorted.map (·.r)).Nodup :=
      sorted_prune_ranks_nodup (step nba c x) (step_ranks_nodup nba c x hnorm hpool)
    have h_idx_le_rank : idx ≤ (sorted[idx]'hidx).r :=
      sorted_nodup_pos_le_rank sorted h_sorted h_nodup idx hidx
    rw [hidx_eq] at h_idx_le_rank
    exact Nat.le_trans h_idx_le_rank h_surv_le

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
    After `normalize_broken`, ranks are `0, 1, …, n-1` (= position indices), so the
    rank function IS the identity on `Fin n` — hence `rank_injective` is
    trivial (✅ proved).

    The `nonempty` invariant is taken as a **hypothesis** `hne` (✅ closed:
    the pipeline caller `msComponentTransition_broken` provides it from
    `prune_keeps_nonempty` + `normalize_broken_keeps_nonempty`).

    The `disjoint` invariant still requires a `step_children_disjoint` lemma
    (Δ_t disjointness across positions); left as a sorry. -/
def preSliceToComponent_broken (ps : PreSlice Q) (hpos : 0 < ps.length)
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

/-! ## Tree-preserving `preSliceToComponent` (uses `.r` as the rank) -/

/-- **Tree-preserving `preSliceToComponent`:** build a `Component` from a
    (normalized) pre-slice, using the slice's `.r` field as the rank (NOT `id`).
    This preserves the rank tree: `parent i = nearest j > i with rank j < rank i`
    is non-trivial whenever the ranks are not in increasing order, so `rankProfile`
    is a multi-element rank-tree path (the structure the thesis's monotonicity
    needs).

    Requires `h_inj` (ranks pairwise distinct) and `h_lt` (ranks fit in `Fin ps.length`);
    `preSliceToComponent_normalize` supplies these from the `normalize` lemmas. -/
def preSliceToComponent (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    Component Q ps.length :=
  { arity := ps.length
    arity_pos := hpos
    sets := fun i => (ps.get i).s
    rank := fun i => ⟨(ps.get i).r, h_lt i⟩
    rank_injective := by
      intro i j h
      by_contra hne
      have h_r : (ps.get i).r = (ps.get j).r := by
        have hval := congrArg Fin.val h
        simpa using hval
      exact h_inj i j hne h_r
    disjoint := hdj
    nonempty := hne }

/-- Convenience: `preSliceToComponent` specialized to `normalize ps`'s output,
    supplying `h_inj`/`h_lt` from `normalize_rank_injective`/`_rank_lt_length`.
    Used by `msComponentTransition` (R3). -/
def preSliceToComponent_normalize (ps : PreSlice Q) (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s) :
    Component Q (normalize ps).length :=
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  preSliceToComponent (normalize ps) hpos hne hdj
    (fun i j hij => by
      have hi : i.1 < ps.length := hlen ▸ i.2
      have hj : j.1 < ps.length := hlen ▸ j.2
      have hne_val : i.1 ≠ j.1 := by intro heq; exact hij (Fin.eq_of_val_eq heq)
      have h := normalize_rank_injective ps i.1 j.1 hi hj hne_val
      simp only [List.get_eq_getElem] at h ⊢
      exact h)
    (fun i => by
      have hi : i.1 < ps.length := hlen ▸ i.2
      have h := normalize_rank_lt_length ps i.1 hi
      simp only [List.get_eq_getElem] at h ⊢
      omega)

/-- `preSliceToComponent`'s `rank i = (ps.get i).r` (the slice's `.r` field), as
    a `Fin ps.length`. -/
lemma preSliceToComponent_rank_eq (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (i : Fin ps.length) :
    ((preSliceToComponent ps hpos hne hdj h_inj h_lt).rank i : ℕ) = (ps.get i).r := by
  rfl

/-- `preSliceToComponent`'s `sets i = (ps.get i).s` (same as the flat version). -/
lemma preSliceToComponent_sets_eq (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (i : Fin ps.length) :
    (preSliceToComponent ps hpos hne hdj h_inj h_lt).sets i = (ps.get i).s := by
  rfl

/-- **Tree-model `parent` characterization (R4):** for `preSliceToComponent`,
    `parent i` reduces to the nearest-position search using `(ps.get _).r`
    directly (since `rank i = ⟨(ps.get i).r, _⟩` definitionally). The rank tree
    is NON-trivial: `parent` can be `some j` when a position `j > i` has
    `(ps.get j).r < (ps.get i).r` — unlike the flat `preSliceToComponent_broken`
    where `rank = id` forces `parent = none` for all `i`. -/
lemma preSliceToComponent_parent_def (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (i : Fin ps.length) :
    (preSliceToComponent ps hpos hne hdj h_inj h_lt).parent i =
      if h : ∃ j : Fin ps.length, (i : ℕ) < j ∧ (ps.get j).r < (ps.get i).r ∧
              ∀ k : Fin ps.length, (i : ℕ) < k → (k : ℕ) < j → (ps.get i).r ≤ (ps.get k).r
       then some (Classical.choose h) else none := by
  rfl

/-- If `parent i = some j` in the tree-model component, then `j > i`,
    `(ps.get j).r < (ps.get i).r`, and `j` is the NEAREST such position
    (minimality: no position between `i` and `j` has rank `< (ps.get i).r`). -/
lemma preSliceToComponent_parent_eq_some_imp (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (i j : Fin ps.length)
    (hpar : (preSliceToComponent ps hpos hne hdj h_inj h_lt).parent i = some j) :
    (i : ℕ) < j ∧ (ps.get j).r < (ps.get i).r ∧
    ∀ k : Fin ps.length, (i : ℕ) < k → (k : ℕ) < j → (ps.get i).r ≤ (ps.get k).r := by
  rw [preSliceToComponent_parent_def] at hpar
  split_ifs at hpar with h
  · injection hpar with hj
    subst hj
    exact Classical.choose_spec h

/-- Specialization of `preSliceToComponent_parent_def` to `preSliceToComponent_normalize`:
    the rank tree uses `(normalize ps).get _).r` (the dense rank from `normalize`)
    instead of the original `.r` values. -/
lemma preSliceToComponent_normalize_parent_def (ps : PreSlice Q)
    (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s)
    (i : Fin (normalize ps).length) :
    (preSliceToComponent_normalize ps hpos hne hdj).parent i =
      if h : ∃ j : Fin (normalize ps).length, (i : ℕ) < j ∧
             ((normalize ps).get j).r < ((normalize ps).get i).r ∧
             ∀ k : Fin (normalize ps).length, (i : ℕ) < k → (k : ℕ) < j →
               ((normalize ps).get i).r ≤ ((normalize ps).get k).r
      then some (Classical.choose h) else none := by
  rfl

/-- **Parent preservation (hmono building block):** the rank tree parent is
    the SAME before and after `normalize` (modulo `Fin.cast` on the arity
    equality). Uses the rank order isomorphism to show the parent conditions
    are equivalent, plus uniqueness of the nearest `j`.

    Since `Fin.cast` is definitionally the identity on `ℕ` values, all cast
    plumbing is `rfl`. -/
lemma preSliceToComponent_normalize_parent_eq
    (c_orig c_norm : Component Q poolSize)
    (h_arity : c_orig.arity = c_norm.arity)
    (h_rank_lt : ∀ (i j : Fin c_orig.arity), (c_orig.rank i : ℕ) < (c_orig.rank j : ℕ) ↔
      (c_norm.rank (i.cast h_arity) : ℕ) < (c_norm.rank (j.cast h_arity) : ℕ))
    (h_rank_le : ∀ (i j : Fin c_orig.arity), (c_orig.rank i : ℕ) ≤ (c_orig.rank j : ℕ) ↔
      (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_norm.rank (j.cast h_arity) : ℕ))
    (i : Fin c_orig.arity) :
    c_norm.parent (i.cast h_arity) = Option.map (Fin.cast h_arity) (c_orig.parent i) := by
  -- Both parents are: if ∃ j, conditions then some (choose h) else none
  -- The conditions are equivalent via h_rank_lt / h_rank_le (since Fin.cast is
  -- identity on ℕ values, (i.cast h_arity : ℕ) = (i : ℕ)).
  have hcast_val : ∀ (j : Fin c_orig.arity), (j.cast h_arity : ℕ) = (j : ℕ) := fun _ => rfl
  have hcast_val' : ∀ (j : Fin c_norm.arity), (j.cast h_arity.symm : ℕ) = (j : ℕ) := fun _ => rfl
  -- Uniqueness of the parent witness in c_norm
  have h_unique : ∀ (j1 j2 : Fin c_norm.arity),
      ((i.cast h_arity : ℕ) < j1 ∧ (c_norm.rank j1 : ℕ) < (c_norm.rank (i.cast h_arity) : ℕ) ∧
       ∀ k : Fin c_norm.arity, (i.cast h_arity : ℕ) < k → (k : ℕ) < j1 → (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_norm.rank k : ℕ)) →
      ((i.cast h_arity : ℕ) < j2 ∧ (c_norm.rank j2 : ℕ) < (c_norm.rank (i.cast h_arity) : ℕ) ∧
       ∀ k : Fin c_norm.arity, (i.cast h_arity : ℕ) < k → (k : ℕ) < j2 → (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_norm.rank k : ℕ)) →
      j1 = j2 := by
    intro j1 j2 ha hb
    by_contra hne; have : (j1 : ℕ) < j2 ∨ (j2 : ℕ) < j1 := by omega
    rcases this with hlt | hgt
    · have := hb.2.2 j1 ha.1 hlt; omega
    · have := ha.2.2 j2 hb.1 hgt; omega
  -- Case split on whether the normalize parent exists
  by_cases h_norm : ∃ j : Fin c_norm.arity,
    (Fin.cast h_arity i : ℕ) < j ∧ c_norm.rank j < c_norm.rank (Fin.cast h_arity i) ∧
    ∀ k : Fin c_norm.arity, (Fin.cast h_arity i : ℕ) < k → (k : ℕ) < j →
      c_norm.rank (Fin.cast h_arity i) ≤ c_norm.rank k
  · -- normalize parent exists → original parent also exists (via rank iso)
    have h_choose_norm := Classical.choose_spec h_norm
    -- Don't destructure h_norm; keep it for if_pos and Classical.choose
    set j := Classical.choose h_norm
    have hj_spec : (i.cast h_arity : ℕ) < j ∧ (c_norm.rank j : ℕ) < (c_norm.rank (i.cast h_arity) : ℕ) ∧
      ∀ k : Fin c_norm.arity, (i.cast h_arity : ℕ) < k → (k : ℕ) < j →
        (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_norm.rank k : ℕ) := h_choose_norm
    obtain ⟨hj_i, hj_r, hj_min⟩ := hj_spec
    have h_orig : ∃ j' : Fin c_orig.arity, (i : ℕ) < j' ∧ c_orig.rank j' < c_orig.rank i ∧
      ∀ k : Fin c_orig.arity, (i : ℕ) < k → (k : ℕ) < j' → c_orig.rank i ≤ c_orig.rank k := by
      refine ⟨j.cast h_arity.symm, hj_i, ?_, ?_⟩
      · have hcast_j : (j.cast h_arity.symm).cast h_arity = j := rfl
        have hrank_j : c_norm.rank ((j.cast h_arity.symm).cast h_arity) = c_norm.rank j :=
          congrArg c_norm.rank hcast_j
        have hlt_iff := h_rank_lt (j.cast h_arity.symm) i
        rw [hrank_j] at hlt_iff
        -- hlt_iff: (c_orig.rank (j.cast h_arity.symm) : ℕ) < (c_orig.rank i : ℕ) ↔
        --          (c_norm.rank j : ℕ) < (c_norm.rank (Fin.cast h_arity i) : ℕ)
        -- hj_r : c_norm.rank j < c_norm.rank (Fin.cast h_arity i)  (Fin.lt)
        -- Need: c_orig.rank (j.cast h_arity.symm) < c_orig.rank i  (Fin.lt)
        -- h_rank_lt uses (c_orig.rank i : ℕ) < (c_orig.rank j : ℕ) (Nat.lt on coerced Fin)
        -- Fin.lt is defined as Fin.val a < Fin.val b, which IS Nat.lt on coerced values.
        -- So (c_orig.rank j' : ℕ) < (c_orig.rank i : ℕ) is the same as c_orig.rank j' < c_orig.rank i.
        -- The iff should work if the types match.
        exact hlt_iff.mpr hj_r
      intro k hki hkj
      have hle_iff := h_rank_le i k
      -- hle_iff: (c_orig.rank i) ≤ (c_orig.rank k) ↔ (c_norm.rank (i.cast h_arity)) ≤ (c_norm.rank (k.cast h_arity))
      -- hj_min (k.cast h_arity) gives: (c_norm.rank (i.cast h_arity)) ≤ (c_norm.rank (k.cast h_arity))
      have hle := hle_iff.mpr (hj_min (k.cast h_arity) hki hkj)
      exact hle
    -- Both parents are `some (choose ...)`; show they pick the same j (via uniq)
    have h_choose_orig := Classical.choose_spec h_orig
    -- Translate h_choose_orig to the normalize setting
    have h_orig_as_norm : (i.cast h_arity : ℕ) < Fin.cast h_arity (Classical.choose h_orig) ∧
        (c_norm.rank (Fin.cast h_arity (Classical.choose h_orig)) : ℕ) < (c_norm.rank (i.cast h_arity) : ℕ) ∧
        ∀ k : Fin c_norm.arity, (i.cast h_arity : ℕ) < k →
          (k : ℕ) < Fin.cast h_arity (Classical.choose h_orig) →
          (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_norm.rank k : ℕ) := by
      refine ⟨h_choose_orig.1, (h_rank_lt (Classical.choose h_orig) i).mp h_choose_orig.2.1, ?_⟩
      intro k hki hkj
      have hcast_k : (k.cast h_arity.symm).cast h_arity = k := rfl
      have hrank_k : c_norm.rank ((k.cast h_arity.symm).cast h_arity) = c_norm.rank k :=
        congrArg c_norm.rank hcast_k
      have hle := h_rank_le i (k.cast h_arity.symm)
      rw [hrank_k] at hle
      have := h_choose_orig.2.2 (k.cast h_arity.symm) hki (by
        have h1 : (k.cast h_arity.symm : ℕ) = (k : ℕ) := rfl
        have h2 : ((Classical.choose h_orig : Fin c_orig.arity) : ℕ) =
            ((Fin.cast h_arity (Classical.choose h_orig)) : ℕ) := rfl
        omega)
      exact hle.mp this
    have h_eq : j = Fin.cast h_arity (Classical.choose h_orig) :=
      h_unique _ _ h_choose_norm h_orig_as_norm
    -- Unfold both parents. Both are if-then-else.
    unfold Component.parent
    -- LHS: if h_norm then some (choose h_norm) else none → some (choose h_norm) (since h_norm holds)
    -- RHS: Option.map ... (if h_orig then some (choose h_orig) else none) → some (Fin.cast h_arity (choose h_orig))
    -- h_eq: choose h_norm = Fin.cast h_arity (choose h_orig)
    -- Use if_pos on both sides (both h_norm and h_orig hold)
    have h_lhs_val : (if h : ∃ j : Fin c_norm.arity,
        (Fin.cast h_arity i : ℕ) < j ∧ c_norm.rank j < c_norm.rank (Fin.cast h_arity i) ∧
        ∀ k : Fin c_norm.arity, (Fin.cast h_arity i : ℕ) < k → (k : ℕ) < j →
          c_norm.rank (Fin.cast h_arity i) ≤ c_norm.rank k
      then some (Classical.choose h) else none) = some j := by
      simp only [dif_pos h_norm]
      rfl
    rw [h_lhs_val]
    have h_rhs_val : Option.map (Fin.cast h_arity)
        (if h : ∃ j : Fin c_orig.arity, (i : ℕ) < j ∧ c_orig.rank j < c_orig.rank i ∧
          ∀ k : Fin c_orig.arity, (i : ℕ) < k → (k : ℕ) < j → c_orig.rank i ≤ c_orig.rank k
        then some (Classical.choose h) else none) = some (Fin.cast h_arity (Classical.choose h_orig)) := by
      simp only [dif_pos h_orig, Option.map_some]
    rw [h_rhs_val, h_eq]
  · -- normalize parent doesn't exist → original also doesn't exist
    have h_no_orig : ¬(∃ j : Fin c_orig.arity, (i : ℕ) < j ∧ (c_orig.rank j : ℕ) < (c_orig.rank i : ℕ) ∧
      ∀ k : Fin c_orig.arity, (i : ℕ) < k → (k : ℕ) < j → (c_orig.rank i : ℕ) ≤ (c_orig.rank k : ℕ)) := by
      intro h_orig
      obtain ⟨j, hj_i, hj_r, hj_min⟩ := h_orig
      have h_norm' : ∃ j' : Fin c_norm.arity, (Fin.cast h_arity i : ℕ) < j' ∧
          c_norm.rank j' < c_norm.rank (Fin.cast h_arity i) ∧
          ∀ k : Fin c_norm.arity, (Fin.cast h_arity i : ℕ) < k → (k : ℕ) < j' →
            c_norm.rank (Fin.cast h_arity i) ≤ c_norm.rank k := by
        refine ⟨Fin.cast h_arity j, hj_i, (h_rank_lt j i).mp hj_r, ?_⟩
        intro k hki hkj
        have hcast_k : (k.cast h_arity.symm).cast h_arity = k := rfl
        have hrank_k : c_norm.rank ((k.cast h_arity.symm).cast h_arity) = c_norm.rank k :=
          congrArg c_norm.rank hcast_k
        have hle := h_rank_le i (k.cast h_arity.symm)
        rw [hrank_k] at hle
        have := hj_min (k.cast h_arity.symm) hki hkj
        exact hle.mp this
      exact h_norm h_norm'
    -- Both parents are none
    unfold Component.parent
    split_ifs with h1
    · exfalso; exact h_no_orig h1
    · -- RHS = Option.map ... none. Need LHS = none too.
      -- LHS: if h : ∃ j : Fin c_norm.arity, ... then some ... else none
      -- h_norm : ¬(∃ j : Fin c_norm.arity, ...)
      by_cases h2 : ∃ j : Fin c_norm.arity,
        (Fin.cast h_arity i : ℕ) < j ∧ c_norm.rank j < c_norm.rank (Fin.cast h_arity i) ∧
        ∀ k : Fin c_norm.arity, (Fin.cast h_arity i : ℕ) < k → (k : ℕ) < j →
          c_norm.rank (Fin.cast h_arity i) ≤ c_norm.rank k
      · exfalso; exact h_norm h2
      · simp only [dif_neg h2, dif_neg h1, Option.map_none]

/- OBSOLETE (flat-model, FALSE after tree-refactor): see PLAN.md. Remove in R6. -/
lemma preSliceToComponent_broken_rank_eq_val (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    ∀ i : Fin ps.length, ((preSliceToComponent_broken ps hpos hne hdj).rank i : ℕ) = i := by
  intro i
  rfl

/-- After `preSliceToComponent_broken`, `parent i = none` for all `i`
    (since `rank = id`, no `j > i` can have `rank j < rank i = i`). -/
/- OBSOLETE (flat-model, FALSE after tree-refactor): see PLAN.md. Remove in R6. -/
lemma preSliceToComponent_broken_parent_none (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s) :
    ∀ i : Fin ps.length, (preSliceToComponent_broken ps hpos hne hdj).parent i = none := by
  intro i
  show (if h : ∃ j, _ then _ else _) = none
  split_ifs with h
  · obtain ⟨j, hj_i_lt_j, hj_rank_lt, -⟩ := h
    have hrank_eq : ∀ k, ((preSliceToComponent_broken ps hpos hne hdj).rank k : ℕ) = k :=
      preSliceToComponent_broken_rank_eq_val ps hpos hne hdj
    have hj_lt : (j : ℕ) < (i : ℕ) := by
      have := hj_rank_lt
      rw [show (preSliceToComponent_broken ps hpos hne hdj).rank j = j from rfl,
           show (preSliceToComponent_broken ps hpos hne hdj).rank i = i from rfl] at this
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

/-- **`step` output is pairwise disjoint on `.s`** (det:391, model-independent):
    left/right children of one position are disjoint (`S∩F` vs `S\F`); children
    of different positions are disjoint via `reducedSucc_disjoint`. Extracted
    from `msComponentTransition_broken`'s inline `hps_pair` so both the flat and the
    tree-preserving (`msComponentTransition`) transitions can reuse it. -/
lemma step_pairwise_disjoint (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) :
    (step nba c x).Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
  have h_intra : ∀ (k : Fin c.arity),
      [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
       (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)].Pairwise
        (fun a b => Disjoint a.s b.s) := by
    intro k
    apply List.Pairwise.cons
    · intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [leftChild, rightChild]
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
    cases ha with
    | inl ha => cases hb with
      | inl hb =>
        rw [ha, hb]
        exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
      | inr hb =>
        rw [ha]
        rw [List.mem_cons] at hb
        cases hb with
        | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
        | inr hb => simp at hb
    | inr ha =>
      rw [List.mem_cons] at ha
      cases ha with
      | inl ha => cases hb with
        | inl hb =>
          rw [ha, hb]
          exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
        | inr hb =>
          rw [ha]
          rw [List.mem_cons] at hb
          cases hb with
          | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
          | inr hb => simp at hb
      | inr ha => simp at ha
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
  exact hrange c.arity

/-- **`prune` preserves pairwise-disjointness of `.s`** (model-independent):
    `pruneWalk` drops empties and keeps `.s` values from the input (each emitted
    entry comes from a distinct input entry), so pairwise-disjointness transfers.
    Extracted from `msComponentTransition_broken`'s inline `hpr_pair`. -/
lemma prune_slice_pairwise_disjoint (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s) := by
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
  have hps_pw : ps.Pairwise (fun a b => Disjoint a.s b.s) := hps
  have hacc : ([] : PreSlice Q).Pairwise (fun a b => Disjoint a.s b.s) :=
    List.Pairwise.nil
  have hheld : ∀ h, (none : Option (PreEntry Q)) = some h →
    ∀ a ∈ ([] : PreSlice Q), Disjoint h.s a.s := by simp
  have hps_held : ∀ e ∈ ps, ∀ h, (none : Option (PreEntry Q)) = some h →
    Disjoint e.s h.s := by simp
  have hps_acc : ∀ e ∈ ps, ∀ a ∈ ([] : PreSlice Q), Disjoint e.s a.s := by simp
  have haux_result := aux ps none [] ⟨[], [], []⟩ hps_pw hacc hheld hps_held hps_acc
  show (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s)
  rw [show (prune ps).slice = (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
  have pw_rev : ∀ (l : PreSlice Q), l.Pairwise (fun a b => Disjoint a.s b.s) →
      l.reverse.Pairwise (fun a b => Disjoint a.s b.s) := by
    intro l h
    induction l with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
      cases h with
      | cons hhd htl =>
        rw [List.reverse_cons]
        have hcross : ∀ a ∈ tl.reverse, Disjoint a.s hd.s :=
          fun a ha => Disjoint.symm (hhd a (List.mem_reverse.mp ha))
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

/-- The **full Muller–Schupp transition**: `step` → `prune` → `normalize_broken` →
    `preSliceToComponent_broken`. Takes a `Component` and a letter, returns the new
    `Component`.

    Requires proof that the result is non-empty (the pre-slice has ≥1 entry).
    Thesis (det:445–448). -/
def msComponentTransition_broken (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hpos : 0 < (normalize_broken (prune (step nba c x)).slice).length) :
    Component Q (normalize_broken (prune (step nba c x)).slice).length := by
  let ps := step nba c x
  let pr := prune ps
  let mg := merge pr.slice
  let ns := normalize_broken mg
  -- Non-emptiness: from prune_keeps_nonempty + normalize_broken_keeps_nonempty.
  -- `mg = merge pr.slice = pr.slice` (merge = identity).
  -- `prune_keeps_nonempty` gives ∀ e ∈ pr.slice, e.s.Nonempty.
  -- `normalize_broken_keeps_nonempty` gives ∀ e ∈ normalize_broken pr.slice, e.s.Nonempty.
  have h_prune : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
  have h_norm : ∀ e ∈ ns, e.s.Nonempty := by
    have : mg = pr.slice := rfl
    rw [this] at *
    exact normalize_broken_keeps_nonempty pr.slice h_prune
  have hne : ∀ i : Fin ns.length, (ns.get i).s.Nonempty := fun i =>
    h_norm (ns.get i) (List.get_mem ns i)
  -- Disjointness: normalize_broken preservation PROVEN (mapIdx_preserves_pairwise_s +
  -- Perm.pairwise_iff + pairwise_iff_get). Remaining: step output pairwise
  -- disjoint (hps_pair, needs Pairwise_flatMap for List.range) + prune
  -- preservation (hpr_pair, needs sublist lemma).
  have hdj : ∀ i j : Fin ns.length, i ≠ j → Disjoint (ns.get i).s (ns.get j).s := by
    intro i j hij
    have hmg_pair : mg.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
      have hps_pair := step_pairwise_disjoint nba c x
      have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
      show mg.Pairwise (fun a b => Disjoint a.s b.s)
      rw [show mg = pr.slice from rfl]
      exact hpr_pair
    have hns_pair : ns.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
      have hperm := List.mergeSort_perm mg (fun a b => a.r ≤ b.r)
      have hsorted : (mg.mergeSort (fun a b => a.r ≤ b.r)).Pairwise
          (fun a b => Disjoint a.s b.s) :=
        (hperm.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mpr hmg_pair
      -- normalize_broken = mergeSort + mapIdx; mapIdx preserves .s (proven via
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
  show Component Q (normalize_broken (prune (step nba c x)).slice).length
  have hns_pos : 0 < ns.length := by
    show 0 < (normalize_broken (prune (step nba c x)).slice).length; exact hpos
  exact preSliceToComponent_broken ns hns_pos hne hdj

/-- **Tree-preserving transition** (R3): `step` → `prune` → `merge` → `normalize`
    → `preSliceToComponent_normalize`. Identical to `msComponentTransition_broken` except
    `normalize` (keeps tuple order, preserves the rank tree) replaces the flat
    `normalize_broken` (sorts by rank), and `preSliceToComponent_normalize` (rank = `.r`)
    replaces `preSliceToComponent_broken` (rank = `id`). The disjointness proof is much
    shorter: `normalize` preserves order, so `normalize_preserves_pairwise_s`
    transfers `mg`'s pairwise-disjointness directly (no `mergeSort`/`mapIdx`
    gymnastics). This is the transition the soundness refactor (R5) will switch
    `macroTransition` to, producing tree-structured macro-states whose
    `rankProfile` is a multi-element rank-tree path (the structure `hmono`
    needs). -/
def msComponentTransition (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (prune (step nba c x)).slice).length := by
  let ps := step nba c x
  let pr := prune ps
  let mg := merge pr.slice
  let ns := normalize mg
  -- Non-emptiness: prune_keeps_nonempty + normalize_keeps_nonempty.
  have h_prune : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
  have h_norm : ∀ e ∈ ns, e.s.Nonempty := by
    have : mg = pr.slice := rfl
    rw [this] at *
    exact normalize_keeps_nonempty pr.slice h_prune
  have hne : ∀ i : Fin ns.length, (ns.get i).s.Nonempty := fun i =>
    h_norm (ns.get i) (List.get_mem ns i)
  -- Disjointness: step pairwise (extracted) + prune preserves (extracted) +
  -- normalize preserves (order unchanged → trivial).
  have hdj : ∀ i j : Fin ns.length, i ≠ j → Disjoint (ns.get i).s (ns.get j).s := by
    intro i j hij
    have hps_pair := step_pairwise_disjoint nba c x
    have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
    have hmg_pair : mg.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
      show mg.Pairwise (fun a b => Disjoint a.s b.s)
      rw [show mg = pr.slice from rfl]
      exact hpr_pair
    have hns_pair : ns.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      normalize_preserves_pairwise_s mg hmg_pair
    by_cases hlt : i < j
    · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) ns).mp hns_pair i j hlt
    · have this : j < i := by omega
      exact Disjoint.symm
        ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) ns).mp hns_pair j i this)
  show Component Q (normalize (prune (step nba c x)).slice).length
  have hns_pos : 0 < ns.length := by
    show 0 < (normalize (prune (step nba c x)).slice).length; exact hpos
  exact preSliceToComponent_normalize pr.slice hns_pos hne hdj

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
    Constructed directly (not via `preSliceToComponent_broken`) to avoid the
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
