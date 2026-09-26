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
4. **`normalize`** (det:434–443): rerank to a dense order-respecting bijection
   (tree-preserving: keeps the slot order, only renumbers).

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

**`normalize`** (det:434–443, tree-preserving): keep the slot order and rerank to
a dense order-respecting bijection (new rank = #entries with smaller rank +
#earlier entries with equal rank). Unlike the old flat sort-based variant, the
rank tree (and hence multi-element rank profiles) survives.

### Invariant lemmas (proven)

- **`prune_keeps_nonempty`** ✅: every entry in the pruned slice is non-empty.
  Proved by structural induction on `pruneWalk` (det:410–414).
- **`priority_even_iff_green`** ✅: `Even(priority) ↔ domRank ∈ green`
  (det:428–429). Proved by case-split on `k ∈ G`: `2*k` is even, `2*max 1 k - 1`
  is odd. Uses `omega` for arithmetic.

### Open sorries in this module

- Both proven ✅: `preSliceToComponent_normalize` consumes
  `prune_slice_pairwise_disjoint` (from `step_pairwise_disjoint`) and
  `prune_keeps_nonempty` + `normalize_keeps_nonempty`.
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

/-- The minimum of a nonempty list is a member of the list (k-never-red
    helper: `domRank = k` with `k ∉ green` forces `k ∈ red` or `A = ∅`). -/
lemma List.minD_mem {d : ℕ} {x : ℕ} (xs : List ℕ) :
    List.minD d (x :: xs) ∈ x :: xs := by
  by_cases h : List.minD d (x :: xs) = x
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.minD_cons_neq_mem xs rfl h)

/-- `List.foldl (min) acc l ≥ B` when `B ≤ acc` and every element of `l` is
    `≥ B` (the foldl accumulator never drops below the floor). -/
lemma List.foldl_min_ge {B : ℕ} (l : List ℕ) (acc : ℕ)
    (hacc : B ≤ acc) (hl : ∀ x ∈ l, B ≤ x) :
    B ≤ List.foldl (fun a b => if a ≤ b then a else b) acc l := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hax : acc ≤ x
    · simp only [hax, if_true]
      exact ih acc hacc (fun y hy => hl y (List.mem_cons_of_mem x hy))
    · simp only [hax, if_false]
      have hx : B ≤ x := hl x (List.mem_cons_self ..)
      exact ih x hx (fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- `List.minD d l ≥ B` when `B ≤ d` and every element of `l` is `≥ B`. -/
lemma List.minD_ge {B : ℕ} (l : List ℕ) (d : ℕ)
    (hd : B ≤ d) (hl : ∀ x ∈ l, B ≤ x) :
    B ≤ List.minD d l := by
  cases l with
  | nil => exact hd
  | cons x xs =>
    rw [List.minD]
    exact List.foldl_min_ge xs x (hl x (List.mem_cons_self ..))
      (fun y hy => hl y (List.mem_cons_of_mem x hy))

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

/-- `List.foldl max b l ≥ b` (the accumulator only grows). -/
private lemma foldl_max_ge_init : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b := by
  intro l
  induction l with
  | nil => intro b; exact Nat.le_refl b
  | cons a tl ih =>
    intro b
    rw [show (a :: tl).foldl max b = tl.foldl max (max b a) from rfl]
    exact Nat.le_trans (Nat.le_max_left b a) (ih (max b a))

/-- `List.foldl max b l ≥ x` for any `x ∈ l` (and any accumulator `b`). -/
private lemma foldl_max_ge_of_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ l → ∀ (b : ℕ),
    x ≤ l.foldl max b := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx (by simp)
  | cons a tl ih =>
    intro x hx b
    rw [show (a :: tl).foldl max b = tl.foldl max (max b a) from rfl]
    rcases List.mem_cons.mp hx with rfl | htl
    · have h1 := foldl_max_ge_init tl (max b x)
      omega
    · exact ih x htl (max b a)

/-- `List.minD d l ≤ r` for any `r ∈ l` and any default `d`. The minimum is at
    most any element. -/
lemma List.minD_le_of_mem (d : ℕ) (l : List ℕ) (r : ℕ) (hr : r ∈ l) :
    List.minD d l ≤ r := by
  cases l with
  | nil => exact absurd hr (by simp)
  | cons hd tl =>
    rw [show List.minD d (hd :: tl) = List.foldl (fun a b => if a ≤ b then a else b) hd tl from rfl]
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

/-- **The empties-fold decomposition** (k-never-red positional engine): walking
    a block of empties followed by `rest` from held-entry `h` is the same as
    walking `rest` with `h` held and the reversed empty ranks prepended to the
    trailing list and the two accumulators. -/
lemma pruneWalk_empties_fold (h : PreEntry Q) (empties rest : PreSlice Q)
    (tr : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_empty : ∀ e ∈ empties, ¬ e.s.Nonempty) :
    pruneWalk (empties ++ rest) (some h) tr acc =
      pruneWalk rest (some h) ((empties.map (·.r)).reverse ++ tr)
        { acc with ranksAtEmpty := (empties.map (·.r)).reverse ++ acc.ranksAtEmpty,
                   imgAlphaHat := (empties.map (·.r)).reverse ++ acc.imgAlphaHat } := by
  induction empties generalizing tr acc with
  | nil => simp
  | cons e es ih =>
    have he0 : ¬ e.s.Nonempty := h_empty e List.mem_cons_self
    have hes : ∀ e' ∈ es, ¬ e'.s.Nonempty :=
      fun x hx => h_empty x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, pruneWalk, if_neg he0]
    set acc' := { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty, imgAlphaHat := e.r :: acc.imgAlphaHat } with hacc'
    rw [ih (e.r :: tr) acc' hes]
    simp only [hacc', List.map_cons, List.reverse_cons, List.cons_append,
      List.nil_append, List.append_assoc]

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
def prune (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] : PruneResult Q :=
  let w := pruneWalk ps none [] ⟨[], [], []⟩
  let slice := w.sliceRev.reverse
  let imgAlphaTilde := slice.map (·.r)
  let G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)

  let R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  let A := G ++ R
  -- Thesis (det:426–427): the dominating rank defaults to `|Q|+1` when no
  -- rank is active.  In our 0-based model with distinct fresh ranks, every
  -- genuine dominating rank is `< poolSize + arity ≤ 2|Q|`, so the default
  -- `2|Q|+1` strictly exceeds all of them: `A = ∅` transitions can never
  -- supply the smallest-infinitely-occurring dominating rank, and every
  -- profile rank sits strictly below the default (the C1 left-visit growth
  -- argument kills the default-regime).
  let k := List.minD (2 * Fintype.card Q + 1) A
  -- Thesis (det:426–428): when A = ∅ the dominating rank is |Q|+1, giving an
  -- odd priority strictly above every 2k (k ≤ poolSize) — the "no active
  -- rank" transition is never the parity-witness.  We use max(rank)+1 (an
  -- upper bound for the thesis's |Q|+1 role, computable from the slice data).
  let prio := if A = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
              else if k ∈ G then 2 * k else 2 * max 1 k - 1
  ⟨slice, {n : ℕ | n ∈ G}, {n : ℕ | n ∈ R}, k, prio⟩

/-- **Walk set-decomposition** (pruned-index→slot order bridge): walking `rest`
    with `held` and accumulator `acc`, the final slice's sets are `acc`'s sets
    (emitted earlier, hence after the new ones once reversed) followed by the
    sets of the non-empty entries of `held :: rest`, in pre-slice order.
    Rank consolidation only affects ranks, not sets. -/
lemma pruneWalk_sets_spec (rest : PreSlice Q) (held : Option (PreEntry Q))
    (tr : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ((pruneWalk rest held tr acc).sliceRev.reverse.map (·.s)) =
      (acc.sliceRev.reverse.map (·.s)) ++
        ((held.toList.map (·.s)) ++
          ((rest.filter (fun e => e.s.Nonempty)).map (·.s))) := by
  induction rest generalizing held tr acc with
  | nil =>
    cases held with
    | none => simp [pruneWalk]
    | some e =>
      simp only [pruneWalk]
      simp [List.reverse_cons, List.map_cons]
  | cons e rest' ih =>
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        set acc' : PruneWalkResult Q :=
          { acc with imgAlphaHat := e.r :: acc.imgAlphaHat } with hacc'
        simp only [pruneWalk, hne, if_true, ← hacc']
        rw [ih (some e) [] acc']
        simp [ hne, List.map_cons, hacc']
      | some h =>
        set acc' : PruneWalkResult Q :=
          { acc with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } with hacc'
        simp only [pruneWalk, hne, if_true, ← hacc']
        rw [ih (some e) [] acc']
        simp [ hne, List.map_cons, List.reverse_cons, hacc']
    · set acc' : PruneWalkResult Q :=
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat } with hacc'
      simp only [pruneWalk, hne, if_false, ← hacc']
      rw [ih held (e.r :: tr) acc']
      simp [ hne, hacc']

/-- Membership in a `take` decays to a bounded index. -/
private lemma mem_take_idx {α : Type*} {l : List α} {x : α} {t : ℕ} (h : x ∈ l.take t) :
    ∃ j, j < t ∧ l[j]? = some x := by
  induction l generalizing t with
  | nil => cases t <;> simp at h
  | cons a l ih =>
    cases t with
    | zero => simp at h
    | succ t' =>
      have htake : (a :: l).take (t' + 1) = a :: l.take t' := by
        simp []
      rw [htake] at h
      rcases List.mem_cons.mp h with rfl | hm
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, hget⟩ := ih hm
        exact ⟨j + 1, by omega, by simp [hget]⟩

/-- Membership in a `drop` decays to a lower-bounded index. -/
private lemma mem_drop_idx {α : Type*} : ∀ (l : List α) (x : α) (t : ℕ),
    x ∈ l.drop t → ∃ j, t ≤ j ∧ l[j]? = some x := by
  intro l
  induction l with
  | nil => intro x t h; simp at h
  | cons a l ih =>
    intro x t h
    cases t with
    | zero =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, hget⟩ := ih x 0 hm
        exact ⟨j + 1, by omega, by simp [hget]⟩
    | succ t' =>
      have hdrop : (a :: l).drop (t' + 1) = l.drop t' := by simp [List.drop]
      rw [hdrop] at h
      obtain ⟨j, hj, hget⟩ := ih x t' h
      exact ⟨j + 1, by omega, by simp [hget]⟩

/-- Pre-image extraction for `map`, by induction on the list (avoids
    case analysis on membership in a stuck `map` term). -/
private lemma mem_map_preimage {α β : Type*} {f : α → β} : ∀ (l : List α) (y : β),
    y ∈ l.map f → ∃ x, x ∈ l ∧ f x = y := by
  intro l
  induction l with
  | nil => intro y h; cases h
  | cons a l ih =>
    intro y h
    rw [List.map_cons] at h
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨a, by simp, rfl⟩
    · obtain ⟨x, hx, hfx⟩ := ih y hm
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- The pruned slice's sets, split at a non-empty slot `t`: the sets of the
    non-empty entries before `t`, the set of entry `t`, and the sets of the
    non-empty entries after `t`, in pre-slice order. -/
lemma prune_survivor_sets_split (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (t : ℕ) (ht : t < ps.length) (hne : (ps[t]'ht).s.Nonempty) :
    ((prune ps).slice.map (·.s)) =
      ((ps.take t).filter (fun e => e.s.Nonempty)).map (·.s) ++
        [(ps[t]'ht).s] ++
        ((ps.drop (t + 1)).filter (fun e => e.s.Nonempty)).map (·.s) := by
  have hsets : ((prune ps).slice.map (·.s)) =
      ((ps.filter (fun e => e.s.Nonempty)).map (·.s)) := by
    simp only [prune]
    rw [pruneWalk_sets_spec]
    simp
  rw [hsets]
  have htd : ps = ps.take (t + 1) ++ ps.drop (t + 1) :=
    (List.take_append_drop (t + 1) ps).symm
  conv =>
    lhs
    rw [htd]
  rw [List.filter_append, List.map_append]
  have htake : ps.take (t + 1) = ps.take t ++ [(ps[t]'ht)] := by simp
  rw [htake, List.filter_append, List.map_append, List.filter_cons_of_pos (by simp [hne])]
  simp

/-- Reading the split from the right: a position past the take-part comes
    from the drop-part. -/
private lemma split_getElem_right {α : Type*} {A : List α} {x y : α} {B : List α}
    {i : ℕ} (hi : A.length < i) (h : (A ++ [x] ++ B)[i]? = some y) :
    y ∈ B := by
  have hAx : (A ++ [x]).length = A.length + 1 := by simp
  rw [List.getElem?_append] at h
  by_cases hc : i < (A ++ [x]).length
  · rw [if_pos hc] at h
    omega
  · rw [if_neg hc] at h
    rw [hAx] at h
    obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp h
    rw [← hget]
    exact List.getElem_mem hk

/-- Reading the split from the left: a position within the take-part. -/
private lemma split_getElem_left {α : Type*} {A : List α} {x y : α} {B : List α}
    {i : ℕ} (hi : i < A.length) (h : (A ++ [x] ++ B)[i]? = some y) :
    y ∈ A := by
  have hAx : (A ++ [x]).length = A.length + 1 := by simp
  rw [List.getElem?_append] at h
  by_cases hc : i < (A ++ [x]).length
  · rw [if_pos hc] at h
    rw [List.getElem?_append] at h
    by_cases hc2 : i < A.length
    · rw [if_pos hc2] at h
      obtain ⟨hk2, hget⟩ := List.getElem?_eq_some_iff.mp h
      rw [← hget]
      exact List.getElem_mem hk2
    · rw [if_neg hc2] at h
      omega
  · omega

/-- **The pruned-index→slot order bridge**: for a pairwise-disjoint pre-slice,
    if `t₁ < t₂` are non-empty slots and `i₁`, `i₂` are pruned-slice positions
    whose sets are the sets of `ps[t₁]`, `ps[t₂]` respectively, then `i₁ < i₂`. -/
lemma prune_survivor_index_lt (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj : ps.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s))
    {t₁ t₂ : ℕ} (ht₁ : t₁ < ps.length) (ht₂ : t₂ < ps.length) (hlt : t₁ < t₂)
    (hne₁ : (ps[t₁]'ht₁).s.Nonempty) (hne₂ : (ps[t₂]'ht₂).s.Nonempty)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (prune ps).slice.length) (hi₂ : i₂ < (prune ps).slice.length)
    (h₁ : ((prune ps).slice[i₁]'hi₁).s = (ps[t₁]'ht₁).s)
    (h₂ : ((prune ps).slice[i₂]'hi₂).s = (ps[t₂]'ht₂).s) :
    i₁ < i₂ := by
  have hmaplen : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length :=
    List.length_map _
  have hS₁ : ((prune ps).slice.map (·.s))[i₁] = (ps[t₁]'ht₁).s := by
    rw [List.getElem_map (f := fun (x : PreEntry Q) => x.s)
      (l := (prune ps).slice) (i := i₁) (h := by omega)]
    exact h₁
  have hS₂ : ((prune ps).slice.map (·.s))[i₂] = (ps[t₂]'ht₂).s := by
    rw [List.getElem_map (f := fun (x : PreEntry Q) => x.s)
      (l := (prune ps).slice) (i := i₂) (h := by omega)]
    exact h₂
  have hS₁? : ((prune ps).slice.map (·.s))[i₁]? = some (ps[t₁]'ht₁).s := by
    simp [hS₁, hi₁]
  have hS₂? : ((prune ps).slice.map (·.s))[i₂]? = some (ps[t₂]'ht₂).s := by
    simp [hS₂, hi₂]
  have hsp₁ := prune_survivor_sets_split ps t₁ ht₁ hne₁
  have hsp₂ := prune_survivor_sets_split ps t₂ ht₂ hne₂
  have hne_set : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).s.Nonempty → (ps[j]'hj).s ≠ (ps[k]'hk).s := by
    intro j k hj hk hjk hnj heq
    rcases Nat.lt_or_ge j k with hltjk | hgejk
    · have hd := List.pairwise_iff_getElem.mp hdisj j k hj hk hltjk
      obtain ⟨x, hx⟩ := hnj
      exact Set.disjoint_left.mp hd hx (heq ▸ hx)
    · have hkj : k < j := by omega
      have hd := List.pairwise_iff_getElem.mp hdisj k j hk hj hkj
      obtain ⟨x, hx⟩ := hnj
      exact Set.disjoint_left.mp hd (heq ▸ hx) hx
  set c₁ := ((ps.take t₁).filter (fun e => e.s.Nonempty)).length with hc₁
  set c₂ := ((ps.take t₂).filter (fun e => e.s.Nonempty)).length with hc₂
  have hfull₁? : (((ps.take t₁).filter (fun e => e.s.Nonempty)).map (·.s) ++
      [(ps[t₁]'ht₁).s] ++
      ((ps.drop (t₁ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))[i₁]? =
      some (ps[t₁]'ht₁).s := by
    rw [← hsp₁]
    exact hS₁?
  have hfull₂? : (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s) ++
      [(ps[t₂]'ht₂).s] ++
      ((ps.drop (t₂ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))[i₂]? =
      some (ps[t₂]'ht₂).s := by
    rw [← hsp₂]
    exact hS₂?
  -- (1) i₁ ≤ c₁: past the take-part, the set would come from a later entry
  have hA : i₁ ≤ c₁ := by
    by_contra hcon
    have hlenA₁ : (((ps.take t₁).filter (fun e => e.s.Nonempty)).map (·.s)).length = c₁ := by
      simp [hc₁]
    have hgt : (((ps.take t₁).filter (fun e => e.s.Nonempty)).map (·.s)).length < i₁ := by omega
    have hBget :=
      split_getElem_right (A := ((ps.take t₁).filter (fun e => e.s.Nonempty)).map (·.s))
        (x := (ps[t₁]'ht₁).s)
        (B := ((ps.drop (t₁ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))
        (i := i₁) hgt hfull₁?
    obtain ⟨e, he_filt, he_set⟩ := mem_map_preimage _ _ hBget
    obtain ⟨hedrop, _⟩ := List.mem_filter.mp he_filt
    obtain ⟨j, hj, hjget⟩ := mem_drop_idx ps e (t₁ + 1) hedrop
    have hjlt : j < ps.length := by
      obtain ⟨hj1, _⟩ := (List.getElem?_eq_some_iff).mp hjget
      exact hj1
    have hjset : (ps[j]'hjlt).s = e.s := by
      obtain ⟨_, hget'⟩ := (List.getElem?_eq_some_iff).mp hjget
      exact congrArg (·.s) hget'
    rw [he_set] at hjset
    have hjne : (ps[j]'hjlt).s.Nonempty := by rw [hjset]; exact hne₁
    exact hne_set j t₁ hjlt ht₁ (by omega) hjne hjset
  -- (2) c₂ ≤ i₂: within the take-part, the set would come from an earlier entry
  have hB : c₂ ≤ i₂ := by
    by_contra hcon
    have hlenA₂ : (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s)).length = c₂ := by
      simp [hc₂]
    have hlt2 : i₂ < (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s)).length := by omega
    have hAget :=
      split_getElem_left (A := ((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s))
        (x := (ps[t₂]'ht₂).s)
        (B := ((ps.drop (t₂ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))
        (i := i₂) hlt2 hfull₂?
    obtain ⟨e, he_filt, he_set⟩ := mem_map_preimage _ _ hAget
    obtain ⟨hetake, _⟩ := List.mem_filter.mp he_filt
    obtain ⟨j, hj, hjget⟩ := mem_take_idx hetake
    have hjlt : j < ps.length := by omega
    have hjset : (ps[j]'hjlt).s = e.s := by
      obtain ⟨_, hget'⟩ := (List.getElem?_eq_some_iff).mp hjget
      exact congrArg (·.s) hget'
    rw [he_set] at hjset
    have hjne : (ps[j]'hjlt).s.Nonempty := by rw [hjset]; exact hne₂
    exact hne_set j t₂ hjlt ht₂ (by omega) hjne hjset
  -- (3) c₁ < c₂
  have hC : c₁ < c₂ := by
    by_contra hcon
    have hle : c₂ ≤ c₁ := by omega
    -- the middle position of the t₁-split reads ps[t₁].s
    have hmid₁? : (((ps.take t₁).filter (fun e => e.s.Nonempty)).map (·.s) ++
        [(ps[t₁]'ht₁).s] ++
        ((ps.drop (t₁ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))[c₁]? =
        some (ps[t₁]'ht₁).s := by
      simp [ hc₁]
    have hS₁c? : ((prune ps).slice.map (·.s))[c₁]? = some (ps[t₁]'ht₁).s := by
      rw [hsp₁]
      exact hmid₁?
    rcases Nat.lt_or_ge c₂ c₁ with hltc | heqc
    · -- c₂ < c₁: the t₂-split places c₁ in its drop-part, whose entries sit after t₂
      have hfullc? : (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s) ++
          [(ps[t₂]'ht₂).s] ++
          ((ps.drop (t₂ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))[c₁]? =
          some (ps[t₁]'ht₁).s := by
        rw [← hsp₂]
        exact hS₁c?
      have hltc' : (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s)).length < c₁ := by
        have : (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s)).length = c₂ := by
          simp [hc₂]
        omega
      have hBget :=
        split_getElem_right (A := ((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s))
          (x := (ps[t₂]'ht₂).s)
          (B := ((ps.drop (t₂ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))
          (i := c₁) hltc' hfullc?
      obtain ⟨e, he_filt, he_set⟩ := mem_map_preimage _ _ hBget
      obtain ⟨hedrop, _⟩ := List.mem_filter.mp he_filt
      obtain ⟨j, hj, hjget⟩ := mem_drop_idx ps e (t₂ + 1) hedrop
      have hjlt : j < ps.length := by
        obtain ⟨hj1, _⟩ := (List.getElem?_eq_some_iff).mp hjget
        exact hj1
      have hjset : (ps[j]'hjlt).s = e.s := by
        obtain ⟨_, hget'⟩ := (List.getElem?_eq_some_iff).mp hjget
        exact congrArg (·.s) hget'
      rw [he_set] at hjset
      have hjne : (ps[j]'hjlt).s.Nonempty := by rw [hjset]; exact hne₁
      exact hne_set j t₁ hjlt ht₁ (by omega) hjne hjset
    · -- c₂ = c₁: the two middle elements coincide
      have hmid₂? : (((ps.take t₂).filter (fun e => e.s.Nonempty)).map (·.s) ++
          [(ps[t₂]'ht₂).s] ++
          ((ps.drop (t₂ + 1)).filter (fun e => e.s.Nonempty)).map (·.s))[c₂]? =
          some (ps[t₂]'ht₂).s := by
        simp [ hc₂]
      have hS₂c? : ((prune ps).slice.map (·.s))[c₂]? = some (ps[t₂]'ht₂).s := by
        rw [hsp₂]
        exact hmid₂?
      have heq : c₁ = c₂ := by omega
      rw [← heq] at hS₂c?
      rw [hS₂c?] at hS₁c?
      simp at hS₁c?
      exact hne_set t₁ t₂ ht₁ ht₂ (by omega) hne₁ hS₁c?.symm
  omega
/-! ## `merge` (det:1092–1255) -/

/-- The `merge` operation: identity for the basic Muller–Schupp construction.
    The general (WP-M) form is `mergeSlice` below, parametrized by a
    `MergeSpec`; the identity `merge` stays as the Muller–Schupp fallback. -/
def merge (ps : PreSlice Q) : PreSlice Q := ps

/-! ### The general merge (det:1139–1155, WP-M) -/

/-- **The general merge grouping (det:1139–1151).** A `MergeSpec` for a
    pre-slice `ps` and the transition's dominating rank `k` partitions the
    positions into contiguous intervals, represented by a monotone group
    label `grp : Fin ps.length → ℕ` (position `i` belongs to group `grp i`;
    contiguity = monotone labels + no skipped labels).

    Constraints (det:1145–1150):
    * (C1) an entry with rank `< k` is alone in its group (`lt_k_single`);
    * (C2) an entry with rank `= k` is the RIGHTMOST member of its group
      (`eq_k_right`) — it may absorb sets to its left, never be merged
      rightward.
    The identity (Muller–Schupp) spec is `grp = id`. -/
structure MergeSpec (ps : PreSlice Q) (k : ℕ) where
  /-- the pre-slice is nonempty (the pruned slice always is) -/
  ps_ne : 0 < ps.length
  /-- the group label of each position -/
  grp : Fin ps.length → ℕ
  /-- labels are monotone (contiguous intervals) -/
  mono : ∀ (i j : Fin ps.length), (i : ℕ) ≤ j → grp i ≤ grp j
  /-- the first group is 0 -/
  start0 : grp ⟨0, ps_ne⟩ = 0
  /-- no label is skipped (each next label increments by ≤ 1) -/
  noSkip : ∀ (i : Fin ps.length) (h : (i : ℕ) + 1 < ps.length),
      grp ⟨(i : ℕ) + 1, h⟩ ≤ grp i + 1
  /-- (C1) rank `< k` ⟹ singleton group (det:1145–1147) -/
  lt_k_single : ∀ (l : Fin ps.length), (ps[l]'l.isLt).r < k →
      ∀ i : Fin ps.length, grp i = grp l → (i : ℕ) = (l : ℕ)
  /-- (C2) rank `= k` ⟹ rightmost member of its group (det:1147–1150) -/
  eq_k_right : ∀ (l : Fin ps.length), (ps[l]'l.isLt).r = k →
      ∀ i : Fin ps.length, (l : ℕ) < i → grp i ≠ grp l

/-- The highest group label (`grp` of the last position); the merged slice
    has `grpMax + 1` entries. -/
def MergeSpec.grpMax {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) : ℕ :=
  σ.grp ⟨ps.length - 1, by have := σ.ps_ne; omega⟩

/-- Every label `≤ grpMax` is taken (groups are nonempty): from `start0`,
    `mono` and `noSkip` (a discrete intermediate-value walk). -/
lemma MergeSpec.grp_surj {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    ∀ j ≤ σ.grpMax, ∃ i : Fin ps.length, σ.grp i = j := by
  have hps := σ.ps_ne
  have hLidx : (ps.length - 1 : ℕ) < ps.length := by omega
  set L : Fin ps.length := ⟨ps.length - 1, hLidx⟩ with hL
  intro j hj
  induction j with
  | zero => exact ⟨⟨0, hps⟩, σ.start0⟩
  | succ j' ih =>
    obtain ⟨i, hi⟩ := ih (Nat.le_trans (Nat.le_succ j') hj)
    by_cases hnext : ∃ i' : Fin ps.length, σ.grp i' = j' + 1
    · exact hnext
    · exfalso
      -- 0 has label 0 < j'+1; L has label ≥ j'+1.  Let p be the largest
      -- position with label < j'+1; then p < L and noSkip forces
      -- grp (p+1) = j'+1 — contradicting hnext.
      set S : Finset (Fin ps.length) :=
        Finset.univ.filter (fun q : Fin ps.length => σ.grp q < j' + 1) with hS
      have h0_mem : (⟨0, hps⟩ : Fin ps.length) ∈ S := by
        rw [hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [σ.start0]; omega
      have hS_ne : S.Nonempty := ⟨⟨0, hps⟩, h0_mem⟩
      set p := S.max' hS_ne with hp
      have hp_mem : p ∈ S := Finset.max'_mem _ _
      have hp_lt : σ.grp p < j' + 1 := (Finset.mem_filter.mp hp_mem).2
      have hp_max : ∀ q : Fin ps.length, (p : ℕ) < q → j' + 1 ≤ σ.grp q := by
        intro q hq
        by_contra hcon
        have hq_mem : q ∈ S := by
          rw [hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hle : q ≤ p := S.le_max' q hq_mem
        have : (q : ℕ) ≤ (p : ℕ) := Fin.le_def.mp hle
        omega
      have hgm : σ.grpMax = σ.grp L := rfl
      have hp_le_L : (p : ℕ) ≤ ps.length - 1 := by omega
      have hp_lt_L : (p : ℕ) < ps.length - 1 := by
        by_contra hge
        have hpe : (p : ℕ) = ps.length - 1 := by omega
        have hgpL : j' + 1 ≤ σ.grp p := by
          have hpeL : p = L := Fin.ext (by omega)
          rw [hpeL, ← hgm]
          exact hj
        omega
      have hp1_lt : (p : ℕ) + 1 < ps.length := by omega
      have hstep := σ.noSkip p hp1_lt
      have hp1_ge : j' + 1 ≤ σ.grp ⟨(p : ℕ) + 1, hp1_lt⟩ :=
        hp_max ⟨(p : ℕ) + 1, hp1_lt⟩ (Nat.lt_succ_self (p : ℕ))
      exact absurd ⟨⟨(p : ℕ) + 1, hp1_lt⟩, by omega⟩ hnext

/-- **One merged group (det:1151–1155):** the union of the member sets and
    the MINIMUM of the member ranks (`sInf` = the minimum; groups are
    nonempty by `grp_surj`). -/
noncomputable def mergedEntry (ps : PreSlice Q) (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) : PreEntry Q :=
  ⟨⋃ i : Fin ps.length,
    if σ.grp i = (j : ℕ) then (ps[i]'i.isLt).s else (∅ : Set Q),
   sInf {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x}⟩

/-- **`mergeSlice` (det:1151–1155):** the grouped pre-slice. -/
noncomputable def mergeSlice (ps : PreSlice Q) (σ : MergeSpec ps k) : PreSlice Q :=
  List.ofFn (mergedEntry ps σ)

lemma mergeSlice_eq (ps : PreSlice Q) (σ : MergeSpec ps k) :
    mergeSlice ps σ = List.ofFn (mergedEntry ps σ) := rfl

lemma mergeSlice_length {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    (mergeSlice ps σ).length = σ.grpMax + 1 := List.length_ofFn

/-- The merged slice's `j`-th entry is the group entry.  Takes the bound
    proof explicitly so `rw` can match the `getElem` form. -/
lemma mergeSlice_getElem {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) (hj : (j : ℕ) < (mergeSlice ps σ).length) :
    (mergeSlice ps σ)[(j : ℕ)]'hj = mergedEntry ps σ j := by
  have hjo : (j : ℕ) < (List.ofFn (mergedEntry ps σ)).length := hj
  exact List.getElem_ofFn hjo

/-- Membership in a merged group's set. -/
lemma mem_mergedEntry_s {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) (q : Q) :
    q ∈ (mergedEntry ps σ j).s ↔
      ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ q ∈ (ps[i]'i.isLt).s := by
  simp only [mergedEntry, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hmem : σ.grp i = (j : ℕ)
    · refine ⟨i, hmem, ?_⟩
      rw [if_pos hmem] at hi
      exact hi
    · rw [if_neg hmem] at hi
      exact absurd hi (by simp)
  · rintro ⟨i, hmem, hq⟩
    exact ⟨i, by rw [if_pos hmem]; exact hq⟩

/-- The merged rank of a group is one of the group's ranks (the minimum;
    groups are nonempty by `grp_surj`). -/
lemma mergedEntry_rank_mem {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) :
    ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (mergedEntry ps σ j).r = (ps[i]'i.isLt).r := by
  have hne : ({x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x} :
      Set ℕ).Nonempty := by
    obtain ⟨i, hi⟩ := σ.grp_surj _ (Nat.lt_succ_iff.mp j.isLt)
    exact ⟨(ps[i]'i.isLt).r, i, hi, rfl⟩
  have hm : sInf {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x}
      ∈ {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x} :=
    Nat.sInf_mem hne
  obtain ⟨i, hi, hr⟩ : ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧
      (ps[i]'i.isLt).r = sInf {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x} := hm
  exact ⟨i, hi, hr.symm⟩

/-- `mergeSlice` keeps entries nonempty. -/
lemma mergeSlice_keeps_nonempty {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hne : ∀ e ∈ ps, e.s.Nonempty) :
    ∀ e ∈ mergeSlice ps σ, e.s.Nonempty := by
  intro e he
  rw [mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  obtain ⟨i, hi, _⟩ := mergedEntry_rank_mem σ j
  obtain ⟨q, hq⟩ := hne _ (List.getElem_mem i.isLt)
  refine ⟨q, ?_⟩
  rw [mem_mergedEntry_s]
  exact ⟨i, hi, hq⟩

/-- `grp j ≤ grpMax`: every label is bounded by the last position's label. -/
lemma MergeSpec.grp_le_grpMax {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : σ.grp j ≤ σ.grpMax := by
  have hps := σ.ps_ne
  have hL : (ps.length - 1 : ℕ) < ps.length := by omega
  have hle : (j : ℕ) ≤ ps.length - 1 := by omega
  exact σ.mono j ⟨ps.length - 1, hL⟩ hle

/-- `mergeSlice` preserves the union of the entries' sets (each group's set
    is the union of its members' sets; the groups partition the positions —
    matches the signature used by `run_containment`). -/
lemma mergeSlice_union {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (q : Q) (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ mergeSlice ps σ, (e : PreEntry Q).s := by
  simp only [Set.mem_iUnion] at hq ⊢
  obtain ⟨e, he_mem, hq_e⟩ := hq
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
  subst hi_eq
  refine ⟨mergedEntry ps σ ⟨σ.grp ⟨i, hi⟩,
    by have h := σ.grp_le_grpMax ⟨i, hi⟩; omega⟩,
    List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
  rw [mem_mergedEntry_s]
  exact ⟨⟨i, hi⟩, rfl, hq_e⟩

/-- `mergeSlice` keeps the entries' sets pairwise disjoint (unions of
    disjoint contiguous groups). -/
lemma mergeSlice_pairwise_disjoint {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hd : ps.Pairwise (fun x y => Disjoint x.s y.s)) :
    (mergeSlice ps σ).Pairwise (fun x y => Disjoint x.s y.s) := by
  rw [mergeSlice_eq, List.pairwise_ofFn]
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro q hq hq'
  obtain ⟨im, him⟩ := mem_mergedEntry_s σ i q |>.mp hq
  obtain ⟨jm, hjm⟩ := mem_mergedEntry_s σ j q |>.mp hq'
  have hne_pos : (im : ℕ) ≠ (jm : ℕ) := by
    rintro hcon
    have him_eq : im = jm := Fin.ext hcon
    subst him_eq
    have : (j : ℕ) = (i : ℕ) := hjm.1.symm.trans him.1
    omega
  -- the pruned entries at distinct positions are disjoint
  have hdisj : Disjoint (ps[im]'im.isLt).s (ps[jm]'jm.isLt).s := by
    rcases Nat.lt_or_gt_of_ne hne_pos with hlt | hgt
    · exact List.pairwise_iff_get.mp hd ⟨im.val, im.isLt⟩ ⟨jm.val, jm.isLt⟩ hlt
    · exact Disjoint.symm
        (List.pairwise_iff_get.mp hd ⟨jm.val, jm.isLt⟩ ⟨im.val, im.isLt⟩ hgt)
  exact Set.disjoint_left.mp hdisj him.2 hjm.2

/-- (C1 consequence, det:1145–1147) a `< k` entry is alone in its group, so
    its merged entry is EXACTLY the original entry (same set, same rank). -/
lemma mergedEntry_of_lt_k {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) (l : Fin ps.length) (hlt : (ps[l]'l.isLt).r < k) :
    mergedEntry ps σ ⟨σ.grp l, by
      have hps := σ.ps_ne
      have hL : (ps.length - 1 : ℕ) < ps.length := by omega
      have hle : (l : ℕ) ≤ ps.length - 1 := by omega
      have hmono := σ.mono l ⟨ps.length - 1, hL⟩ hle
      have hgm : σ.grpMax = σ.grp ⟨ps.length - 1, hL⟩ := rfl
      omega⟩ = (ps[l]'l.isLt) := by
  have hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp l → (i : ℕ) = (l : ℕ) :=
    σ.lt_k_single l (Nat.lt_of_lt_of_le hlt hle)
  have hunion : ⋃ i : Fin ps.length,
      (if σ.grp i = σ.grp l then (ps[i]'i.isLt).s else (∅ : Set Q))
        = (ps[l]'l.isLt).s := by
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases him : σ.grp i = σ.grp l
      · rw [if_pos him] at hi
        have : i = l := Fin.ext (hsingle i him)
        subst this
        exact hi
      · rw [if_neg him] at hi
        exact absurd hi (by simp)
    · intro hq
      refine ⟨l, ?_⟩
      rw [if_pos rfl]
      exact hq
  have hset : {x | ∃ i : Fin ps.length, σ.grp i = σ.grp l ∧ (ps[i]'i.isLt).r = x}
      = {(ps[l]'l.isLt).r} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = l := Fin.ext (hsingle i hi)
      subst this
      rfl
    · rintro rfl
      exact ⟨l, rfl, rfl⟩
  rw [mergedEntry, hunion, hset, csInf_singleton]


/-! ## The slot map (M4.1–M4.3: the position shift under merge) -/

/-- **The slot map (M4.1):** each pruned-slice position lands in its group's
    merged slot — the position shift of det:1482–1490. -/
noncomputable def mergeSlotOf {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : Fin (mergeSlice ps σ).length :=
  ⟨σ.grp j, by
    have hle := σ.grp_le_grpMax j
    have hlen := mergeSlice_length (ps := ps) (k := k) σ
    omega⟩

lemma mergeSlotOf_val {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : (mergeSlotOf σ j : ℕ) = σ.grp j := rfl

/-- The slot map is monotone (group labels are). -/
lemma mergeSlotOf_le {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j j' : Fin ps.length) (hjj : (j : ℕ) ≤ (j' : ℕ)) :
    (mergeSlotOf σ j : ℕ) ≤ (mergeSlotOf σ j') :=
  σ.mono j j' hjj

/-- The slot map lands in the mergedEntry index space (the transport bridge:
    the merged slice's length is `grpMax + 1` but not whnf-reducible). -/
lemma mergeSlotOf_lt_grpMax {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : (mergeSlotOf σ j : ℕ) < σ.grpMax + 1 := by
  have hlen := mergeSlice_length (ps := ps) (k := k) σ
  have hb := (mergeSlotOf σ j).isLt
  omega

/-- **M4.2 (`< k` invariance):** a `< k` position's merged slot IS the
    position itself — C1 forces its group to be the singleton `{l}`. -/
lemma mergeSlice_get_of_lt_k {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) (l : Fin ps.length) (hlt : (ps[l]'l.isLt).r < k) :
    (mergeSlice ps σ)[mergeSlotOf σ l] = (ps[l]'l.isLt) := by
  have hbound : (mergeSlotOf σ l : ℕ) < (mergeSlice ps σ).length :=
    (mergeSlotOf σ l).isLt
  have hget := mergeSlice_getElem σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩ hbound
  exact hget.trans (mergedEntry_of_lt_k σ hle l hlt)

/-- **M4.2 (injectivity on `< k`):** distinct `< k` positions land in distinct
    slots (their merged entries are the positions themselves, whose sets are
    pairwise disjoint and nonempty). -/
lemma mergeSlotOf_inj_of_lt_k {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hpw : ps.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s))
    (hne : ∀ e ∈ ps, e.s.Nonempty)
    (j j' : Fin ps.length) (hj : (ps[j]'j.isLt).r < k)
    (hj' : (ps[j']'j'.isLt).r < k)
    (hij : (mergeSlotOf σ j : ℕ) = (mergeSlotOf σ j')) :
    (j : ℕ) = (j' : ℕ) := by
  by_contra hne_idx
  have hget := mergeSlice_get_of_lt_k σ le_rfl j hj
  have hget' := mergeSlice_get_of_lt_k σ le_rfl j' hj'
  have hentreq : (ps[j]'j.isLt) = (ps[j']'j'.isLt) := by
    have hcongr : (mergeSlice ps σ).get (mergeSlotOf σ j)
        = (mergeSlice ps σ).get (mergeSlotOf σ j') :=
      congrArg ((mergeSlice ps σ).get) (Fin.ext hij)
    have hg1 : (mergeSlice ps σ).get (mergeSlotOf σ j)
        = (mergeSlice ps σ)[mergeSlotOf σ j] := rfl
    have hg2 : (mergeSlice ps σ).get (mergeSlotOf σ j')
        = (mergeSlice ps σ)[mergeSlotOf σ j'] := rfl
    rw [← hget, ← hget', ← hg1, ← hg2, hcongr]
  have hs : (ps[j]'j.isLt).s = (ps[j']'j'.isLt).s := by rw [hentreq]
  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hp := (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hpw
      ⟨(j : ℕ), j.isLt⟩ ⟨(j' : ℕ), j'.isLt⟩ hlt
    have hg1 : (List.get ps ⟨(j : ℕ), j.isLt⟩).s = (ps[j]'j.isLt).s := rfl
    have hg2 : (List.get ps ⟨(j' : ℕ), j'.isLt⟩).s = (ps[j']'j'.isLt).s := rfl
    rw [hg1, hg2] at hp
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp hp
    rw [hs, Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem j'.isLt)).ne_empty
  · have hp := (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hpw
      ⟨(j' : ℕ), j'.isLt⟩ ⟨(j : ℕ), j.isLt⟩ hgt
    have hg1 : (List.get ps ⟨(j : ℕ), j.isLt⟩).s = (ps[j]'j.isLt).s := rfl
    have hg2 : (List.get ps ⟨(j' : ℕ), j'.isLt⟩).s = (ps[j']'j'.isLt).s := rfl
    rw [hg1, hg2] at hp
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp hp
    rw [hs, Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem j'.isLt)).ne_empty

/-- **M4.3 (the rank-`k` slot):** the merged rank of the group containing a
    rank-`k` entry is exactly `k` — every member's rank is `≥ k` (a `< k`
    member would force the group to be that member's singleton, excluding
    `l`), and `l` itself contributes rank `k`. -/
lemma mergedEntry_rank_eq_k {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (l : Fin ps.length) (hlk : (ps[l]'l.isLt).r = k) :
    (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r = k := by
  have hleB := σ.grp_le_grpMax l
  have hmem : k ∈ {x | ∃ i : Fin ps.length, σ.grp i = σ.grp l ∧ (ps[i]'i.isLt).r = x} :=
    ⟨l, rfl, hlk⟩
  have hle : (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r ≤ k := by
    unfold mergedEntry
    exact Nat.sInf_le hmem
  by_contra hcon
  have hlt : (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r < k := by omega
  have hmin : (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r
      ∈ {x | ∃ i : Fin ps.length, σ.grp i = σ.grp l ∧ (ps[i]'i.isLt).r = x} := by
    unfold mergedEntry
    have hne : ({x | ∃ i : Fin ps.length, σ.grp i = σ.grp l ∧ (ps[i]'i.isLt).r = x} :
        Set ℕ).Nonempty := ⟨k, hmem⟩
    exact Nat.sInf_mem hne
  obtain ⟨i, hi, hr⟩ := hmin
  have hsingle := σ.lt_k_single i (by omega) l hi.symm
  have hreq : (ps[l]'l.isLt).r = (ps[i]'i.isLt).r := by
    have he : ps[l]'l.isLt = ps[i]'i.isLt := by
      simp only [Fin.ext hsingle]
    rw [he]
  omega


/-- The merged rank of a group is at most each member's rank (the sInf
    lower bound) — the σ-general replacement for the identity pipeline's
    dense-rank machinery: under a coarsening merge the component's ranks are
    group infs, so rank density ("every `v < arity` is achieved") fails, but
    this monotone bound survives. -/
lemma mergedEntry_rank_le_of_grp' {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (i : Fin ps.length) (j : Fin (σ.grpMax + 1)) (hij : σ.grp i = (j : ℕ)) :
    (mergedEntry ps σ j).r ≤ (ps[i]'i.isLt).r :=
  Nat.sInf_le ⟨i, hij, rfl⟩

/-- **The σ-general rank bridge (replaces the identity pipeline's rank
    density):** a group's merged rank is `< k` iff some member's rank is
    `< k`.  Combined with `mergedEntry_rank_le_of_grp'` this says the merged
    rank sits between the group's minimum member rank and each member rank —
    exactly what the k-cut argument needs without dense rank names. -/
lemma mergedEntry_rank_lt_iff_exists_lt {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k) (j : Fin (σ.grpMax + 1)) :
    (mergedEntry ps σ j).r < k ↔
      ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r < k := by
  constructor
  · intro hlt
    obtain ⟨i, hi, hr⟩ := mergedEntry_rank_mem σ j
    exact ⟨i, hi, by rw [← hr]; exact hlt⟩
  · rintro ⟨i, hi, hlt⟩
    exact lt_of_le_of_lt (mergedEntry_rank_le_of_grp' σ i j hi) hlt


/-- **The merged ranks are pairwise distinct:** distinct groups' infs are
    ranks of disjoint positions, and the pruned ranks are pairwise distinct.
    This is the σ-general substitute for `prune_ranks_nodup` — the normalize
    machinery downstream (`normalize_rank_lt_iff`, `normalize_rank_injective`,
    the dense-rank facts) consumes it as the `h_inj` hypothesis. -/
lemma mergedEntry_rank_ne_of_ne {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i j : Fin (σ.grpMax + 1)) (hij : (i : ℕ) ≠ (j : ℕ)) :
    (mergedEntry ps σ i).r ≠ (mergedEntry ps σ j).r := by
  obtain ⟨m, hm, hr⟩ := mergedEntry_rank_mem σ i
  obtain ⟨m', hm', hr'⟩ := mergedEntry_rank_mem σ j
  intro hcon
  have hgrp : m ≠ m' := by
    intro heq
    apply hij
    rw [← hm, ← hm', heq]
  have h1 : (ps[m]'m.isLt).r = (mergedEntry ps σ i).r := hr.symm
  have h2 : (ps[m']'m'.isLt).r = (mergedEntry ps σ j).r := hr'.symm
  exact h m m' m.isLt m'.isLt (fun he => hgrp (Fin.eq_of_val_eq he))
    (h1.trans (hcon.trans h2.symm))

lemma mergeSlice_ranks_nodup {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    ((mergeSlice ps σ).map (·.r)).Nodup := by
  rw [mergeSlice_eq, List.map_ofFn, List.nodup_ofFn]
  intro i j hij
  by_contra hne
  exact absurd hij (mergedEntry_rank_ne_of_ne σ h i j (fun he => hne (Fin.ext he)))

/-- The merged rank of a `< k` position's group is the position's own rank
    (the C1 singleton's inf). -/
lemma mergedEntry_rank_eq_of_lt_k {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (l : Fin ps.length) (hlt : (ps[l]'l.isLt).r < k) :
    (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r = (ps[l]'l.isLt).r := by
  rw [mergedEntry_of_lt_k σ le_rfl l hlt]

/-! ### the identity spec (M1.4) -/

/-- The identity (Muller–Schupp) merge spec: every position is its own group
    (the finest admissible grouping — det:1260–1262). -/
def identityMergeSpec (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length) :
    MergeSpec ps k where
  ps_ne := hne
  grp := fun i => (i : ℕ)
  mono := fun _ _ h => h
  start0 := rfl
  noSkip := fun _ _ => le_rfl
  lt_k_single := fun _ _ _ h => h
  eq_k_right := fun l _ i hi hcon => by
    have : (i : ℕ) = (l : ℕ) := hcon
    omega

lemma identityMergeSpec_grpMax {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length) :
    (identityMergeSpec ps k hne).grpMax = ps.length - 1 := by rfl

/-- **The singleton-spec arity (the σ doubling route's merge side):** if the
    spec's group map is injective (every group a singleton — forced at
    `A = ∅`, where `domRank` is the default `2|Q|+1` and every entry's rank
    is below it), the merged slice has exactly `ps.length` entries: `grp i ≤ i`
    (from `start0` + `noSkip` by induction) bounds `grpMax + 1 ≤ ps.length`,
    and the injectivity gives `ps.length` distinct labels in `[0, grpMax]`,
    i.e. `ps.length ≤ grpMax + 1`. -/
lemma MergeSpec.grpMax_eq_of_injective {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hinj : ∀ i j : Fin ps.length, σ.grp i = σ.grp j → i = j) :
    σ.grpMax + 1 = ps.length := by
  classical
  -- grp i ≤ i for every i (start0 + noSkip induction; the index-Fin's proof
  -- components are canonically rebound by defeq so omega sees one atom)
  have hle : ∀ (n : ℕ) (h : n < ps.length), σ.grp ⟨n, h⟩ ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h
      have h0' : σ.grp ⟨0, h⟩ = 0 := σ.start0
      omega
    | succ m ih =>
      intro h
      have hm : m < ps.length := by omega
      have hskip' : σ.grp ⟨m + 1, h⟩ ≤ σ.grp ⟨m, hm⟩ + 1 := σ.noSkip ⟨m, hm⟩ h
      have hprev := ih hm
      omega
  -- upper bound: grpMax + 1 ≤ ps.length
  have hL : (ps.length - 1 : ℕ) < ps.length := by have := σ.ps_ne; omega
  have hup : σ.grpMax + 1 ≤ ps.length := by
    have hgm : σ.grpMax = σ.grp ⟨ps.length - 1, hL⟩ := rfl
    have hleL := hle (ps.length - 1) hL
    omega
  -- lower bound: the labels give an injection Fin ps.length → Fin (grpMax+1)
  have hinjF : Function.Injective
      (fun (i : Fin ps.length) =>
        (⟨σ.grp i, Nat.lt_succ_of_le (σ.grp_le_grpMax i)⟩ :
          Fin (σ.grpMax + 1))) := by
    intro i j hij
    have hval := congrArg Fin.val hij
    exact hinj i j hval
  have hcard := Fintype.card_le_of_injective (β := Fin (σ.grpMax + 1)) _ hinjF
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- The identity spec's merged slice IS the original slice (M1.4 — the
    regression gate for the seam integration). -/
lemma mergeSlice_identity {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length) :
    mergeSlice ps (identityMergeSpec ps k hne) = ps := by
  have hlen : (mergeSlice ps (identityMergeSpec ps k hne)).length = ps.length := by
    rw [mergeSlice_length, identityMergeSpec_grpMax]; omega
  refine List.ext_get hlen (fun j hj₁ hj₂ => ?_)
  simp only [List.get_eq_getElem] at hj₁ hj₂ ⊢
  have hjlt : (j : ℕ) < ps.length := hj₂
  rw [mergeSlice_getElem (identityMergeSpec ps k hne) ⟨j, by
    rw [identityMergeSpec_grpMax]; omega⟩ hj₁]
  simp only [mergedEntry]
  have hset : {x | ∃ i : Fin ps.length,
      (identityMergeSpec ps k hne).grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x}
      = {(ps[j]'hjlt).r} := by
    ext x
    simp only [identityMergeSpec, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = ⟨j, hjlt⟩ := Fin.ext hi
      subst this
      rfl
    · rintro rfl
      exact ⟨⟨j, hjlt⟩, rfl, rfl⟩
  have hunion : ⋃ i : Fin ps.length,
      (if (identityMergeSpec ps k hne).grp i = (j : ℕ) then (ps[i]'i.isLt).s
      else (∅ : Set Q)) = (ps[j]'hjlt).s := by
    ext q
    simp only [identityMergeSpec, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases him : (i : ℕ) = j
      · rw [if_pos him] at hi
        have : i = ⟨j, hjlt⟩ := Fin.ext him
        subst this
        exact hi
      · rw [if_neg him] at hi
        exact absurd hi (by simp)
    · intro hq
      refine ⟨⟨j, hjlt⟩, ?_⟩
      rw [if_pos rfl]
      exact hq
  rw [hunion, hset, csInf_singleton]

/-- **The admissibility of a group interval `[a, b)`** (the C1/C2 constraints
    of det:1145–1150, for the group as a whole): a `< k` member forces the
    singleton; a `= k` member must be the interval's last. -/
def GroupAdmissible (ps : PreSlice Q) (k : ℕ) (a b : ℕ) : Prop :=
  (∀ l : Fin ps.length, a ≤ (l : ℕ) → (l : ℕ) < b → (ps[l]'l.isLt).r < k → b = a + 1) ∧
  (∀ l : Fin ps.length, a ≤ (l : ℕ) → (l : ℕ) < b → (ps[l]'l.isLt).r = k → (l : ℕ) + 1 = b)

/-- The singletons are admissible. -/
lemma GroupAdmissible_singleton (ps : PreSlice Q) (k : ℕ) (a : ℕ)
    (_ha : a < ps.length) :
    GroupAdmissible ps k a (a + 1) := by
  refine ⟨?_, ?_⟩
  · intro l _ h2 _
    omega
  · intro l _ h2 _
    omega

section MaxCollapse
open Classical

/-- The end of the greedy maximal group starting at `a` (det:1264–1268
    "maximal collapse"): the largest `b ≤ ps.length` such that `[a, b)` is
    admissible. -/
noncomputable def groupEnd (ps : PreSlice Q) (k : ℕ) (a : ℕ) : ℕ :=
  Nat.findGreatest (fun b => a ≤ b ∧ GroupAdmissible ps k a b) ps.length

lemma groupEnd_le (ps : PreSlice Q) (k : ℕ) (a : ℕ) :
    groupEnd ps k a ≤ ps.length := by
  have h := (Nat.findGreatest_eq_iff (P := fun b => a ≤ b ∧ GroupAdmissible ps k a b)
    (k := ps.length) (m := groupEnd ps k a)).mp rfl
  exact h.1

/-- The characterizing spec of the greedy end: it is admissible (when
    nondegenerate) and maximal. -/
lemma groupEnd_spec (ps : PreSlice Q) (k : ℕ) (a : ℕ) :
    (groupEnd ps k a ≠ 0 → a ≤ groupEnd ps k a ∧ GroupAdmissible ps k a (groupEnd ps k a))
    ∧ ∀ n, groupEnd ps k a < n → n ≤ ps.length → ¬(a ≤ n ∧ GroupAdmissible ps k a n) := by
  have h := (Nat.findGreatest_eq_iff (P := fun b => a ≤ b ∧ GroupAdmissible ps k a b)
    (k := ps.length) (m := groupEnd ps k a)).mp rfl
  exact ⟨h.2.1, h.2.2⟩

/-- The greedy end is at least `a + 1` (the singleton group starting at `a`
    is admissible) whenever `a` is a valid position. -/
lemma groupEnd_ge_succ (ps : PreSlice Q) (k : ℕ) (a : ℕ) (ha : a < ps.length) :
    a + 1 ≤ groupEnd ps k a := by
  have hpos : 0 < groupEnd ps k a := by
    show 0 < Nat.findGreatest (fun b => a ≤ b ∧ GroupAdmissible ps k a b) ps.length
    rw [Nat.findGreatest_pos]
    exact ⟨a + 1, by omega, by omega, ⟨by omega, GroupAdmissible_singleton ps k a ha⟩⟩
  obtain ⟨h1, h2⟩ := groupEnd_spec ps k a
  obtain ⟨ha', _⟩ := h1 (Nat.ne_of_gt hpos)
  by_contra hcon
  have hmax := h2 (a + 1) (by omega) (by omega)
  exact hmax ⟨Nat.le_succ a, GroupAdmissible_singleton ps k a ha⟩

end MaxCollapse

/-- The greedy ends-sequence: `e₀ = 0`, `e_{j+1} = groupEnd eⱼ` — the
    maximal-collapse interval boundaries (det:1264–1268). -/
noncomputable def maxEnds (ps : PreSlice Q) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => groupEnd ps k (maxEnds ps k j)

lemma maxEnds_le {ps : PreSlice Q} {k : ℕ} (j : ℕ) :
    maxEnds ps k j ≤ ps.length := by
  induction j with
  | zero => simp only [maxEnds]; omega
  | succ j ih =>
    show groupEnd ps k (maxEnds ps k j) ≤ ps.length
    exact groupEnd_le ps k _

/-- Once the sequence reaches `ps.length` it stays there. -/
lemma maxEnds_eq_len {ps : PreSlice Q} {k : ℕ} {j : ℕ}
    (h : maxEnds ps k j = ps.length) : maxEnds ps k (j + 1) = ps.length := by
  show groupEnd ps k (maxEnds ps k j) = ps.length
  rw [h]
  by_cases h0 : ps.length = 0
  · have := groupEnd_le ps k ps.length
    omega
  · obtain ⟨h1, h2⟩ := groupEnd_spec ps k ps.length
    have hne0 : groupEnd ps k ps.length ≠ 0 := by
      intro hcon
      have hcontra := h2 ps.length (by rw [hcon]; exact Nat.pos_of_ne_zero h0)
        (Nat.le_refl _)
        ⟨Nat.le_refl _, by
          constructor <;> intro l _ h3 _ <;> omega⟩
      exact hcontra
    obtain ⟨hge, _⟩ := h1 hne0
    have hle := groupEnd_le ps k ps.length
    omega

/-- The ends grow strictly until reaching `ps.length`. -/
lemma maxEnds_ge {ps : PreSlice Q} {k : ℕ} (_hne : 0 < ps.length) (j : ℕ) :
    min j ps.length ≤ maxEnds ps k j := by
  induction j with
  | zero => simp only [maxEnds]; exact min_le_left _ _
  | succ j ih =>
    rcases Nat.lt_or_ge (maxEnds ps k j) ps.length with hlt | hge
    · have h1 := groupEnd_ge_succ ps k (maxEnds ps k j) hlt
      have hj : j < ps.length := by
        rcases Nat.lt_or_ge j ps.length with hjlt | hjge
        · exact hjlt
        · rw [min_eq_right hjge] at ih
          omega
      have hjle : j ≤ maxEnds ps k j := by
        rw [min_eq_left (Nat.le_of_lt hj)] at ih
        exact ih
      have h1' : maxEnds ps k j + 1 ≤ maxEnds ps k (j + 1) := h1
      rw [min_eq_left (show j + 1 ≤ ps.length from hj)]
      omega
    · have hflat := maxEnds_eq_len (Nat.le_antisymm (maxEnds_le j) hge)
      rw [hflat]
      exact min_le_right _ _

lemma maxEnds_len_of_ge {ps : PreSlice Q} {k : ℕ} {j : ℕ}
    (h : ps.length ≤ j) : maxEnds ps k j = ps.length := by
  rcases Nat.eq_zero_or_pos ps.length with h0 | hpos
  · rw [h0]
    have hle : maxEnds ps k j ≤ ps.length := maxEnds_le j
    omega
  · have hge : min j ps.length ≤ maxEnds ps k j := maxEnds_ge hpos j
    rw [min_eq_right h] at hge
    exact Nat.le_antisymm (maxEnds_le j) hge

/-- Witness for the greedy label's `Nat.find`: the interval past the last
    end contains every position. -/
lemma maxEnds_find_witness {ps : PreSlice Q} {k : ℕ} (_hne : 0 < ps.length)
    (i : Fin ps.length) : ∃ n, (i : ℕ) < maxEnds ps k (n + 1) :=
  ⟨ps.length, by rw [maxEnds_len_of_ge (Nat.le_succ ps.length)]; exact i.isLt⟩

/-- The greedy group label: the LEAST interval index `j` whose end `e_{j+1}`
    exceeds `i` — equivalently, the index of the interval containing `i`. -/
noncomputable def maxGrp (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length)
    (i : Fin ps.length) : ℕ :=
  @Nat.find (fun n => (i : ℕ) < maxEnds ps k (n + 1)) _ (maxEnds_find_witness hne i)

lemma maxGrp_spec_lt {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := by
  rw [maxGrp]
  exact Nat.find_spec (maxEnds_find_witness hne i)

lemma maxGrp_spec_ge {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) : maxEnds ps k (maxGrp ps k hne i) ≤ (i : ℕ) := by
  by_cases h0 : maxGrp ps k hne i = 0
  · rw [h0]
    have hz : maxEnds ps k 0 = 0 := rfl
    omega
  · have hpos : 0 < maxGrp ps k hne i := by omega
    have h1le : 1 ≤ maxGrp ps k hne i := by omega
    have hmgrfl : maxGrp ps k hne i = Nat.find (maxEnds_find_witness hne i) := rfl
    have hmin := @Nat.find_min (fun n => (i : ℕ) < maxEnds ps k (n + 1)) _
      (maxEnds_find_witness hne i) (maxGrp ps k hne i - 1) (by omega)
    rw [Nat.sub_add_cancel h1le] at hmin
    have hlt : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
    omega

lemma maxEnds_mono {ps : PreSlice Q} {k : ℕ} (_hne : 0 < ps.length) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → maxEnds ps k a ≤ maxEnds ps k b := by
  intro b hab
  induction b with
  | zero =>
    rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge (maxEnds ps k b) ps.length with hlt | hge
    · have h1 : maxEnds ps k b + 1 ≤ maxEnds ps k (b + 1) :=
        groupEnd_ge_succ ps k (maxEnds ps k b) hlt
      have hle : maxEnds ps k b ≤ ps.length := maxEnds_le b
      rcases Nat.lt_or_ge a (b + 1) with hlt2 | heq
      · have hle2 : maxEnds ps k a ≤ maxEnds ps k b := ih (by omega)
        omega
      · rw [Nat.le_antisymm hab heq]
    · have hflat := maxEnds_eq_len (Nat.le_antisymm (maxEnds_le b) hge)
      have hle : maxEnds ps k b ≤ ps.length := maxEnds_le b
      rcases Nat.lt_or_ge a (b + 1) with hlt2 | heq
      · have hle2 : maxEnds ps k a ≤ maxEnds ps k b := ih (by omega)
        omega
      · rw [Nat.le_antisymm hab heq]

lemma maxGrp_le_of {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) (h : (i : ℕ) + 1 < ps.length) (m : ℕ)
    (hm : (i : ℕ) + 1 < maxEnds ps k (m + 1)) :
    maxGrp ps k hne ⟨(i : ℕ) + 1, h⟩ ≤ m := by
  rw [maxGrp, Nat.find_le_iff]
  exact ⟨m, Nat.le_refl _, hm⟩

/-- The defining characterization: `maxGrp i = j` iff `i` lies in the j-th
    interval `[e_j, e_{j+1})`. -/
lemma maxGrp_charac {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) (j : ℕ) :
    maxGrp ps k hne i = j ↔ maxEnds ps k j ≤ (i : ℕ) ∧ (i : ℕ) < maxEnds ps k (j + 1) := by
  constructor
  · intro h
    subst h
    refine ⟨?_, maxGrp_spec_lt hne i⟩
    by_cases h0 : maxGrp ps k hne i = 0
    · rw [h0]
      have hz : maxEnds ps k 0 = 0 := rfl
      omega
    · have hpos : 0 < maxGrp ps k hne i := by omega
      have h1le : 1 ≤ maxGrp ps k hne i := by omega
      have hmgrfl : maxGrp ps k hne i = Nat.find (maxEnds_find_witness hne i) := rfl
      have hmin := @Nat.find_min (fun n => (i : ℕ) < maxEnds ps k (n + 1)) _
        (maxEnds_find_witness hne i) (maxGrp ps k hne i - 1) (by omega)
      rw [Nat.sub_add_cancel h1le] at hmin
      have hlt : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
      omega
  · rintro ⟨h1, h2⟩
    rw [maxGrp, Nat.find_eq_iff]
    refine ⟨h2, ?_⟩
    intro m hm
    have hme : maxEnds ps k (m + 1) ≤ maxEnds ps k j :=
      maxEnds_mono hne (m + 1) j (by omega)
    have hlt : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
    omega

lemma maxGrp_zero {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) (hi : (i : ℕ) = 0) : maxGrp ps k hne i = 0 := by
  have hifin : i = ⟨0, hne⟩ := Fin.ext hi
  rw [hifin]
  rw [maxGrp, Nat.find_eq_iff]
  refine ⟨?_, ?_⟩
  · show (0 : ℕ) < groupEnd ps k 0
    have hge := groupEnd_ge_succ ps k 0 hne
    omega
  · intro m hm
    omega

/-- **The maximal-collapse `MergeSpec` (det:1264–1268):** the greedy coarsest
    admissible grouping — each interval extends as far as C1/C2 allow. -/
noncomputable def maxCollapseSpec (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length) :
    MergeSpec ps k where
  ps_ne := hne
  grp := fun i => maxGrp ps k hne i
  mono := fun i j hij => by
    by_contra hcon
    have h1 : maxEnds ps k (maxGrp ps k hne i) ≤ (i : ℕ) := maxGrp_spec_ge hne i
    have h2 : (j : ℕ) < maxEnds ps k (maxGrp ps k hne j + 1) := maxGrp_spec_lt hne j
    have hme : maxEnds ps k (maxGrp ps k hne j + 1)
        ≤ maxEnds ps k (maxGrp ps k hne i) :=
      maxEnds_mono hne (maxGrp ps k hne j + 1) (maxGrp ps k hne i) (by omega)
    omega
  start0 := maxGrp_zero hne _ rfl
  noSkip := fun i h => by
    show maxGrp ps k hne ⟨(i : ℕ) + 1, h⟩ ≤ maxGrp ps k hne i + 1
    by_cases hlt : (i : ℕ) + 1 < maxEnds ps k (maxGrp ps k hne i + 1)
    · exact Nat.le_trans (maxGrp_le_of hne i h _ hlt) (Nat.le_succ _)
    · have hspec : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
      have hcap : maxEnds ps k (maxGrp ps k hne i + 1) ≤ ps.length :=
        maxEnds_le (maxGrp ps k hne i + 1)
      have hi1 : maxEnds ps k (maxGrp ps k hne i + 1) = (i : ℕ) + 1 := by omega
      have hpos : maxEnds ps k (maxGrp ps k hne i + 1) < ps.length := by
        rw [hi1]
        have him := i.isLt
        omega
      have hg : maxEnds ps k (maxGrp ps k hne i + 1) + 1
          ≤ maxEnds ps k (maxGrp ps k hne i + 2) :=
        groupEnd_ge_succ ps k (maxEnds ps k (maxGrp ps k hne i + 1)) hpos
      have hg' : maxEnds ps k (maxGrp ps k hne i + 1 + 1)
          ≥ maxEnds ps k (maxGrp ps k hne i + 1) + 1 := hg
      exact maxGrp_le_of hne i h _ (by omega)
  lt_k_single := fun l hlt i hi => by
    have hne0 : maxEnds ps k (maxGrp ps k hne l + 1) ≠ 0 := by
      have hlt2 : (l : ℕ) < maxEnds ps k (maxGrp ps k hne l + 1) := maxGrp_spec_lt hne l
      omega
    obtain ⟨h1, _⟩ := groupEnd_spec ps k (maxEnds ps k (maxGrp ps k hne l))
    obtain ⟨hge, hadm⟩ := h1 hne0
    obtain ⟨hc1, _⟩ := hadm
    have hsingle : maxEnds ps k (maxGrp ps k hne l + 1)
        = maxEnds ps k (maxGrp ps k hne l) + 1 :=
      hc1 l (maxGrp_spec_ge hne l) (maxGrp_spec_lt hne l) hlt
    obtain ⟨hi1, hi2⟩ := (maxGrp_charac hne i (maxGrp ps k hne l)).mp hi
    have hl_mem : maxEnds ps k (maxGrp ps k hne l) ≤ (l : ℕ) := maxGrp_spec_ge hne l
    have hl_lt : (l : ℕ) < maxEnds ps k (maxGrp ps k hne l + 1) := maxGrp_spec_lt hne l
    have hiA : (i : ℕ) ≤ maxEnds ps k (maxGrp ps k hne l) := by omega
    have hlA : (l : ℕ) ≤ maxEnds ps k (maxGrp ps k hne l) := by omega
    omega
  eq_k_right := fun l hlk i hi => by
    by_contra hcon
    have hne0 : maxEnds ps k (maxGrp ps k hne l + 1) ≠ 0 := by
      have hlt2 : (l : ℕ) < maxEnds ps k (maxGrp ps k hne l + 1) := maxGrp_spec_lt hne l
      omega
    obtain ⟨h1, _⟩ := groupEnd_spec ps k (maxEnds ps k (maxGrp ps k hne l))
    obtain ⟨hge, hadm⟩ := h1 hne0
    obtain ⟨_, hc2⟩ := hadm
    have hlast : (l : ℕ) + 1 = maxEnds ps k (maxGrp ps k hne l + 1) :=
      hc2 l (maxGrp_spec_ge hne l) (maxGrp_spec_lt hne l) hlk
    obtain ⟨hi1, hi2⟩ := (maxGrp_charac hne i (maxGrp ps k hne l)).mp hcon
    have hl_mem : maxEnds ps k (maxGrp ps k hne l) ≤ (l : ℕ) := maxGrp_spec_ge hne l
    omega

/-- **A merge strategy (det:1128–1133):** `merge` is nondeterministic; a
    strategy fixes one admissible grouping per transition.  The choice may
    depend on the pruned slice, the transition's dominating rank `k`, and
    the green set `G` (the Safra-style subtree collapse needs `G`,
    det:1273–1281). -/
structure MergeStrategy (Q : Type*) where
  choose : (ps : PreSlice Q) → (k : ℕ) → (G : Set ℕ) → 0 < ps.length →
    MergeSpec ps k

/-- The identity (Muller–Schupp) strategy: singleton groups (det:1260–1262). -/
def identityMergeStrategy (Q : Type*) : MergeStrategy Q where
  choose ps _ _ hne := identityMergeSpec ps _ hne

/-- The maximal-collapse strategy (det:1264–1268): the greedy coarsest
    admissible grouping. -/
noncomputable def maxCollapseStrategy (Q : Type*) : MergeStrategy Q where
  choose ps k _ hne := maxCollapseSpec ps k hne

/-! ## Tree-preserving `normalize` (det:434–443)

Flat `mergeSort`-then-renumber REORDERS the tuple, which det:434–443 does NOT
permit (`t' := tilde{t}` is fixed; only `α'` is reranked to a compact
order-respecting bijection). Sorting would also flatten the rank tree
(`parent = none` → singleton profiles), which breaks the `hmono` argument.
`normalize` therefore KEEPS the post-prune slot order and only reranks to a
dense, order-respecting bijection (ties broken by position), preserving the
rank tree. This is the variant used by `macroTransition`. -/

/-- **Tree-preserving `normalize`** (det:434–443): keep the tuple order
    (`t' := tilde{t}`, NOT reordered) and rerank to a compact order-respecting
    bijection `α'`, ties broken by position. The new rank of position `i` is
    `(# entries with rank < ps[i].r) + (# entries at positions < i with rank = ps[i].r)`
    — the 0-indexed dense rank with position tie-break, a bijection `0..n-1`
    respecting the post-prune rank preorder. This PRESERVES the rank tree (parent
    `↑(i) = nearest j>i with rank j < rank i` stays non-trivial → multi-element
    rank-profiles), unlike a sort-and-renumber variant. -/
def normalize (ps : PreSlice Q) : PreSlice Q :=
  ps.mapIdx fun (i : ℕ) (e : PreEntry Q) =>
    ⟨e.s, (ps.filter (fun e' => e'.r < e.r)).length
        + ((ps.take i).filter (fun e' => e'.r = e.r)).length⟩
/-- General `.s`-preservation for `mapIdx`-based reranking: for ANY rank function
    `f`, `(l.mapIdx (fun i e => ⟨e.s, f i e⟩)).map (·.s) = l.map (·.s)`. -/
private lemma mapIdx_preserves_s (l : List (PreEntry Q)) (f : ℕ → PreEntry Q → ℕ) :
    (l.mapIdx (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, f i e⟩ : PreEntry Q))).map (·.s) = l.map (·.s) := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih =>
    have h_tail : (as.mapIdx (fun (i : ℕ) (e : PreEntry Q) =>
        (⟨e.s, f (i + 1) e⟩ : PreEntry Q))).map (·.s) = as.map (·.s) :=
      ih (fun (i : ℕ) (e : PreEntry Q) => f (i + 1) e)
    simp only [List.mapIdx_cons, List.map_cons, h_tail]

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
    signature used by `run_containment`). -/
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
        simp [  hlt]
      have h2 : (hd :: tl).filter (fun e => e.r = r) = tl.filter (fun e => e.r = r) := by
        simp [  heq]
      rw [h1, h2, List.length_cons, List.length_cons]
      omega
    · by_cases heq : hd.r = r
      · have h1 : (hd :: tl).filter (fun e => e.r < r) = tl.filter (fun e => e.r < r) := by
          simp [  hlt]
        have h2 : (hd :: tl).filter (fun e => e.r = r) = hd :: tl.filter (fun e => e.r = r) := by
          simp [  heq]
        rw [h1, h2, List.length_cons, List.length_cons]
        omega
      · have h1 : (hd :: tl).filter (fun e => e.r < r) = tl.filter (fun e => e.r < r) := by
          simp [  hlt]
        have h2 : (hd :: tl).filter (fun e => e.r = r) = tl.filter (fun e => e.r = r) := by
          simp [  heq]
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

/-- **Dense rank = pruned rank below k** (k-never-red engine): in a pruned
    slice with pairwise-distinct ranks, if ≥ k entries have rank < k
    (hfrozen) and every component rank value below k is present in the
    slice (the `rank_lt_k_in_slice` value-survival), then for any slot with
    pruned rank r < k, `normalize` assigns dense rank EXACTLY r — the
    rerank is the identity on the <k block.  (Proof: the #smaller-count is
    exactly r: all of 0..r-1 present by surjectivity, distinctness bars
    anything else below r; the tie term is 0.) -/
lemma normalize_dense_rank_eq_of_lt_k (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length)
    (h_val : ∀ v : ℕ, v < (ps[i]'hi).r → v ∈ ps.map (·.r)) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r = (ps[i]'hi).r := by
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'hi).r with hr_def
  -- the two counting terms
  set a := (ps.filter (fun e' => e'.r < r)).length with ha_def
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length with hb_def
  -- tie term b = 0 (distinct ranks; only slot i has rank r, and it is not in take i)
  have h_b_eq_zero : b = 0 := by
    by_contra hne
    have h_pos : 0 < b := by omega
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
        have : j < (ps.take i).length := hj_lt
        rw [List.length_take] at this
        omega
      exact h_inj j i hj_lt_ps hi (by omega) h_j_r
  -- the below-count a = r exactly: (≤) nodup-bounded; (≥) all values 0..r-1 present
  -- a ≤ r: pigeonhole (mirror of normalize_dense_rank_le's proof, :808-840)
  have h_a_le : a ≤ r := by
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
  -- a ≥ r: every value v < r is present (h_val via r < k) → range r ⊆ toFinset
  have h_a_ge : r ≤ a := by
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
    have h_sup : Finset.range r ⊆ ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      have h_v_in : v ∈ ps.map (·.r) := h_val v (by omega)
      obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp h_v_in
      have h_e_filter : e ∈ ps.filter (fun e' => e'.r < r) := by
        rw [List.mem_filter]
        constructor
        · exact he_mem
        · rw [he_r]
          exact decide_eq_true_iff.mpr (by omega)
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨e, h_e_filter, he_r⟩
    have h_cardge := Finset.card_le_card h_sup
    rw [h_card, Finset.card_range] at h_cardge
    rw [List.length_map] at h_cardge
    exact h_cardge
  -- conclude: dense rank of slot i = a + b = r + 0 = r
  omega
/-- A `Nodup` list of naturals all `< r`, with `k < r` not in the list, has
    length `≤ r - 1` (pigeonhole: `{0, …, r-1} \ {k}` has `r-1` elements). -/
lemma List.length_le_of_nodup_bounded_missing (l : List ℕ) (h_nodup : l.Nodup)
    (h_bound : ∀ x ∈ l, x < r) (hk_lt : k < r) (hk_notin : k ∉ l) :
    l.length ≤ r - 1 := by
  classical
  have h_toFinset_card : l.toFinset.card = l.length := List.toFinset_card_of_nodup h_nodup
  have h_subset : l.toFinset ⊆ (Finset.range r).erase k := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_range]
    have hx_mem : x ∈ l := List.mem_toFinset.mp hx
    have hx_ne_k : x ≠ k := by intro h; subst h; exact hk_notin hx_mem
    have hx_lt : x < r := h_bound x hx_mem
    exact ⟨hx_ne_k, hx_lt⟩
  have h_card : ((Finset.range r).erase k).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk_lt), Finset.card_range]
  calc l.length = l.toFinset.card := h_toFinset_card.symm
    _ ≤ ((Finset.range r).erase k).card := Finset.card_le_card h_subset
    _ = r - 1 := h_card

/-- **Gap-closing (strict dense-rank decrease when a rank is missing).**
    If the pre-slice has pairwise-distinct ranks (each `< ps.length`), entry `i`
    has rank `r`, and a rank `k < r` is NOT present in the slice, then the dense
    rank assigned by `normalize` to entry `i` is strictly `< r` (the gap at `k`
    is closed). Key lemma for the k-never-red argument (det:1529–1531). -/
-- (B5 in PLAN.md: the shift fact — no length-bound hypothesis needed; the
-- counting `List.length_le_of_nodup_bounded_missing` only uses distinctness
-- and the missing value, so this applies to pruned slices whose values may
-- exceed the slice length, e.g. fresh left-child ranks.)
lemma normalize_dense_rank_strictly_lt_of_missing (ps : PreSlice Q)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r)
    (i : ℕ) (hi : i < ps.length) (r : ℕ) (hir : (ps[i]'hi).r = r)
    (k : ℕ) (hk_lt : k < r) (hk_missing : k ∉ ps.map (·.r)) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r < r := by
  simp only [normalize, List.getElem_mapIdx]
  -- The simp produces a goal with `ps[i].r`; rewrite it to `r` via `hir`.
  conv_lhs => rw [show (ps[i]'hi).r = r from hir]
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  -- Distinct ranks → only ps[i] has rank r, and ps[i] ∉ ps.take i → b = 0.
  have h_b_zero : b = 0 := by
    unfold b
    by_contra hpos
    have h_pos : 0 < b := by omega
    have h_filter_ne : (ps.take i).filter (fun e' => e'.r = r) ≠ [] := by
      by_contra hnil
      have : ((ps.take i).filter (fun e' => e'.r = r)).length = 0 := by rw [hnil]; simp
      omega
    obtain ⟨e', he'_mem⟩ := List.exists_mem_of_ne_nil _ h_filter_ne
    have he'_filter : e' ∈ (ps.take i).filter (fun e' => e'.r = r) := he'_mem
    obtain ⟨he'_in_take, he'_r⟩ := List.mem_filter.mp he'_filter
    have he'_r' : e'.r = r := decide_eq_true_iff.mp he'_r
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_in_take
    have hj_lt_ps : j < ps.length := by
      have : j < (ps.take i).length := hj_lt
      rw [List.length_take] at this; omega
    have h_j_r : (ps[j]'hj_lt_ps).r = r := by
      have h_take_eq : (ps.take i)[j]'hj_lt = ps[j]'hj_lt_ps := by simp [List.getElem_take]
      rw [← h_take_eq, hj_eq]; exact he'_r'
    have h_j_ne_i : j ≠ i := by
      have h_take_le : (ps.take i).length ≤ i := List.length_take_le i ps
      have h_j_lt_i : j < i := by
        have : j < (ps.take i).length := hj_lt
        rw [List.length_take] at this; omega
      omega
    have hcon := h_inj j i hj_lt_ps hi h_j_ne_i
    rw [h_j_r, hir] at hcon; exact hcon rfl
  -- dense rank = a + 0 = a = #{e' : e'.r < r}. Bound a ≤ r - 1.
  have h_a_le : a ≤ r - 1 := by
    -- The ranks < r present in ps are distinct (h_inj) values in {0,...,r-1},
    -- with k (< r) absent (hk_missing). So at most r-1 of them.
    have hlen : (ps.map (·.r)).length = ps.length := by simp
    have h_rank_nodup : (ps.map (·.r)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro j k' h_eq
      have h_i_lt : (↑j : ℕ) < ps.length := by rw [← hlen]; exact j.is_lt
      have h_j_lt : (↑k' : ℕ) < ps.length := by rw [← hlen]; exact k'.is_lt
      have h_ranks : (ps[↑j]'h_i_lt).r = (ps[↑k']'h_j_lt).r := by
        have h1 : (ps.map (·.r))[↑j]'(j.is_lt) = (ps[↑j]'h_i_lt).r := by simp
        have h2 : (ps.map (·.r))[↑k']'(k'.is_lt) = (ps[↑k']'h_j_lt).r := by simp
        rw [← h1, ← h2]; exact h_eq
      by_contra h_ne
      have h_val_ne : (↑j : ℕ) ≠ (↑k' : ℕ) := fun h => h_ne (Fin.eq_of_val_eq h)
      exact absurd h_ranks (h_inj ↑j ↑k' h_i_lt h_j_lt h_val_ne)
    have h_filter_ranks_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
      h_rank_nodup.sublist (List.Sublist.map (·.r) (List.filter_sublist : (ps.filter _).Sublist ps))
    have h_all_lt : ∀ x ∈ (ps.filter (fun e' => e'.r < r)).map (·.r), x < r := by
      intro x hx
      obtain ⟨e, he_filter, he_x⟩ := List.mem_map.mp hx
      rw [← he_x]
      exact decide_eq_true_iff.mp (List.mem_filter.mp he_filter).2
    have h_k_notin : k ∉ (ps.filter (fun e' => e'.r < r)).map (·.r) := by
      intro hx
      obtain ⟨e, he_filter, he_x⟩ := List.mem_map.mp hx
      have he_mem : e ∈ ps := (List.mem_filter.mp he_filter).1
      exact hk_missing (by simp only [List.mem_map]; exact ⟨e, he_mem, he_x⟩)
    unfold a
    -- (ps.filter ...).length = ((ps.filter ...).map .r).length (map preserves length)
    have h_map_len : ((ps.filter (fun e' => e'.r < r)).map (·.r)).length =
        (ps.filter (fun e' => e'.r < r)).length := by simp [List.length_map]
    rw [← h_map_len]
    exact List.length_le_of_nodup_bounded_missing _ h_filter_ranks_nodup h_all_lt hk_lt h_k_notin
  -- dense rank = a + b, with b = 0 and a ≤ r - 1 and 0 < r (from hk_lt).
  have hr_pos : 0 < r := by omega
  have h_b0 : b = 0 := h_b_zero
  have h_a' : a ≤ r - 1 := h_a_le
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
        simp [  h1]
      have h_in : hd.r < rk := by omega
      have h3 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
        simp [  h_in]
      have hne : ¬ hd.r = rj := by omega
      have h4 : (hd :: tl).filter (fun e => e.r = rj) = tl.filter (fun e => e.r = rj) := by
        simp [  hne]
      rw [h2, h3, h4, List.length_cons, List.length_cons]; omega
    · by_cases h2 : hd.r = rj
      · have h_in : hd.r < rk := by omega
        have h3 : (hd :: tl).filter (fun e => e.r < rj) = tl.filter (fun e => e.r < rj) := by
          simp [  h1]
        have h4 : (hd :: tl).filter (fun e => e.r = rj) = hd :: tl.filter (fun e => e.r = rj) := by
          simp [  h2]
        have h5 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
          simp [  h_in]
        rw [h3, h4, h5, List.length_cons, List.length_cons]; omega
      · have h3 : (hd :: tl).filter (fun e => e.r < rj) = tl.filter (fun e => e.r < rj) := by
          simp [  h1]
        have h4 : (hd :: tl).filter (fun e => e.r = rj) = tl.filter (fun e => e.r = rj) := by
          simp [  h2]
        by_cases h5 : hd.r < rk
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6, List.length_cons]; omega
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6]; omega

open Classical in
/-- **The frozen-count pigeonhole:** if every value `v < k` occurs as a rank
    and the ranks are pairwise distinct, then at least `k` entries have rank
    `< k` — the `hfrozen` hypothesis-form the dense-rank lemmas consume. -/
lemma filter_lt_length_ge_of_dense {ps : PreSlice Q} (k : ℕ)
    (h_nodup : (ps.map (·.r)).Nodup)
    (h_val : ∀ v : ℕ, v < k → v ∈ ps.map (·.r)) :
    k ≤ (ps.filter (fun e => e.r < k)).length := by
  have hsub : (ps.filter (fun e => e.r < k)).Sublist ps := List.filter_sublist
  have hnodup : ((ps.filter (fun e => e.r < k)).map (·.r)).Nodup :=
    h_nodup.sublist (List.Sublist.map (·.r) hsub)
  have hcard : ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      = ((ps.filter (fun e => e.r < k)).map (·.r)).length :=
    List.toFinset_card_of_nodup hnodup
  have hrange : Finset.range k ⊆
      ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp (h_val v (by omega))
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨e, List.mem_filter.mpr ⟨he_mem, ?_⟩, he_r⟩
    rw [he_r]
    exact decide_eq_true_iff.mpr (by omega)
  have hle := Finset.card_le_card hrange
  rw [hcard, Finset.card_range] at hle
  rw [List.length_map] at hle
  exact hle

open Classical in
/-- **The σ-general count-equality (M4.4b's bridge):** a `< k` position's
    dense rank is the same in the merged-normalized and the plain normalize
    outputs.  All `< k` groups are C1-singletons (so each `< k` rank is its
    group's inf) and every `≥ k` group-inf stays `≥ k`, so the ranks counted
    below a `< k` rank coincide.  Consequently the `< k` rank-values — hence
    the k-cuts — are identical between the identity and σ pipelines. -/
lemma mergeSlice_dense_rank_eq_of_lt_k {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length)
    (h_val : ∀ v : ℕ, v < (ps[i]'hi).r → v ∈ ps.map (·.r))
    (hik : (ps[i]'hi).r < k) :
    ((normalize (mergeSlice ps σ))[(σ.grp ⟨i, hi⟩ : ℕ)]'
      (by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨i, hi⟩))).r
      = ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r := by
  have hbm : (σ.grp ⟨i, hi⟩ : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]
    exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨i, hi⟩)
  -- the merged slice's rank-injectivity in the ℕ-getElem form
  have h_inj_m : ∀ (a b : ℕ) (ha : a < (mergeSlice ps σ).length)
      (hb : b < (mergeSlice ps σ).length), a ≠ b →
      ((mergeSlice ps σ)[a]'ha).r ≠ ((mergeSlice ps σ)[b]'hb).r := by
    intro a b ha hb hab hcon
    have hbg : (mergeSlice ps σ).length = σ.grpMax + 1 := mergeSlice_length σ
    have hA : a < σ.grpMax + 1 := by rw [hbg] at ha; exact ha
    have hB : b < σ.grpMax + 1 := by rw [hbg] at hb; exact hb
    have hfin := mergedEntry_rank_ne_of_ne σ h_inj ⟨a, hA⟩ ⟨b, hB⟩ hab
    rw [mergeSlice_getElem σ ⟨a, hA⟩ ha, mergeSlice_getElem σ ⟨b, hB⟩ hb] at hcon
    exact hfin hcon
  -- every value below the slot's rank is a merged rank (it is a <k pruned
  -- rank — below r < k — hence its own singleton group's inf)
  have h_val_m : ∀ v : ℕ, v < (ps[i]'hi).r → v ∈ (mergeSlice ps σ).map (·.r) := by
    intro v hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp (h_val v hv)
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp he_mem
    have hmv : (ps[(⟨m, hm⟩ : Fin ps.length)]'hm).r = v := by
      rw [← hm_eq] at he_r; exact he_r
    have hinf := mergedEntry_rank_eq_of_lt_k σ ⟨m, hm⟩
      (by rw [hmv]; omega)
    refine List.mem_map.mpr ⟨mergedEntry ps σ ⟨σ.grp ⟨m, hm⟩,
      mergeSlotOf_lt_grpMax σ ⟨m, hm⟩⟩, ?_, ?_⟩
    · rw [mergeSlice_eq]; exact List.mem_ofFn.mpr ⟨_, rfl⟩
    · exact hinf.trans hmv
  -- the group of i is the singleton {i}, so its merged rank is (ps[i]).r < k
  have hget_eq_entry : (mergeSlice ps σ)[(σ.grp ⟨i, hi⟩ : ℕ)]'hbm
      = mergedEntry ps σ ⟨σ.grp ⟨i, hi⟩, mergeSlotOf_lt_grpMax σ ⟨i, hi⟩⟩ :=
    mergeSlice_getElem σ ⟨σ.grp ⟨i, hi⟩, mergeSlotOf_lt_grpMax σ ⟨i, hi⟩⟩ hbm
  have hmg_r : ((mergeSlice ps σ)[(σ.grp ⟨i, hi⟩ : ℕ)]'hbm).r = (ps[i]'hi).r := by
    rw [hget_eq_entry, mergedEntry_rank_eq_of_lt_k σ ⟨i, hi⟩ hik]
    rfl
  have h_val_m' : ∀ v : ℕ,
      v < ((mergeSlice ps σ)[(σ.grp ⟨i, hi⟩ : ℕ)]'hbm).r →
      v ∈ (mergeSlice ps σ).map (·.r) := by
    rw [hmg_r]; exact h_val_m
  have hmerged := normalize_dense_rank_eq_of_lt_k (mergeSlice ps σ) h_inj_m
    (σ.grp ⟨i, hi⟩) hbm h_val_m'
  have hplain := normalize_dense_rank_eq_of_lt_k ps h_inj i hi h_val
  rw [hmerged, hmg_r, hplain]

open Classical in
/-- **The per-step `< k` transport (M4.4b):** a `< k` position's entry
    survives the merge-normalize pipeline with its set preserved exactly and
    its dense rank unchanged — the form the engine's position-map transport
    composes with (the σ-component's `< k` region coincides with the identity
    pipeline's). -/
lemma mergeSlice_trans_lt_k_get {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (p : ℕ) (hp : p < ps.length) (hpk : (ps[p]'hp).r < k)
    (h_val : ∀ v : ℕ, v < (ps[p]'hp).r → v ∈ ps.map (·.r)) :
    ((normalize (mergeSlice ps σ))[(σ.grp ⟨p, hp⟩ : ℕ)]'
      (by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨p, hp⟩))).s
      = (ps[p]'hp).s
    ∧ ((normalize (mergeSlice ps σ))[(σ.grp ⟨p, hp⟩ : ℕ)]'
      (by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨p, hp⟩))).r
      = ((normalize ps)[p]'(by rw [normalize_length ps]; exact hp)).r := by
  have hbmg : (σ.grp ⟨p, hp⟩ : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]
    exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨p, hp⟩)
  have hbm : (σ.grp ⟨p, hp⟩ : ℕ) < (normalize (mergeSlice ps σ)).length := by
    rw [normalize_length]; exact hbmg
  refine ⟨?_, ?_⟩
  · -- the set part: normalize keeps .s positionwise, the merged slot's set is
    -- the <k position's set (C1 singleton)
    have h1 := normalize_get_s (mergeSlice ps σ) (σ.grp ⟨p, hp⟩) hbmg
    have h2 := mergeSlice_getElem σ ⟨σ.grp ⟨p, hp⟩, by
      rw [mergeSlice_length] at hbmg; exact hbmg⟩ hbmg
    have h3 := mergedEntry_of_lt_k σ le_rfl ⟨p, hp⟩ hpk
    exact h1.trans ((congrArg (fun e => (e : PreEntry Q).s) h2).trans
      (congrArg (fun e => (e : PreEntry Q).s) h3))
  · -- the rank part: the count-equality
    exact mergeSlice_dense_rank_eq_of_lt_k σ h_inj p hp h_val hpk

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
    simp [  hir]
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

/-- **Dense rank = count of smaller pruned ranks** (k-never-red count
    identity): with pairwise-distinct pruned ranks, `normalize` assigns
    slot `i` the dense rank `#{j : pruned[j].r < pruned[i].r}` — the
    #smaller term of the definition, the #earlier-equal tie term being 0
    by distinctness.  This is the counting engine for the boundary drop:
    dense ranks are COUNTS, so a missing value below r (e.g. the red rank
    k < r) directly decreases the count below r. -/
lemma normalize_dense_rank_eq_count (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r =
      (ps.filter (fun e' => e'.r < (ps[i]'hi).r)).length := by
  simp only [normalize, List.getElem_mapIdx]
  -- the tie term is 0 by rank distinctness (only slot i has rank ps[i].r,
  -- and slot i is not in ps.take i)
  have h_b_eq_zero : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
      (List.take i ps)).length = 0 := by
    by_contra hne
    have h_pos : 0 < (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
        (List.take i ps)).length := by omega
    have h_filter_nonempty : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
        (List.take i ps)) ≠ [] := by
      by_contra h_nil
      have : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
          (List.take i ps)).length = 0 := by
        rw [h_nil]; simp
      omega
    cases h_filter : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
        (List.take i ps)) with
    | nil => exact absurd h_filter h_filter_nonempty
    | cons e' _ =>
      have he'_filter_mem : e' ∈ (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
          (List.take i ps)) := by
        rw [h_filter]; exact .head _
      have he'_mem : e' ∈ List.take i ps := (List.mem_filter.mp he'_filter_mem).1
      have he'_r : e'.r = (ps[i]'hi).r := by
        have h_decide := (List.mem_filter.mp he'_filter_mem).2
        exact decide_eq_true_iff.mp h_decide
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_mem
      have hj_lt_ps : j < ps.length := by
        have : j < (List.take i ps).length := hj_lt
        rw [List.length_take] at this
        omega
      have h_j_r : (ps[j]'hj_lt_ps).r = (ps[i]'hi).r := by
        have h_take_eq : (List.take i ps)[j]'hj_lt = ps[j]'hj_lt_ps := by
          simp [List.getElem_take]
        rw [← h_take_eq, hj_eq]; exact he'_r
      have h_j_lt_i : j < i := by
        have : j < (List.take i ps).length := hj_lt
        rw [List.length_take] at this
        omega
      exact h_inj j i hj_lt_ps hi (by omega) h_j_r
  rw [h_b_eq_zero]
  omega

/-- **The dense rerank drops when a smaller rank is missing** (k-never-red
    engine, det:1528-1532): if the pruned slice's ranks are distinct, slot `i`
    carries pruned rank `r`, and some `k < r` is missing from the pruned ranks
    (the rank-k entry was pruned away), then the dense rerank at `i` is at most
    `r - 1`: the ranks below `r` occupy at most `r - 1` values since `k` is
    skipped. -/
lemma normalize_dense_rank_le_of_missing (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length) (r : ℕ) (hr : (ps[i]'hi).r = r)
    (k : ℕ) (hklt : k < r) (hkmiss : k ∉ ps.map (·.r)) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≤ r - 1 := by
  rw [normalize_dense_rank_eq_count ps h_inj i hi, hr]
  -- the filter's rank-image is a nodup subset of [0, r) \ {k}
  have h_ps_nodup : (ps.map (·.r)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro j j' h_eq
    have h_j_lt : ↑j < ps.length := by
      have : (ps.map (·.r)).length = ps.length := by simp
      omega
    have h_j'_lt : ↑j' < ps.length := by
      have : (ps.map (·.r)).length = ps.length := by simp
      omega
    have h_ranks : (ps[↑j]'h_j_lt).r = (ps[↑j']'h_j'_lt).r := by
      have h1 : (ps.map (·.r))[↑j]'(j.is_lt) = (ps[↑j]'h_j_lt).r := by simp
      have h2 : (ps.map (·.r))[↑j']'(j'.is_lt) = (ps[↑j']'h_j'_lt).r := by simp
      rw [← h1, ← h2]; exact h_eq
    have hjeq : (↑j : ℕ) = (↑j' : ℕ) := by
      by_contra h_ne
      exact h_inj ↑j ↑j' h_j_lt h_j'_lt h_ne h_ranks
    exact Fin.ext hjeq
  have hfil_sub : (ps.filter (fun e' => e'.r < r)).Sublist ps := List.filter_sublist
  have hfil_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
    h_ps_nodup.sublist (List.Sublist.map (·.r) hfil_sub)
  have hsub : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset
      ⊆ (Finset.range r).erase k := by
    intro v hv
    have hv' : v ∈ (ps.filter (fun e' => e'.r < r)).map (·.r) :=
      List.mem_toFinset.mp hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp hv'
    obtain ⟨he'_ps, he'_lt⟩ := List.mem_filter.mp he'_mem
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hvk
      exact hkmiss (List.mem_map.mpr ⟨e', he'_ps, hvk ▸ he'_r⟩)
    · have hlt : e'.r < r := by simpa using he'_lt
      have hrv : e'.r = v := he'_r
      simp only [Finset.mem_range]
      omega
  have hlen_eq : (ps.filter (fun e' => e'.r < r)).length
      = ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hfil_nodup]
    simp
  have hcard_le := Finset.card_le_card hsub
  have herase : ((Finset.range r).erase k).card = r - 1 := by
    rw [Finset.card_erase_of_mem]
    · simp
    · simp; exact hklt
  omega

/-- **Normalize ranks are surjective onto `[0, length)`** (counting kill
    asset): with pairwise-distinct ranks (the pruned slice invariant), the
    dense rerank is injective (normalize_rank_injective) and bounded
    (normalize_rank_lt_length), so the `length` values land injectively in
    `Fin length` — hence every value below `length` is achieved.  This makes
    `poolSize = arity` components' ranks a BIJECTION onto `[0, arity)`. -/
lemma normalize_rank_surjective (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r < ps.length) :
    ∃ i : ℕ, ∃ _hi : i < ps.length,
      ((normalize ps)[i]'(by rw [normalize_length ps]; exact _hi)).r = r := by
  -- the finset of new ranks has card = length (injective image), ⊆ Fin length
  -- (bounded), so it is all of Fin length — hence r is in it.
  set S : Finset ℕ := (Finset.univ (α := Fin ps.length)).image
    (fun i => ((normalize ps)[i.val]'(by rw [normalize_length ps]; exact i.isLt)).r)
  have h_card : S.card = ps.length := by
    rw [Finset.card_image_of_injOn]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      by_contra hne
      by_cases hab' : a.val = b.val
      · exact hne (Fin.ext hab')
      · exact normalize_rank_injective ps a.val b.val a.isLt b.isLt hab' hab
  have h_sub : ∀ x ∈ S, x < ps.length := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, hix⟩
    have h1 : ((normalize ps)[i.val]'(by rw [normalize_length ps]; exact i.isLt)).r
        < ps.length := normalize_rank_lt_length ps i.val i.isLt
    rw [hix] at h1
    exact h1
  -- S ⊆ Finset.range ps.length, both have card ps.length → equal
  have h_range : S ⊆ Finset.range ps.length := by
    intro x hx
    rw [Finset.mem_range]
    exact h_sub x hx
  have h_range_card : (Finset.range ps.length).card = ps.length := by simp
  have h_eq : S = Finset.range ps.length :=
    Finset.eq_of_subset_of_card_le h_range (by rw [h_range_card, h_card])
  have h_mem : r ∈ S := by
    rw [h_eq, Finset.mem_range]
    exact hr
  rcases Finset.mem_image.mp h_mem with ⟨i, _, hir⟩
  exact ⟨i.val, i.isLt, hir⟩

/-- Dense-rank surjectivity for any slice that IS a `normalize` image (the
    σ-general form; normalize's tie-breaker makes the output ranks distinct
    unconditionally, so no injectivity hypothesis is needed). -/
lemma normalize_rank_surjective_of_eq {ps qn : PreSlice Q}
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hqn : qn = normalize ps) (r : ℕ) (hr : r < qn.length) :
    ∃ i : ℕ, ∃ hi : i < qn.length, (qn[i]'hi).r = r := by
  subst hqn
  have hr' : r < ps.length := by rw [← normalize_length ps]; exact hr
  obtain ⟨i, hi, hir⟩ := normalize_rank_surjective ps r hr'
  exact ⟨i, by rw [normalize_length]; exact hi, hir⟩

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

/-- **The dense-rank ordering of the merged-normalized slice mirrors the
    merged rank-value ordering** (the `normalize_rank_lt_iff` instance with
    the merged ranks' distinctness): a slot's dense rank is smaller than
    another's iff its MERGED rank is smaller — the value bridge the σ-parent
    argument consumes (a slot with a smaller dense rank than a `< k` slot has
    a `< k` merged rank, so its group contains a `< k` member). -/
lemma normalize_mergeSlice_rank_lt_iff {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (g₁ g₂ : Fin (σ.grpMax + 1)) :
    (mergedEntry ps σ g₁).r < (mergedEntry ps σ g₂).r ↔
      ((normalize (mergeSlice ps σ))[(g₁ : ℕ)]'
        (by rw [normalize_length, mergeSlice_length]; exact g₁.isLt)).r
      < ((normalize (mergeSlice ps σ))[(g₂ : ℕ)]'
        (by rw [normalize_length, mergeSlice_length]; exact g₂.isLt)).r := by
  have h_inj_m : ∀ (a b : ℕ) (ha : a < (mergeSlice ps σ).length)
      (hb : b < (mergeSlice ps σ).length), a ≠ b →
      ((mergeSlice ps σ)[a]'ha).r ≠ ((mergeSlice ps σ)[b]'hb).r := by
    intro a b ha hb hab hcon
    have hA : a < σ.grpMax + 1 := by rw [mergeSlice_length] at ha; exact ha
    have hB : b < σ.grpMax + 1 := by rw [mergeSlice_length] at hb; exact hb
    have hfin := mergedEntry_rank_ne_of_ne σ h_inj ⟨a, hA⟩ ⟨b, hB⟩ hab
    rw [mergeSlice_getElem σ ⟨a, hA⟩ ha, mergeSlice_getElem σ ⟨b, hB⟩ hb] at hcon
    exact hfin hcon
  have hiff := normalize_rank_lt_iff (mergeSlice ps σ) (g₁ : ℕ) (g₂ : ℕ)
    (by rw [mergeSlice_length]; exact g₁.isLt)
    (by rw [mergeSlice_length]; exact g₂.isLt) h_inj_m
  have hkey : ((mergeSlice ps σ)[(g₁ : ℕ)]'
      (by rw [mergeSlice_length]; exact g₁.isLt)).r
      < ((mergeSlice ps σ)[(g₂ : ℕ)]'
      (by rw [mergeSlice_length]; exact g₂.isLt)).r
      ↔ (mergedEntry ps σ g₁).r < (mergedEntry ps σ g₂).r := by
    rw [mergeSlice_getElem σ g₁ (by rw [mergeSlice_length]; exact g₁.isLt),
      mergeSlice_getElem σ g₂ (by rw [mergeSlice_length]; exact g₂.isLt)]
  constructor
  · intro h
    exact hiff.mp (hkey.mpr h)
  · intro h
    exact hkey.mp (hiff.mpr h)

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

/-- **pruneWalk rank floor (≥k seam foundation):** if `B` bounds the held
    entry's rank, every trailing rank, and every rank in the remaining list,
    then every entry the walk emits (beyond what was already in `acc`) has
    rank `≥ B`. This is the mechanism behind "consolidation can only absorb
    ranks from the window" (det:1476–1478). -/
lemma pruneWalk_floor (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (B : ℕ)
    (hB_held : ∀ e, held = some e → B ≤ e.r)
    (hB_tr : ∀ x ∈ tr, B ≤ x)
    (hB_l : ∀ e ∈ l, B ≤ e.r) :
    ∀ x ∈ (pruneWalk l held tr acc).sliceRev, x ∈ acc.sliceRev ∨ B ≤ x.r := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact Or.inl hx
    | some e =>
      simp only [pruneWalk, List.mem_cons] at hx
      rcases hx with hxE | hx_acc
      · right
        subst hxE
        refine List.minD_ge (e.r :: tr) e.r (hB_held e rfl) ?_
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_tr
        · exact hB_held e rfl
        · exact hB_tr y hy_tr
      · exact Or.inl hx_acc
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        -- Hold e; acc.sliceRev unchanged.
        have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        have h_key := ih (some e) []
          {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => by injection hf with h; subst h; exact hB_e) (by simp)
          (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
        rw [hstep] at hx
        exact h_key x hx
      | some h =>
        -- Emit h with consolidated rank, then hold e.
        have hB_h : B ≤ h.r := hB_held h rfl
        have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        have h_key := ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => by injection hf with h'; subst h'; exact hB_e) (by simp)
          (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
        rw [hstep] at hx
        rcases h_key x hx with hmem | hge
        · have hmem' : x ∈ ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev := hmem
          simp only [List.mem_cons] at hmem'
          rcases hmem' with hxE | hx_acc
          · right
            subst hxE
            refine List.minD_ge (h.r :: tr) h.r hB_h ?_
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy_tr
            · exact hB_h
            · exact hB_tr y hy_tr
          · exact Or.inl hx_acc
        · exact Or.inr hge
    · -- Empty: record rank, keep holding.
      have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
      have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      have h_key := ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
        hB_held
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy_tr
          · exact hB_e
          · exact hB_tr y hy_tr)
        (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
      rw [hstep] at hx
      exact h_key x hx

/-- **pruneWalk splits along list concatenation:** processing `a ++ b` from a
    given state is processing `b` from some intermediate state. This is the
    walking-state decomposition used to scope `pruneWalk_floor` to a window. -/
lemma pruneWalk_append (a b : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∃ held' : Option (PreEntry Q), ∃ tr' : List ℕ, ∃ acc' : PruneWalkResult Q,
      pruneWalk (a ++ b) held tr acc = pruneWalk b held' tr' acc' := by
  induction a generalizing held tr acc with
  | nil => exact ⟨held, tr, acc, rfl⟩
  | cons e rest ih =>
    rw [List.cons_append]
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (e :: (rest ++ b)) none tr acc =
            pruneWalk (rest ++ b) (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        obtain ⟨held', tr', acc', hEq⟩ :=
          ih (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
        exact ⟨held', tr', acc', hstep.trans hEq⟩
      | some h =>
        have hstep : pruneWalk (e :: (rest ++ b)) (some h) tr acc =
            pruneWalk (rest ++ b) (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        obtain ⟨held', tr', acc', hEq⟩ := ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
        exact ⟨held', tr', acc', hstep.trans hEq⟩
    · have hstep : pruneWalk (e :: (rest ++ b)) held tr acc =
          pruneWalk (rest ++ b) held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      obtain ⟨held', tr', acc', hEq⟩ := ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
      exact ⟨held', tr', acc', hstep.trans hEq⟩

/-- **pruneWalk snoc split:** if the list ends with a nonempty entry `e`
    (before the tail `b`), then processing `as ++ [e] ++ b` from
    `(held, tr, acc)` equals processing `b` from `(some e, [], acc')` — the
    held is exactly `e` and the trailing buffer is reset. This scopes
    `pruneWalk_floor` to a window (split at the nonempty boundary entries). -/
lemma pruneWalk_snoc_split (as : PreSlice Q) (e : PreEntry Q) (b : PreSlice Q)
    (held : Option (PreEntry Q)) (tr : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : e.s.Nonempty) :
    ∃ acc' : PruneWalkResult Q,
      pruneWalk (as ++ [e] ++ b) held tr acc = pruneWalk b (some e) [] acc' := by
  induction as generalizing held tr acc with
  | nil =>
    rw [List.nil_append, List.cons_append]
    simp only [pruneWalk, if_pos hne]
    cases held with
    | none => exact ⟨{acc with imgAlphaHat := e.r :: acc.imgAlphaHat}, rfl⟩
    | some f =>
      exact ⟨{acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat}, rfl⟩
  | cons g rest ih =>
    rw [List.cons_append]
    by_cases hgne : g.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) none tr acc =
            pruneWalk (rest ++ [e] ++ b) (some g) []
              {acc with imgAlphaHat := g.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hgne]
        obtain ⟨acc', hEq⟩ := ih (some g) []
          {acc with imgAlphaHat := g.r :: acc.imgAlphaHat}
        exact ⟨acc', hstep.trans hEq⟩
      | some f =>
        have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) (some f) tr acc =
            pruneWalk (rest ++ [e] ++ b) (some g) []
              {acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := g.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hgne]
        obtain ⟨acc', hEq⟩ := ih (some g) []
          {acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := g.r :: acc.imgAlphaHat}
        exact ⟨acc', hstep.trans hEq⟩
    · have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) held tr acc =
          pruneWalk (rest ++ [e] ++ b) held (g.r :: tr)
            {acc with ranksAtEmpty := g.r :: acc.ranksAtEmpty,
                      imgAlphaHat := g.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hgne]
      obtain ⟨acc', hEq⟩ := ih held (g.r :: tr)
        {acc with ranksAtEmpty := g.r :: acc.ranksAtEmpty,
                  imgAlphaHat := g.r :: acc.imgAlphaHat}
      exact ⟨acc', hstep.trans hEq⟩

/-- **pruneWalk set-origin invariant:** every entry the walk emits (beyond
    what was already in `acc`) carries the SET of some entry of the superlist
    `l₀` (given the same for the initial `acc` and held). Used to identify
    pruned-slice sets with step-slice sets, and to discharge the `acc`
    disjunct of `pruneWalk_floor` by set-disjointness. -/
lemma pruneWalk_set_origin (l₀ l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hl_sub : ∀ f ∈ l, f ∈ l₀)
    (hheld : ∀ f, held = some f → ∃ g ∈ l₀, g.s = f.s)
    (hacc : ∀ x ∈ acc.sliceRev, ∃ g ∈ l₀, g.s = x.s) :
    ∀ x ∈ (pruneWalk l held tr acc).sliceRev, ∃ g ∈ l₀, g.s = x.s := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    simp only [pruneWalk] at hx
    cases held with
    | none => exact hacc x hx
    | some f =>
      simp only [List.mem_cons] at hx
      rcases hx with hxE | hx_acc
      · subst hxE
        obtain ⟨g, hg_mem, hg_s⟩ := hheld f rfl
        exact ⟨g, hg_mem, hg_s⟩
      · exact hacc x hx_acc
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        have hheld' : ∀ f, some e = some f → ∃ g ∈ l₀, g.s = f.s := by
          intro f hf
          injection hf with h; subst h
          exact ⟨e, hl_sub e (List.mem_cons_self ..), rfl⟩
        rw [hstep] at hx
        exact ih (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => hl_sub f (List.mem_cons_of_mem e hf)) hheld' hacc x hx
      | some h =>
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        obtain ⟨g0, hg0_mem, hg0_s⟩ := hheld h rfl
        have hheld' : ∀ f, some e = some f → ∃ g ∈ l₀, g.s = f.s := by
          intro f hf
          injection hf with h'; subst h'
          exact ⟨e, hl_sub e (List.mem_cons_self ..), rfl⟩
        have hacc' : ∀ y ∈ (⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev : PreSlice Q),
            ∃ g ∈ l₀, g.s = y.s := by
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with hyE | hy_acc
          · subst hyE
            exact ⟨g0, hg0_mem, hg0_s⟩
          · exact hacc y hy_acc
        rw [hstep] at hx
        exact ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => hl_sub f (List.mem_cons_of_mem e hf)) hheld' hacc' x hx
    · have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      rw [hstep] at hx
      exact ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => hl_sub f (List.mem_cons_of_mem e hf)) hheld hacc x hx


/-- **Position monotonicity:** the pruned-slice position formula
    `#(nonempty in ps.take i)` is monotone nondecreasing in `i`. Used (with
    `prune_slice_getElem_of_nonempty` + set injectivity) to translate between
    pruned-slice slots and step-slice indices. -/
lemma filter_nonempty_position_mono (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hij : i ≤ j) :
    ((ps.take i).filter (·.s.Nonempty)).length ≤
      ((ps.take j).filter (·.s.Nonempty)).length := by
  have hsub : (ps.take i).Sublist (ps.take j) := by
    have h1 : ps.take i = (ps.take j).take i := by
      rw [List.take_take]; congr 1; omega
    exact h1 ▸ List.take_sublist i (ps.take j)
  have hfil : ((ps.take i).filter (·.s.Nonempty)).Sublist
      ((ps.take j).filter (·.s.Nonempty)) :=
    List.Sublist.filter (p := fun e => e.s.Nonempty) hsub
  exact hfil.length_le

/-- One `pruneWalk` step over a nonempty head with a held entry: the held
    entry is emitted with its consolidated rank and the head becomes held. -/
lemma pruneWalk_cons_held_eq (f : PreEntry Q) (rest : PreSlice Q)
    (h : PreEntry Q) (T : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : f.s.Nonempty) :
    pruneWalk (f :: rest) (some h) T acc =
      pruneWalk rest (some f) []
        {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: T)⟩ :: acc.sliceRev,
                  imgAlphaHat := f.r :: acc.imgAlphaHat} := by
  simp only [pruneWalk, if_pos hne]

/-- **pruneWalk preserves the accumulator:** entries already in `acc.sliceRev`
    are carried through to the output (the walk only ever prepends to
    `sliceRev`). -/
lemma pruneWalk_preserve (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ x ∈ acc.sliceRev, x ∈ (pruneWalk l held tr acc).sliceRev := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact hx
    | some h =>
      have hout : (pruneWalk [] (some h) tr acc).sliceRev =
          ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev := rfl
      rw [hout]
      exact List.mem_cons_of_mem _ hx
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        rw [hstep]
        exact ih (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} x hx
      | some h =>
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        rw [hstep]
        exact ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat} x (List.mem_cons_of_mem _ hx)
    · have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      rw [hstep]
      exact ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat} x hx

/-- **pruneWalk over an all-empty chunk:** walking empties preserves the held
    entry, accumulates their ranks into the trailing buffer, and leaves the
    accumulated `sliceRev` intact. -/
lemma pruneWalk_empties (em : PreSlice Q) (b : PreSlice Q) (h : PreEntry Q)
    (T : List ℕ) (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_em : ∀ g ∈ em, ¬ g.s.Nonempty) :
    ∃ T' : List ℕ, ∃ acc' : PruneWalkResult Q,
      pruneWalk (em ++ b) (some h) T acc = pruneWalk b (some h) T' acc' ∧
      (∀ x ∈ T', x ∈ T ∨ ∃ g ∈ em, g.r = x) ∧
      (∀ x ∈ acc.sliceRev, x ∈ acc'.sliceRev) := by
  induction em generalizing T acc with
  | nil => exact ⟨T, acc, rfl, fun x hx => Or.inl hx, fun x hx => hx⟩
  | cons e rest ih =>
    rw [List.cons_append]
    have hstep : pruneWalk (e :: (rest ++ b)) (some h) T acc =
        pruneWalk (rest ++ b) (some h) (e.r :: T)
          {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                    imgAlphaHat := e.r :: acc.imgAlphaHat} := by
      simp only [pruneWalk, if_neg (h_em e (List.mem_cons_self ..))]
    obtain ⟨T', acc'', hEq, hInv, hPres⟩ := ih (e.r :: T)
      {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                imgAlphaHat := e.r :: acc.imgAlphaHat}
      (fun g hg => h_em g (List.mem_cons_of_mem e hg))
    refine ⟨T', acc'', hstep.trans hEq, ?_, ?_⟩
    · intro x hx
      rcases hInv x hx with hmem | horg
      · rcases List.mem_cons.mp hmem with rfl | hm
        · exact Or.inr ⟨e, List.mem_cons_self .., rfl⟩
        · exact Or.inl hm
      · obtain ⟨g, hg_mem, hg_r⟩ := horg
        exact Or.inr ⟨g, List.mem_cons_of_mem e hg_mem, hg_r⟩
    · intro x hx
      exact hPres x hx

/-- **First nonempty entry after an index** (used to locate the emission
    point of a held entry): if `ps[N]` is nonempty and `i₀ < N`, then there is
    a first nonempty index `j` in `(i₀, N]`. -/
lemma exists_first_nonempty_after (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (d i₀ N : ℕ) (hEq : i₀ + d = N) (hi₀N : i₀ < N) (hN : N < ps.length)
    (hneN : ((ps[N]'hN).s.Nonempty)) :
    ∃ j, i₀ < j ∧ j ≤ N ∧ (∃ hj : j < ps.length, ((ps[j]'hj).s.Nonempty)) ∧
      (∀ k, i₀ < k → k < j → ∀ hk : k < ps.length,
        ¬ ((ps[k]'hk).s.Nonempty)) := by
  revert hN hneN
  induction d generalizing i₀ with
  | zero =>
    intro hN hneN
    omega
  | succ d ih =>
    intro hN hneN
    have hlen_next : i₀ + 1 < ps.length := by omega
    by_cases hnext : ((ps[i₀ + 1]'hlen_next).s.Nonempty)
    · refine ⟨i₀ + 1, by omega, by omega, ⟨hlen_next, hnext⟩, ?_⟩
      intro k hk₁ hk₂ hk
      exact absurd hk₂ (by omega)
    · have hEq' : (i₀ + 1) + d = N := by omega
      have hnextN : ((ps[N]'hN).s.Nonempty) := hneN
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have hNe : i₀ + 1 = N := by omega
        have hcontra : ((ps[i₀ + 1]'hlen_next).s.Nonempty) := by
          have hEqEntry : ((ps[(i₀ + 1 : ℕ)]'hlen_next) : PreEntry Q) =
              ((ps[N]'hN) : PreEntry Q) :=
            congrArg (fun i => ps.get (i : Fin ps.length)) (Fin.ext hNe)
          rw [hEqEntry]
          exact hneN
        exact absurd hcontra hnext
      · have hlt : i₀ + 1 < N := by omega
        have hind := ih (i₀ + 1) hEq' hlt hN hnextN
        obtain ⟨j, hj₁, hj₂, hj₃, hj₄⟩ := hind
        obtain ⟨hj, hne_j⟩ := hj₃
        refine ⟨j, by omega, hj₂, ⟨hj, hne_j⟩, ?_⟩
        intro k hk₁ hk₂ hk
        have hle : i₀ + 1 ≤ k := by omega
        rcases Nat.eq_or_lt_of_le hle with hke | hkg
        · subst hke; exact hnext
        · exact hj₄ k hkg hk₂ hk

lemma pruneWalk_held_survives_rank_le_trailing (ps : PreSlice Q)
    (h : PreEntry Q) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (_hne : h.s.Nonempty) (r₀ : ℕ) (hr₀ : r₀ ∈ trailing) :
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


/-- **The absorber corollary** (k-never-red positional engine): a nonempty
    entry `h` followed by a block of empties (one of which has rank `r₀`)
    emits a survivor of `h`'s set with pruned rank `≤ r₀` — the held entry
    consolidates `min(h.r :: trailing)` over the whole empty block. -/
lemma pruneWalk_survivor_of_held_before_empties (h : PreEntry Q)
    (empties rest : PreSlice Q) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : h.s.Nonempty) (r₀ : ℕ)
    (h_empty : ∀ e ∈ empties, ¬ e.s.Nonempty)
    (hr₀ : r₀ ∈ empties.map (·.r)) :
    ∃ s ∈ (pruneWalk (h :: empties ++ rest) none [] acc).sliceRev,
      s.s = h.s ∧ s.r ≤ r₀ := by
  have hstep1 : ∀ (L : PreSlice Q) (ac : PruneWalkResult Q),
      pruneWalk (h :: L) none [] ac =
        pruneWalk L (some h) [] { ac with imgAlphaHat := h.r :: ac.imgAlphaHat } := by
    intro L ac
    rw [pruneWalk]
    rw [if_pos hne]
  rw [List.cons_append, hstep1 (empties ++ rest) acc,
    pruneWalk_empties_fold h empties rest []
      { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
  have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
    simpa using List.mem_reverse.mpr hr₀
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    pruneWalk_held_survives_rank_le_trailing rest h
      ((empties.map (·.r)).reverse ++ [])
      { { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } with ranksAtEmpty := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).ranksAtEmpty, imgAlphaHat := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).imgAlphaHat }
      hne r₀ hmem_r0
  exact ⟨e', he'mem, he's, he'r⟩

/-- **The general-prefix absorber**: a nonempty entry `h` preceded by an
    arbitrary prefix `l₁` and followed by a block of empties (one of which has
    rank `r₀`) emits a survivor of `h`'s set with pruned rank `≤ r₀`, from any
    incoming walk state. Both held-cases reset `tr` to `[]` when `h` is
    processed (it is nonempty), so the fold plus the held-survivor lemma fire. -/
lemma pruneWalk_survivor_before_empties_gen (l₁ : PreSlice Q) (h : PreEntry Q)
    (empties rest : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : h.s.Nonempty) (r₀ : ℕ)
    (h_empty : ∀ e ∈ empties, ¬ e.s.Nonempty)
    (hr₀ : r₀ ∈ empties.map (·.r)) :
    ∃ s ∈ (pruneWalk (l₁ ++ h :: empties ++ rest) held tr acc).sliceRev,
      s.s = h.s ∧ s.r ≤ r₀ := by
  induction l₁ generalizing held tr acc with
  | nil =>
    rw [List.nil_append]
    cases held with
    | none =>
      rw [List.cons_append]
      have hstep : pruneWalk (h :: (empties ++ rest)) none tr acc =
          pruneWalk (empties ++ rest) (some h) []
            { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } := by
        rw [pruneWalk.eq_3]
        rw [if_pos hne]
      rw [hstep, pruneWalk_empties_fold h empties rest []
        { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
      have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
        simpa using List.mem_reverse.mpr hr₀
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        pruneWalk_held_survives_rank_le_trailing rest h
          ((empties.map (·.r)).reverse ++ [])
          { { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } with ranksAtEmpty := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).ranksAtEmpty, imgAlphaHat := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).imgAlphaHat }
          hne r₀ hmem_r0
      exact ⟨e', he'mem, he's, he'r⟩
    | some g =>
      rw [List.cons_append]
      have hstep : pruneWalk (h :: (empties ++ rest)) (some g) tr acc =
          pruneWalk (empties ++ rest) (some h) []
            { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                       imgAlphaHat := h.r :: acc.imgAlphaHat } := by
        rw [pruneWalk.eq_4]
        rw [if_pos hne]
      rw [hstep, pruneWalk_empties_fold h empties rest []
        { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                   imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
      have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
        simpa using List.mem_reverse.mpr hr₀
      set accg : PruneWalkResult Q := { acc with
        sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
        imgAlphaHat := h.r :: acc.imgAlphaHat } with haccg
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        pruneWalk_held_survives_rank_le_trailing rest h
          ((empties.map (·.r)).reverse ++ [])
          { accg with ranksAtEmpty := (empties.map (·.r)).reverse ++ accg.ranksAtEmpty, imgAlphaHat := (empties.map (·.r)).reverse ++ accg.imgAlphaHat }
          hne r₀ hmem_r0
      exact ⟨e', he'mem, he's, he'r⟩
  | cons hd tl ih =>
    simp only [List.cons_append]
    by_cases hhd : hd.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) none tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some hd) []
              { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_3]
          rw [if_pos hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some hd) []
          { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
      | some g =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) (some g) tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some hd) []
              { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_4]
          rw [if_pos hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some hd) []
          { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
    · cases held with
      | none =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) none tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) none (hd.r :: tr)
              { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_3]
          rw [if_neg hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih none (hd.r :: tr)
          { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
      | some g =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) (some g) tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some g) (hd.r :: tr)
              { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_4]
          rw [if_neg hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some g) (hd.r :: tr)
          { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩

/-- **The rank-k absorber at indices** (k-never-red positional engine): if a
    nonempty entry sits at index `p`, an empty entry sits at index `j > p`, and
    every entry strictly between them is empty, then the prune emits a survivor
    of the index-`p` entry's set with pruned rank `≤` the index-`j` entry's rank
    — the held `p`-entry absorbs the `j`-entry's rank into its trailing block. -/
lemma prune_survivor_le_of_empty_between (L : PreSlice Q) (p j : ℕ)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hp : p < L.length) (hj : j < L.length) (hpj : p < j)
    (h_star : (L[p]'hp).s.Nonempty)
    (h_k_empty : ¬ (L[j]'hj).s.Nonempty)
    (h_between : ∀ m, p < m → m < j → ∀ (hm : m < L.length),
      ¬ (L[m]'hm).s.Nonempty) :
    ∃ s ∈ (pruneWalk L none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev,
      s.s = (L[p]'hp).s ∧ s.r ≤ (L[j]'hj).r := by
  have hp1 : p + 1 ≤ j := by omega
  -- every entry of the between-block is empty
  have h_take_empty : ∀ f ∈ (L.drop (p + 1)).take (j - p - 1), ¬ f.s.Nonempty := by
    intro f hf
    obtain ⟨i, hi_len, hfi⟩ := List.mem_iff_getElem.mp hf
    have hlen : i < j - p - 1 := by
      rw [List.length_take] at hi_len
      omega
    have h1 : ((L.drop (p + 1)).take (j - p - 1))[i]'hi_len
        = (L.drop (p + 1))[i]'(by rw [List.length_drop]; omega) := by
      rw [List.getElem_take]
    have h2 : (L.drop (p + 1))[i]'(by rw [List.length_drop]; omega)
        = (L[p + 1 + i]'(by omega : p + 1 + i < L.length)) := by
      rw [List.getElem_drop]
    rw [← hfi, h1, h2]
    exact h_between (p + 1 + i) (by omega) (by omega) (by omega)
  -- the full decomposition: L = take p ++ L[p] :: (take-block ++ [L[j]] ++ drop (j+1))
  have h2 : L.drop p = (L[p]'hp) :: L.drop (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hd_drop' : p + 1 + (j - p - 1) = j := by omega
  have h3 : (L.drop (p + 1)).take (j - p - 1) ++ L.drop j = L.drop (p + 1) := by
    refine Eq.trans ?_ (List.take_append_drop (j - p - 1) (L.drop (p + 1)))
    rw [List.drop_drop, hd_drop']
  have h4 : L.drop j = (L[j]'hj) :: L.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have h2 : L.drop p = (L[p]'hp) :: L.drop (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hd_drop' : p + 1 + (j - p - 1) = j := by omega
  have h3 : (L.drop (p + 1)).take (j - p - 1) ++ L.drop j = L.drop (p + 1) := by
    refine Eq.trans ?_ (List.take_append_drop (j - p - 1) (L.drop (p + 1)))
    rw [List.drop_drop, hd_drop']
  have h4 : L.drop j = (L[j]'hj) :: L.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have hL : L = (L.take p ++ (L[p]'hp :: ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]))) ++ L.drop (j + 1) := by
    calc L = L.take p ++ L.drop p := (List.take_append_drop p L).symm
    _ = L.take p ++ ((L[p]'hp) :: L.drop (p + 1)) := by rw [h2]
    _ = L.take p ++ ((L[p]'hp) :: ((L.drop (p + 1)).take (j - p - 1) ++ L.drop j)) := by rw [h3]
    _ = L.take p ++ ((L[p]'hp) :: ((L.drop (p + 1)).take (j - p - 1) ++ ((L[j]'hj) :: L.drop (j + 1)))) := by rw [h4]
    _ = (L.take p ++ (L[p]'hp :: ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]))) ++ L.drop (j + 1) := by
          rw [List.append_assoc, List.cons_append, List.append_assoc, List.singleton_append]
  -- apply the general absorber
  obtain ⟨s, hs_mem, hs_set, hs_r⟩ :=
    pruneWalk_survivor_before_empties_gen (L.take p) (L[p]'hp)
      ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]) (L.drop (j + 1)) none [] (⟨[], [], []⟩ : PruneWalkResult Q)
      h_star (L[j]'hj).r
      (by
        intro e he
        rcases List.mem_append.mp he with hm | hm
        · exact h_take_empty e hm
        · rcases List.mem_singleton.mp hm with rfl
          exact h_k_empty)
      (by
        have hmap : List.map (fun x => x.r) ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj])
            = List.map (fun x => x.r) ((L.drop (p + 1)).take (j - p - 1)) ++ (L[j]'hj).r :: [] := by
          rw [List.map_append, List.map_cons, List.map_nil]
        rw [hmap]
        exact List.mem_append.mpr (Or.inr (by simp)))
  refine ⟨s, ?_, hs_set, hs_r⟩
  rw [hL]
  exact hs_mem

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
      simp only [ ↓if_neg hempty]
      refine pruneWalk_held_survives_rank_le_trailing _ _ _ _ hne e₀.r
        (List.mem_cons_self)
    | some h =>
      simp only [ ↓if_neg hempty]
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

lemma step_ranks_nodup {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (_hpool : c.arity ≤ poolSize) :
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
    simp only [List.mem_cons,  List.not_mem_nil, or_false] at hv1 hv2
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega

/-- **Step ranks are distinct (general version):** the step output of ANY
    component has distinct ranks: left children get `poolSize + n` (distinct,
    `≥ poolSize`), right children get `c.rank n` (injective, `< poolSize`).
    Unlike `step_ranks_nodup`, this does not need `rank = id`. -/
lemma step_ranks_nodup_gen {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    ((step nba c x).map (·.r)).Nodup := by
  rw [step, List.map_flatMap, List.nodup_flatMap]
  constructor
  · -- Each position's rank-pair `[poolSize + n, c.rank n]` is nodup.
    intro n hn
    have hn_lt : n < c.arity := List.mem_range.mp hn
    rw [dif_pos hn_lt]
    show List.Nodup [poolSize + n, (c.rank ⟨n, hn_lt⟩ : ℕ)]
    have hne : poolSize + n ≠ (c.rank ⟨n, hn_lt⟩ : ℕ) := by
      have := (c.rank ⟨n, hn_lt⟩).isLt
      omega
    exact List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton _⟩
  · -- Distinct positions give disjoint rank-pairs.
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range hi, List.getElem_range hj]
    have hi_lt : i < c.arity := by rw [List.length_range] at hi; exact hi
    have hj_lt : j < c.arity := by rw [List.length_range] at hj; exact hj
    simp only [Function.onFun, dif_pos hi_lt, dif_pos hj_lt]
    show List.Disjoint [poolSize + i, (c.rank ⟨i, hi_lt⟩ : ℕ)]
           [poolSize + j, (c.rank ⟨j, hj_lt⟩ : ℕ)]
    have hres_ne : (c.rank ⟨i, hi_lt⟩ : ℕ) ≠ (c.rank ⟨j, hj_lt⟩ : ℕ) := by
      intro hcon
      have hfin : c.rank ⟨i, hi_lt⟩ = c.rank ⟨j, hj_lt⟩ := Fin.eq_of_val_eq hcon
      have hind := c.rank_injective hfin
      exact (Nat.ne_of_lt hij) (congrArg Fin.val hind)
    intro v hv1 hv2
    simp only [List.mem_cons,  List.not_mem_nil, or_false] at hv1 hv2
    have hlt_i := (c.rank ⟨i, hi_lt⟩).isLt
    have hlt_j := (c.rank ⟨j, hj_lt⟩).isLt
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega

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
      simp only [Option.toList_none, List.map_nil, List.nil_append, List.append_nil ] at h
      -- h : (acc.sliceRev.map (·.r) ++ trailing).Nodup
      exact h.of_append_left
    | some e =>
      -- pruneWalk [] (some e) trailing acc emits ⟨e.s, minD⟩.
      simp only [Option.toList_some, List.map_cons, List.map_nil, 
                 List.append_nil, List.singleton_append] at h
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
        simp only [Option.toList_none, List.map_nil, List.nil_append, List.map_cons ] at h
        -- h : (acc.sliceRev.map (·.r) ++ trailing ++ e.r :: rest.map).Nodup
        show (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup
        exact h.sublist (List.Sublist.append_left
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)) _)
      | some hd =>
        simp only [pruneWalk, ↓if_pos hne]
        apply ih
        simp only [Option.toList_some, List.map_cons, List.map_nil, 
                    List.singleton_append, List.map_cons ] at h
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
      simp only [List.map_cons] at h
      -- h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --      (trailing ++ e.r :: rest.map))).Nodup  (right-nested)
      -- goal : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --         ((e.r :: trailing) ++ rest.map))).Nodup  — a permutation.
      refine (List.Perm.nodup_iff ?_).mpr h
      repeat' apply List.Perm.append_left
      exact List.perm_middle.symm


/-- **Generic rank-injectivity from `Nodup` (the shared `h_inj` form):** a
    slice whose rank-map is `Nodup` carries pairwise-distinct ranks at
    distinct slots — the hypothesis form the normalize machinery consumes.
    (Previously re-derived inline at five call sites.) -/
lemma ranks_injective_of_map_nodup {ps : PreSlice Q}
    (h : (ps.map (·.r)).Nodup) :
    ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r := by
  intro a b ha hb hab hcon
  have hpw : (ps.map (·.r)).Pairwise (· ≠ ·) := h
  have hmap_len : (ps.map (·.r)).length = ps.length := by simp
  have hget_a : (ps.map (·.r))[a]'(by rw [hmap_len]; exact ha) = (ps[a]'ha).r := by
    simp only [List.getElem_map]
  have hget_b : (ps.map (·.r))[b]'(by rw [hmap_len]; exact hb) = (ps[b]'hb).r := by
    simp only [List.getElem_map]
  by_contra hne
  have hlt : a < b ∨ b < a := by omega
  rcases hlt with hlt | hgt
  · have := List.pairwise_iff_getElem.mp hpw a b (by rw [hmap_len]; exact ha)
      (by rw [hmap_len]; exact hb) hlt
    rw [hget_a, hget_b] at this
    exact absurd hcon this
  · have := List.pairwise_iff_getElem.mp hpw b a (by rw [hmap_len]; exact hb)
      (by rw [hmap_len]; exact ha) hgt
    rw [hget_b, hget_a] at this
    exact absurd hcon.symm this

/-- **`prune` produces distinct ranks:** If the input pre-slice has distinct
    ranks, then the pruned slice has distinct ranks. This is the key invariant
    making the surviving slice a valid ranked slice, and it feeds
    `sorted_nodup_pos_le_rank` for cross-component monotonicity. -/
lemma prune_ranks_nodup (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (ps.map (·.r)).Nodup) :
    ((prune ps).slice.map (·.r)).Nodup := by
  show (((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse).map (·.r)).Nodup
  rw [List.map_reverse, List.nodup_reverse]
  apply pruneWalk_ranks_nodup
  simpa using h


/-- **Pointwise rank distinctness** (the `h_dist` form of `prune_ranks_nodup`):
    two distinct slots of the pruned slice carry distinct ranks. -/
lemma prune_slice_rank_ne {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
    (hb : b < (prune (step nba c x)).slice.length) (hab : a ≠ b) :
    ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r :=
  ranks_injective_of_map_nodup
    (prune_ranks_nodup _ (step_ranks_nodup_gen nba c x)) a b ha hb hab


lemma reducedSucc_eq_leftChild_union_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (i : Fin c.arity) (x : Symbol) :
    reducedSucc nba c i x = leftChild nba c i x ∪ rightChild nba c i x := by
  rw [leftChild, rightChild]
  exact (Set.inter_union_sdiff _ _).symm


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
/-- **B2:** If an accepting state `q'` is in the image of `Q_t` under `x`,
    then it lies in some left child (`reducedSucc ∩ accept`).

    *Proof:* `reducedSucc_union_eq_image` gives `∃ k, q' ∈ reducedSucc(c, k, x)`.
    Since `q' ∈ accept`, `q' ∈ reducedSucc(c, k, x) ∩ accept = leftChild`. -/

lemma green_iff_in_slice_and_ranksAtEmpty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).green ↔
      r ∈ (prune ps).slice.map (·.r) ∧
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  simp only [prune]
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

/-- **M4.2 frozen-count bridge (C1 singletons survive the merge):** if the
    pruned slice has `≥ k` entries with rank `< k`, so does the merged slice
    (for any admissible spec with `k ≤ K`).  Mechanism: each `< k` pruned
    entry IS its group's merged entry (`mergeSlice_get_of_lt_k`), so its rank
    occurs in the merged `< k` filter; the merged ranks are pairwise distinct
    (`mergeSlice_ranks_nodup`), so the occurrence set only grows and the
    `toFinset`-card counting transfers the bound. -/
lemma merged_frozen_of_pruned {ps : PreSlice Q} [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k K : ℕ) (σ : MergeSpec ps K) (hkK : k ≤ K)
    (hr_nodup : (ps.map (·.r)).Nodup)
    (hf : k ≤ (ps.filter (fun e => e.r < k)).length) :
    k ≤ ((mergeSlice ps σ).filter (fun e => e.r < k)).length := by
  classical
  -- every pruned <k entry's rank occurs in the merged <k filter
  have hsub : ∀ v ∈ (ps.filter (fun e => e.r < k)).map (·.r),
      v ∈ ((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r) := by
    intro v hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hv
    have he_lt : e.r < k := decide_eq_true_iff.mp (List.mem_filter.mp he_mem).2
    obtain ⟨l, hl_len, hl_get⟩ := List.mem_iff_getElem.mp
      (List.mem_filter.mp he_mem).1
    have hlt : (ps[l]'hl_len).r < k := by
      rw [hl_get]; exact he_lt
    have hget : (mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩] = ps[l]'hl_len :=
      mergeSlice_get_of_lt_k σ hkK ⟨l, hl_len⟩ hlt
    have hbnd : (mergeSlotOf σ ⟨l, hl_len⟩ : ℕ) < (mergeSlice ps σ).length :=
      (mergeSlotOf σ ⟨l, hl_len⟩).isLt
    have hent : ((mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩]
        : PreEntry Q) ∈ (mergeSlice ps σ).filter (fun e => e.r < k) := by
      refine List.mem_filter.mpr ⟨List.getElem_mem hbnd, ?_⟩
      rw [hget, hl_get]
      exact decide_eq_true_iff.mpr he_lt
    exact List.mem_map.mpr
      ⟨(mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩], hent, by
        rw [hget, hl_get]; exact he_r⟩
  -- both rank lists are Nodup
  have hA_nodup : ((ps.filter (fun e => e.r < k)).map (·.r)).Nodup :=
    hr_nodup.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      List.filter_sublist)
  have hB_nodup : (((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r)).Nodup :=
    (mergeSlice_ranks_nodup σ (ranks_injective_of_map_nodup hr_nodup)).sublist
      (List.Sublist.map (fun x : PreEntry Q => x.r) List.filter_sublist)
  -- the counting
  have hcard : ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      ≤ (((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro v hv
    rw [List.mem_toFinset]
    exact hsub v (List.mem_toFinset.mp hv)
  rw [List.toFinset_card_of_nodup hA_nodup, List.toFinset_card_of_nodup hB_nodup,
    List.length_map, List.length_map] at hcard
  exact hf.trans hcard

/-- **Dominating rank is at most any green rank:** If `r` is green
    (i.e. `r ∈ G`), then `domRank = minD (2|Q|+1) (G ++ R) ≤ r`, since `r ∈ G → r ∈ G ++ R`
    and the minimum is at most every element. -/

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
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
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

/-- **Step entries with equal nonempty sets have equal ranks:** the step tuple
    is pairwise disjoint, so two entries sharing a nonempty set coincide.
    (Extracted from `prune_survivor_rank_ge`; used by the k-never-red
    consolidated-rank argument.) -/
lemma step_rank_eq_of_set_eq (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    (e₀ e' : PreEntry Q) (he₀ : e₀ ∈ step nba c x) (he' : e' ∈ step nba c x)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := step_pairwise_disjoint nba c x
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (step nba c x) ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (step nba c x) ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')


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
    simp only [step, List.mem_flatMap]
    refine ⟨k, hk_mem, ?_⟩
    simp
  · refine ⟨⟨rightChild nba c k x, c.rank k⟩, ?_, h_right⟩
    simp only [step, List.mem_flatMap]
    refine ⟨k, hk_mem, ?_⟩
    simp

/-- Length of a flatMap over a range with constant block length 2. -/
lemma flatMap_range_two_length {β : Type*} (f : ℕ → List β) (N : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) :
    ((List.range N).flatMap f).length = 2 * N := by
  rw [List.length_flatMap]
  rw [List.map_congr_left fun n hn => hlen n (List.mem_range.mp hn)]
  rw [show (List.range N).map (fun _ => 2) = (List.range N).map (Function.const _ 2) from rfl,
      List.map_const, List.length_range]
  simp only [List.sum_replicate]
  show N * 2 = 2 * N
  omega

/-- Indexing into a flatMap of constant-2 blocks: index `2*m+1` lands on the
    second element of block `m` (getElem? form, avoids dependent proofs). -/
lemma flatMap_range_two_getElem?_snd {β : Type*} (f : ℕ → List β) (N m : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) (hm : m < N) :
    ((List.range N).flatMap f)[2*m+1]? = (f m)[1]? := by
  have hlm : ((List.range m).flatMap f).length = 2 * m :=
    flatMap_range_two_length f m (fun n hn => hlen n (by omega))
  have h1 : List.range N = (List.range (m+1)) ++ (List.range (N-(m+1))).map (m+1 + ·) := by
    have h := @List.range_add (m+1) (N-(m+1))
    rw [show m+1+(N-(m+1)) = N from by omega] at h
    exact h
  have h2 : List.range (m+1) = List.range m ++ [m] := List.range_succ
  rw [h1, h2, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  calc (((List.range m).flatMap f ++ f m) ++ ((List.range (N-(m+1))).map (m+1 + ·)).flatMap f)[2*m+1]?
      = ((List.range m).flatMap f ++ f m)[2*m+1]? :=
        List.getElem?_append_left (by rw [List.length_append, hlm, hlen m hm]; omega)
    _ = (f m)[2*m+1 - ((List.range m).flatMap f).length]? :=
        List.getElem?_append_right (by rw [hlm]; omega)
    _ = (f m)[1]? := by rw [hlm, show 2*m+1-2*m = 1 from by omega]

/-- Indexing into a flatMap of constant-2 blocks: index `2*m` lands on the
    first element of block `m` (getElem? form). -/
lemma flatMap_range_two_getElem?_fst {β : Type*} (f : ℕ → List β) (N m : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) (hm : m < N) :
    ((List.range N).flatMap f)[2*m]? = (f m)[0]? := by
  have hlm : ((List.range m).flatMap f).length = 2 * m :=
    flatMap_range_two_length f m (fun n hn => hlen n (by omega))
  have h1 : List.range N = (List.range (m+1)) ++ (List.range (N-(m+1))).map (m+1 + ·) := by
    have h := @List.range_add (m+1) (N-(m+1))
    rw [show m+1+(N-(m+1)) = N from by omega] at h
    exact h
  have h2 : List.range (m+1) = List.range m ++ [m] := List.range_succ
  rw [h1, h2, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  calc (((List.range m).flatMap f ++ f m) ++ ((List.range (N-(m+1))).map (m+1 + ·)).flatMap f)[2*m]?
      = ((List.range m).flatMap f ++ f m)[2*m]? :=
        List.getElem?_append_left (by rw [List.length_append, hlm, hlen m hm]; omega)
    _ = (f m)[2*m - ((List.range m).flatMap f).length]? :=
        List.getElem?_append_right (by rw [hlm])
    _ = (f m)[0]? := by rw [hlm, show 2*m-2*m = 0 from by omega]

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
  simp only [step, List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- **Right-child rank is the original rank (hmono Gap 3 building block):**
    The right child of position `k` appears in the step output with rank
    `(c.rank k : ℕ)` — the SAME rank as position `k` in the original component.
    (No `hnorm` hypothesis needed — this is by `step`'s definition.)

    This is the key fact for the step monotonicity "right-child" case: the
    right child inherits the original rank, so its rank-tree path matches
    `c`'s path to position `k` (since left children have higher ranks
    `≥ poolSize > c.rank k` and don't affect the parent relations among
    right children). -/
lemma rightChild_rank_is_original {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (k : Fin c.arity) (x : Symbol) :
    ⟨rightChild nba c k x, (c.rank k : ℕ)⟩ ∈ step nba c x := by
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  simp only [step, List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- `step nba c x` has length `2 * c.arity` (each position produces a left-child
    and a right-child entry). -/
lemma step_length {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    (step nba c x).length = 2 * c.arity := by
  unfold step
  rw [List.length_flatMap]
  have heq : ∀ (n : ℕ), n < c.arity →
      ((if hn : n < c.arity then
        let j : Fin c.arity := ⟨n, hn⟩
        [⟨leftChild nba c j x, poolSize + n⟩,
         ⟨rightChild nba c j x, (c.rank j : ℕ)⟩] else ([] : PreSlice Q)).length) = 2 := by
    intro n hn
    rw [dif_pos hn]
    simp only [List.length_cons, List.length_nil]
  rw [List.map_congr_left fun n hn => heq n (List.mem_range.mp hn)]
  rw [show (List.range c.arity).map (fun _ => 2) =
        (List.range c.arity).map (Function.const _ 2) from rfl,
      List.map_const, List.length_range]
  simp only [List.sum_replicate]
  -- Goal: c.arity • 2 = 2 * c.arity, where • is Nat multiplication (via smul).
  show c.arity * 2 = 2 * c.arity
  omega

/-- **Step rank < poolSize ⟹ right child (hmono Gap 3 building block):**
    Any entry in `step nba c x` whose rank is `< poolSize` must be a right child
    (with rank `(c.rank p : ℕ)` for some position `p`). Left children have ranks
    `poolSize + p ≥ poolSize`, so they cannot have rank `< poolSize`.

    This is the key structural fact for step monotonicity: for `k ≤ poolSize`,
    the k-cut of a profile in the step output only involves right children's
    ranks (= `c`'s original ranks), since left children's ranks `≥ poolSize ≥ k`
    are at or beyond the k-cut boundary. -/
lemma step_rank_lt_poolSize_is_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) (hr : e.r < poolSize) :
    ∃ p : Fin c.arity, e.s = rightChild nba c p x ∧ e.r = (c.rank p : ℕ) := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  rw [dif_pos hn_val] at hn_in
  simp at hn_in
  rcases hn_in with heq1 | heq2
  · exfalso
    have : e.r = poolSize + n := by rw [heq1]
    omega
  · refine ⟨⟨n, hn_val⟩, ?_, ?_⟩
    · rw [heq2]
    · rw [heq2]

-- Bookkeeping fact **B3** (PLAN.md): the shape disjunction for step entries.
-- Unlike `step_rank_lt_poolSize_is_rightChild` this makes NO assumption on
-- the rank, so it applies in the small-arity regime where a fresh left-child
-- rank can sit below the dominating rank.
/-- **Step-entry shape (B3):** every entry of `step nba c x` is either a
    left-child entry (fresh rank `poolSize + p ≥ poolSize`) or a right-child
    entry (original rank `(c.rank p : ℕ) < poolSize`). -/
lemma step_entry_shape {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) :
    (∃ p : Fin c.arity, e = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩)
    ∨ (∃ p : Fin c.arity, e = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩) := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  rw [dif_pos hn_val] at hn_in
  simp at hn_in
  rcases hn_in with heq1 | heq2
  · exact Or.inl ⟨⟨n, hn_val⟩, heq1⟩
  · exact Or.inr ⟨⟨n, hn_val⟩, heq2⟩

/-- The `2*m+1`-th entry of `step nba c x` is position `m`'s right-child entry
    `⟨rightChild nba c m x, (c.rank m : ℕ)⟩` (getElem? form; position-level
    companion of `rightChild_rank_is_original`). -/
lemma step_getElem?_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (m : Fin c.arity) :
    (step nba c x)[2*(m:ℕ)+1]? = some ⟨rightChild nba c m x, (c.rank m : ℕ)⟩ := by
  have hlen2 : ∀ n, n < c.arity →
      (if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)).length = 2 := by
    intro n hn; rw [dif_pos hn]; rfl
  have hun : step nba c x = (List.range c.arity).flatMap (fun n =>
      if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)) := rfl
  rw [hun, flatMap_range_two_getElem?_snd _ c.arity m hlen2 m.2]
  show ((if hm2 : (m:ℕ) < c.arity then
      let i : Fin c.arity := ⟨(m:ℕ), hm2⟩
      ([⟨leftChild nba c i x, poolSize + (m:ℕ)⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
      else ([] : PreSlice Q)))[1]? = some ⟨rightChild nba c m x, (c.rank m : ℕ)⟩
  rw [dif_pos m.2]; rfl

lemma step_getElem?_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (m : Fin c.arity) :
    (step nba c x)[2*(m:ℕ)]? = some ⟨leftChild nba c m x, poolSize + (m : ℕ)⟩ := by
  have hlen2 : ∀ n, n < c.arity →
      (if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)).length = 2 := by
    intro n hn; rw [dif_pos hn]; rfl
  have hun : step nba c x = (List.range c.arity).flatMap (fun n =>
      if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)) := rfl
  rw [hun, flatMap_range_two_getElem?_fst _ c.arity m hlen2 m.2]
  show ((if hm2 : (m:ℕ) < c.arity then
      let i : Fin c.arity := ⟨(m:ℕ), hm2⟩
      ([⟨leftChild nba c i x, poolSize + (m:ℕ)⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
      else ([] : PreSlice Q)))[0]? = some ⟨leftChild nba c m x, poolSize + (m : ℕ)⟩
  rw [dif_pos m.2]; rfl

/-- **The `2m`-th step entry IS position `m`'s left-child entry (M4.4c, was 7
    inline unpack dances in `step_profile_mono`).** -/
lemma step_entry_leftChild {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (j : Fin c.arity)
    (hj : 2*(j:ℕ) < (step nba c x).length) :
    ((step nba c x)[2*(j:ℕ)]'hj) = ⟨leftChild nba c j x, poolSize + (j : ℕ)⟩ := by
  obtain ⟨_hbound, hget⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_leftChild nba c x j)
  exact hget

/-- **The `2m+1`-th step entry IS position `m`'s right-child entry (M4.4c, was
    7 inline unpack dances in `step_profile_mono`).** -/
lemma step_entry_rightChild {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (j : Fin c.arity)
    (hj : 2*(j:ℕ)+1 < (step nba c x).length) :
    ((step nba c x)[2*(j:ℕ)+1]'hj) = ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := by
  obtain ⟨_hbound, hget⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba c x j)
  exact hget

/-- **The rank of the step entry at an even index `j = 2m` is `poolSize + m`
    (the LC(m) entry's rank; M4.4c, was two inline window-bound dances in
    `step_profile_mono`).** -/
lemma step_getElem_rank_leftChild {poolSize : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (j : ℕ) (hj : j < (step nba c x).length) (hmod : j % 2 = 0)
    (hm : j / 2 < c.arity) :
    ((step nba c x)[j]'hj).r = poolSize + j / 2 := by
  have hj2 : j = 2 * (j / 2) := by omega
  have h1 : (step nba c x)[j]? =
      some ⟨leftChild nba c (⟨j / 2, hm⟩ : Fin c.arity) x, poolSize + j / 2⟩ := by
    conv_lhs => rw [hj2]
    exact step_getElem?_leftChild nba c x ⟨j / 2, hm⟩
  obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
  have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
      ((step nba c x)[j]'h' : PreEntry Q) := rfl
  rw [hEq, hget']

/-- **The rank of the step entry at an odd index `j = 2m+1` is `c.rank m`
    (the RC(m) entry's rank; M4.4c, was two inline window-bound dances in
    `step_profile_mono`).** -/
lemma step_getElem_rank_rightChild {poolSize : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (j : ℕ) (hj : j < (step nba c x).length) (hmod : j % 2 = 1)
    (hm : j / 2 < c.arity) :
    ((step nba c x)[j]'hj).r = (c.rank ⟨j / 2, hm⟩ : ℕ) := by
  have hj2 : j = 2 * (j / 2) + 1 := by omega
  have h1 : (step nba c x)[j]? =
      some ⟨rightChild nba c (⟨j / 2, hm⟩ : Fin c.arity) x,
        (c.rank ⟨j / 2, hm⟩ : ℕ)⟩ := by
    conv_lhs => rw [hj2]
    exact step_getElem?_rightChild nba c x ⟨j / 2, hm⟩
  obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
  have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
      ((step nba c x)[j]'h' : PreEntry Q) := rfl
  rw [hEq, hget']

/-- **The nonempty-filter count is monotone in the take-bound (M4.4c, was 3
    inline copies inside `step_profile_mono`).** -/
lemma filter_count_mono (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (j₁ j₂ : ℕ) (hle : j₁ ≤ j₂) (_hlen₂ : j₂ < ps.length) :
    ((ps.take j₁).filter (·.s.Nonempty)).length
      ≤ ((ps.take j₂).filter (·.s.Nonempty)).length := by
  have htake : ps.take j₁ = (ps.take j₂).take j₁ := by
    rw [List.take_take, Nat.min_eq_left hle]
  calc ((ps.take j₁).filter (·.s.Nonempty)).length
      = (((ps.take j₂).take j₁).filter (·.s.Nonempty)).length := by rw [htake]
    _ ≤ ((ps.take j₂).filter (·.s.Nonempty)).length :=
      List.Sublist.length_le (List.Sublist.filter _
        (List.take_sublist j₁ (ps.take j₂)))

/-! ## Pre-slice → Component (closing the loop) + pipeline invariants -/

/-! ### Pipeline invariants: non-emptiness (used by `preSliceToComponent`) -/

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
lemma prune_keeps_nonempty (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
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
    [Fintype Q]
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
    [Fintype Q]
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

/-- **Absorber bound (consolidation floor over an absorbed empty):** if the
    non-empty entry `h` sits at position `i`, the empty entry `e` at position
    `j > i`, and every entry strictly between them is empty, then `e` falls
    into `h`'s trailing consolidation window, so the entry emitted for `h`'s
    slot has rank `≤ e.r` (the consolidated rank is `min(h.r :: trailing)` and
    `e.r` lies in the trailing list; thesis det:413–414). This is the
    "surviving entry's α̃ is at most the rank of any empty entry it absorbs"
    bound used for the ≥k parent case. -/
lemma prune_absorb_empty_rank_le (ps : PreSlice Q) (i j : ℕ) (h e : PreEntry Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hi : ps[i]? = some h) (hj : ps[j]? = some e) (hij : i < j)
    (hwin : ∀ i' : ℕ, i < i' → i' < j → ∀ x : PreEntry Q,
      ps[i']? = some x → ¬ x.s.Nonempty)
    (hne : h.s.Nonempty) (he_empty : ¬ e.s.Nonempty) :
    ∃ e' ∈ (prune ps).slice, e'.s = h.s ∧ e'.r ≤ e.r := by
  -- Cons structure of the drops at `i` and `j`.
  obtain ⟨t, hdropi⟩ : ∃ t, ps.drop i = h :: t := by
    have hd0 : (ps.drop i)[0]? = some h := by rw [List.getElem?_drop]; simpa using hi
    cases hd : ps.drop i with
    | nil => rw [hd] at hd0; simp at hd0
    | cons a t =>
      rw [hd] at hd0
      simp only [List.getElem?_cons_zero] at hd0
      injection hd0 with h1
      subst h1
      exact ⟨t, rfl⟩
  have hti : t = ps.drop (i + 1) := by
    show (h :: t).drop 1 = ps.drop (i + 1)
    rw [← hdropi, List.drop_drop]
  obtain ⟨t₀, hdropj⟩ : ∃ t₀, ps.drop j = e :: t₀ := by
    have hd0 : (ps.drop j)[0]? = some e := by rw [List.getElem?_drop]; simpa using hj
    cases hd : ps.drop j with
    | nil => rw [hd] at hd0; simp at hd0
    | cons a t₀ =>
      rw [hd] at hd0
      simp only [List.getElem?_cons_zero] at hd0
      injection hd0 with h1
      subst h1
      exact ⟨t₀, rfl⟩
  have htj : t₀ = ps.drop (j + 1) := by
    show (e :: t₀).drop 1 = ps.drop (j + 1)
    rw [← hdropj, List.drop_drop]
  -- The window between `h` and `e` is all-empty.
  have hmid : ∀ x ∈ (ps.drop (i + 1)).take (j - i - 1), ¬ x.s.Nonempty := by
    intro x hx
    obtain ⟨k, hk, hget⟩ := List.mem_take_iff_getElem.mp hx
    have hklen : k < (ps.drop (i + 1)).length := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
    have hlen : (ps.drop (i + 1)).length = ps.length - (i + 1) := by simp
    rw [List.getElem_drop] at hget
    refine hwin (i + 1 + k) (by omega) (by omega) x ?_
    rw [List.getElem?_eq_getElem (by omega)]
    rw [hget]
  -- Reach the held state: walking over any prefix, the entry `h` becomes held
  -- with an empty trailing list, then the mid-empties and `e` accumulate into
  -- the trailing list, putting `e.r` into it.
  have reach : ∀ (mid : PreSlice Q), (∀ x ∈ mid, ¬ x.s.Nonempty) →
      ∀ (tr : List ℕ) (ac : PruneWalkResult Q),
      ∃ e' ∈ (pruneWalk (mid ++ e :: ps.drop (j + 1)) (some h) tr ac).sliceRev,
        e'.s = h.s ∧ e'.r ≤ e.r := by
    intro mid
    induction mid with
    | nil =>
      intro _ tr ac
      simp only [List.nil_append, pruneWalk]
      simp only [↓if_neg he_empty]
      exact pruneWalk_held_survives_rank_le_trailing (ps.drop (j + 1)) h (e.r :: tr)
        { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty,
                   imgAlphaHat := e.r :: ac.imgAlphaHat } hne e.r List.mem_cons_self
    | cons m₀ m' ih =>
      intro hmid tr ac
      simp only [List.cons_append, pruneWalk]
      simp only [↓if_neg (hmid m₀ List.mem_cons_self)]
      exact ih (fun x hx => hmid x (List.mem_cons_of_mem _ hx)) (m₀.r :: tr)
        { ac with ranksAtEmpty := m₀.r :: ac.ranksAtEmpty,
                   imgAlphaHat := m₀.r :: ac.imgAlphaHat }
  have thru : ∀ (pre : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      ∃ e' ∈ (pruneWalk
        (pre ++ h :: ((ps.drop (i + 1)).take (j - i - 1) ++ e :: ps.drop (j + 1)))
        held tr ac).sliceRev, e'.s = h.s ∧ e'.r ≤ e.r := by
    intro pre
    induction pre with
    | nil =>
      intro held tr ac
      simp only [List.nil_append, pruneWalk]
      simp only [↓if_pos hne]
      cases held with
      | none =>
        exact reach _ hmid [] { ac with imgAlphaHat := h.r :: ac.imgAlphaHat }
      | some h₀ =>
        exact reach _ hmid []
          { ac with sliceRev := ⟨h₀.s, (h₀.r :: tr).minD h₀.r⟩ :: ac.sliceRev,
                     imgAlphaHat := h.r :: ac.imgAlphaHat }
    | cons hd tl ih =>
      intro held tr ac
      simp only [List.cons_append, pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none =>
          exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
        | some h₀ =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨h₀.s, (h₀.r :: tr).minD h₀.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat }
  -- Assemble the split of `ps`.
  have h3 : (ps.drop (i + 1)).drop (j - i - 1) = ps.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  have hsplit : ps = ps.take i ++ h
      :: ((ps.drop (i + 1)).take (j - i - 1) ++ e :: ps.drop (j + 1)) := by
    calc ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
      _ = ps.take i ++ h :: t := by rw [hdropi]
      _ = ps.take i ++ h :: ps.drop (i + 1) := by rw [hti]
      _ = ps.take i ++ h :: ((ps.drop (i + 1)).take (j - i - 1)
            ++ (ps.drop (i + 1)).drop (j - i - 1)) := by rw [List.take_append_drop]
      _ = ps.take i ++ h :: ((ps.drop (i + 1)).take (j - i - 1) ++ ps.drop j) := by rw [h3]
      _ = ps.take i ++ h :: ((ps.drop (i + 1)).take (j - i - 1)
            ++ e :: ps.drop (j + 1)) := by rw [hdropj, htj]
  obtain ⟨e', he'mem, he's, he'r⟩ := thru (ps.take i) none [] ⟨[], [], []⟩
  refine ⟨e', ?_, he's, he'r⟩
  simp only [prune]
  rw [hsplit, List.mem_reverse]
  exact he'mem

lemma domRank_le_of_green (ps : PreSlice Q)
    [Fintype Q]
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
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  rw [Set.mem_setOf_eq] at hr
  have hGA : r ∈ A := List.mem_append_left _ hr
  rw [hk]
  exact List.minD_le_of_mem _ A r hGA

/-- **Dominating rank is at most any red rank:** If `r` is red
    (i.e. `r ∈ R`), then `domRank = minD (2|Q|+1) (G ++ R) ≤ r`, since `r ∈ R → r ∈ G ++ R`
    and the minimum is at most every element. -/
lemma domRank_le_of_red (ps : PreSlice Q)
    [Fintype Q]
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
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  rw [Set.mem_setOf_eq] at hr
  have hRA : r ∈ A := List.mem_append_right _ hr
  rw [hk]
  exact List.minD_le_of_mem _ A r hRA

/-- **Red ranks are exactly the `img(α̂)` ranks that did not survive. -/
lemma red_iff (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).red ↔
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat ∧
      r ∉ (prune ps).slice.map (·.r) := by
  simp only [prune]
  constructor
  · intro h
    simp only [Set.mem_setOf_eq] at h
    rw [List.mem_filter] at h
    exact ⟨h.1, by simpa using h.2⟩
  · intro ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq]
    rw [List.mem_filter]
    exact ⟨h1, by simpa using h2⟩

/-- `imgAlphaHat` grows along `pruneWalk`. -/
lemma imgAlphaHat_subset_pruneWalk (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ac.imgAlphaHat ⊆ (pruneWalk l held tr ac).imgAlphaHat := by
  induction l generalizing held tr ac with
  | nil => simp only [pruneWalk]; cases held <;> simp
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · rw [if_pos hhd]
      cases held with
      | none =>
        have := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
        intro x hx
        exact this (List.mem_cons_of_mem _ hx)
      | some h =>
        have := ih (some hd) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
        intro x hx
        exact this (List.mem_cons_of_mem _ hx)
    · rw [if_neg hhd]
      have := ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
      intro x hx
      exact this (List.mem_cons_of_mem _ hx)

/-- `ranksAtEmpty` grows along `pruneWalk`. -/
lemma ranksAtEmpty_subset_pruneWalk (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ac.ranksAtEmpty ⊆ (pruneWalk l held tr ac).ranksAtEmpty := by
  induction l generalizing held tr ac with
  | nil => simp only [pruneWalk]; cases held <;> simp
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · rw [if_pos hhd]
      cases held with
      | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
      | some h => exact ih (some hd) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
    · rw [if_neg hhd]
      have := ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
      intro x hx
      exact this (List.mem_cons_of_mem _ hx)

/-- Every entry's rank lands in `imgAlphaHat` (= `img(α̂)`). -/
lemma imgAlphaHat_mem_of_mem (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) :
    e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), e ∈ l →
      e.r ∈ (pruneWalk l held tr ac).imgAlphaHat := by
    intro l held tr ac he'
    induction l generalizing held tr ac with
    | nil => exact absurd he' (by simp)
    | cons hd tl ih =>
      simp only [pruneWalk]
      rcases List.mem_cons.mp he' with rfl | htl
      · by_cases hhd : e.s.Nonempty
        · rw [if_pos hhd]
          cases held with
          | none =>
            exact imgAlphaHat_subset_pruneWalk tl (some e) [] _ List.mem_cons_self
          | some hh =>
            exact imgAlphaHat_subset_pruneWalk tl (some e) [] _ List.mem_cons_self
        · rw [if_neg hhd]
          exact imgAlphaHat_subset_pruneWalk tl held (e.r :: tr) _ List.mem_cons_self
      · by_cases hhd : hd.s.Nonempty
        · rw [if_pos hhd]
          cases held with
          | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
          | some hh => exact ih (some hd) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
        · rw [if_neg hhd]
          exact ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
  exact h ps none [] ⟨[], [], []⟩ he


/-- **Converse of `imgAlphaHat_mem_of_mem`:** every rank in `imgAlphaHat` is the
    rank of some step entry (`img(α̂)` is exactly the set of step ranks).
    Needed to exhibit the rank-`k` entry in the k-never-red argument
    (det:1518–1532). -/
lemma imgAlphaHat_rank_of_entry (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat) :
    ∃ e ∈ ps, e.r = r := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), r ∈ (pruneWalk l held tr ac).imgAlphaHat →
      r ∈ ac.imgAlphaHat ∨ ∃ e ∈ l, e.r = r := by
    intro l held tr ac
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => intro h'; exact Or.inl h'
      | some e => intro h'; exact Or.inl h'
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · rw [if_pos hhd]
        cases held with
        | none =>
          have h' := ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat }
          intro hr'
          rcases h' hr' with hmem | hex
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
            · exact Or.inl hmem'
          · obtain ⟨e, hem, hrr⟩ := hex
            exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
        | some hh =>
          have h' := ih (some hd) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat }
          intro hr'
          rcases h' hr' with hmem | hex
          · rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
            · exact Or.inl hmem'
          · obtain ⟨e, hem, hrr⟩ := hex
            exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
      · rw [if_neg hhd]
        have h' := ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat }
        intro hr'
        rcases h' hr' with hmem | hex
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
          · exact Or.inl hmem'
        · obtain ⟨e, hem, hrr⟩ := hex
          exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, hrr⟩
  rcases h ps none [] ⟨[], [], []⟩ hr with h' | hex
  · exact absurd h' (by simp : ¬ (r ∈ (⟨[], [], []⟩ : PruneWalkResult Q).imgAlphaHat))
  · exact hex


/-- **Every component rank below k survives the prune** (k-never-red asset):
    a position j with rank r < k has its RC entry in the step with rank r;
    if r were not in img(α̃), r would be red (r ∈ img(α̂), r ∉ img(α̃)),
    forcing domRank ≤ r < k — contradicting domRank ≥ k.  Hence r ∈ img(α̃). -/
lemma rank_lt_k_in_slice {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (j : Fin c.arity) :
    (c.rank j : ℕ) < k →
    (c.rank j : ℕ) ∈ (prune (step nba c x)).slice.map (·.r) := by
  intro hjk
  have he : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈ step nba c x := by
    rw [List.mem_iff_getElem?]
    refine ⟨2 * (j : ℕ) + 1, ?_⟩
    exact step_getElem?_rightChild nba c x j
  have hhat : (c.rank j : ℕ)
      ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat :=
    imgAlphaHat_mem_of_mem (step nba c x) _ he
  by_contra hnot
  have hred : (c.rank j : ℕ) ∈ (prune (step nba c x)).red :=
    (red_iff (step nba c x) _).mpr ⟨hhat, hnot⟩
  have := domRank_le_of_red (step nba c x) _ hred
  omega

/-- Every empty entry's rank lands in `ranksAtEmpty`. -/
lemma ranksAtEmpty_mem_of_empty (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hne : ¬ e.s.Nonempty) :
    e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), e ∈ l →
      e.r ∈ (pruneWalk l held tr ac).ranksAtEmpty := by
    intro l held tr ac he'
    induction l generalizing held tr ac with
    | nil => exact absurd he' (by simp)
    | cons hd tl ih =>
      simp only [pruneWalk]
      rcases List.mem_cons.mp he' with rfl | htl
      · rw [if_neg hne]
        exact ranksAtEmpty_subset_pruneWalk tl held (e.r :: tr) _ List.mem_cons_self
      · by_cases hhd : hd.s.Nonempty
        · rw [if_pos hhd]
          cases held with
          | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
          | some hh => exact ih (some hd) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
        · rw [if_neg hhd]
          exact ih held (hd.r :: tr) { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty, imgAlphaHat := hd.r :: ac.imgAlphaHat } htl
  exact h ps none [] ⟨[], [], []⟩ he

/-- **Entries with rank below the dominating rank are non-empty (det:1479–1482):**
    if `e.r < domRank`, then `e` cannot be empty — its rank would be at-empty, and
    either green (if it survives in the image) or red (if not), in both cases
    forcing `domRank ≤ e.r`. This is the thesis's "no rank `< k_i` marked an
    empty set after `step`". -/
lemma nonempty_of_rank_lt_domRank (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hr : e.r < (prune ps).domRank) :
    e.s.Nonempty := by
  by_contra hne
  have h_rae := ranksAtEmpty_mem_of_empty ps e he hne
  have h_hat := imgAlphaHat_mem_of_mem ps e he
  by_cases himg : e.r ∈ (prune ps).slice.map (·.r)
  · have h_green : e.r ∈ (prune ps).green :=
      (green_iff_in_slice_and_ranksAtEmpty ps e.r).mpr ⟨himg, h_rae⟩
    have := domRank_le_of_green ps e.r h_green
    omega
  · have h_red : e.r ∈ (prune ps).red :=
      (red_iff ps e.r).mpr ⟨h_hat, himg⟩
    have := domRank_le_of_red ps e.r h_red
    omega

/-- **Consolidated rank tracking:** For any rank `r` in the surviving slice,
    either `r` was the original rank of some non-empty entry in `ps`, or
    `r ∈ ranksAtEmpty` (it came from a trailing empty through consolidation).

    This is the key plumbing fact: it connects surviving ranks to either
    non-empty entries (original ranks) or empty entries (ranksAtEmpty).
    Combined with `green_iff_in_slice_and_ranksAtEmpty`, this gives:
    if `r` is in the surviving slice and `r` came from a trailing empty,
    then `r` is GREEN. -/
lemma consolidated_rank_tracking (ps : PreSlice Q)
    [Fintype Q]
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
        simp only [] at hx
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
    [Fintype Q]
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

/-- **Origin of a low pruned rank (B3-consumable):** a pruned-slice rank `r`
    below the dominating rank `k` is either an old right-child rank (equal to
    `(c.rank p : ℕ)` for some position) or a fresh left-child rank
    (`≥ poolSize`).  NO `k ≤ poolSize` hypothesis — the disjunction is what
    survives in the small-arity regime (a fresh LC block cannot consolidate
    below its fresh value without a smaller surviving empty rank, i.e. green
    below `k`). -/
lemma pruned_lt_domRank_origin {poolSize : ℕ}
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank)
    (r : ℕ) (hr_mem : r ∈ (prune (step nba c x)).slice.map (·.r)) (hrk : r < k) :
    (∃ p : Fin c.arity, r = (c.rank p : ℕ)) ∨ poolSize ≤ r := by
  have hr_dom : r < (prune (step nba c x)).domRank := hrk.trans_le hdom
  obtain ⟨e, he_mem, he_ne, he_r⟩ :=
    surviving_rank_below_domRank_from_nonempty (step nba c x) r hr_mem hr_dom
  rcases step_entry_shape nba c x e he_mem with ⟨p, hp⟩ | ⟨p, hp⟩
  · right
    have hr_fresh : e.r = poolSize + (p : ℕ) := by rw [hp]
    omega
  · left
    exact ⟨p, by rw [← he_r, hp]⟩

/-- **Consolidated rank less than original implies in ranksAtEmpty:**
    If a non-empty entry `e` with rank `e.r` survives prune with a DIFFERENT
    consolidated rank `r < e.r`, then `r ∈ ranksAtEmpty` (it came from a
    trailing empty through `min(e.r :: trailing)`).

    This is the key fact for Case B of `step3_4_combined`: if the left child's
    fresh rank is `poolSize + m` but the consolidated rank `r < poolSize + m`,
    then `r` came from trailing → `r ∈ ranksAtEmpty` → `r` is green. -/
lemma consolidated_lt_original_in_ranksAtEmpty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (_he : e ∈ ps) (_hne : e.s.Nonempty)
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
      · simp only [ ↓if_pos hhd] at he' ⊢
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
      · simp only [ ↓if_neg hhd] at he' ⊢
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
    [Fintype Q]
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

/-- **Prune preserves low-rank non-empty entries (hmono Gap 2: prune k-cut
    preservation, det:1479–1496).** If a non-empty entry `e` has rank `r` strictly
    below `domRank`, then `e` survives `prune` with its rank UNCHANGED (not
    consolidated to a smaller value).

    *Proof:* By `nonempty_entry_survives_prune_rank_le`, `e` survives with rank
    `≤ r`. If the surviving rank `r'` is strictly less than `r`, then
    `consolidated_lt_original_in_ranksAtEmpty` puts `r'` in `ranksAtEmpty`, hence
    `r'` is green (`green_iff_in_slice_and_ranksAtEmpty`), so `domRank ≤ r'`
    (`domRank_le_of_green`) — contradicting `r' < r < domRank`. So `r' = r`. -/
lemma prune_preserves_low_rank_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e : PreEntry Q) (he : e ∈ ps) (hne : e.s.Nonempty)
    (hunique : ∀ e' ∈ ps, e'.s = e.s → e'.r = e.r)
    (hr_lt : e.r < (prune ps).domRank) :
    ∃ e' ∈ (prune ps).slice, e'.s = e.s ∧ e'.r = e.r := by
  obtain ⟨e', he'_mem, he'_s, he'_le⟩ :=
    nonempty_entry_survives_prune_rank_le ps e he hne
  by_cases heq : e'.r = e.r
  · exact ⟨e', he'_mem, he'_s, heq⟩
  have h_lt : e'.r < e.r := by omega
  have hr_witness : ∃ e'' ∈ (prune ps).slice, e''.s = e.s ∧ e''.r = e'.r :=
    ⟨e', he'_mem, he'_s, rfl⟩
  have h_in_empty : e'.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    consolidated_lt_original_in_ranksAtEmpty ps e he hne hunique e'.r hr_witness heq
  have hr_slice : e'.r ∈ (prune ps).slice.map (·.r) := by
    simp only [List.mem_map]
    exact ⟨e', he'_mem, rfl⟩
  have h_green : e'.r ∈ (prune ps).green :=
    (green_iff_in_slice_and_ranksAtEmpty ps e'.r).mpr ⟨hr_slice, h_in_empty⟩
  have hdom := domRank_le_of_green ps e'.r h_green
  omega

/-- **The quiet-values pigeonhole (M4.4c δ-phase, extracted from
    `normalize_rank_ge_of_quiet`):** if every value `v < k` occurs somewhere
    in the slice and the value at `z` is `≥ k`, then at least `k` entries
    have rank strictly below the value at `z`. -/
lemma filter_below_length_ge_of_quiet (s : PreSlice Q)
    [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ) (z : ℕ) (hz : z < s.length)
    (hquiet : ∀ v : ℕ, v < k → v ∈ s.map (·.r))
    (hval : k ≤ (s[z]'hz).r) :
    k ≤ (s.filter (fun e => e.r < (s[z]'hz).r)).length := by
  -- the k quiet values sit strictly below the slice value at z
  have h_sub : ∀ v ∈ Finset.range k,
      v ∈ (s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r) := by
    intro v hv
    have hvk : v < k := Finset.mem_range.mp hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp (hquiet v hvk)
    refine List.mem_map.mpr ⟨e', ?_, he'_r⟩
    refine List.mem_filter.mpr ⟨he'_mem, ?_⟩
    have hltv : e'.r < (s[z]'hz).r := by omega
    rw [decide_eq_true_iff.mpr hltv]
  have hrange : (Finset.range k).card = k := Finset.card_range k
  have hcard : (Finset.range k).card ≤
      ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).toFinset.card := by
    refine Finset.card_le_card ?_
    intro v hv
    exact List.mem_toFinset.mpr (h_sub v hv)
  have hcard2 : ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).toFinset.card
      ≤ ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).length :=
    List.toFinset_card_le _
  have hmaplen : ((s.filter (fun e => e.r < (s[z]'hz).r)).map (·.r)).length
      = (s.filter (fun e => e.r < (s[z]'hz).r)).length := by simp
  omega

/-- **The dense-rank floor from the quiet names (M4.4c, the hardened seam-floor
    core — no old-component density anywhere):** in a pre-slice with
    pairwise-distinct ranks, if the value at position `z` is `≥ k` and every
    value `v < k` occurs somewhere in the slice, then the dense-normalized
    rank at `z` is `≥ k` — there are `k` distinct values strictly below. -/
lemma normalize_rank_ge_of_quiet (s : PreSlice Q)
    [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < s.length) (hb : b < s.length), a ≠ b →
      (s[a]'ha).r ≠ (s[b]'hb).r)
    (k : ℕ) (z : ℕ) (hz : z < s.length)
    (hquiet : ∀ v : ℕ, v < k → v ∈ s.map (·.r))
    (hval : k ≤ (s[z]'hz).r) :
    k ≤ ((normalize s)[z]'(by rw [normalize_length]; exact hz)).r := by
  have h_len := filter_below_length_ge_of_quiet s k z hz hquiet hval
  have h_count := normalize_dense_rank_eq_count s h_inj z hz
  rw [h_count]
  exact h_len

/-- **The dense-rank lower bound by the below-count (M4.4c δ-phase, the
    duplicate-tolerant form of `normalize_dense_rank_eq_count`):** the dense
    rank at `i` is at least the number of entries with strictly smaller rank
    (the tie term only adds).  Holds unconditionally — no injectivity. -/
lemma normalize_rank_ge_count (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < ps.length) :
    (ps.filter (fun e' => e'.r < (ps[i]'hi).r)).length ≤
      ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r := by
  simp only [normalize, List.getElem_mapIdx]
  omega

/-- **Filter-length monotonicity under a pointwise implication** (the
    counting primitive for the dense-order mirror). -/
private lemma filter_length_le_of_imp {α : Type*} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) (l : List α) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · have hq : q a = true := h a hp
      simp [hp, hq]
      exact ih
    · by_cases hq : q a = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        exact ih

/-- **Filter-length additivity for disjoint predicates** (the counting
    primitive for the dense-order mirror's strict case). -/
private lemma filter_or_length {α : Type*} (p q : α → Bool)
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) (l : List α) :
    (l.filter (fun x => p x || q x)).length
      = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a with
    | true =>
      cases hqa : q a with
      | true => exact absurd ⟨hpa, hqa⟩ (hdisj a)
      | false =>
        have hor : (p a || q a) = true := by simp [hpa]
        have hnq : ¬ (q a = true) := by rw [hqa]; simp
        rw [List.filter_cons, if_pos hor, List.filter_cons, if_pos hpa,
          List.filter_cons, if_neg hnq]
        simp only [List.length_cons]
        rw [ih]
        omega
    | false =>
      cases hqa : q a with
      | true =>
        have hor : (p a || q a) = true := by simp [hqa]
        have hnp : ¬ (p a = true) := by rw [hpa]; simp
        rw [List.filter_cons, if_pos hor, List.filter_cons, if_neg hnp,
          List.filter_cons, if_pos hqa]
        simp only [List.length_cons]
        rw [ih]
        omega
      | false =>
        have hor : ¬ ((p a || q a) = true) := by simp [hpa, hqa]
        have hnp : ¬ (p a = true) := by rw [hpa]; simp
        have hnq : ¬ (q a = true) := by rw [hqa]; simp
        rw [List.filter_cons, if_neg hor, List.filter_cons, if_neg hnp,
          List.filter_cons, if_neg hnq, ih]

/-- **The merged-value bound by the member ranks (M4.4c δ-phase M1, the
    strategy-free core):** if every member of group `j'` has rank `≥ B`, then
    the merged value (the sInf of the member ranks) is `≥ B`. -/
lemma mergedEntry_ge_of_members_ge {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j' : Fin (σ.grpMax + 1)) (B : ℕ)
    (h : ∀ i : Fin ps.length, σ.grp i = (j' : ℕ) → B ≤ (ps[i]'i.isLt).r) :
    B ≤ (mergedEntry ps σ j').r := by
  unfold mergedEntry
  have hmem : ∀ x ∈ {x | ∃ i : Fin ps.length, σ.grp i = (j' : ℕ) ∧
      (ps[i]'i.isLt).r = x}, B ≤ x := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [← hx]; exact h i hi
  have hne : {x | ∃ i : Fin ps.length, σ.grp i = (j' : ℕ) ∧
      (ps[i]'i.isLt).r = x}.Nonempty := by
    obtain ⟨i, hi⟩ := MergeSpec.grp_surj σ (j' : ℕ) (Nat.lt_succ_iff.mp j'.isLt)
    exact ⟨(ps[i]'i.isLt).r, i, hi, rfl⟩
  exact le_csInf hne hmem

/-- **The dense-order mirror (M4.4c δ-phase, the σ-side ζ-minimality core):**
    in any slice, an earlier position with a smaller-or-equal value has a
    smaller-or-equal dense rank (the tie term is position-monotone). -/
lemma normalize_dense_le_of_le {ps : PreSlice Q}
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i ≤ j)
    (hv : (ps[i]'hi).r ≤ (ps[j]'hj).r) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≤
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  -- the below-count grows with the threshold
  have hbelow : (ps.filter (fun e => e.r < (ps[i]'hi).r)).length ≤
      (ps.filter (fun e => e.r < (ps[j]'hj).r)).length := by
    refine filter_length_le_of_imp _ _ (fun e he => ?_) ps
    have h1 : e.r < (ps[i]'hi).r := by simpa using he
    simpa using Nat.lt_of_lt_of_le h1 hv
  -- the tie term is position-monotone (take i ⊆ take j)
  have htake : (ps.take i).Sublist (ps.take j) := by
    have h1 : ps.take i = (ps.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [h1]
    exact List.take_sublist _ _
  by_cases heq : (ps[i]'hi).r = (ps[j]'hj).r
  · -- equal values: the tie term is position-monotone (take i ⊆ take j)
    have htake : ps.take i = (ps.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    have hsub : (ps.take i).Sublist (ps.take j) := by
      rw [htake]; exact List.take_sublist i (ps.take j)
    have htie : ((ps.take i).filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        ((ps.take j).filter (fun e => e.r = (ps[i]'hi).r)).length :=
      List.Sublist.length_le (List.Sublist.filter _ hsub)
    have hD : ((ps.take j).filter (fun e => e.r = (ps[j]'hj).r)).length
        = ((ps.take j).filter (fun e => e.r = (ps[i]'hi).r)).length := by
      rw [heq]
    simp only [normalize, List.getElem_mapIdx]
    omega
  · -- strictly smaller: the below-vj class contains the below-vi class
    -- and all rank-=(vi) entries, in particular the tie entries of i
    have hvlt : (ps[i]'hi).r < (ps[j]'hj).r := Nat.lt_of_le_of_ne hv heq
    have hkey : (ps.filter (fun e => e.r < (ps[i]'hi).r)).length
        + (ps.filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        (ps.filter (fun e => e.r < (ps[j]'hj).r)).length := by
      have hsplit : (ps.filter (fun e => decide (e.r < (ps[i]'hi).r)
            || decide (e.r = (ps[i]'hi).r))).length
          = (ps.filter (fun e => decide (e.r < (ps[i]'hi).r))).length
            + (ps.filter (fun e => decide (e.r = (ps[i]'hi).r))).length :=
        filter_or_length (fun e => decide (e.r < (ps[i]'hi).r))
          (fun e => decide (e.r = (ps[i]'hi).r))
          (fun e h => by
            simp at h
            omega) ps
      have himp : (ps.filter (fun e => decide (e.r < (ps[i]'hi).r)
            || decide (e.r = (ps[i]'hi).r))).length ≤
          (ps.filter (fun e => decide (e.r < (ps[j]'hj).r))).length :=
        filter_length_le_of_imp
          (fun e => decide (e.r < (ps[i]'hi).r) || decide (e.r = (ps[i]'hi).r))
          (fun e => decide (e.r < (ps[j]'hj).r))
          (fun e he => by
            simp only [Bool.or_eq_true, decide_eq_true_iff] at he ⊢
            omega) ps
      omega
    have hB : ((ps.take i).filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        (ps.filter (fun e => e.r = (ps[i]'hi).r)).length :=
      List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist i ps))
    simp only [normalize, List.getElem_mapIdx]
    omega

/-- **The slot map (M4.4c δ-phase, the thesis's position-shift abstraction):**
    a map from pruned positions to component slots that never goes backwards
    and never skips a `< k` entry — everything the seam proofs consume about
    the identity count (ω = id) and the merge slot map (ω = grp). -/
structure SlotMap (ps : PreSlice Q) (k : ℕ) where
  /-- the map itself -/
  ω : ℕ → ℕ
  /-- monotone: never goes backwards -/
  mono : ∀ a b : ℕ, a ≤ b → ω a ≤ ω b
  /-- no-skip: a `< k` entry's slot is not passed over by a later position's
      slot -/
  noskip : ∀ (b : Fin ps.length) (c : ℕ), (b : ℕ) < c → c < ps.length →
    ((ps[b]'b.isLt).r < k) → ω b < ω c
  /-- right-anchored strictness: no earlier slot reaches a `< k` entry's slot
      (monotone + the C1 singleton at the `< k` entry) -/
  noskip_at : ∀ (b : Fin ps.length) (c : Fin ps.length), (b : ℕ) < (c : ℕ) →
    ((ps[c]'c.isLt).r < k) → ω b < ω c

/-- The identity slot map (the Muller–Schupp pipeline): every position maps
    to itself. -/
def idSlotMap (ps : PreSlice Q) (k : ℕ) : SlotMap ps k where
  ω := fun a => a
  mono := fun _ _ h => h
  noskip := by
    intro b c hbc _ _; exact hbc
  noskip_at := by
    intro b c hbc _; exact hbc

/-- **The merge slot map IS a slot map (M4.4c δ-phase, the σ instantiation):**
    `grp` is monotone (`MergeSpec.mono`) and never skips a `< k` entry — the
    entry sits in its C1 singleton group, so any later position's group label
    is strictly larger.  The map is totalized by saturating at `grpMax` for
    out-of-range arguments (never consumed — the seam proofs only apply `ω`
    to in-range positions). -/
noncomputable def mergeSlotMapω {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (a : ℕ) : ℕ :=
  if h : a < ps.length then σ.grp ⟨a, h⟩ else σ.grpMax

noncomputable def mergeSlotMap {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) : SlotMap ps k where
  ω := mergeSlotMapω σ
  mono := by
    intro a b hab
    unfold mergeSlotMapω
    by_cases hA : a < ps.length
    · by_cases hB : b < ps.length
      · have hAB : a < ps.length := Nat.lt_of_le_of_lt hab hB
        rw [dif_pos hA, dif_pos hB]
        exact σ.mono ⟨a, hA⟩ ⟨b, hB⟩ hab
      · rw [dif_pos hA, dif_neg hB]
        have hle := σ.grp_le_grpMax ⟨a, hA⟩
        omega
    · by_cases hB : b < ps.length
      · rw [dif_neg hA, dif_pos hB]
        omega
      · rw [dif_neg hA, dif_neg hB]
  noskip := by
    intro b c hbc hcl hlt
    unfold mergeSlotMapω
    have hB : (b : ℕ) < ps.length := b.isLt
    have hC : (c : ℕ) < ps.length := hcl
    rw [dif_pos hB, dif_pos hC]
    have hlt' : (ps[b]'b.isLt).r < k := hlt
    -- b's group is a singleton: any position with the same label is b itself
    have hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp b → (i : ℕ) = (b : ℕ) :=
      σ.lt_k_single b (Nat.lt_of_lt_of_le hlt' hle)
    by_contra hge
    have hle : σ.grp ⟨c, hC⟩ ≤ σ.grp b := Nat.not_lt.mp hge
    have hmono : σ.grp b ≤ σ.grp ⟨c, hC⟩ := by
      have hbc' : (b : ℕ) ≤ ((⟨c, hC⟩ : Fin ps.length) : ℕ) :=
        Nat.le_of_lt hbc
      exact σ.mono b ⟨c, hC⟩ hbc'
    have heq : σ.grp ⟨c, hC⟩ = σ.grp b := Nat.le_antisymm hle hmono
    have hcb : (⟨c, hC⟩ : Fin ps.length) = b := Fin.ext (hsingle ⟨c, hC⟩ heq)
    have : (c : ℕ) = (b : ℕ) := congrArg Fin.val hcb
    omega
  noskip_at := by
    intro b c hbc hlt
    unfold mergeSlotMapω
    rw [dif_pos b.isLt, dif_pos c.isLt]
    have hmonoL : σ.grp ⟨(b : ℕ), b.isLt⟩ ≤ σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      σ.mono ⟨(b : ℕ), b.isLt⟩ ⟨(c : ℕ), c.isLt⟩ (Nat.le_of_lt hbc)
    by_contra hge
    have heq : σ.grp ⟨(b : ℕ), b.isLt⟩ = σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      Nat.le_antisymm hmonoL (Nat.not_lt.mp hge)
    have hEq : (↑b : ℕ) = (↑c : ℕ) :=
      σ.lt_k_single ⟨(c : ℕ), c.isLt⟩ (Nat.lt_of_lt_of_le hlt hle)
        ⟨(b : ℕ), b.isLt⟩ heq
    omega

/-- **The σ seam floor (M4.4c δ-phase S1):** if every value `v < k` occurs
    as a pruned rank (the quiet-values fact) and the merged entry at group
    `j'` has value `≥ k`, then the dense rank of the merged-normalized slice
    at `j'` is `≥ k` — the `< k` positions sit in singleton groups (C1), so
    their values survive the merge as `k` distinct merged values strictly
    below the slot's value; the tie term of the dense reranking only adds
    (`normalize_rank_ge_count`, duplicate-tolerant). -/
lemma merged_normalize_rank_ge_k {ps : PreSlice Q} {k K : ℕ} [Fintype Q]
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (j' : Fin (σ.grpMax + 1))
    (hval : k ≤ (mergedEntry ps σ j').r) :
    k ≤ ((normalize (mergeSlice ps σ))[(j' : ℕ)]'
      (by rw [normalize_length, mergeSlice_length]; exact j'.isLt)).r := by
  -- (1) every v < k occurs as a merged rank: its pruned position l has
  -- rank v < k, so l's group is a singleton (C1) whose merged value is v.
  have hquietM : ∀ v : ℕ, v < k → v ∈ (mergeSlice ps σ).map (·.r) := by
    intro v hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp (hquiet v hv)
    obtain ⟨l, hl_len, hl_eq⟩ := List.mem_iff_getElem.mp he'_mem
    have hlt : (ps[l]'hl_len).r < k := by rw [hl_eq]; omega
    have hget := mergeSlice_get_of_lt_k σ hle (⟨l, hl_len⟩ : Fin ps.length) hlt
    refine List.mem_map.mpr ⟨(mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩]'
      (mergeSlotOf σ ⟨l, hl_len⟩).isLt, List.getElem_mem _, ?_⟩
    · rw [hget]
      show (ps[l]'hl_len).r = v
      rw [hl_eq, he'_r]
  -- (2) the value at j' in the merged slice is the merged entry's value.
  have hz : (j' : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]; exact j'.isLt
  have hval' : k ≤ ((mergeSlice ps σ)[(j' : ℕ)]'hz).r := by
    rw [mergeSlice_getElem σ j' hz]; exact hval
  -- (3) the pigeonhole at the merged slice + the ≥-count bound.
  have h_len := filter_below_length_ge_of_quiet (mergeSlice ps σ) k j'.val hz
    hquietM hval'
  have h_ge := normalize_rank_ge_count (mergeSlice ps σ) j'.val hz
  exact Nat.le_trans h_len h_ge

/-- **The group floor lifts (M4.4c δ-phase):** if the position `m` has rank
    `≥ k`, then the merged-normalized rank at its group is `≥ k` — every
    other member has rank `≥ k` (a `< k` member would be a C1 singleton,
    forcing it to be `m`), so M1 gives the merged value `≥ k` and S1 gives
    the dense rank.  This is the per-site glue for the σ survivor floor. -/
lemma merged_normalize_rank_ge_k_of_group_ge {ps : PreSlice Q} {k K : ℕ}
    [Fintype Q]
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (m : ℕ) (hm : m < ps.length)
    (hr_m : k ≤ (ps[m]'hm).r)
    (hG : σ.grp ⟨m, hm⟩ < σ.grpMax + 1) :
    k ≤ ((normalize (mergeSlice ps σ))[σ.grp ⟨m, hm⟩]'(by
      rw [normalize_length, mergeSlice_length]; exact hG)).r := by
  have hmem : ∀ i : Fin ps.length, σ.grp i = σ.grp ⟨m, hm⟩ →
      k ≤ (ps[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = m
    · -- i = m: the assumed floor
      have hientry : (ps[i]'i.isLt).r = (ps[m]'hm).r := by
        have hFe : (⟨m, hm⟩ : Fin ps.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      exact hr_m
    · -- i ≠ m: rank < k → singleton → i = m — contra
      by_contra hfin
      have hlt : (ps[i]'i.isLt).r < k := by omega
      have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt hle) ⟨m, hm⟩ hi.symm
      have heq' : (i : ℕ) = m := hsingle.symm
      omega
  have hM1 := mergedEntry_ge_of_members_ge σ ⟨σ.grp ⟨m, hm⟩, hG⟩ k hmem
  exact merged_normalize_rank_ge_k σ hle hquiet ⟨σ.grp ⟨m, hm⟩, hG⟩ hM1

lemma rc_survives_position {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k) :
    ∃ (idx : ℕ), ∃ (hidx : idx < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r ≤ (c.rank j : ℕ) := by
  set ps := step nba c x
  have h_rc_mem : ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c j x
  have h_rc_ne : (rightChild nba c j x).Nonempty :=
    nonempty_of_rank_lt_domRank ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem
      (by simp; exact hjk.trans_le hdom)
  obtain ⟨e_s, h_s_mem, h_s_s, h_s_le⟩ :=
    nonempty_entry_survives_prune_rank_le ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem h_rc_ne
  obtain ⟨idx, h_idx_mem, h_idx_eq⟩ := List.mem_iff_getElem.mp h_s_mem
  have h_get_eq : (prune ps).slice.get ⟨idx, h_idx_mem⟩ = e_s := by
    rw [List.get_eq_getElem, h_idx_eq]
  refine ⟨idx, h_idx_mem, ?_, ?_⟩
  · rw [h_get_eq]; exact h_s_s
  · rw [h_get_eq]; exact h_s_le

/-- **Right-child survival position with EXACT rank under `domRank ≥ k`:**
    strengthens `rc_survives_position`: for a position `j` with rank `< k`, the
    surviving right-child entry in the pruned slice has EXACTLY the original
    rank `(c.rank j : ℕ)` — ranks below `domRank` are never consolidated
    (`prune_preserves_low_rank_nonempty`). This is the "no < k red/green"
    exactness of the thesis (det:1482–1490). -/
lemma rc_survives_position_exact {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k) :
    ∃ (idx : ℕ), ∃ (hidx : idx < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r = (c.rank j : ℕ) := by
  set ps := step nba c x
  have h_rc_mem : ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c j x
  have h_rc_ne : (rightChild nba c j x).Nonempty :=
    nonempty_of_rank_lt_domRank ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem
      (by simp; exact hjk.trans_le hdom)
  have hunique : ∀ e' ∈ ps, e'.s = rightChild nba c j x → e'.r = (c.rank j : ℕ) := by
    intro e' he' hs'
    have hpw := step_pairwise_disjoint nba c x
    obtain ⟨i', hi', hget⟩ := List.mem_iff_getElem.mp he'
    obtain ⟨irc, hirc, hgetrc⟩ := List.mem_iff_getElem.mp h_rc_mem
    have hget' : List.get (step nba c x) ⟨i', hi'⟩ = e' := by
      rw [List.get_eq_getElem]; exact hget
    have hgetrc' : List.get (step nba c x) ⟨irc, hirc⟩ =
        ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := by
      rw [List.get_eq_getElem]; exact hgetrc
    have h_idx_eq : i' = irc := by
      by_contra hne_idx
      rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
      · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨irc, hirc⟩ hlt
        rw [hget', hgetrc'] at h_pair
        have h2 : Disjoint e'.s (rightChild nba c j x) := h_pair
        have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
        rw [hs', Set.inter_self] at h_inter
        exact absurd h_inter h_rc_ne.ne_empty
      · have h_pair := List.pairwise_iff_get.mp hpw ⟨irc, hirc⟩ ⟨i', hi'⟩ hgt
        rw [hgetrc', hget'] at h_pair
        have h2 : Disjoint (rightChild nba c j x) e'.s := h_pair
        have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
        rw [hs', Set.inter_self] at h_inter
        exact absurd h_inter h_rc_ne.ne_empty
    subst h_idx_eq
    have h := hget.symm.trans hgetrc
    rw [h]
  obtain ⟨e₂, he₂_mem, he₂_s, he₂_r⟩ :=
    prune_preserves_low_rank_nonempty ps ⟨rightChild nba c j x, (c.rank j : ℕ)⟩
      h_rc_mem h_rc_ne hunique (by simp; exact hjk.trans_le hdom)
  obtain ⟨idx, h_idx_mem, h_idx_eq⟩ := List.mem_iff_getElem.mp he₂_mem
  have h_get_eq : (prune ps).slice.get ⟨idx, h_idx_mem⟩ = e₂ := by
    rw [List.get_eq_getElem, h_idx_eq]
  refine ⟨idx, h_idx_mem, ?_, ?_⟩
  · rw [h_get_eq]; exact he₂_s
  · rw [h_get_eq]; exact he₂_r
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

lemma prune_slice_pairwise_disjoint (ps : PreSlice Q)
    [Fintype Q]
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

/-- **Position uniqueness by set (pruned slice):** if the input's sets are
    pairwise disjoint, then a set occurs at most once in the pruned slice
    (all slice entries are non-empty, so equal sets would contradict
    disjointness). -/
lemma prune_slice_set_injective (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (a b : ℕ) (ha : a < (prune ps).slice.length) (hb : b < (prune ps).slice.length)
    (h : ((prune ps).slice[a]'ha).s = ((prune ps).slice[b]'hb).s) : a = b := by
  have hpr := prune_slice_pairwise_disjoint ps hps
  have hne := prune_keeps_nonempty ps
  have h' : (List.get (prune ps).slice ⟨a, ha⟩).s = (List.get (prune ps).slice ⟨b, hb⟩).s := by
    rw [List.get_eq_getElem, List.get_eq_getElem]; exact h
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with hab | hab
  · have h_pair := List.pairwise_iff_get.mp hpr ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [← h', Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem ha)).ne_empty
  · have h_pair := List.pairwise_iff_get.mp hpr ⟨b, hb⟩ ⟨a, ha⟩ hab
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [h', Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem hb)).ne_empty

/-! ## `prune` preserves the order of surviving entries (`.s` sequence) -/

/-- **Between-slot floor (generic):** if `ps[a]` and `ps[b]` are nonempty with
    `a < b`, every entry of `ps` strictly between `a` and `b` has rank `≥ B`,
    and `m` is a pruned-slice slot strictly between the survivor-slots of
    `ps[a]` and `ps[b]` (i.e. between `#(nonempty in ps.take a)` and
    `#(nonempty in ps.take b)`), then `pr[m].r ≥ B`.

    *Proof:* `pr[m]` carries the survivor of some `ps[j]` with `a < j < b`
    (position translation via the filtered-s-sequence equality and set
    injectivity). The survivor of `ps[j]` is the held entry emitted at the
    first nonempty index `jstar` after `j` (which exists and is `≤ b` since
    `ps[b]` is nonempty); its consolidated rank is `minD (ps[j].r :: T')`
    where `T'` collects the ranks of the empty entries in `(j, jstar)` — all
    inside `(a, b)`, hence `≥ B`; and `ps[j].r ≥ B` by `hB_win`. Both bounds
    feed `List.minD_ge`. -/
lemma prune_slice_rank_ge_between (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (B : ℕ) (a b : ℕ) (_ha : a < ps.length) (hb : b < ps.length) (_hab : a < b)
    (hne_b : (ps[b]'hb).s.Nonempty)
    (hB_win : ∀ (j : ℕ), a < j → j < b → ∀ hj : j < ps.length, B ≤ (ps[j]'hj).r)
    (i₀ : ℕ) (hi₀_lo : a < i₀) (hi₀_hi : i₀ < b)
    (hi₀ : i₀ < ps.length)
    (hne_i₀ : (ps[i₀]'hi₀).s.Nonempty)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hm_s : ((prune ps).slice[m]'hm).s = (ps[i₀]'hi₀).s) :
    B ≤ ((prune ps).slice[m]'hm).r := by
  have hB_i₀ : B ≤ (ps[i₀]'hi₀).r := hB_win i₀ hi₀_lo hi₀_hi hi₀
  -- the first nonempty index jstar after i₀ (exists since ps[b] is nonempty)
  obtain ⟨jstar, hjstar_lo, hjstar_hi, hjstar_ne, hjstar_min⟩ :=
    exists_first_nonempty_after ps (b - i₀) i₀ b
      (by omega) (by omega) hb hne_b
  obtain ⟨hjstar_len, hne_jstar⟩ := hjstar_ne
  -- list splits
  have hsplit1 : ps = ps.take i₀ ++ [ps[i₀]'hi₀] ++ ps.drop (i₀+1) := by
    have h1 : ps.take (i₀+1) = ps.take i₀ ++ [ps[i₀]'hi₀] := by
      rw [List.take_add_one]; simp [hi₀]
    have h2 : ps.take (i₀+1) ++ ps.drop (i₀+1) = ps := List.take_append_drop (i₀+1) ps
    conv_lhs => rw [← h2, h1]
  have hsplit2 : ps.drop (i₀+1) =
      (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) := by
    have h4 : ps.drop jstar = [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) := by
      have h1b : ps.take (jstar+1) ++ ps.drop (jstar+1) = ps := List.take_append_drop (jstar+1) ps
      rw [List.take_add_one] at h1b
      rw [show ps[jstar]? = some (ps[jstar]'hjstar_len) from by simp [hjstar_len],
        Option.toList_some] at h1b
      rw [List.append_assoc] at h1b
      have h3b : ps.take jstar ++ ps.drop jstar = ps := List.take_append_drop jstar ps
      have h4b : ps.take jstar ++ ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) =
          ps.take jstar ++ ps.drop jstar := h1b.trans h3b.symm
      exact List.append_right_injective _ h4b.symm
    calc ps.drop (i₀+1)
        = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ (ps.drop (i₀+1)).drop (jstar - (i₀+1)) :=
          (List.take_append_drop (jstar - (i₀+1)) (ps.drop (i₀+1))).symm
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ ps.drop jstar := by
            rw [List.drop_drop, show (i₀+1) + (jstar - (i₀+1)) = jstar from by omega]
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) := by
            rw [h4]
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) :=
            (List.append_assoc _ _ _).symm
  -- walk chain: split at the snoc ps[i₀], walk the empties, emit at ps[jstar]
  obtain ⟨acc₁, hwalk1⟩ := pruneWalk_snoc_split (as := ps.take i₀) (e := ps[i₀]'hi₀)
    (b := ps.drop (i₀+1)) none [] ⟨[], [], []⟩ hne_i₀
  have hwalk1' : pruneWalk ps none [] ⟨[], [], []⟩ =
      pruneWalk (ps.drop (i₀+1)) (some (ps[i₀]'hi₀)) [] acc₁ := by
    conv_lhs => rw [hsplit1]
    exact hwalk1
  obtain ⟨T', acc₁', hwalk2, hT'bound, hT'pres⟩ :=
    pruneWalk_empties (em := (ps.drop (i₀+1)).take (jstar - (i₀+1)))
      (b := [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (h := ps[i₀]'hi₀) [] acc₁
      (by
        intro g hg
        obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hg
        have hlen_drop : (ps.drop (i₀+1)).length = ps.length - (i₀+1) := List.length_drop
        have hlen_em : t < (ps.drop (i₀+1)).length := by
          have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
            List.take_sublist _ _
          exact Nat.lt_of_lt_of_le ht hsub.length_le
        have hk : (i₀+1) + t < ps.length := by
          have hle : t ≤ (ps.drop (i₀+1)).length := Nat.le_of_lt hlen_em
          have h2 := hlen_drop
          omega
        have hlt_jstar : (i₀+1) + t < jstar := by
          have h1 : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).length
              = min (jstar - (i₀+1)) (ps.drop (i₀+1)).length := List.length_take
          have h2 := hlen_em
          have h3 := hjstar_lo
          omega
        have hg_ps : g = ps[(i₀+1) + t]'hk := by
          rw [← hget, List.getElem_take, List.getElem_drop]
        rw [hg_ps]
        exact hjstar_min ((i₀+1) + t) (by omega) hlt_jstar hk)
  have hwalk2' : pruneWalk (ps.drop (i₀+1)) (some (ps[i₀]'hi₀)) [] acc₁ =
      pruneWalk ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (some (ps[i₀]'hi₀)) T' acc₁' := by
    conv_lhs => rw [hsplit2, List.append_assoc]
    exact hwalk2
  rw [List.cons_append] at hwalk2
  have hstep3 : pruneWalk ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (some (ps[i₀]'hi₀)) T' acc₁' =
      pruneWalk (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) []
        {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} :=
    pruneWalk_cons_held_eq (f := ps[jstar]'hjstar_len) (rest := ps.drop (jstar+1))
      (h := ps[i₀]'hi₀) T' acc₁' hne_jstar
  -- the emitted entry's rank ≥ B
  have hT'_le : ∀ y ∈ T', B ≤ y := by
    intro y hy
    rcases hT'bound y hy with hmem | horg
    · exact absurd hmem (by simp)
    · obtain ⟨g, hg_mem, hg_r⟩ := horg
      obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hg_mem
      have hlen_drop : (ps.drop (i₀+1)).length = ps.length - (i₀+1) := List.length_drop
      have hk : (i₀+1) + t < ps.length := by
        have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
          List.take_sublist _ _
        have hlt : t < (ps.drop (i₀+1)).length := Nat.lt_of_lt_of_le ht hsub.length_le
        have h2 := hlen_drop
        omega
      have hlt_jstar : (i₀+1) + t < jstar := by
        have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
          List.take_sublist _ _
        have h1 : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).length
            = min (jstar - (i₀+1)) (ps.drop (i₀+1)).length := List.length_take
        have h2 := ht
        have h3 := hjstar_lo
        omega
      have hg_ps : g = ps[(i₀+1) + t]'hk := by
        rw [← hget, List.getElem_take, List.getElem_drop]
      rw [← hg_r, hg_ps]
      exact hB_win ((i₀+1) + t) (by omega) (by omega) (by omega)
  have hminD : B ≤ List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T') := by
    refine List.minD_ge ((ps[i₀]'hi₀).r :: T') (ps[i₀]'hi₀).r hB_i₀ ?_
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyT
    · exact hB_i₀
    · exact hT'_le y hyT
  -- the emitted entry lives in the final pruned slice, at slot m
  have hout : pruneWalk ps none [] ⟨[], [], []⟩ =
      pruneWalk (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) []
        {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} :=
    hwalk1'.trans (hwalk2'.trans hstep3)
  set acc'' := {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} with hacc''
  let hE : PreEntry Q := PreEntry.mk (ps[i₀]'hi₀).s
      (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T'))
  have hE_mem_acc : hE ∈ ({acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} : PruneWalkResult Q).sliceRev := by
    show hE ∈ PreEntry.mk (ps[i₀]'hi₀).s
        (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev
    exact List.mem_cons_self
  have hE_mem_final : hE ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev := by
    rw [hout]
    exact pruneWalk_preserve (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) [] acc'' hE
      hE_mem_acc
  -- pr.slice = sliceRev.reverse; e* ∈ pr.slice at some index idx = m
  have hpr_slice : (prune ps).slice =
      (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse := rfl
  obtain ⟨idx, hidx, hidx_get⟩ :=
    List.mem_iff_getElem.mp
      (List.mem_reverse.mpr hE_mem_final)
  have hidx_s : ((prune ps).slice[idx]'hidx).s = (ps[i₀]'hi₀).s := by
    have h1 : ((prune ps).slice[idx]'hidx : PreEntry Q) = hE := hidx_get
    rw [h1]
  have hidx_eq : idx = m :=
    prune_slice_set_injective ps hdisj_ps idx m hidx hm (hidx_s.trans hm_s.symm)
  subst hidx_eq
  calc B ≤ List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T') := hminD
    _ = ((prune ps).slice[idx]'hidx).r := by
        rw [show ((prune ps).slice[idx]'hidx : PreEntry Q) = hE from hidx_get]

/-- The `.s` sequence produced by `pruneWalk` equals the accumulator's `.s`
    sequence, then the held entry's `.s`, then the remaining list's `.s`
    sequence filtered to non-emptiness. This is the order-preservation engine:
    surviving entries appear in their original relative order. -/
lemma pruneWalk_s_rev_reverse_eq_append (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ((pruneWalk l held tr ac).sliceRev.reverse.map (·.s))
      = ac.sliceRev.reverse.map (·.s)
        ++ (held.toList.map (·.s))
        ++ (l.filter (·.s.Nonempty)).map (·.s) := by
  induction l generalizing held tr ac with
  | nil =>
    simp only [pruneWalk]
    cases held with
    | none => simp
    | some h =>
      show (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev).reverse.map (·.s) = _
      rw [List.reverse_cons, List.map_append]
      simp [Option.toList_some]
  | cons e rest ih =>
    by_cases he : e.s.Nonempty
    · have hhe : decide e.s.Nonempty = true := decide_eq_true_iff.mpr he
      have hfilter : (e :: rest).filter (·.s.Nonempty) = e :: rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, hhe, if_true]
      cases held with
      | none =>
        have h1 := ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
        have hw : pruneWalk (e :: rest) none tr ac
            = pruneWalk rest (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat } := by
          simp only [pruneWalk]
          rw [if_pos he]
        rw [hw, h1, hfilter]
        simp [Option.toList_none]
      | some h =>
        have h1 := ih (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
        have hw : pruneWalk (e :: rest) (some h) tr ac
            = pruneWalk rest (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat } := by
          simp only [pruneWalk]
          rw [if_pos he]
        rw [hw, h1, hfilter, List.reverse_cons, List.map_append]
        simp [Option.toList_some, List.append_assoc]
    · have hhe : decide e.s.Nonempty = false := decide_eq_false_iff_not.mpr he
      have hfilter : (e :: rest).filter (·.s.Nonempty) = rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, hhe, if_neg (show ¬ (false = true) from Bool.false_ne_true)]
      have hw : pruneWalk (e :: rest) held tr ac
          = pruneWalk rest held (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat } := by
        simp only [pruneWalk]
        rw [if_neg he]
      rw [hw, ih held (e.r :: tr) _, hfilter]

/-- **The pruned slice's `.s` sequence is the filtered input's `.s` sequence:**
    every non-empty entry survives, in order. -/
lemma prune_slice_map_s_eq_filter_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
  show ((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev).reverse.map (·.s) = _
  rw [pruneWalk_s_rev_reverse_eq_append ps none [] ⟨[], [], []⟩]
  simp [Option.toList_none]

/-- Position of a non-empty element inside the filtered list (getElem? form to
    avoid dependent index rewrites): element `l[i]` (non-empty) sits at position
    `#(non-empty among l[0..i))`. -/
lemma filter_getElem?_of_nonempty (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < l.length) (hne : (l[i]'hi).s.Nonempty) :
    (l.filter (·.s.Nonempty))[((l.take i).filter (·.s.Nonempty)).length]? = some (l[i]'hi) := by
  have hne' : decide (l[i]'hi).s.Nonempty = true := decide_eq_true_iff.mpr hne
  have h_decomp : l = l.take i ++ [l[i]'hi] ++ l.drop (i + 1) := by
    have h2 : l[i]'hi :: l.drop (i + 1) = l.drop i := List.getElem_cons_drop hi
    have h3 : [l[i]'hi] ++ l.drop (i + 1) = l[i]'hi :: l.drop (i + 1) := rfl
    have h4 : l.take i ++ [l[i]'hi] ++ l.drop (i + 1) = l := by
      rw [List.append_assoc, h3, h2, List.take_append_drop]
    rw [h4]
  have h_sing : [l[i]'hi].filter (·.s.Nonempty) = [l[i]'hi] := by
    simp only [List.filter_cons, List.filter_nil, if_pos hne']
  have h_filter : l.filter (·.s.Nonempty)
      = (l.take i).filter (·.s.Nonempty) ++ [l[i]'hi] ++ (l.drop (i + 1)).filter (·.s.Nonempty) := by
    conv_lhs => rw [h_decomp]
    rw [List.filter_append, List.filter_append, h_sing]
  rw [h_filter, List.append_assoc, List.getElem?_append]
  have hlt : ¬ ((l.take i).filter (·.s.Nonempty)).length <
      ((l.take i).filter (·.s.Nonempty)).length := lt_irrefl _
  rw [if_neg hlt]
  have hsub : ((l.take i).filter (·.s.Nonempty)).length -
      ((l.take i).filter (·.s.Nonempty)).length = 0 := Nat.sub_self _
  rw [hsub]
  simp

/-- The filtered-position is strictly monotone: if `i < j` are both non-empty,
    the position of `l[i]` in `l.filter (·.s.Nonempty)` is strictly less than
    the position of `l[j]`. -/
lemma filter_nonempty_position_lt (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < l.length) (_hj : j < l.length) (hij : i < j)
    (hne_i : (l[i]'hi).s.Nonempty) :
    ((l.take i).filter (·.s.Nonempty)).length < ((l.take j).filter (·.s.Nonempty)).length := by
  -- take (i+1) = take i ++ [l[i]], so filter length grows by 1; take (i+1) <+ take j.
  have h_take : l.take (i + 1) = l.take i ++ [l[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h_sing : [l[i]'hi].filter (·.s.Nonempty) = [l[i]'hi] := by
    have hne' : decide (l[i]'hi).s.Nonempty = true := decide_eq_true_iff.mpr hne_i
    simp only [List.filter_cons, List.filter_nil, if_pos hne']
  have h1 : ((l.take (i + 1)).filter (·.s.Nonempty)).length
      = ((l.take i).filter (·.s.Nonempty)).length + 1 := by
    rw [h_take, List.filter_append, h_sing, List.length_append]
    simp
  have h2 : List.Sublist ((l.take (i + 1)).filter (·.s.Nonempty)) ((l.take j).filter (·.s.Nonempty)) := by
    have hsub : List.Sublist (l.take (i + 1)) (l.take j) := by
      have htk : l.take (i + 1) = (l.take j).take (i + 1) := by
        rw [List.take_take]
        congr 1
        omega
      rw [htk]
      exact List.take_sublist (i + 1) (l.take j)
    exact hsub.filter _
  have h3 := h2.length_le
  omega

/-- The surviving entry in the pruned slice corresponding to a non-empty input
    element `ps[i]`: it sits at position `#(non-empty among ps[0..i))`. -/
lemma prune_slice_getElem_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < ps.length) (hne : (ps[i]'hi).s.Nonempty) :
    ∃ (a : ℕ) (ha : a < (prune ps).slice.length),
      ((prune ps).slice[a]'ha).s = (ps[i]'hi).s ∧
      a = ((ps.take i).filter (·.s.Nonempty)).length := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hgm := filter_getElem?_of_nonempty ps i hi hne
  -- (slice.map s)[a]? = some (ps[i].s) where a = filter-position
  have h_a? : ((prune ps).slice.map (·.s))[((ps.take i).filter (·.s.Nonempty)).length]?
      = some (ps[i]'hi).s := by
    rw [hmap, List.getElem?_map, hgm]
    rfl
  -- numeric bound
  have h_lt : ((ps.take i).filter (·.s.Nonempty)).length < (prune ps).slice.length := by
    by_contra hcon
    push Not at hcon
    have hlm : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length := by simp
    have hnone : ((prune ps).slice.map (·.s))[((ps.take i).filter (·.s.Nonempty)).length]?
        = none := by
      rw [List.getElem?_eq_none_iff]
      omega
    rw [hnone] at h_a?
    simp at h_a?
  refine ⟨_, h_lt, ?_, rfl⟩
  -- value identification
  have h1 := h_a?
  have h_len_map : ((ps.take i).filter (·.s.Nonempty)).length
      < ((prune ps).slice.map (·.s)).length := by
    have hlm : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length := by simp
    omega
  rw [List.getElem?_eq_getElem h_len_map] at h1
  have hinj := Option.some.inj h1
  simpa using hinj

/-- A pruned-slice slot carrying the set of a nonempty entry `ps[j]` is exactly
    the survivor-slot `#(nonempty in ps.take j)`. -/
lemma prune_slice_slot_eq_filter_count (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (j : ℕ) (hj : j < ps.length) (hne : (ps[j]'hj).s.Nonempty)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hm_s : ((prune ps).slice[m]'hm).s = (ps[j]'hj).s) :
    m = ((ps.take j).filter (·.s.Nonempty)).length := by
  obtain ⟨a, ha, ha_s, rfl_a⟩ := prune_slice_getElem_of_nonempty ps j hj hne
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hm_s, ha_s]
  have : m = a := prune_slice_set_injective ps hdisj_ps m a hm ha hsame
  rw [this]; exact rfl_a

/-- A nonempty pruned-slice slot's set comes from some nonempty entry of `ps`. -/
lemma prune_slice_mem_s_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (_hne : ((prune ps).slice[m]'hm).s.Nonempty) :
    ∃ (j : ℕ) (hj : j < ps.length),
      (ps[j]'hj).s = ((prune ps).slice[m]'hm).s ∧ (ps[j]'hj).s.Nonempty := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hmem : ((prune ps).slice[m]'hm).s ∈
      ((prune ps).slice.map (·.s)) :=
    List.mem_map.mpr ⟨(prune ps).slice[m]'hm, List.mem_iff_getElem.mpr ⟨m, hm, rfl⟩, rfl⟩
  rw [hmap] at hmem
  obtain ⟨e, he_mem, he_s⟩ := List.mem_map.mp hmem
  have he_filt := (List.mem_filter.mp he_mem).2
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he_mem).1
  refine ⟨j, hj, ?_, ?_⟩
  · rw [hje]; exact he_s
  · rw [hje]; exact decide_eq_true_iff.mp he_filt

/-- **Between-slot floor (packaged):** if `ps[a]` and `ps[b]` are nonempty with
    `a < b`, every entry of `ps` strictly between them has rank `≥ B`, and `m`
    is a pruned-slice slot strictly between the survivor-slots of `ps[a]` and
    `ps[b]`, then `pr[m].r ≥ B`. -/
lemma prune_slice_rank_ge_between_slots (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (B : ℕ) (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length) (hab : a < b)
    (hne_b : (ps[b]'hb).s.Nonempty)
    (hB_win : ∀ (j : ℕ), a < j → j < b → ∀ hj : j < ps.length, B ≤ (ps[j]'hj).r)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hgt : ((ps.take a).filter (·.s.Nonempty)).length < m)
    (hlt : m < ((ps.take b).filter (·.s.Nonempty)).length) :
    B ≤ ((prune ps).slice[m]'hm).r := by
  have hne_m : ((prune ps).slice[m]'hm).s.Nonempty :=
    prune_keeps_nonempty ps ((prune ps).slice[m]'hm) (List.getElem_mem hm)
  obtain ⟨j, hj, hjs, hjne⟩ := prune_slice_mem_s_of_nonempty ps m hm hne_m
  have hm_count : m = ((ps.take j).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj_ps j hj hjne m hm hjs.symm
  have hj_gt : a < j := by
    by_contra hcon
    push Not at hcon
    have hmono := filter_nonempty_position_mono ps j a (Nat.le_of_lt_succ (by omega))
    omega
  have hj_lt : j < b := by
    by_contra hcon
    push Not at hcon
    have hmono := filter_nonempty_position_mono ps b j hcon
    omega
  exact prune_slice_rank_ge_between ps hdisj_ps B a b ha hb hab hne_b hB_win j
    hj_gt hj_lt hj hjne m hm (by rw [hjs])

/-! ### M4.4c G-phase helpers (extracted once; consumed by both step proofs) -/

/-- **The last nonempty entry before a target (the absorber idiom, deduped):**
    with a nonempty entry at `base`, there is a LAST nonempty entry at some
    `iM ∈ [base, target)`, and everything strictly between `iM` and `target`
    is empty.  The four absorber sites of the ≥k seam (the two `Nat.find`
    dances at the boundary cruxes, and the head comparisons) instantiate
    this. -/
lemma last_nonempty_before (ps : PreSlice Q)
    (base target : ℕ) (hbase : base < target) (htgt : target < ps.length)
    (hb : base < ps.length) (hbs : (ps[base]'hb).s.Nonempty) :
    ∃ (iM : ℕ) (hiM : iM < ps.length),
      base ≤ iM ∧ iM < target ∧ (ps[iM]'hiM).s.Nonempty ∧
      ∀ (i' : ℕ), iM < i' → i' < target → ∀ (x : PreEntry Q),
      ps[i']? = some x → ¬ x.s.Nonempty := by
  classical
  have hP_vac : ∀ i' : ℕ, target ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    fun i' hn hi' x hx => absurd hi' (by omega)
  have hex_p : ∃ n : ℕ, ∀ i' : ℕ, n ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    ⟨target, hP_vac⟩
  have hfind_spec : ∀ i' : ℕ, Nat.find hex_p ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    Nat.find_spec hex_p
  have hfind_le : Nat.find hex_p ≤ target := Nat.find_min' hex_p hP_vac
  have hfind_gt : base < Nat.find hex_p := by
    by_contra hle
    have hle' : Nat.find hex_p ≤ base := by omega
    have hspec := hfind_spec base hle' hbase
    exact hspec _ (List.getElem?_eq_getElem hb) hbs
  let iM := Nat.find hex_p - 1
  have hiM_N : iM < target := by omega
  have hiM_ge : base ≤ iM := by omega
  have hiM_len : iM < ps.length := by omega
  have hiM_some : ∃ x : PreEntry Q, ps[iM]? = some x ∧ x.s.Nonempty := by
    by_contra hempty2
    push Not at hempty2
    have hpm : ∀ i' : ℕ, iM ≤ i' → i' < target →
        ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty := by
      intro i' hi1 hi2 x hx
      rcases Nat.lt_or_ge i' (Nat.find hex_p) with hlt | hge
      · have hii : i' = iM := by omega
        subst hii
        intro hne
        exact hne.ne_empty (hempty2 x hx)
      · exact hfind_spec i' hge hi2 x hx
    have hle' : iM < Nat.find hex_p := by omega
    have hnot := Nat.find_min hex_p hle' hpm
    omega
  obtain ⟨x, hx_some, hxs⟩ := hiM_some
  have hx_get : ps[iM]'hiM_len = x := by
    have h1 : ps[iM]? = some (ps[iM]'hiM_len) := List.getElem?_eq_getElem hiM_len
    rw [h1] at hx_some
    exact Option.some.inj hx_some
  have hxs_get : (ps[iM]'hiM_len).s.Nonempty := by rw [hx_get]; exact hxs
  refine ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, ?_⟩
  intro i' hi1 hi2 x hx
  exact hfind_spec i' (by omega) hi2 x hx

/-- **The pruned-survivor position of a nonempty step entry (the LC/RC-case
    opening idiom, deduped):** a nonempty step entry survives the prune at
    some pruned position with the same set and a rank `≤` the original. -/
lemma pruned_survivor_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (E : PreEntry Q) (hE : E ∈ ps) (hE_ne : E.s.Nonempty) :
    ∃ (u : ℕ) (hu : u < (prune ps).slice.length),
      ((prune ps).slice[u]'hu).s = E.s ∧ ((prune ps).slice[u]'hu).r ≤ E.r := by
  obtain ⟨e, hemem, hes, her⟩ := nonempty_entry_survives_prune_rank_le ps E hE hE_ne
  obtain ⟨u, hu, hu_eq⟩ := List.mem_iff_getElem.mp hemem
  exact ⟨u, hu, by rw [hu_eq]; exact hes, by rw [hu_eq]; exact her⟩

/-- **The consolidated-into-green floor (deduped):** if the step's `e₀`-set
    entry has a unique original rank and its pruned image `e₁` has a DIFFERENT
    rank, then `e₁` was consolidated, its rank is green, hence
    `≥ (prune ps).domRank` — no room hypothesis. -/
lemma consolidated_green_floor (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e₀ : PreEntry Q) (he₀ : e₀ ∈ ps) (hne₀ : e₀.s.Nonempty)
    (huni : ∀ e' ∈ ps, e'.s = e₀.s → e'.r = e₀.r)
    (e₁ : PreEntry Q) (he₁ : e₁ ∈ (prune ps).slice) (hs₁ : e₁.s = e₀.s)
    (hdiff : e₁.r ≠ e₀.r) :
    (prune ps).domRank ≤ e₁.r := by
  have h_in_empty : e₁.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    consolidated_lt_original_in_ranksAtEmpty ps e₀ he₀ hne₀ huni e₁.r
      ⟨e₁, he₁, hs₁, rfl⟩ hdiff
  have h_r_in_slice : e₁.r ∈ (prune ps).slice.map (·.r) :=
    List.mem_map.mpr ⟨e₁, he₁, rfl⟩
  have h_green : e₁.r ∈ (prune ps).green :=
    (green_iff_in_slice_and_ranksAtEmpty ps e₁.r).mpr ⟨h_r_in_slice, h_in_empty⟩
  exact domRank_le_of_green ps e₁.r h_green

/-- **LC(p)/RC(p) survivor positions are adjacent (M4.4c G2):** with both
    children nonempty, their entries' pruned positions differ by one — L(p)
    sits at step-index `2p`, R(p) at `2p+1`, and L(p)'s nonemptiness steps
    the filter count. -/
lemma lc_rc_survivor_positions_adjacent {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (p : Fin c.arity)
    (h_lc_ne : (leftChild nba c p x).Nonempty) (h_rc_ne : (rightChild nba c p x).Nonempty)
    (u_lc u_rc : ℕ)
    (hu_lc_mem : u_lc < (prune (step nba c x)).slice.length)
    (hu_rc_mem : u_rc < (prune (step nba c x)).slice.length)
    (hu_lc_s : ((prune (step nba c x)).slice[u_lc]'hu_lc_mem).s = leftChild nba c p x)
    (hu_rc_s : ((prune (step nba c x)).slice[u_rc]'hu_rc_mem).s = rightChild nba c p x) :
    u_rc = u_lc + 1 := by
  let ps := step nba c x
  have hdisj := step_pairwise_disjoint nba c x
  have hinj := prune_slice_set_injective ps hdisj
  have hp2 : 2*(p:ℕ) < ps.length := by rw [step_length nba c x]; omega
  have hp21 : 2*(p:ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
  have h_ps_2p : (ps[2*(p:ℕ)]'hp2) = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ := by
    obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba c x p)
    exact hget
  have h_ps_2p1 : (ps[2*(p:ℕ)+1]'hp21) = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ := by
    obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x p)
    exact hget
  have h_lc_ps : (ps[2*(p:ℕ)]'hp2).s.Nonempty := by rw [h_ps_2p]; exact h_lc_ne
  have h_rc_ps : (ps[2*(p:ℕ)+1]'hp21).s.Nonempty := by rw [h_ps_2p1]; exact h_rc_ne
  obtain ⟨a_lc, ha_lc, ha_lc_s, ha_lc_eq⟩ := prune_slice_getElem_of_nonempty ps _ hp2 h_lc_ps
  obtain ⟨a_rc, ha_rc, ha_rc_s, ha_rc_eq⟩ := prune_slice_getElem_of_nonempty ps _ hp21 h_rc_ps
  have ha_lc_s' : ((prune ps).slice[a_lc]'ha_lc).s = leftChild nba c p x := by
    rw [ha_lc_s, h_ps_2p]
  have ha_rc_s' : ((prune ps).slice[a_rc]'ha_rc).s = rightChild nba c p x := by
    rw [ha_rc_s, h_ps_2p1]
  have h_alc : a_lc = u_lc := hinj a_lc u_lc ha_lc hu_lc_mem (ha_lc_s'.trans hu_lc_s.symm)
  have h_arc : a_rc = u_rc := hinj a_rc u_rc ha_rc hu_rc_mem (ha_rc_s'.trans hu_rc_s.symm)
  have h_take : ps.take (2*(p:ℕ)+1) = ps.take (2*(p:ℕ)) ++ [ps[2*(p:ℕ)]'hp2] := by
    rw [List.take_add_one,
      show (ps[2*(p:ℕ)]? = some (ps[2*(p:ℕ)]'hp2)) from List.getElem?_eq_getElem _]
    simp
  have h_count : ((ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty)).length =
      ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)).length + 1 := by
    have h1 : (ps.take (2*(p:ℕ)+1)).filter (·.s.Nonempty) =
        ((ps.take (2*(p:ℕ))).filter (·.s.Nonempty)) ++
          ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)) := by
      rw [h_take, List.filter_append]
    rw [h1, List.length_append]
    have h2 : ([ps[2*(p:ℕ)]'hp2].filter (·.s.Nonempty)).length = 1 := by
      have h_dec : decide ((ps[2*(p:ℕ)]'hp2).s.Nonempty) = true :=
        decide_eq_true_iff.mpr h_lc_ps
      simp [h_dec]
    rw [h2]
  rw [← h_arc, ← h_alc, ha_rc_eq, ha_lc_eq, h_count]

/-- **Position uniqueness by set (M4.4c G8'):** in a set-pairwise-disjoint
    slice with nonempty entries, two positions carrying the same set coincide
    (their entries would otherwise be disjoint yet equal and nonempty).  The
    position-level form the σ C-cases consume on the merged-normalized
    slice. -/
lemma slice_set_injective (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (hne : ∀ (i : ℕ) (hi : i < ps.length), (ps[i]'hi).s.Nonempty)
    (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length)
    (h : (ps[a]'ha).s = (ps[b]'hb).s) : a = b := by
  by_contra hne_ab
  rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
  · have h_pair := List.pairwise_iff_get.mp hpw ⟨a, ha⟩ ⟨b, hb⟩ hlt
    simp only [List.get_eq_getElem] at h_pair
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [h, Set.inter_self] at h_inter
    exact absurd h_inter (hne b hb).ne_empty
  · have h_pair := List.pairwise_iff_get.mp hpw ⟨b, hb⟩ ⟨a, ha⟩ hgt
    simp only [List.get_eq_getElem] at h_pair
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [← h, Set.inter_self] at h_inter
    exact absurd h_inter (hne a ha).ne_empty

/-- **Entry uniqueness by set (M4.4c G8):** in a set-pairwise-disjoint slice,
    two nonempty-set entries with the same set are the same entry (else their
    sets would be disjoint yet equal and nonempty).  The `step_profile_mono`
    sites used three inline copies of this dance. -/
lemma pairwise_set_entry_eq
    (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (e₁ e₂ : PreEntry Q) (he₁ : e₁ ∈ ps) (he₂ : e₂ ∈ ps)
    (hne : e₁.s.Nonempty) (hset : e₁.s = e₂.s) : e₁ = e₂ := by
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp he₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp he₂
  have hget₁' : List.get ps ⟨i₁, hi₁⟩ = e₁ := by rw [List.get_eq_getElem]; exact hget₁
  have hget₂' : List.get ps ⟨i₂, hi₂⟩ = e₂ := by rw [List.get_eq_getElem]; exact hget₂
  have h_idx_eq : i₁ = i₂ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hlt
      rw [hget₁', hget₂'] at h_pair
      have h2 : Disjoint e₁.s e₂.s := h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
      rw [← hset, Set.inter_self] at h_inter
      exact absurd h_inter hne.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₂, hi₂⟩ ⟨i₁, hi₁⟩ hgt
      rw [hget₂', hget₁'] at h_pair
      have h2 : Disjoint e₂.s e₁.s := h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
      rw [← hset, Set.inter_self] at h_inter
      exact absurd h_inter hne.ne_empty
  subst h_idx_eq
  exact hget₁'.symm.trans hget₂'

/-- The Fin/get form of `prune_slice_set_injective` (the pairwise-disjoint
    pruned slice's sets are unique per position — the ψ-iqueness idiom). -/
lemma prune_slice_get_set_injective (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (a b : Fin (prune ps).slice.length)
    (h : ((prune ps).slice.get a).s = ((prune ps).slice.get b).s) : a = b := by
  have h1 : ((prune ps).slice.get a).s = ((prune ps).slice[a.val]'a.isLt).s := rfl
  have h2 : ((prune ps).slice.get b).s = ((prune ps).slice[b.val]'b.isLt).s := rfl
  exact Fin.ext (prune_slice_set_injective ps hps a.val b.val a.isLt b.isLt
    (by rw [← h1, ← h2]; exact h))

/-- **Order preservation (`W11`):** the surviving entries' relative order in the
    pruned slice matches their order in the input. -/
lemma prune_slice_s_order (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i < j)
    (hne_i : (ps[i]'hi).s.Nonempty) (hne_j : (ps[j]'hj).s.Nonempty) :
    ∃ (a b : ℕ) (ha : a < (prune ps).slice.length) (hb : b < (prune ps).slice.length),
      ((prune ps).slice[a]'ha).s = (ps[i]'hi).s ∧
      ((prune ps).slice[b]'hb).s = (ps[j]'hj).s ∧
      a < b := by
  obtain ⟨a, ha, ha_s, rfl_a⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨b, hb, hb_s, rfl_b⟩ := prune_slice_getElem_of_nonempty ps j hj hne_j
  have hlt : a < b := by
    rw [rfl_a, rfl_b]
    exact filter_nonempty_position_lt ps i j hi hj hij hne_i
  exact ⟨a, b, ha, hb, ha_s, hb_s, hlt⟩


/-- **Right-child slice positions are order-preserving:** for two `< k`-rank
    positions `j₁ < j₂`, their surviving right-child entries appear in the
    pruned slice in the same order. Uses `prune_slice_s_order` on the step
    indices `2*j₁+1 < 2*j₂+1` and set-position uniqueness
    (`prune_slice_set_injective`). -/
lemma rc_pos_monotone {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (j₁ j₂ : Fin c.arity) (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (i₁ : ℕ) (hi₁ : i₁ < (prune (step nba c x)).slice.length)
    (hg₁ : ((prune (step nba c x)).slice.get ⟨i₁, hi₁⟩).s = rightChild nba c j₁ x)
    (i₂ : ℕ) (hi₂ : i₂ < (prune (step nba c x)).slice.length)
    (hg₂ : ((prune (step nba c x)).slice.get ⟨i₂, hi₂⟩).s = rightChild nba c j₂ x) :
    i₁ < i₂ := by
  have hne₁ : (rightChild nba c j₁ x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c j₁ x, (c.rank j₁ : ℕ)⟩
      (rightChild_rank_is_original nba c j₁ x) (by simp; exact hj₁.trans_le hdom)
  have hne₂ : (rightChild nba c j₂ x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c j₂ x, (c.rank j₂ : ℕ)⟩
      (rightChild_rank_is_original nba c j₂ x) (by simp; exact hj₂.trans_le hdom)
  have hpos₁ : 2*(j₁:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hpos₂ : 2*(j₂:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hs₁ : ((step nba c x)[2*(j₁:ℕ)+1]'hpos₁).s = rightChild nba c j₁ x := by
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₁)
    have hval : (step nba c x)[2*(j₁:ℕ)+1]'hpos₁ =
        ⟨rightChild nba c j₁ x, (c.rank j₁ : ℕ)⟩ := hget
    rw [hval]
  have hs₂ : ((step nba c x)[2*(j₂:ℕ)+1]'hpos₂).s = rightChild nba c j₂ x := by
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₂)
    have hval : (step nba c x)[2*(j₂:ℕ)+1]'hpos₂ =
        ⟨rightChild nba c j₂ x, (c.rank j₂ : ℕ)⟩ := hget
    rw [hval]
  obtain ⟨a, b, ha, hb, ha_s, hb_s, hab⟩ :=
    prune_slice_s_order (step nba c x) (2*(j₁:ℕ)+1) (2*(j₂:ℕ)+1) hpos₁ hpos₂ (by omega)
      (by rw [hs₁]; exact hne₁) (by rw [hs₂]; exact hne₂)
  have hra : ((prune (step nba c x)).slice[a]'ha).s = rightChild nba c j₁ x :=
    ha_s.trans hs₁
  have hrb : ((prune (step nba c x)).slice[b]'hb).s = rightChild nba c j₂ x :=
    hb_s.trans hs₂
  have hg₁' : ((prune (step nba c x)).slice[i₁]'hi₁).s = rightChild nba c j₁ x := hg₁
  have hg₂' : ((prune (step nba c x)).slice[i₂]'hi₂).s = rightChild nba c j₂ x := hg₂
  have ha_eq : a = i₁ :=
    prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x)
      a i₁ ha hi₁ (hra.trans hg₁'.symm)
  have hb_eq : b = i₂ :=
    prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x)
      b i₂ hb hi₂ (hrb.trans hg₂'.symm)
  omega


/-! ## Rank absorption: a later empty's rank is dominated by a surviving entry -/
/-- `List.minD d l ≤ r` for any `d` when `r ∈ l` (nonempty lists are
    default-independent). -/
lemma List.minD_le_of_mem_gen (d : ℕ) (l : List ℕ) (r : ℕ) (hr : r ∈ l) :
    List.minD d l ≤ r := by
  cases l with
  | nil => exact absurd hr (by simp)
  | cons x xs =>
    exact List.minD_le_of_mem d (x :: xs) r hr

/-- `sliceRev` grows along `pruneWalk` (new emissions are prepended). -/
lemma sliceRev_subset_pruneWalk (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ac.sliceRev ⊆ (pruneWalk l held tr ac).sliceRev := by
  induction l generalizing held tr ac with
  | nil =>
    simp only [pruneWalk]
    cases held with
    | none => simp
    | some h =>
      show ac.sliceRev ⊆ (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev)
      intro x hx
      exact List.mem_cons_of_mem _ hx
  | cons e rest ih =>
    simp only [pruneWalk]
    by_cases he : e.s.Nonempty
    · rw [if_pos he]
      cases held with
      | none => exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
      | some h =>
        have h1 := ih (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
        intro x hx
        exact h1 (List.mem_cons_of_mem _ hx)
    · rw [if_neg he]
      exact ih held (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }

/-- **Trailing absorption:** if `r ∈ tr` while a non-empty `h` is held, then
    eventually an emitted entry has rank `≤ r` (namely, `h`'s consolidated
    rank `min(h.r :: tr) ≤ r`). -/
lemma pruneWalk_trailing_absorbed (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q) (r : ℕ)
    (hr : r ∈ tr) :
    ∃ x ∈ (pruneWalk l (some h) tr ac).sliceRev.reverse, x.r ≤ r := by
  induction l generalizing h tr ac with
  | nil =>
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, by simp, ?_⟩
    exact List.minD_le_of_mem_gen h.r (h.r :: tr) r (List.mem_cons_of_mem _ hr)
  | cons e rest ih =>
    simp only [pruneWalk]
    by_cases he : e.s.Nonempty
    · rw [if_pos he]
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, ?_⟩
      · have hsub := sliceRev_subset_pruneWalk rest (some e) [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
        exact List.mem_reverse.mpr (hsub (List.mem_cons_self))
      · exact List.minD_le_of_mem_gen h.r (h.r :: tr) r (List.mem_cons_of_mem _ hr)
    · rw [if_neg he]
      exact ih h (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat } (List.mem_cons_of_mem _ hr)

/-- **Absorption with a held non-empty entry:** walking `l` holding a non-empty
    entry, any empty `e_b ∈ l` gets its rank dominated by a surviving entry. -/
lemma pruneWalk_absorb_after_nonempty (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q) (e_b : PreEntry Q)
    (hne_h : h.s.Nonempty) (hne_b : ¬ e_b.s.Nonempty) (heb : e_b ∈ l) :
    ∃ x ∈ (pruneWalk l (some h) tr ac).sliceRev.reverse, x.r ≤ e_b.r := by
  induction l generalizing h tr ac with
  | nil =>
    exact absurd heb (by simp)
  | cons e rest ih =>
    rcases List.mem_cons.mp heb with rfl | htl
    · -- e = e_b (empty): absorbed into trailing; held stays h.
      simp only [pruneWalk]
      rw [if_neg hne_b]
      exact pruneWalk_trailing_absorbed rest h (e_b.r :: tr)
        { ac with ranksAtEmpty := e_b.r :: ac.ranksAtEmpty, imgAlphaHat := e_b.r :: ac.imgAlphaHat }
        e_b.r (List.mem_cons_self)
    · -- e_b ∈ rest: walk one step, then recurse.
      simp only [pruneWalk]
      by_cases he : e.s.Nonempty
      · rw [if_pos he]
        exact ih e [] { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat } he htl
      · rw [if_neg he]
        exact ih h (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat } hne_h htl

/-- **Absorption with a non-empty entry to the left (red-rank elimination):**
    walking `front ++ e_b :: back` where `front` contains a non-empty entry,
    the empty `e_b`'s rank is dominated by some surviving entry. This is the
    key fact that closes the red case: a non-empty entry to the left of an
    empty one forces the empty's rank to be absorbed (never purely red). -/
lemma pruneWalk_absorb_of_later_empty (front back : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) (e_b : PreEntry Q)
    (hne_b : ¬ e_b.s.Nonempty)
    (hfront : ∃ x ∈ front, x.s.Nonempty) :
    ∃ x ∈ (pruneWalk (front ++ e_b :: back) held tr ac).sliceRev.reverse, x.r ≤ e_b.r := by
  induction front generalizing held tr ac with
  | nil =>
    obtain ⟨x, hx, -⟩ := hfront
    exact absurd hx (by simp)
  | cons f rest ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hf : f.s.Nonempty
    · rw [if_pos hf]
      cases held with
      | none =>
        exact pruneWalk_absorb_after_nonempty (rest ++ e_b :: back) f []
          { ac with imgAlphaHat := f.r :: ac.imgAlphaHat } e_b hf hne_b
          (List.mem_append_right _ (List.mem_cons_self))
      | some h =>
        exact pruneWalk_absorb_after_nonempty (rest ++ e_b :: back) f []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := f.r :: ac.imgAlphaHat }
          e_b hf hne_b (List.mem_append_right _ (List.mem_cons_self))
    · rw [if_neg hf]
      have hfront' : ∃ x ∈ rest, x.s.Nonempty := by
        obtain ⟨x, hx, hxne⟩ := hfront
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd hxne hf
        · exact ⟨x, h', hxne⟩
      exact ih held (f.r :: tr)
        { ac with ranksAtEmpty := f.r :: ac.ranksAtEmpty, imgAlphaHat := f.r :: ac.imgAlphaHat }
        hfront'

noncomputable def msComponentTransition (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice
    omega
  -- Non-emptiness: prune_keeps_nonempty + mergeSlice_keeps_nonempty +
  -- normalize_keeps_nonempty.
  have h_prune : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have h_mg_ne : ∀ e ∈ mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne), e.s.Nonempty :=
    mergeSlice_keeps_nonempty _ h_prune
  have h_norm : ∀ e ∈ normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne)), e.s.Nonempty :=
    normalize_keeps_nonempty _ h_mg_ne
  have hne' : ∀ i : Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length,
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).get i).s.Nonempty := fun i =>
    h_norm _ (List.get_mem _ i)
  -- Disjointness: step pairwise (extracted) + prune preserves (extracted) +
  -- mergeSlice pairwise (M1.3) + normalize preserves (order unchanged).
  have hdj : ∀ i j : Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length, i ≠ j →
      Disjoint ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).get i).s
        ((normalize (mergeSlice (prune (step nba c x)).slice
          (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
            (prune (step nba c x)).green hne))).get j).s := by
    intro i j hij
    have hps_pair := step_pairwise_disjoint nba c x
    have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
    have hmg_pair : (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne)).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      mergeSlice_pairwise_disjoint _ hpr_pair
    have hns_pair : (normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      normalize_preserves_pairwise_s _ hmg_pair
    by_cases hlt : i < j
    · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair i j hlt
    · have this : j < i := by omega
      exact Disjoint.symm
        ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair j i this)
  show Component Q (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length
  have hns_pos : 0 < (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length := by
    rw [normalize_length, mergeSlice_length]
    omega
  exact preSliceToComponent_normalize (mergeSlice (prune (step nba c x)).slice
    (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
      (prune (step nba c x)).green hne)) hns_pos hne' hdj

/-- The merged-then-normalized transition slice (the WP-M pipeline tail:
    `normalize ∘ merge ∘ prune ∘ step`) — the slice the successor component
    is built from.  Named once so downstream statements stay short. -/
noncomputable def transSliceM (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) : PreSlice Q :=
  normalize (mergeSlice (prune (step nba c x)).slice
    (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
      (prune (step nba c x)).green
      (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))

/-! ## Initial state (det:445–446) -/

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
lemma priority_even_iff_green (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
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
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  -- Goal now: Even (if A = [] then 2*(max rank+1)+1 else if k ∈ G then 2*k
  -- else 2*max 1 k - 1) ↔ k ∈ {n | n ∈ G}
  have h_even : ∀ n : ℕ, Even (2 * n) := fun n => ⟨n, by omega⟩
  have h_odd : ∀ n : ℕ, ¬ Even (2 * max 1 n - 1) := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    -- `2 * max 1 n - 1 = m + m` plus `max 1 n ≥ 1` gives a parity contradiction.
    have : max 1 n ≥ 1 := Nat.le_max_left 1 n
    omega
  have h_odd_big : ¬ Even (2 * (w.imgAlphaHat.foldl max 0 + 1) + 1) := by
    intro hn
    obtain ⟨m, hm⟩ := hn
    omega
  by_cases hAe : A = []
  · -- A = ∅: priority = 2*(max rank+1)+1 (odd); domRank = 1 ∉ G = ∅.
    have hG_nil : G = [] := by
      by_contra hne
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
      have hmem : g ∈ G ++ R := List.mem_append.mpr (Or.inl hg)
      rw [← hA, hAe] at hmem
      simp at hmem
    have hk1 : k = 2 * Fintype.card Q + 1 := by
      show List.minD (2 * Fintype.card Q + 1) A = 2 * Fintype.card Q + 1
      rw [hAe]
      rfl
    have hkG : ¬ (k ∈ G) := by
      rw [hk1, hG_nil]
      simp
    rw [hAe]
    simp only [ ↓reduceIte, Set.mem_setOf_eq]
    refine ⟨fun heven => absurd heven h_odd_big, fun h => absurd h hkG⟩
  · rw [if_neg hAe]
    by_cases hg : k ∈ G
    · -- k ∈ G: priority = 2*k (even). RHS = True.
      simp only [hg, ↓reduceIte, Set.mem_setOf_eq, iff_true]
      exact h_even k
    · -- k ∉ G: priority = 2 * max 1 k - 1 (odd). RHS = False.
      simp only [hg, ↓reduceIte, Set.mem_setOf_eq]
      refine ⟨fun heven => (h_odd k heven).elim, fun h => h.elim⟩

/-- **Priority lower bound (off the default):** if the dominating rank is not
    the `A = ∅` default `2|Q|+1`, then `priority ≥ 2 * domRank - 1`.
    From the formula: if green, `priority = 2*domRank ≥ 2*domRank - 1`;
    if red, `priority = 2*max 1 domRank - 1 ≥ 2*domRank - 1` (since `max 1 r ≥ r`).
    The `A = ∅` case is excluded by the hypothesis: there the dominating rank
    equals the default. -/
lemma priority_ge_2_domRank_minus_1 (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune ps).domRank < 2 * Fintype.card Q + 1) :
    2 * (prune ps).domRank - 1 ≤ (prune ps).priority := by
  simp only [prune] at hnd ⊢
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1) with hk
  -- A = ∅ would force k = 2|Q|+1, contradicting hnd
  have hAne : ¬ (A = []) := by
    intro hAe
    rw [hAe] at hk
    have hkD : k = 2 * Fintype.card Q + 1 := hk
    exact absurd hkD (by omega)
  rw [if_neg hAne]
  -- priority = if k ∈ G then 2*k else 2*max 1 k - 1
  -- Both cases ≥ 2*k - 1 (green: 2*k ≥ 2*k - 1; red: 2*max 1 k - 1 ≥ 2*k - 1)
  by_cases hg : k ∈ G
  · simp only [hg, ↓reduceIte]; omega
  · simp only [hg, ↓reduceIte]; omega

/-- **Priority = 2*domRank when green.** -/
lemma priority_eq_2_domRank_of_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hgreen : (prune ps).domRank ∈ (prune ps).green) :
    (prune ps).priority = 2 * (prune ps).domRank := by
  simp only [prune]
  set w := pruneWalk ps none [] ⟨[], [], []⟩
  set slice := w.sliceRev.reverse
  set imgAlphaTilde := slice.map (·.r)
  set G := imgAlphaTilde.filter (· ∈ w.ranksAtEmpty)
  set R := w.imgAlphaHat.filter (· ∉ imgAlphaTilde)
  set A := G ++ R
  set k := A.minD (2 * Fintype.card Q + 1)
  have hk : k ∈ G := hgreen
  have hAe : ¬ (A = []) := by
    intro hnil
    have hmem : k ∈ G ++ R := List.mem_append.mpr (Or.inl hk)
    rw [show G ++ R = A from rfl, hnil] at hmem
    simp at hmem
  rw [if_neg hAe]
  simp only [hk, ↓reduceIte]


/-- **A = ∅ priority floor (thesis det:426–428 convention):** when both green
    and red are empty, the active-rank list is empty and the priority is
    `2*(max step rank + 1) + 1 ≥ 3` — strictly above every `2k` with `k ≤ 1`
    (the only `k` compatible with `domRank = minD 1 ∅ = 1` under
    `hdomrank_ge_k`).  Discharges the A = ∅ edge of the k-never-red argument
    by arithmetic. -/
lemma three_le_priority_of_green_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hgreen : (prune ps).green = ∅) (hred : (prune ps).red = ∅) :
    3 ≤ (prune ps).priority := by
  simp only [prune]
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set G := w.sliceRev.reverse.map (·.r) |>.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r)) with hR
  have hG_nil : G = [] := by
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
    have hg' : g ∈ (prune ps).green := hg
    rw [hgreen] at hg'
    exact absurd hg' (Set.notMem_empty g)
  have hR_nil : R = [] := by
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hne
    have hr' : r ∈ (prune ps).red := hr
    rw [hred] at hr'
    exact absurd hr' (Set.notMem_empty r)
  show 3 ≤ (if G ++ R = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
      else _)
  rw [show G ++ R = [] from by rw [hG_nil, hR_nil]; rfl]
  simp only [if_true]
  omega

/-- **`slice.length = ps.length` when `red = ∅`:** if no rank disappears,
    then every step rank survives as some pruned rank (`img α̂ ⊆ img α̃` as
    sets), the toFinset cards satisfy `ps.length ≤ slice.length`, and the
    prune-walk only emits non-empty entries (`slice.length ≤ ps.length`). -/
lemma slice_length_eq_of_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnodup : (ps.map (·.r)).Nodup)
    (hred : (prune ps).red = ∅) :
    (prune ps).slice.length = ps.length := by
  have hsub : ∀ r ∈ ps.map (·.r), r ∈ (prune ps).slice.map (·.r) := by
    intro r hr
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hr
    subst he_r
    have h_in_hat : e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat :=
      imgAlphaHat_mem_of_mem ps e he_mem
    by_contra h_not
    have h_in_red : e.r ∈ (prune ps).red := (red_iff ps e.r).mpr ⟨h_in_hat, h_not⟩
    rw [hred] at h_in_red
    exact absurd h_in_red (Set.notMem_empty _)
  -- Cardinality comparison.
  have h_card_le : (ps.map (·.r)).toFinset.card ≤
      ((prune ps).slice.map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro r hr
    rw [List.mem_toFinset] at hr ⊢
    exact hsub r hr
  rw [List.toFinset_card_of_nodup hnodup] at h_card_le
  have h_nodupsli : ((prune ps).slice.map (·.r)).Nodup := prune_ranks_nodup ps hnodup
  rw [List.toFinset_card_of_nodup h_nodupsli] at h_card_le
  simp only [List.length_map] at h_card_le
  -- slice.length ≤ ps.length via the sets-map characterization.
  have h_len_le : (prune ps).slice.length ≤ ps.length := by
    have hmap := prune_slice_map_s_eq_filter_nonempty ps
    have h1 : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
      have := congrArg List.length hmap
      rwa [List.length_map, List.length_map] at this
    rw [h1]
    exact List.length_filter_le _ _
  omega

/-- **The locate pair:** `green = ∅ ∧ red = ∅` implies every pre-slice entry is
    non-empty, i.e. the prune removed nothing (used card-free; the exact
    doubling comes via `step_length`). -/
lemma all_nonempty_of_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnodup : (ps.map (·.r)).Nodup)
    (hred : (prune ps).red = ∅) :
    (ps.filter (·.s.Nonempty)).length = ps.length := by
  have h := slice_length_eq_of_red_empty ps hnodup hred
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have h1 : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hmap
    rwa [List.length_map, List.length_map] at this
  omega

/-- **Every `step` rank is `< poolSize + arity`:** the fresh left-child ranks
    are `poolSize + n` with `n < arity`, and the original component ranks are
    `< poolSize`. Used to bound the dominating rank (WP-D). -/
lemma mem_step_rank_lt {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) :
    e.r < poolSize + c.arity := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_lt : n < c.arity := List.mem_range.mp hn_mem
  rw [dif_pos hn_lt] at hn_in
  simp only [List.mem_cons] at hn_in
  rcases hn_in with rfl | h
  · show poolSize + n < poolSize + c.arity
    omega
  · rcases h with rfl | h
    · show ((c.rank ⟨n, hn_lt⟩ : Fin poolSize) : ℕ) < poolSize + c.arity
      have := (c.rank ⟨n, hn_lt⟩).isLt
      omega
    · cases h

/-- **`ranksAtEmpty ⊆ imgAlphaHat`:** the walk records every entry's rank in
    `imgAlphaHat`, so anything recorded as marking an empty set is a step rank. -/
lemma ranksAtEmpty_mem_imgAlphaHat (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ x ∈ ac.ranksAtEmpty, x ∈ ac.imgAlphaHat) →
      r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ (pruneWalk l held tr ac).imgAlphaHat := by
    intro l held tr ac hacc
    induction l generalizing held tr ac with
    | nil =>
      intro hr'
      cases held with
      | none => exact hacc r hr'
      | some e => exact hacc r hr'
    | cons e rest ih =>
      intro hr'
      simp only [pruneWalk] at hr' ⊢
      by_cases hne : e.s.Nonempty
      · rw [if_pos hne] at hr' ⊢
        cases held with
        | none =>
          exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
            (fun x hx => List.mem_cons_of_mem _ (hacc x hx)) hr'
        | some hh =>
          exact ih (some e) [] { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat := e.r :: ac.imgAlphaHat }
            (fun x hx => List.mem_cons_of_mem _ (hacc x hx)) hr'
      · rw [if_neg hne] at hr' ⊢
        exact ih held (e.r :: tr) { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hacc x hx')) hr'
  exact h ps none [] ⟨[], [], []⟩ (fun x hx => by simp at hx) hr

/-- **Every active rank is a step rank:** green and red ranks are
    `< poolSize + arity` (WP-D factoring).  Green ranks lie in `ranksAtEmpty`
    (hence in `img(α̂)` via `ranksAtEmpty_mem_imgAlphaHat`); red ranks lie in
    `img(α̂) \ img(α̃)` directly; both are step-entry ranks, bounded by
    `mem_step_rank_lt`. -/
lemma active_rank_lt_step (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (v : ℕ) (hv : v ∈ (prune (step nba c x)).green ∨ v ∈ (prune (step nba c x)).red) :
    v < poolSize + c.arity := by
  set ps := step nba c x with hps
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  rcases hv with hv | hv
  · obtain ⟨_, h_rae⟩ := (green_iff_in_slice_and_ranksAtEmpty ps v).mp hv
    have hhat := ranksAtEmpty_mem_imgAlphaHat ps v h_rae
    obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hhat
    rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
  · -- v ∈ red = {n | n ∈ R-list} with R-list = imgAlphaHat.filter …
    have hmem : v ∈ w.imgAlphaHat := by
      have hR : v ∈ (w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r))) := by
        have hset : v ∈ {n : ℕ | n ∈ w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r))} := hv
        exact hset
      exact (List.mem_filter.mp hR).1
    obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hmem
    rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem

/-- **At an `A = ∅` step the priority exceeds `2 · poolSize`:** with no active
    rank the priority takes the `A = ∅` branch `2·(max img(α̂)+1)+1`, and the
    left-child rank `poolSize + 0` appears in `img(α̂)` unconditionally
    (`imgAlphaHat` records every pre-slice rank).  Feeds GOAL-2's `A = ∅`
    case via `k ≤ poolSize`. -/
lemma priority_gt_double_poolSize_of_A_empty (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hG : (prune (step nba c x)).green = ∅)
    (hR : (prune (step nba c x)).red = ∅) :
    2 * poolSize < (prune (step nba c x)).priority := by
  set ps := step nba c x with hps
  simp only [prune]
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set G := w.sliceRev.reverse.map (·.r) |>.filter (· ∈ w.ranksAtEmpty) with hG_eq
  set R := w.imgAlphaHat.filter (· ∉ w.sliceRev.reverse.map (·.r)) with hR_eq
  have hG_nil : G = [] := by
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
    have hg' : g ∈ (prune ps).green := hg
    rw [hG] at hg'
    exact absurd hg' (Set.notMem_empty g)
  have hR_nil : R = [] := by
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil R hne
    have hr' : r ∈ (prune ps).red := hr
    rw [hR] at hr'
    exact absurd hr' (Set.notMem_empty r)
  -- the LC(0) rank is in img(α̂) (every pre-slice rank is recorded)
  have hlc0 : ⟨leftChild nba c ⟨0, c.arity_pos⟩ x, (poolSize + 0 : ℕ)⟩ ∈ ps :=
    leftChild_rank_is_fresh nba c ⟨0, c.arity_pos⟩ x
  have hmem : (poolSize + 0 : ℕ) ∈ w.imgAlphaHat :=
    imgAlphaHat_mem_of_mem ps _ hlc0
  have hmax : poolSize ≤ w.imgAlphaHat.foldl max 0 := by
    have := foldl_max_ge_of_mem _ (poolSize + 0) hmem 0
    omega
  -- the priority takes the A = ∅ branch
  show 2 * poolSize < (if G ++ R = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
    else _)
  rw [show G ++ R = [] from by rw [hG_nil, hR_nil]; rfl]
  simp only [if_true]
  omega

/-- **The dominating rank is bounded by `poolSize + arity` when some rank is
    red** (a red rank is active and `< poolSize + arity`; the dominating rank
    is at most every active rank). -/
lemma domRank_le_poolSize_plus_arity_of_red_ne (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hR : (prune (step nba c x)).red ≠ ∅) :
    (prune (step nba c x)).domRank ≤ poolSize + c.arity := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hR
  have hvlt := active_rank_lt_step nba c x v (Or.inr hv)
  have hle := domRank_le_of_red (step nba c x) v hv
  omega

/-- **The dominating rank is bounded by `poolSize + arity`, unless it is the
    `A = ∅` default** (WP-D: the dominating-rank sequence takes finitely many
    values). If some rank is active, `min A ∈ A` and every active rank is a
    step rank (via `imgAlphaHat`); if `A = ∅`, the dominating rank is the
    default `2|Q|+1`. -/
lemma domRank_le_poolSize_plus_arity (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune (step nba c x)).domRank ≤ poolSize + c.arity ∨
      (prune (step nba c x)).domRank = 2 * Fintype.card Q + 1 := by
  set ps := step nba c x with hps
  have hpool_pos : 1 ≤ poolSize := by
    have := (c.rank ⟨0, c.arity_pos⟩).isLt
    omega
  set w := pruneWalk ps none [] ⟨[], [], []⟩ with hw
  set imgT := w.sliceRev.reverse.map (·.r) with himgT
  set G := imgT.filter (· ∈ w.ranksAtEmpty) with hG
  set R := w.imgAlphaHat.filter (· ∉ imgT) with hR
  have hdom_eq : (prune ps).domRank = List.minD (2 * Fintype.card Q + 1) (G ++ R) := rfl
  rw [hdom_eq]
  by_cases hnil : G ++ R = []
  · rw [hnil]
    exact Or.inr rfl
  · obtain ⟨a, ta, hA⟩ : ∃ a ta, G ++ R = a :: ta := by
      cases h : G ++ R with
      | nil => exact absurd h hnil
      | cons a ta => exact ⟨a, ta, rfl⟩
    rw [hA]
    have hmin_mem : List.minD 1 (a :: ta) ∈ a :: ta := List.minD_mem ta
    have hmemA : List.minD 1 (a :: ta) ∈ G ++ R := by rw [hA]; exact hmin_mem
    have hbound : ∀ v ∈ G ++ R, v < poolSize + c.arity := by
      intro v hv
      rcases List.mem_append.mp hv with hG_v | hR_v
      · rw [hG, List.mem_filter] at hG_v
        have hhat := ranksAtEmpty_mem_imgAlphaHat ps v (of_decide_eq_true hG_v.2)
        obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hhat
        rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
      · rw [hR, List.mem_filter] at hR_v
        obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hR_v.1
        rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
    have hmin_eq : List.minD (2 * Fintype.card Q + 1) (a :: ta)
        = List.minD 1 (a :: ta) := rfl
    have := hbound (List.minD 1 (a :: ta)) hmemA
    refine Or.inl ?_
    omega

end classical

end LeanNbadet.Determinize
