/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Component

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
convention (thesis uses 1-based). When no rank is active (`A = ∅`) an odd
default above every genuine priority is emitted instead.

This module implements phases 1 and 2 on the abstract `Set` level.  Those
definitions are specifications, not executable code; the executable `Finset`
mirror with the same behaviour is `Exec.lean` (D8).  Design decisions D0–D12
and the deviation register are in `DEVIATIONS.md`; the correctness proofs
follow in later modules.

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
- `k = min A` (det:426); when `A = ∅` the sentinel `2|Q|+1` is used.
- Priority: `if k ∈ G then 2*k else 2*max 1 k - 1` (det:428–429).

*Why the post-processing?* The thesis defines G and R AFTER seeing the full
result. In Lean, we walk the list first (collecting bookkeeping), then compute
G/R from the final slice. This matches the thesis exactly (det:421–425).

**`merge`** (det:1092): `def merge ps := ps` — identity for Muller–Schupp.

**`normalize`** (det:434–443, tree-preserving): keep the slot order and rerank to
a dense order-respecting bijection (new rank = #entries with smaller rank +
#earlier entries with equal rank). Unlike the old flat sort-based variant, the
rank tree (and hence multi-element rank profiles) survives.

### Invariant lemmas

- **`prune_keeps_nonempty`**: every entry in the pruned slice is non-empty.
  Proved by structural induction on `pruneWalk` (det:410–414).
- **`priority_even_iff_green`**: `Even(priority) ↔ domRank ∈ green`
  (det:428–429). Proved by case-split on `k ∈ G`: `2*k` is even, `2*max 1 k - 1`
  is odd.
- `preSliceToComponentNormalize` consumes `prune_slice_pairwise_disjoint`
  (from `step_pairwise_disjoint`) and `prune_keeps_nonempty` +
  `normalize_keeps_nonempty`.
-/

@[expose] public section

/-- Minimum of a `List ℕ` with a default for the empty case. Defined at file
    scope (outside the namespace) so that dot notation `xs.minD d` resolves
    to `List.minD d xs`. -/
def List.minD (default : ℕ) : List ℕ → ℕ
  | [] => default
  | first :: rest => rest.foldl (fun a b => if a ≤ b then a else b) first

/-- **Left-fold of `min` is non-increasing in the start value. -/
lemma List.foldl_min_le (l : List ℕ) (b : ℕ) :
    (l.foldl (fun x y => if x ≤ y then x else y) b) ≤ b := by
  induction l generalizing b with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    by_cases hby : b ≤ y
    · rw [ite_eq_left hby]; exact ih b
    · rw [ite_eq_right hby]; exact le_trans (ih y) (le_of_not_ge hby)

/-- **Left-fold of `min` over a concatenated list is `≤` the fold over the
prefix** (extra elements can only lower the minimum). -/
lemma List.foldl_min_le_append (l l' : List ℕ) (a : ℕ) :
    ((l ++ l').foldl (fun x y => if x ≤ y then x else y) a)
      ≤ l.foldl (fun x y => if x ≤ y then x else y) a := by
  rw [List.foldl_append]
  exact List.foldl_min_le l' _

/-- **Appending more candidates to a `List.minD` can only lower the result. -/
lemma List.minD_cons_append_le (d r : ℕ) (l l' : List ℕ) :
    List.minD d (r :: (l ++ l')) ≤ List.minD d (r :: l) := by
  rw [List.minD, List.minD, List.foldl_append]
  exact List.foldl_min_le l' _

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
      change List.foldl (fun a b => if a ≤ b then a else b) y ys ≤ x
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
      simp only [List.minD, List.foldl_cons, hxy, ite_true] at hne ⊢
      by_cases heq : List.minD d (x :: ys) = x
      · exact absurd heq hne
      · have hmem := ih heq
        exact List.mem_cons_of_mem y hmem
    · -- acc = y, result = foldl min y ys = minD d (y :: ys)
      simp only [hxy]
      by_cases heq : List.minD d (y :: ys) = y
      · change List.foldl (fun a b => if a ≤ b then a else b) y ys ∈ y :: ys
        rw [show List.foldl (fun a b => if a ≤ b then a else b) y ys = List.minD d (y :: ys) from
            rfl, heq]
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
    · simp only [hax, ite_true]
      exact ih acc hacc (fun y hy => hl y (List.mem_cons_of_mem x hy))
    · simp only [hax, ite_false]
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
    · simp only [hax, ite_true]; exact ih acc
    · simp only [hax, ite_false]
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
    · simp only [hax, ite_true]
      rcases List.mem_cons.mp hr with rfl | hxs
      · -- r = x, goal: foldl acc xs ≤ x. Have hax : acc ≤ x. And foldl ≤ acc. omega.
        have := List.foldl_min_le_acc acc xs
        omega
      · exact ih acc hxs
    · simp only [hax, ite_false]
      rcases List.mem_cons.mp hr with heq | hxs
      · -- r = x
        rw [heq]
        exact List.foldl_min_le_acc x xs
      · exact ih x hxs

/-- `List.foldl max b l ≥ b` (the accumulator only grows). -/
lemma foldl_max_ge_init : ∀ (l : List ℕ) (b : ℕ), b ≤ l.foldl max b := by
  intro l
  induction l with
  | nil => intro b; exact Nat.le_refl b
  | cons a tl ih =>
    intro b
    rw [show (a :: tl).foldl max b = tl.foldl max (max b a) from rfl]
    exact Nat.le_trans (Nat.le_max_left b a) (ih (max b a))

/-- `List.foldl max b l ≥ x` for any `x ∈ l` (and any accumulator `b`). -/
lemma foldl_max_ge_of_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ l → ∀ (b : ℕ),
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

/-- `List.foldl max b l ≤ B` when every element of `l` is `≤ B` and `b ≤ B`. -/
lemma foldl_max_le_of_forall_le : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) →
    ∀ b, b ≤ B → l.foldl max b ≤ B := by
  intro l
  induction l with
  | nil => intro B _ b hb; exact hb
  | cons a tl ih =>
    intro B hl b hb
    have ha : a ≤ B := hl a (List.mem_cons_self ..)
    have ht : ∀ x ∈ tl, x ≤ B := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact ih B ht (max b a) (max_le hb ha)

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

/-- **Anti-monotonicity of `List.minD` under list inclusion** (a superset has a
smaller-or-equal minimum; for nonempty first list).  This is the
trailing-monotonicity kernel: more empty ranks in `trailing` only lower the
emitted `minD` rank. -/
lemma List.minD_le_of_subset {d x : ℕ} {xs m : List ℕ} (h : ∀ y ∈ x :: xs, y ∈ m) :
    List.minD d m ≤ List.minD d (x :: xs) :=
  List.minD_le_of_mem d m _ (h _ (List.minD_mem (x := x) xs))

namespace LeanNbadet.Determinize

open Set Cslib Automata

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

/-! ## Pre-slice (intermediate representation between `step` and `normalize`) -/

/-- A pre-slice entry: a set paired with its tentative rank (before pruning). -/
structure PreEntry (Q : Type*) where
  /-- The set at this position. -/
  s : Set Q
  /-- Its tentative rank before pruning. -/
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
  -- So `reducedSucc(S_i) ∩ reducedSucc(S_j) ⊆ setImage(S_i) ∩ (setImage(S_j) \ setImage(leftUnion
  -- j)) = ∅`.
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


/-- The union of all reduced successors equals the full image of `Qt` (det:391).

    `∪_j Δ_t(S_j, x) = Δ(∪_k S_k, x) = setImage(Qt, x)`.

    This is the key fact that makes the run-containment invariant work:
    every successor of every state in `Qt` ends up in some child set
    after `step`. -/
lemma reducedSucc_union_eq_image {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) :
    (⋃ j : Fin c.arity, reducedSucc nba c j x) = nba.setImage c.Qt x := by
  -- Forward: reducedSucc(S_j) ⊆ setImage(S_j) ⊆ setImage(Qt).
  -- Reverse: q' ∈ setImage(Qt) → ∃ q ∈ Qt with Tr(q, x, q').
  -- Qt = ∪_k S_k, so q ∈ S_j for some j.
  -- If q is in the leftmost S_j that reaches q', then q' ∈ Δ_t(S_j).
  -- Otherwise, q' was already reached by some S_k with k < j, so q' ∈ Δ(∪_{k<j} S_k)
  -- and hence q' ∉ Δ_t(S_j). But q' IS in some Δ_t(S_m) (the leftmost that reaches it).
  ext q'
  constructor
  · intro hq'
    simp only [Set.mem_iUnion] at hq'
    obtain ⟨j, hj⟩ := hq'
    have h_img : q' ∈ nba.setImage (c.sets j) x := Set.sdiff_subset hj
    have h_Si_Qt : c.sets j ⊆ c.Qt := by
      intro q hq
      simp only [RankTuple.Qt, Set.mem_iUnion]
      exact ⟨j, hq⟩
    have h_mono : nba.setImage (c.sets j) x ⊆ nba.setImage c.Qt x := by
      intro q'' hq''
      rw [LTS.mem_setImage] at hq'' ⊢
      obtain ⟨s, hs, htr⟩ := hq''
      exact ⟨s, h_Si_Qt hs, htr⟩
    exact h_mono h_img
  · intro hq'
    rw [LTS.mem_setImage] at hq'
    obtain ⟨q, hq_qt, hq_tr⟩ := hq'
    simp only [RankTuple.Qt, Set.mem_iUnion] at hq_qt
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
  /-- The consolidated slice: empty sets dropped, ranks merged (det:411–414). -/
  slice : PreSlice Q
  /-- Green ranks `G`: surviving ranks that marked empty positions (det:421–422). -/
  green : Set ℕ
  /-- Red ranks `R`: ranks that disappeared (det:424–425). -/
  red : Set ℕ
  /-- The dominating rank `k = min (G ∪ R)`, or the sentinel when `G ∪ R = ∅`
      (det:426–427). -/
  domRank : ℕ
  /-- The emitted parity priority (det:428–429). -/
  priority : ℕ

/-- Output of `pruneWalk`: the consolidated slice plus bookkeeping needed to
    compute green/red after the walk.

    - `sliceRev`: surviving entries with consolidated ranks, in **reverse**
      order (newest first; caller does `reverse`).
    - `ranksAtEmpty`: `α̂(j)` for every empty position `j` encountered.
    - `imgAlphaHat`: every rank appearing in the pre-slice (= `img(α̂)`). -/
structure PruneWalkResult (Q : Type*) where
  /-- Surviving entries with consolidated ranks, in reverse order. -/
  sliceRev : List (PreEntry Q)
  /-- The ranks seen at empty positions (det:413–414, 421–422). -/
  ranksAtEmpty : List ℕ
  /-- Every rank occurring in the input pre-slice (det:424–425). -/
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
    simp only [List.cons_append, pruneWalk, ite_eq_right he0]
    set acc' :=
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty, imgAlphaHat := e.r :: acc.imgAlphaHat }
            with hacc'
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
    5. `A := G ∪ R`, `k := min A` (det:426).  If `A = ∅` the sentinel
       `k = 2|Q|+1` is used: the thesis uses `|Q|+1` (its 1-based world), and
       any value strictly above every genuine dominating rank plays the same
       role (such a transition can never be the parity witness).
    6. **Priority**: `2k` if `k ∈ G` (green, even), else `2 * max 1 k − 1`
       (red, odd). The thesis formula is `2k − 1` (det:428–429), which assumes
       1-based ranks and thus `k ≥ 1`. We use `max 1 k` so the formula is also
       valid for `k = 0` (0-based convention), preserving parity.  When
       `A = ∅` (step 5) the branch instead emits the odd
       `2 * (largest pre-slice rank + 1) + 1`, above every priority from a
       nonempty `A`. -/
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
  -- The `A = ∅` case (det:426–428): the thesis attaches a default odd
  -- priority to the sentinel |Q|+1, so such transitions are never the parity
  -- witness.  The formalization uses the strictly larger sentinel
  -- `domRank = 2|Q|+1` and emits an odd priority from the largest rank in the
  -- pre-slice; both stay above the genuine range of the distinct-rank model.
  let prio := if A = [] then 2 * (w.imgAlphaHat.foldl max 0 + 1) + 1
              else if k ∈ G then 2 * k else 2 * max 1 k - 1
  ⟨slice, {n : ℕ | n ∈ G}, {n : ℕ | n ∈ R}, k, prio⟩

/-- List plumbing (not in det): the minimum-with-default of a nonempty
    `ℕ`-list is a member.  Shared by the `domRank ∈ A` arguments. -/
lemma minD_mem_of_ne_nil {d : ℕ} {A : List ℕ} (h : A ≠ []) : A.minD d ∈ A := by
  cases A with
  | nil => exact absurd rfl h
  | cons x xs => exact List.minD_mem (d := d) (x := x) xs

/-- The green-rank filter list `G` of `prune` (membership in `green`). -/
noncomputable abbrev pruneG (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] : List ℕ :=
  ((prune ps).slice.map (·.r)).filter
    (· ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty)

/-- The red-rank filter list `R` of `prune` (membership in `red`). -/
noncomputable abbrev pruneR (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] : List ℕ :=
  (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.filter
    (· ∉ (prune ps).slice.map (·.r))

/-- The prune signal list `A = G ++ R`, named so the `domRank` lemmas need no
    `set`-chain. -/
noncomputable abbrev pruneA (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] : List ℕ :=
  pruneG ps ++ pruneR ps

/-- **`prune` component projections** (no `set`-chain needed): each field of
    `prune ps` in terms of the shared walk result.  Avoids re-running
    `simp only [prune]` + `set w := pruneWalk …` in every prune-level lemma. -/
lemma prune_slice (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).slice = (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse := rfl

lemma prune_green (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).green =
      {n : ℕ | n ∈ ((prune ps).slice.map (·.r)).filter
        (· ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty)} := rfl

lemma prune_red (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).red =
      {n : ℕ | n ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.filter
        (· ∉ (prune ps).slice.map (·.r))} := rfl

lemma prune_domRank (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).domRank =
      List.minD (2 * Fintype.card Q + 1)
        (((prune ps).slice.map (·.r)).filter
            (· ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty)
          ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.filter
            (· ∉ (prune ps).slice.map (·.r))) := rfl

lemma prune_priority (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).priority =
      (if pruneA ps = [] then
          2 * ((pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.foldl max 0 + 1) + 1
        else if (prune ps).domRank ∈ pruneG ps then 2 * (prune ps).domRank
        else 2 * max 1 (prune ps).domRank - 1) := rfl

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
      change ac.sliceRev ⊆ (⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev)
      intro x hx
      exact List.mem_cons_of_mem _ hx
  | cons e rest ih =>
    simp only [pruneWalk]
    by_cases he : e.s.Nonempty
    · rw [ite_eq_left he]
      cases held with
      | none => exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
      | some h =>
        have h1 :=
            ih (some e) []
                { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r
                :: ac.imgAlphaHat }
        intro x hx
        exact h1 (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right he]
      exact ih held (e.r :: tr)
          { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }

/-- `domRank` is the minimum of `pruneA` (with the empty default). -/
lemma prune_domRank' (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).domRank = (pruneA ps).minD (2 * Fintype.card Q + 1) := rfl

/-- Membership in `pruneA` is membership in `green ∪ red`. -/
lemma mem_pruneA (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (r : ℕ) :
    r ∈ pruneA ps ↔ r ∈ (prune ps).green ∪ (prune ps).red := by
  simp only [pruneA, prune_green, prune_red, Set.mem_union, Set.mem_ofPred_eq,
    List.mem_append]

lemma pruneG_eq_nil_of_green_eq_empty (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hgreen : (prune ps).green = ∅) : pruneG ps = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro g hg
  have hg' : g ∈ (prune ps).green := by rw [prune_green, Set.mem_ofPred_eq]; exact hg
  rw [hgreen] at hg'
  exact Set.notMem_empty g hg'

lemma pruneR_eq_nil_of_red_eq_empty (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hred : (prune ps).red = ∅) : pruneR ps = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro r hr
  have hr' : r ∈ (prune ps).red := by rw [prune_red, Set.mem_ofPred_eq]; exact hr
  rw [hred] at hr'
  exact Set.notMem_empty r hr'

/-- The priority in the non-default case (packaged `if`). -/
lemma priority_eq_ite_of_ne_empty (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (hA : pruneA ps ≠ []) :
    (prune ps).priority =
      (if (prune ps).domRank ∈ pruneG ps then 2 * (prune ps).domRank
       else 2 * max 1 (prune ps).domRank - 1) := by
  rw [prune_priority, ite_eq_right hA]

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
        simp only [pruneWalk, hne, ite_true, ← hacc']
        rw [ih (some e) [] acc']
        simp [ hne, List.map_cons, hacc']
      | some h =>
        set acc' : PruneWalkResult Q :=
          { acc with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } with hacc'
        simp only [pruneWalk, hne, ite_true, ← hacc']
        rw [ih (some e) [] acc']
        simp [ hne, List.map_cons, List.reverse_cons, hacc']
    · set acc' : PruneWalkResult Q :=
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat } with hacc'
      simp only [pruneWalk, hne, ite_false, ← hacc']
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
  · rw [ite_eq_left hc] at h
    omega
  · rw [ite_eq_right hc] at h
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
  · rw [ite_eq_left hc] at h
    rw [List.getElem?_append] at h
    by_cases hc2 : i < A.length
    · rw [ite_eq_left hc2] at h
      obtain ⟨hk2, hget⟩ := List.getElem?_eq_some_iff.mp h
      rw [← hget]
      exact List.getElem_mem hk2
    · rw [ite_eq_right hc2] at h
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

end LeanNbadet.Determinize
