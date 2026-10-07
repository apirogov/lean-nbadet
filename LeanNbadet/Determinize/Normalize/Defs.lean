/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import Cslib.Computability.Automata.NA.Basic

/-!
# Tree-preserving `normalize` (det:434–443)

Flat `mergeSort`-then-renumber REORDERS the tuple, which det:434–443 does NOT
permit (`t' := tilde{t}` is fixed; only `α'` is reranked).  `normalize` keeps
the post-prune slot order and reranks to a dense, order-respecting bijection
(ties broken by position), preserving the rank tree.

## Contents
- `normalize` (det:434–443) and its position-level preservation laws
  (`normalize_length`, `normalize_get_s`, `normalize_keeps_nonempty`,
  `normalize_preserves_union`, `normalize_preserves_pairwise_s`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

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

end LeanNbadet.Determinize
