/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import LeanNbadet.Determinize.RankTuple

/-!
# Ranked slices (`Component`, thesis det:194–211)

A **ranked slice** (the basic macro-state) is an ordered tuple of pairwise-
disjoint, non-empty subsets of `Q`, equipped with an **injective ranking** into
a shared global pool.  The ranking encodes a tree/forest structure on the tuple
positions (thesis det:494–516).

`Component` is a `RankTuple` (the shared rank-tree vocabulary) with the extra
invariants of non-emptiness and positive arity; all rank-tree / rank-profile
theory is stated over `RankTuple` and reused here.

Design notes (Option B/D4/D11, 0-based ranks, field choices) are in
`DEVIATIONS.md`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}

/-- A **ranked slice** (component of a macro-state): an ordered tuple of
    non-empty, pairwise-disjoint subsets of `Q`, with ranks drawn from a shared
    global pool.  Thesis (det:194–211, generalized in opt:160–168). -/
structure Component (Q : Type*) (poolSize : ℕ) extends RankTuple Q poolSize where
  /-- Tuple is non-empty (`n_i ≥ 1`). -/
  arity_pos : 0 < arity
  /-- Each set is non-empty. -/
  nonempty : ∀ i : Fin arity, (sets i).Nonempty

namespace Component

variable {poolSize : ℕ} (c : Component Q poolSize)

attribute [local instance] Classical.propDecidable

/-- Coercion to the shared `RankTuple`, so the rank-tree / rank-profile theory
    applies to `Component`s without restating anything. -/
noncomputable instance : Coe (Component Q poolSize) (RankTuple Q poolSize) :=
  ⟨Component.toRankTuple⟩

/-- State `q` belongs to at most one set (by disjointness). -/
lemma idxOf_unique {q : Q} {i j : Fin c.arity}
    (hi : q ∈ c.sets i) (hj : q ∈ c.sets j) : i = j :=
  RankTuple.idxOf_unique (c := c.toRankTuple) hi hj

/-- The index of a member is its position. -/
lemma idxOf_eq_some_of_mem {q : Q} {j : Fin c.arity} (h : q ∈ c.sets j) :
    c.idxOf q = some j :=
  RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) h

/-- The profile-of-state equals the profile at its (unique) position. -/
lemma rankProfileOf_eq_of_mem (q : Q) (hq : q ∈ c.Qt) (i : Fin c.arity)
    (hi : q ∈ c.sets i) : c.rankProfileOf q hq = c.rankProfile i :=
  RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) q hq i hi

/-- The arity of a component is at most `|Q|`. -/
lemma arity_le_card [Fintype Q] : c.arity ≤ Fintype.card Q := by
  have h_ex : ∀ i : Fin c.arity, ∃ q : Q, q ∈ c.sets i := c.nonempty
  let f (i : Fin c.arity) : Q := Classical.choose (h_ex i)
  have hf : ∀ i, f i ∈ c.sets i := fun i => Classical.choose_spec (h_ex i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdisj := c.disjoint i j hne
    have hfi : f i ∈ c.sets i := hf i
    have hfj : f j ∈ c.sets j := hf j
    rw [← hij] at hfj
    have h_inter : f i ∈ c.sets i ∩ c.sets j := ⟨hfi, hfj⟩
    exact absurd h_inter (by
      have : c.sets i ∩ c.sets j = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
      rw [this]; simp)
  have hle :=
      @Fintype.card_le_of_injective (Fin c.arity) Q (Fin.fintype c.arity) inferInstance f hf_inj
  have : Fintype.card (Fin c.arity) = c.arity := Fintype.card_fin c.arity
  omega

end Component

end LeanNbadet.Determinize
