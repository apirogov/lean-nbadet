/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Data.Component

/-!
# Modular component data

`MComponent`: the empty-set-tolerant ranked tuple used by the modular
construction.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}
variable {Symbol : Type*}

/-- A **modular component** (opt:160–168): like `Component`, but its sets may
    be empty and the tuple may be empty (`nᵢ = 0`, explicitly allowed at
    opt:167–168).  This is the shape during `step`/`relocate`, before `prune`
    removes the empty sets (opt:216–234); ranks are injective into the shared
    pool. -/
@[ext] structure MComponent (Q : Type*) (poolSize : ℕ) extends RankTuple Q poolSize

namespace MComponent

variable {poolSize : ℕ} (c : MComponent Q poolSize)

/-- Coercion to the shared `RankTuple`, so the rank-tree / rank-profile theory
    applies to `MComponent`s without restating anything. -/
noncomputable instance : Coe (MComponent Q poolSize) (RankTuple Q poolSize) :=
  ⟨MComponent.toRankTuple⟩

/-- Union of all sets — the states tracked by this component. -/
def Qt : Set Q := ⋃ i, c.sets i

/-- The ranks reserved by this component (a subset of the global pool). -/
def rankSet : Set (Fin poolSize) := Set.range c.rank

/-- Membership characterization of `Qt`. -/
lemma mem_Qt {q : Q} : q ∈ c.Qt ↔ ∃ i : Fin c.arity, q ∈ c.sets i := by
  simp [Qt]

/-- A component with nonempty tracked set has positive arity. -/
lemma arity_pos_of_Qt_nonempty (h : c.Qt.Nonempty) : 0 < c.arity := by
  by_contra h0
  push Not at h0
  have har : c.arity = 0 := by omega
  obtain ⟨q, hq⟩ := h
  rw [Qt, Set.mem_iUnion] at hq
  obtain ⟨j, -⟩ := hq
  exact absurd j.isLt (by omega)

/-- Forget the non-emptiness invariants of a `Component`. -/
def ofComponent (c : Component Q poolSize) : MComponent Q poolSize where
  arity := c.arity
  sets := c.sets
  rank := c.rank
  rank_injective := c.rank_injective
  disjoint := c.disjoint

@[simp] lemma ofComponent_arity (c : Component Q poolSize) :
    (ofComponent c).arity = c.arity := rfl

@[simp] lemma ofComponent_sets (c : Component Q poolSize) (i : Fin c.arity) :
    (ofComponent c).sets i = c.sets i := rfl

@[simp] lemma ofComponent_Qt (c : Component Q poolSize) :
    (ofComponent c).Qt = c.Qt := rfl

/-! ### `step` for a modular component (opt:216, det:389–400) -/

/-- Union of all sets strictly left of position `i` (det:391). -/
def leftUnion (c : MComponent Q poolSize) (i : Fin c.arity) : Set Q :=
  RankTuple.leftUnion c.toRankTuple i

/-- **Reduced successors** (det:391):
    `Δ_t(Sᵢ,x) := Δ(Sᵢ,x) \ Δ(∪_{j<i} S_j, x)` — order-sensitive: each
    successor is claimed by the leftmost set that reaches it. -/
def reducedSucc (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  RankTuple.reducedSucc nba c.toRankTuple i x

/-- Reduced successors at distinct positions are disjoint (det:391). -/
lemma reducedSucc_disjoint_of_lt (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (i j : Fin c.arity) (x : Symbol)
    (hij : (i : ℕ) < (j : ℕ)) :
    Disjoint (c.reducedSucc nba i x) (c.reducedSucc nba j x) :=
  RankTuple.reducedSucc_disjoint nba c.toRankTuple i j x
    (fun h => Nat.ne_of_lt hij (congrArg Fin.val h))

/-- Reduced successors at distinct positions are disjoint (det:391). -/
lemma reducedSucc_disjoint (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (i j : Fin c.arity) (x : Symbol)
    (hij : i ≠ j) :
    Disjoint (c.reducedSucc nba i x) (c.reducedSucc nba j x) :=
  RankTuple.reducedSucc_disjoint nba c.toRankTuple i j x hij

/-- The left union of the leftmost position is empty (no positions to its left). -/
lemma leftUnion_zero (c : MComponent Q poolSize) (h : 0 < c.arity) :
    RankTuple.leftUnion c.toRankTuple ⟨0, h⟩ = ∅ := by
  rw [RankTuple.leftUnion]
  ext q
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  omega

/-- The reduced successors of the leftmost position are nonempty when the
    leftmost set is nonempty and the NBA is total (`leftUnion 0 = ∅`, so
    `reducedSucc 0 = setImage(sets 0, x)`). -/
lemma reducedSucc_zero_nonempty (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (h : 0 < c.arity) (x : Symbol) (hne : (c.sets ⟨0, h⟩).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (c.reducedSucc nba ⟨0, h⟩ x).Nonempty := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨q', hq'⟩ := htotal q x
  refine ⟨q', ?_, ?_⟩
  · rw [LTS.mem_setImage]; exact ⟨q, hq, hq'⟩
  · rw [leftUnion_zero c h]
    intro hmem
    rw [LTS.mem_setImage] at hmem
    obtain ⟨r, hr, -⟩ := hmem
    exact hr

/-- The union of all reduced successors equals the full image of `Qt` (det:391):

    `∪_j Δ_t(S_j, x) = Δ(∪_k S_k, x) = setImage(Qt, x)`.

    This is the key fact that makes the run-containment invariant work:
    every successor of every state in `Qt` ends up in some child set
    after `step` (the modular analogue of `reducedSucc_union_eq_image`). -/
lemma reducedSucc_union_eq_image (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) :
    (⋃ j : Fin c.arity, c.reducedSucc nba j x) = nba.setImage c.Qt x :=
  RankTuple.reducedSucc_union_eq_image nba c.toRankTuple x

/-- Left child (det:395): accepting reduced successors. -/
def leftChild (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  c.reducedSucc nba i x ∩ nba.accept

/-- Right child (det:396): non-accepting reduced successors. -/
def rightChild (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  c.reducedSucc nba i x \ nba.accept

/-! ### The stepped tuple -/

/-- Decode a flat position `j` of a stepped tuple: `((j/2), j%2)` via the
    product equivalence `Fin c.arity × Fin 2 ≃ Fin (c.arity * 2)`; the second
    component is `0` for the left child and `1` for the right child. -/
def stepSplit (c : MComponent Q poolSize) (j : Fin (c.arity * 2)) :
    Fin c.arity × Fin 2 :=
  (finProdFinEquiv (m := c.arity) (n := 2)).symm j

lemma stepSplit_injective (c : MComponent Q poolSize) :
    Function.Injective c.stepSplit :=
  (finProdFinEquiv (m := c.arity) (n := 2)).symm.injective

/-- The set of flat position `j` after `step`: left child if `j` is even,
    right child otherwise (det:392–396). -/
def stepSet (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize) (x : Symbol)
    (j : Fin (c.arity * 2)) : Set Q :=
  if (c.stepSplit j).2.val = 0
  then c.leftChild nba (c.stepSplit j).1 x
  else c.rightChild nba (c.stepSplit j).1 x

@[simp] lemma stepSet_left (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) {j : Fin (c.arity * 2)} (hj : (c.stepSplit j).2.val = 0) :
    c.stepSet nba x j = c.leftChild nba (c.stepSplit j).1 x := by
  simp only [stepSet, ite_eq_left hj]

@[simp] lemma stepSet_right (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) {j : Fin (c.arity * 2)} (hj : ¬ (c.stepSplit j).2.val = 0) :
    c.stepSet nba x j = c.rightChild nba (c.stepSplit j).1 x := by
  simp only [stepSet, ite_eq_right hj]

/-- The rank of flat position `j` after `step`: fresh `poolSize + off + i` for
    a left child, inherited rank for a right child (det:392–396, D6). -/
def stepRank (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (j : Fin (c.arity * 2)) :
    Fin poolSize' :=
  if (c.stepSplit j).2.val = 0
  then ⟨poolSize + off + (c.stepSplit j).1.val,
    by have h1 := (c.stepSplit j).1.isLt; omega⟩
  else ⟨(c.rank (c.stepSplit j).1).val,
    by have h1 := (c.rank (c.stepSplit j).1).isLt; omega⟩

@[simp] lemma stepRank_left (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') {j : Fin (c.arity * 2)}
    (hj : (c.stepSplit j).2.val = 0) :
    c.stepRank off poolSize' h j =
      ⟨poolSize + off + (c.stepSplit j).1.val,
        by have h1 := (c.stepSplit j).1.isLt; omega⟩ := by
  simp only [stepRank, ite_eq_left hj]

@[simp] lemma stepRank_right (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') {j : Fin (c.arity * 2)}
    (hj : ¬ (c.stepSplit j).2.val = 0) :
    c.stepRank off poolSize' h j =
      ⟨(c.rank (c.stepSplit j).1).val,
        by have h1 := (c.rank (c.stepSplit j).1).isLt; omega⟩ := by
  simp only [stepRank, ite_eq_right hj]

/-- **Modular `step` of one component** (opt:216, det:389–400): each position
    becomes a left child (accepting reduced successors, fresh rank
    `poolSize + off + i`) and a right child (non-accepting, inherited rank).
    The target pool `poolSize'` must fit the fresh ranks (`h`). -/
def step (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    MComponent Q poolSize' where
  arity := c.arity * 2
  sets := c.stepSet nba x
  rank := c.stepRank off poolSize' h
  rank_injective := by
    intro j k hjk
    have hsplit : c.stepSplit j = c.stepSplit k := by
      by_cases hj : (c.stepSplit j).2.val = 0 <;>
        by_cases hk : (c.stepSplit k).2.val = 0
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_left _ _ _ _ hj, stepRank_left _ _ _ _ hk] at hv
        exact Prod.ext (Fin.ext (by simpa using hv)) (Fin.ext (by omega))
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_left _ _ _ _ hj, stepRank_right _ _ _ _ hk] at hv
        have h1 := (c.rank (c.stepSplit k).1).isLt
        omega
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_right _ _ _ _ hj, stepRank_left _ _ _ _ hk] at hv
        have h1 := (c.rank (c.stepSplit j).1).isLt
        omega
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_right _ _ _ _ hj, stepRank_right _ _ _ _ hk] at hv
        have hfst : (c.stepSplit j).1 = (c.stepSplit k).1 :=
          c.rank_injective (Fin.ext (by simpa using hv))
        have h2j := (c.stepSplit j).2.isLt
        have h2k := (c.stepSplit k).2.isLt
        exact Prod.ext hfst (Fin.ext (by omega))
    exact c.stepSplit_injective hsplit
  disjoint := by
    intro j k hjk
    by_cases hpos : (c.stepSplit j).1 = (c.stepSplit k).1
    · -- same source position: parities differ
      have hpar_ne : (c.stepSplit j).2 ≠ (c.stepSplit k).2 := by
        intro hh
        exact hjk (c.stepSplit_injective (Prod.ext hpos hh))
      by_cases hj : (c.stepSplit j).2.val = 0
      · have hk : ¬ (c.stepSplit k).2.val = 0 := by
          intro hk0
          exact hpar_ne (Fin.ext (by omega))
        simp only [stepSet_left _ _ _ hj, stepSet_right _ _ _ hk,
          leftChild, rightChild]
        refine Set.disjoint_left.mpr ?_
        intro q hqj hqk
        exact hqk.2 hqj.2
      · have hk : (c.stepSplit k).2.val = 0 := by
          have hj2 := (c.stepSplit j).2.isLt
          have hk2 := (c.stepSplit k).2.isLt
          omega
        simp only [stepSet_right _ _ _ hj, stepSet_left _ _ _ hk,
          leftChild, rightChild]
        refine Set.disjoint_left.mpr ?_
        intro q hqj hqk
        exact hqj.2 hqk.2
    · refine Disjoint.mono ?_ ?_ (c.reducedSucc_disjoint nba _ _ x hpos)
      · by_cases hj : (c.stepSplit j).2.val = 0
        · rw [stepSet_left _ _ _ hj]; exact Set.inter_subset_left
        · rw [stepSet_right _ _ _ hj]; exact Set.sdiff_subset
      · by_cases hk : (c.stepSplit k).2.val = 0
        · rw [stepSet_left _ _ _ hk]; exact Set.inter_subset_left
        · rw [stepSet_right _ _ _ hk]; exact Set.sdiff_subset

/-- **`step` covers the successor image**: the tracked set of the stepped
    component is exactly the image of the original tracked set under `x`.
    This is the step-coverage fact used by the run-tracking invariant. -/
lemma step_Qt (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (c.step nba x off poolSize' h).Qt = nba.setImage c.Qt x := by
  rw [MComponent.Qt]
  change (⋃ j : Fin (c.arity * 2), c.stepSet nba x j) = nba.setImage c.Qt x
  rw [← c.reducedSucc_union_eq_image nba x]
  apply Set.Subset.antisymm
  · intro q' hq'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq'
    by_cases hpar : (c.stepSplit j).2.val = 0
    · simp only [stepSet, ite_eq_left hpar] at hj
      exact Set.mem_iUnion.mpr ⟨(c.stepSplit j).1, Set.inter_subset_left hj⟩
    · simp only [stepSet, ite_eq_right hpar] at hj
      exact Set.mem_iUnion.mpr ⟨(c.stepSplit j).1, Set.sdiff_subset hj⟩
  · intro q' hq'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq'
    by_cases hacc : q' ∈ nba.accept
    · refine Set.mem_iUnion.mpr
        ⟨finProdFinEquiv (m := c.arity) (n := 2) (i, (0 : Fin 2)), ?_⟩
      have hsplit : c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (0 : Fin 2))) = (i, 0) := by
        simp only [stepSplit]
        exact Equiv.symm_apply_apply _ _
      have hpar : (c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (0 : Fin 2)))).2.val = 0 := by
        rw [hsplit]
        rfl
      rw [stepSet_left nba c x hpar, hsplit]
      exact ⟨hi, hacc⟩
    · refine Set.mem_iUnion.mpr
        ⟨finProdFinEquiv (m := c.arity) (n := 2) (i, (1 : Fin 2)), ?_⟩
      have hsplit : c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (1 : Fin 2))) = (i, 1) := by
        simp only [stepSplit]
        exact Equiv.symm_apply_apply _ _
      have hpar : ¬ (c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (1 : Fin 2)))).2.val = 0 := by
        rw [hsplit]
        change ¬ ((1 : Fin 2).val = 0)
        decide
      rw [stepSet_right nba c x hpar, hsplit]
      exact ⟨hi, hacc⟩

/-- View a non-empty `MComponent` as a basic `Component`, so the base
    rank-tree/profile machinery can be reused on the modular terminal tuple. -/
noncomputable def toComponent (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    Component Q poolSize where
  arity := c.arity
  arity_pos := hpos
  sets := c.sets
  rank := c.rank
  rank_injective := c.rank_injective
  disjoint := c.disjoint
  nonempty := hne

@[simp] lemma toComponent_arity (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).arity = c.arity := rfl

@[simp] lemma toComponent_sets (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).sets = c.sets := rfl

@[simp] lemma toComponent_rank (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).rank = c.rank := rfl

@[simp] lemma toComponent_Qt (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).Qt = c.Qt := rfl

/-- `toComponent` commutes with the rank-tree parent. -/
lemma toComponent_parent (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty)
    (i : Fin c.arity) :
    (c.toComponent hpos hne).parent i = c.parent i := rfl

end MComponent

end LeanNbadet.Determinize
