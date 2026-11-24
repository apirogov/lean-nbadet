/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Plugin

/-!
# Rank blocks

A tuple's ranks occupy a reserved half-open interval of the shared rank pool.
These predicates are the decomposed rank-disjointness interface: step ranks
either inherit an old block rank or use a fresh rank from the tuple's reserved
step block, and relocation only preserves old ranks or appends the tuple's
fresh `stepPool + i` rank.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*} {poolSize : ℕ}

/-- All ranks of a component lie in the half-open interval `[lo, hi)`. -/
def RankBlock (c : MComponent Q poolSize) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ (c.rank j).val ∧ (c.rank j).val < hi

/-- A standard step rank either inherits an old block rank or lies in the
    tuple's fresh step block `[poolSize + off, poolSize + off + arity)`. -/
lemma MComponent.step_rank_block (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (lo hi : ℕ)
    (hblock : RankBlock c lo hi) (j : Fin (c.step nba x off poolSize' h).arity) :
    (lo ≤ ((c.step nba x off poolSize' h).rank j).val ∧
        ((c.step nba x off poolSize' h).rank j).val < hi) ∨
      (poolSize + off ≤ ((c.step nba x off poolSize' h).rank j).val ∧
        ((c.step nba x off poolSize' h).rank j).val < poolSize + off + c.arity) := by
  change (lo ≤ (c.stepRank off poolSize' h j).val ∧
      (c.stepRank off poolSize' h j).val < hi) ∨
    (poolSize + off ≤ (c.stepRank off poolSize' h j).val ∧
      (c.stepRank off poolSize' h j).val < poolSize + off + c.arity)
  by_cases hj : (c.stepSplit j).2.val = 0
  · right
    rw [MComponent.stepRank_left _ _ _ _ hj]
    change poolSize + off ≤ poolSize + off + ((c.stepSplit j).1 : ℕ) ∧
      poolSize + off + ((c.stepSplit j).1 : ℕ) < poolSize + off + c.arity
    have := (c.stepSplit j).1.isLt
    omega
  · left
    rw [MComponent.stepRank_right _ _ _ _ hj]
    change lo ≤ ((c.rank (c.stepSplit j).1).val) ∧
      ((c.rank (c.stepSplit j).1).val) < hi
    exact hblock (c.stepSplit j).1

/-- Rank of a cast-successor position after standard relocation. -/
lemma standardRelocate_rank_castSucc (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (j : Fin c.arity) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).rank (Fin.castSucc j)
      = Fin.castLE hle (c.rank j) := by
  simp [standardRelocate]

/-- Rank of the fresh last position after standard relocation. -/
lemma standardRelocate_rank_last (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).rank (Fin.last c.arity)
      = ⟨freshRank, hfresh⟩ := by
  simp [standardRelocate]

/-- Removing wrong states preserves a rank block. -/
lemma MComponent.removeWrong_rank_block (c : MComponent Q poolSize)
    (hle : poolSize ≤ poolSize') (wrong : Set Q) (lo hi : ℕ)
    (hblock : RankBlock c lo hi) :
    RankBlock (MComponent.removeWrong hle c wrong) lo hi := by
  intro j
  change lo ≤ (c.rank j).val ∧ (c.rank j).val < hi
  exact hblock j

/-- Standard relocation either keeps an old block rank or uses the single
    fresh rank `freshRank`. -/
lemma standardRelocate_rank_mem (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (lo hi : ℕ) (hblock : RankBlock c lo hi)
    (j : Fin (c.arity + 1)) :
    (lo ≤ ((standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).rank j).val ∧
      ((standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).rank j).val < hi) ∨
      ((standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).rank j).val = freshRank := by
  cases j using Fin.lastCases with
  | last =>
    right
    rw [standardRelocate_rank_last]
  | cast j' =>
    left
    rw [standardRelocate_rank_castSucc]
    exact hblock j'

end LeanNbadet.Determinize
