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

end LeanNbadet.Determinize
