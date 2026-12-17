/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa

/-!
# Modular run pool and rank bounds

Basic cardinality and rank bounds along the modular run: initial total arity,
the eventual rank pool bound, and the uniform bound on the dominating rank.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

/-- The initial macro-state's total arity is at most `m * max 1 |Q|`. -/
lemma mInit_totalArity_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) :
    (mInit nba σ).totalArity ≤ σ.m * max 1 (Fintype.card Q) := by
  refine offsetNat_le_mul _ (fun i => ?_) σ.m le_rfl
  exact (le_of_eq (by simp [MacroState.mInit])).trans (le_max_left 1 _)

/-- **Arbitrary-start pool cardinality bound:** from step `1` on, the rank pool
    of the modular run is at most `|Q|`. -/
lemma mRun_poolSize_le_card_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) :
    (mRun nba σs dec s0 w n).poolSize ≤ Fintype.card Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact mTransition_poolSize_le_card nba _ (w k) dec σs

/-- Along the modular run (from step 1 on), the rank pool is at most `|Q|`. -/
lemma mRun_poolSize_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {n : ℕ} (hn : 1 ≤ n) :
    (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ Fintype.card Q :=
  mRun_poolSize_le_card_from nba σ σs dec (mInit nba σ) w (n := n) (by omega)

/-- **A uniform bound on the dominating rank along the run** (the finite
    priority range used by the soundness transfer). -/
theorem dominantRank_run_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (n : ℕ) :
    dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      ≤ 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
  rcases n with _ | k
  · have hpool : (mInit nba σ).poolSize = σ.m := rfl
    have htot : (mInit nba σ).totalArity ≤ σ.m * max 1 (Fintype.card Q) :=
      mInit_totalArity_le nba σ
    have hN : max 1 (Fintype.card Q) ≤ Fintype.card Q + 1 := by omega
    have hstep : (mInit nba σ).stepPool + σ.m
        ≤ 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
      rw [MacroState.stepPool, hpool]
      have htot' : (mInit nba σ).totalArity ≤ σ.m * (Fintype.card Q + 1) :=
        htot.trans (Nat.mul_le_mul_left _ hN)
      nlinarith
    exact (dominantRank_le nba (mInit nba σ) (w 0) dec).trans (by omega)
  · have hpool : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).poolSize
        ≤ Fintype.card Q := mTransition_poolSize_le_card nba _ (w k) dec σs
    have htot : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).totalArity
        ≤ σ.m * Fintype.card Q := mTransition_totalArity_le nba _ (w k) dec σs
    have hstep : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).stepPool
          + σ.m ≤ 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
      rw [MacroState.stepPool]
      have htot' : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).totalArity
          ≤ σ.m * (Fintype.card Q + 1) := htot.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      nlinarith
    rw [MacroState.mRun_succ]
    exact (dominantRank_le nba _ (w (k + 1)) dec).trans (by omega)

end MacroState

end LeanNbadet.Determinize
