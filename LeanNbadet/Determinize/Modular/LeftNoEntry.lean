/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RightNoEntry

/-! # Left-side no-entry on the fixed tuple -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- `mGoodLeft = none` iff there is no bad-left candidate. -/
lemma mGoodLeft_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    mGoodLeft nba σ σs dec w t i k hk = none
      ↔ mGoodLeftCand nba σ σs dec w t i k hk = ∅ := by
  unfold mGoodLeft
  by_cases h : (mGoodLeftCand nba σ σs dec w t i k hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

/-- A bad-left candidate yields a `some` good-left neighbour at least as large. -/
lemma mGoodLeft_some_of_mem_cand [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k)
    {j : ℕ} (hj : j ∈ mGoodLeftCand nba σ σs dec w t i k hk) :
    ∃ l', mGoodLeft nba σ σs dec w t i k hk = some l' ∧ j ≤ l' := by
  have hne : (mGoodLeftCand nba σ σs dec w t i k hk).Nonempty := ⟨j, hj⟩
  set l' := (mGoodLeftCand nba σ σs dec w t i k hk).max' hne with hl'
  have hl : mGoodLeft nba σ σs dec w t i k hk = some l' := by
    unfold mGoodLeft
    rw [dite_eq_left hne]
  exact ⟨l', hl, mGoodLeft_mem_bounds nba σ σs dec w t i k hk hl hj⟩

end LeanNbadet.Determinize
