/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa

/-!
# Modular run-transfer contracts

The soundness and completeness transfer conditions `SoundnessCondition` and
`CompletenessCondition`, together with the uniform rank bound used to state
them.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

open MacroState

/-- A uniform bound on the modular dominating rank along a run: it exceeds the
    sentinel `s.stepPool + σ.m + 1` and every genuine event (cf. `dominantRank_run_le`). -/
noncomputable def rankBound (Q : Type*) [Fintype Q] (σ : ModularSetup Q) : ℕ :=
  2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1

/-- **Soundness condition**: the accepting run stays in
    tuple `i` from `N` on, and there is an extracted rank `k` (below the
    uniform bound) with: the global dominating rank is eventually `≥ k`, equals
    `k` infinitely often, and whenever it equals `k` the rank `k` is green. -/
def SoundnessCondition (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ) : Prop :=
  (∃ u : ℕ → Q,
    (u 0 ∈ nba.start) ∧
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
    (∃ᶠ n in atTop, u n ∈ nba.accept) ∧
    (∀ n ≥ N, u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt))
  ∧ ∃ k : ℕ,
      k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop,
        dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
          k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)


/-- **Completeness condition**: the rank `r` (below the
    sentinel) is carried by tuple `i` from time `j` on (green infinitely often,
    red only finitely often), every tail level tracks a state, and `2r+2` is
    the min-i.o. priority.  This mirrors the thesis's "the most important rank is
    green infinitely often and red only finitely often, hence from some point
    it is always assigned to a set inside the same tuple", without demanding
    greenness at every single step (which `rankShift` would not preserve). -/
def CompletenessCondition (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (j r : ℕ) : Prop :=
  r < rankBound Q σ ∧
  (∀ n ≥ j, ((mRun nba σs dec (mInit nba σ) w n).Qs).Nonempty) ∧
  (∀ᶠ n in atTop,
    r ∉ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) ∧
  (∃ᶠ n in atTop,
    r ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) ∧
  (∃ᶠ n in atTop, mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2) ∧
  (∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p)

end LeanNbadet.Determinize
