/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof
public import LeanNbadet.Determinize.Modular.RunStabilization
public import LeanNbadet.Determinize.Modular.UnmarkedBound
public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Modular.GoodPred

/-!
# The final completeness transfer (`CompletenessCondition → accepting run`)

Mirrors `E3.goodpieces` on the modular `mGoodSet`/`mGoodReach`/`mUnmarkedLengthBound`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **Good-pieces reachability** (modular): there is a length `S > 0` such that
every state of `mGoodSet` at time `t+S` is reachable by an accepting length-`S`
run segment from some state of `mGoodSet` at time `t`. -/
theorem mGoodpieces [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin σ.m)
    (hreg : mRunStabilization nba σ σs w k t0 i) {t : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((runMacroState nba σ σs w t).comps i).arity,
      (((runMacroState nba σ σs w t).comps i).rank p).val = k) :
    ∃ S, 0 < S ∧
      ∀ q ∈ mGoodSet nba σ σs (ambientDec Q) w (t + S) i k
          ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1),
        ∃ (p : Q), p ∈ mGoodSet nba σ σs (ambientDec Q) w t i k hk_t ∧
          ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
            (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
            ∃ r < S, qs (r + 1) ∈ nba.accept := by
  obtain ⟨S, hS⟩ := mUnmarkedLengthBound nba σ σs w ht0 ht i hreg hk_t
  have hSpos : 0 < S := by
    by_contra hcon
    push Not at hcon
    have hzero : S = 0 := by omega
    subst hzero
    refine hS (fun _ => ((mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : Fin _) : ℕ))
      le_rfl (fun l hl => goodLeftBoundary_lt nba σ σs (ambientDec Q) w t i k hk_t hl) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have : r = 0 := by omega
      subst this
      simpa only [Nat.add_zero] using (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t).isLt
    · intro r hr; omega
    · intro r hr; omega
  exact ⟨S, hSpos, fun q hq => mGoodReach nba σ σs w i hreg ht hk_t hS hq⟩


end LeanNbadet.Determinize
