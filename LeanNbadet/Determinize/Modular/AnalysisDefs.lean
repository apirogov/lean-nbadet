/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily

/-!
# Generic analysis contracts

The family-level `SoundnessConditionFam`/`CompletenessConditionFam` interfaces consumed by the
generic soundness/completeness assembly. Kept below the composition proof so
analysis layers share one contract.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- Family-level soundness condition for tuple `i` from time `N`: an accepting
    run is tracked from `N`, and eventually the minimal event rank is green. -/
def SoundnessConditionFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ) : Prop :=
  (∃ u : ℕ → Q,
    (u 0 ∈ nba.start) ∧
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
    (∃ᶠ n in Filter.atTop, u n ∈ nba.accept) ∧
    (∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt))
  ∧ ∃ k : ℕ,
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k) ∧
      (∀ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k →
          k ∈ (RawState.runFam p nba dec σs
            (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec)

/-- Family-level completeness condition for tuple `i`: the globally tracked set is
    nonempty from `j`, rank `r` is eventually green and not red there, and the
    faithful priority `2*(r+1)` is minimal infinitely often. -/
def CompletenessConditionFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (j r : ℕ) : Prop :=
  (∀ n ≥ j, (RawState.runFam p nba dec σs
    (RawState.initFam p.store nba σ) w n).Tracked.Nonempty) ∧
  (∀ᶠ n in Filter.atTop,
    r ∉ (((p.component.ruleOf i).signals nba
      ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).pruneCompFam p nba (w n) dec i)).2)) ∧
  (∃ᶠ n in Filter.atTop,
    r ∈ (((p.component.ruleOf i).signals nba
      ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).pruneCompFam p nba (w n) dec i)).1)) ∧
  (∃ᶠ n in Filter.atTop,
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).prioFamFaithful p nba (w n) dec = 2 * (r + 1)) ∧
  (∀ q < 2 * (r + 1), ¬ ∃ᶠ n in Filter.atTop,
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).prioFamFaithful p nba (w n) dec = q)

end LeanNbadet.Determinize
