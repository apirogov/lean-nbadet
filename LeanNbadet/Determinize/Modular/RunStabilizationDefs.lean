/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Modular.Dpa

/-!
# Shared modular run-stabilization conditions

The per-step and tail run-stabilization facts consumed by the good-set and
transfer analysis.  Kept below `GoodPred` so the context is not tied to one
proof layer.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

variable {Q Symbol : Type*}

/-- The per-step good run-stabilization condition at time `n` (see `mRunStabilization`). -/
def mRunStabilizationStep [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k : ℕ) (n : ℕ) (i : Fin σ.m) : Prop :=
  k ≤ dominantRank nba (runMacroState nba σ σs w n) (w n) (ambientDec Q)
  ∧ k ≤ (runMacroState nba σ σs w n).poolSize
  ∧ (∀ v < k, v ∉ mEvents nba (runMacroState nba σ σs w n) (w n) (ambientDec Q))
  ∧ k ∉ (pruneTuple nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) i).red
  ∧ rankShift (allRanks nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) σs) k = k
  ∧ (∃ p : Fin ((runMacroState nba σ σs w n).comps i).arity,
      (((runMacroState nba σ σs w n).comps i).rank p).val = k)
  ∧ k < (mStep nba (runMacroState nba σ σs w n) (w n)).poolSize + i

/-- **Modular run stabilization** on a tail: all per-step facts needed to iterate
`mGoodPred` from time `t0` in tuple `i`, plus `k` green infinitely often. -/
def mRunStabilization [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k t0 : ℕ) (i : Fin σ.m) : Prop :=
  (∀ n ≥ t0, mRunStabilizationStep nba σ σs w k n i)
  ∧ (∃ᶠ n in atTop,
      k ∈ (pruneTuple nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) i).green)

end LeanNbadet.Determinize
