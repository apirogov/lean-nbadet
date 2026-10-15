/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.RankTree

/-!
# Modular profile monotonicity (M5 Layer 3)

The modular soundness analysis (`Accepts nba w → ∃ i N, TailSound …`) runs the
base `lem:nba_to_dpa` argument on the tracked run's rank-profile inside its
terminal tuple.  This module introduces the modular `profileAt` (the
rank-profile of the tracked run-state at time `n` in tuple `i`) and its basic
plumbing, mirroring the base `profileAtσ`.

Thesis references: `opt:216–273`, `det:1348–1372`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

namespace MacroState

/-- The **modular `profileAt`**: the rank-profile of the tracked run-state
    `u n` in tuple `i` of the modular run.  Mirrors the base `profileAtσ`. -/
noncomputable def profileAt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) : List ℕ :=
  RankTuple.rankProfileOf ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple (u n)
    ((mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n))

/-- **`h_at_i` for the modular sequence:** `profileAt n` is the rank-profile at
    the (unique) position of `u n` in tuple `i`. -/
lemma profileAt_eq_rankProfile (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
      ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos ∧
      profileAt nba σ σs dec w u i hstart hrun hprt n
        = RankTuple.rankProfile ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos := by
  let c := (mRun nba σs dec (mInit nba σ) w n).comps i
  have hmem : u n ∈ c.Qt := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  · unfold profileAt
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u n) _ pos hpos

end MacroState

end LeanNbadet.Determinize
