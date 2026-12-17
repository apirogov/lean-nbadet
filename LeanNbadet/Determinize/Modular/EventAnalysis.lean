/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RunAnalysisConstruction
public import LeanNbadet.Determinize.Modular.Language

/-!
# Event analysis from hit-local activity

This file shifts the global event analysis to the accepting run's terminal
tuple, applies the arbitrary-start never-red analysis construction, and
transfers the result back to the original modular run.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- Eventual domination shifts between the original and tail runs. -/
lemma dominantRank_eventually_shift [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ) :
    (∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ↔
      (∀ᶠ n in atTop, k ≤ dominantRank nba
        (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec) := by
  let p : ℕ → Prop := fun n =>
    k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
  constructor
  · intro h
    have hpre : ∀ᶠ n in atTop, p (n + N) := (eventually_add_iff p N).mpr h
    simpa only [p, Nat.add_comm, dominantRank_shift] using hpre
  · intro h
    have hpre : ∀ᶠ n in atTop, p (n + N) := by
      filter_upwards [h] with n hn
      simpa only [p, Nat.add_comm, dominantRank_shift] using hn
    exact (eventually_add_iff p N).mp hpre

/-- Frequent hits shift between the original and tail runs. -/
lemma dominantRank_frequently_shift [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ) :
    (∃ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ↔
      (∃ᶠ n in atTop, dominantRank nba
        (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k) := by
  let p : ℕ → Prop := fun n =>
    dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
  constructor
  · intro h
    have hpre : ∃ᶠ n in atTop, p (n + N) := (frequently_add_iff p N).mpr h
    simpa only [p, Nat.add_comm, dominantRank_shift] using hpre
  · intro h
    have hpre : ∃ᶠ n in atTop, p (n + N) := by
      apply h.mono
      intro n hn
      simpa only [p, Nat.add_comm, dominantRank_shift] using hn
    exact (frequently_add_iff p N).mp hpre

/-- Shifted `hnred` from hit-local event activity. -/
lemma mRun_hnred_shift_of_event_hits [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w' : ωSequence Symbol)
    (u' : ℕ → Q) (i : Fin σ.m) (s0 : MacroState Q σ) (k : ℕ)
    (hQs : u' 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u' 0 ∈ σ.prt j → u' 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)))
    (hprt : ∀ n, u' n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept)
    (hdom : ∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, dominantRank nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q) = k)
    (hev : ∀ᶠ n in atTop, dominantRank nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q) = k →
      (mEvents nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
        (ambientDec Q)).Nonempty) :
    ∀ᶠ n in atTop,
      dominantRank nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      dominantRank nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) := by
  obtain ⟨Np, hpool⟩ := mRun_poolSize_ge_of_hev_hits_from nba σ σs (ambientDec Q) w'
    s0 i k hdom hhits hev
  obtain ⟨Nh, hNh⟩ := Filter.eventually_atTop.mp hdom
  let M := max (max Nh Np) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hk : ∀ n, M ≤ n → k ≤ dominantRank nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q) := fun n hn =>
    hNh n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hp : ∀ n, M ≤ n → k ≤ (mRun nba σs (ambientDec Q) s0 w' n).poolSize :=
    fun n hn => hpool n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  exact RunAnalysisConstruction.mRun_hnred_of_pack nba σ σs w' u' i s0 hQs hinit hrun hprt k M
    hM hk hp hinf

end LeanNbadet.Determinize
