/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof
public import LeanNbadet.Determinize.Modular.RunAnalysisConstruction
public import LeanNbadet.Determinize.Modular.ProfileConstruction
public import LeanNbadet.Determinize.Modular.ProfileMonoKNeverRed
public import LeanNbadet.Determinize.Modular.TailTransfer

/-!
# Language equivalence from a tracked accepting run

The arbitrary-start analysis construction in `RunAnalysisConstruction` discharges the soundness
and zero-red
analysis; this file instantiates it at `mInit` and isolates the remaining
eventual activity and tracking premises.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- **Finite-prefix invariance of existential acceptance for a run.** -/
lemma run_accept_shift_iff (nba : NA.Buchi Q Symbol) (u : ℕ → Q) (N : ℕ) :
    (∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) ↔
      (∃ᶠ n in Filter.atTop, u (N + n + 1) ∈ nba.accept) := by
  rw [← frequently_add_iff (fun n => u (n + 1) ∈ nba.accept) N]
  simp only [Nat.add_assoc, Nat.add_comm]


/-- **Tail tracking data:** eventual responsibility tracking supplies the
    permanent tracking of the shifted run together with the initial tracking
    facts required by `mRun_tracks_from`. -/
lemma eventual_prt_shift_data [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (u : ℕ → Q) (i : Fin σ.m) (N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hN : ∀ n ≥ N, u n ∈ σ.prt i) :
    (∀ n, u (N + n) ∈ σ.prt i) ∧
      u N ∈ (mRun nba σs dec (mInit nba σ) w N).Qs ∧
      (∀ j : Fin σ.m, u N ∈ σ.prt j →
        u N ∈ ((mRun nba σs dec (mInit nba σ) w N).comps j).Qt) := by
  refine ⟨fun n => hN (N + n) (by omega), ?_, ?_⟩
  · exact (mRun_tracks nba σ σs dec hstart hrun).1 N
  · intro j hj
    exact (mRun_tracks nba σ σs dec hstart hrun).2 N j hj

/-- A finite time shift does not change eventual occurrence. -/
lemma eventually_add_iff (p : ℕ → Prop) (N : ℕ) :
    (∀ᶠ n in Filter.atTop, p (n + N)) ↔ (∀ᶠ n in Filter.atTop, p n) := by
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a + N, fun b hb => ?_⟩
    have hbN : b - N ≥ a := by omega
    have h := ha (b - N) hbN
    rwa [Nat.sub_add_cancel (by omega)] at h
  · rintro ⟨a, ha⟩
    exact ⟨a, fun b hb => ha (b + N) (by omega)⟩

/-- Non-redness at hits transfers from the shifted run back to the original. -/
lemma mRed_hits_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ)
    (h : ∀ᶠ n in Filter.atTop,
      dominantRank nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k →
      k ∉ mRed nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec) :
    ∀ᶠ n in Filter.atTop,
      dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
  let p : ℕ → Prop := fun n =>
    dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
    k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
  have hshift : ∀ᶠ n in Filter.atTop, p (n + N) := by
    filter_upwards [h] with n hn
    simpa only [p, Nat.add_comm, dominantRank_shift, mRed_shift] using hn
  have hpre : ∀ᶠ n in Filter.atTop, p (n + N) := hshift
  simpa only [p] using (eventually_add_iff p N).mp hpre

end LeanNbadet.Determinize
