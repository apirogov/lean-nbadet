/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.EngineFrom
public import LeanNbadet.Determinize.Modular.Language

/-!
# Event analysis from hit-local activity

This file shifts the global event analysis to the accepting run's terminal
tuple, applies the arbitrary-start never-red engine, and transfers the result
back to the original modular run.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- Eventual domination shifts between the original and tail runs. -/
lemma mK_eventually_shift [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ) :
    (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ↔
      (∀ᶠ n in atTop, k ≤ mK nba
        (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec) := by
  let p : ℕ → Prop := fun n =>
    k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
  constructor
  · intro h
    have hpre : ∀ᶠ n in atTop, p (n + N) := (eventually_add_iff p N).mpr h
    simpa only [p, Nat.add_comm, mK_shift] using hpre
  · intro h
    have hpre : ∀ᶠ n in atTop, p (n + N) := by
      filter_upwards [h] with n hn
      simpa only [p, Nat.add_comm, mK_shift] using hn
    exact (eventually_add_iff p N).mp hpre

/-- Frequent hits shift between the original and tail runs. -/
lemma mK_frequently_shift [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ) :
    (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ↔
      (∃ᶠ n in atTop, mK nba
        (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k) := by
  let p : ℕ → Prop := fun n =>
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
  constructor
  · intro h
    have hpre : ∃ᶠ n in atTop, p (n + N) := (frequently_add_iff p N).mpr h
    simpa only [p, Nat.add_comm, mK_shift] using hpre
  · intro h
    have hpre : ∃ᶠ n in atTop, p (n + N) := by
      apply h.mono
      intro n hn
      simpa only [p, Nat.add_comm, mK_shift] using hn
    exact (frequently_add_iff p N).mp hpre

set_option maxHeartbeats 5000000 in
-- Large shifted-run/profile terms; elaboration needs more heartbeats.
/-- Shifted `hnred` from hit-local event activity. -/
lemma mRun_hnred_shift_of_event_hits [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w' : ωSequence Symbol)
    (u' : ℕ → Q) (i : Fin σ.m) (s0 : MacroState Q σ) (k : ℕ)
    (hQs : u' 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u' 0 ∈ σ.prt j → u' 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)))
    (hprt : ∀ n, u' n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q) = k)
    (hev : ∀ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q) = k →
      (mEvents nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
        (ambientDec Q)).Nonempty) :
    ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) := by
  obtain ⟨Np, hpool⟩ := mRun_poolSize_ge_of_hev_hits_from nba σ σs (ambientDec Q) w'
    s0 i k hdom hhits hev
  obtain ⟨Nh, hNh⟩ := Filter.eventually_atTop.mp hdom
  let M := max (max Nh Np) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n)
      (ambientDec Q) := fun n hn =>
    hNh n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hp : ∀ n, M ≤ n → k ≤ (mRun nba σs (ambientDec Q) s0 w' n).poolSize :=
    fun n hn => hpool n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  exact EngineFrom.mRun_hnred_of_pack nba σ σs w' u' i s0 hQs hinit hrun hprt k M
    hM hk hp hinf

set_option maxHeartbeats 20000000 in
-- Large shifted-run/profile terms; elaboration needs more heartbeats.
/-- **Soundness from hit-local event activity.**  If the event set is nonempty at
    the `mK = k` hits, the arbitrary-start engine proves the event conjunct and
    the modular DPA accepts. -/
theorem accepts_mDPA_of_event_hits [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSCC : SCCPreserving nba σ) (haccept : ωAcceptor.Accepts nba w)
    (k : ℕ) (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q) = k)
    (hev : ∀ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q) = k →
      (mEvents nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
        (ambientDec Q)).Nonempty) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w := by
  obtain ⟨N, i, hN⟩ := mRun_final_prt (u := Soundness.acceptingRun nba w haccept)
    (w := w) nba σ hSCC (fun n => Soundness.acceptingRun_trans nba w haccept n)
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w N
  let w' := ωSequence.drop N w
  let u' : ℕ → Q := fun n => Soundness.acceptingRun nba w haccept (N + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w
    (Soundness.acceptingRun nba w haccept) i N
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n) hN
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (Soundness.acceptingRun nba w haccept (N + n))
      ((ωSequence.drop N w) n) (Soundness.acceptingRun nba w haccept (N + (n + 1)))
    rw [show (ωSequence.drop N w) n = w (n + N) from rfl,
      show w (n + N) = w (N + n) from congrArg w (Nat.add_comm n N)]
    exact Soundness.acceptingRun_trans nba w haccept (N + n)
  have hinf' : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept := by
    have h := (run_accept_shift_iff nba (Soundness.acceptingRun nba w haccept) N).mp
      (acceptingRun_inf_accept_succ nba w haccept)
    simpa only [u', Nat.add_assoc] using h
  have hdom' := (mK_eventually_shift nba σ σs (ambientDec Q) w N k).mp hdom
  have hhits' := (mK_frequently_shift nba σ σs (ambientDec Q) w N k).mp hhits
  have hev' := mEvents_hits_shift nba σ σs (ambientDec Q) w N k hev
  have hnr' := mRun_hnred_shift_of_event_hits nba σ σs w' u' i s0 k hQs hinit hrun'
    hprt' hinf' hdom' hhits' hev'
  have hgen' : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      k ∈ mGreen nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    (hnr'.and hev').mono fun n hn hmk =>
      mem_mGreen_of_mK_eq nba σ _ (w' n) (ambientDec Q) hmk
        (by simpa [hmk] using hn.1 hmk) (hn.2 hmk)
  have hnrK : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      k ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    hnr'.mono fun n hn hmk => by simpa [hmk] using hn hmk
  have hnr := mRed_hits_shift nba σ σs (ambientDec Q) w N k (by
    simpa only [s0, w'] using hnrK)
  have hnrM : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) :=
    hnr.mono fun n hn hmk => by simpa [hmk] using hn
  have hevent := hEvent_of_eventually_not_mRed nba σ σs (ambientDec Q) w k hklt hdom
    hhits hnrM hev
  obtain ⟨i₂, N₂, hT⟩ := tailSound_of_event nba σ σs (ambientDec Q) w hSCC haccept hevent
  exact accepts_of_tailSound nba σ σs (ambientDec Q) w hT

set_option maxHeartbeats 20000000 in
-- Large shifted-run/profile terms; elaboration needs more heartbeats.
/-- **Soundness from the eventual pool bound.**  The pool bound supplies
    hit-local event activity, so no separate event premise is needed. -/
theorem accepts_mDPA_of_pool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSCC : SCCPreserving nba σ) (haccept : ωAcceptor.Accepts nba w)
    (k : ℕ) (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q) = k)
    (hpool : ∃ N, ∀ n ≥ N,
      k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w n).poolSize) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w := by
  obtain ⟨N, i, hN⟩ := mRun_final_prt (u := Soundness.acceptingRun nba w haccept)
    (w := w) nba σ hSCC (fun n => Soundness.acceptingRun_trans nba w haccept n)
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w N
  let w' := ωSequence.drop N w
  let u' : ℕ → Q := fun n => Soundness.acceptingRun nba w haccept (N + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w
    (Soundness.acceptingRun nba w haccept) i N
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n) hN
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (Soundness.acceptingRun nba w haccept (N + n))
      ((ωSequence.drop N w) n) (Soundness.acceptingRun nba w haccept (N + (n + 1)))
    rw [show (ωSequence.drop N w) n = w (n + N) from rfl,
      show w (n + N) = w (N + n) from congrArg w (Nat.add_comm n N)]
    exact Soundness.acceptingRun_trans nba w haccept (N + n)
  have hinf' : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept := by
    have h := (run_accept_shift_iff nba (Soundness.acceptingRun nba w haccept) N).mp
      (acceptingRun_inf_accept_succ nba w haccept)
    simpa only [u', Nat.add_assoc] using h
  have hdom' := (mK_eventually_shift nba σ σs (ambientDec Q) w N k).mp hdom
  have hhits' := (mK_frequently_shift nba σ σs (ambientDec Q) w N k).mp hhits
  obtain ⟨N₀, hN₀⟩ := hpool
  have hpoolOrig : ∀ᶠ n in atTop,
      k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w n).poolSize :=
    Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩
  have hpool' : ∀ᶠ t in atTop,
      k ≤ (mRun nba σs (ambientDec Q) s0 w' t).poolSize := by
    have hshift : ∀ᶠ t in atTop,
        k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t)).poolSize :=
      Filter.eventually_atTop.mpr ⟨N₀, fun t ht =>
        hN₀ (N + t) (le_trans ht (Nat.le_add_left t N))⟩
    filter_upwards [hshift] with t ht
    rw [mRun_shift] at ht
    simpa only [s0, w'] using ht
  have hev' := mRun_hev_at_hits_of_pool_from nba σ σs w' s0 k N₀ (by
    intro t ht
    have h := hN₀ (N + t) (le_trans ht (Nat.le_add_left t N))
    rw [mRun_shift] at h
    simpa only [s0, w'] using h)
  have hnr' := mRun_hnred_shift_of_event_hits nba σ σs w' u' i s0 k hQs hinit hrun'
    hprt' hinf' hdom' hhits' hev'
  have hgen' : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      k ∈ mGreen nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    (hnr'.and hev').mono fun n hn hmk =>
      mem_mGreen_of_mK_eq nba σ _ (w' n) (ambientDec Q) hmk
        (by simpa [hmk] using hn.1 hmk) (hn.2 hmk)
  have hnrK : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      k ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    hnr'.mono fun n hn hmk => by simpa [hmk] using hn hmk
  have hnr := mRed_hits_shift nba σ σs (ambientDec Q) w N k (by
    simpa only [s0, w'] using hnrK)
  have hnrM : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) :=
    hnr.mono fun n hn hmk => by simpa [hmk] using hn
  have hevOrig := mRun_hev_at_hits_of_pool nba σ σs w k N₀ hN₀
  have hevent := hEvent_of_eventually_not_mRed nba σ σs (ambientDec Q) w k hklt hdom
    hhits hnrM hevOrig
  obtain ⟨i₂, N₂, hT⟩ := tailSound_of_event nba σ σs (ambientDec Q) w hSCC haccept hevent
  exact accepts_of_tailSound nba σ σs (ambientDec Q) w hT

end LeanNbadet.Determinize
