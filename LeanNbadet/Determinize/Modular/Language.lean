/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.EngineFrom
public import LeanNbadet.Determinize.Modular.ProfileFrom
public import LeanNbadet.Determinize.Modular.ProfileMonoKNeverRed
public import LeanNbadet.Determinize.Modular.TailTransfer

/-!
# Language equivalence from a tracked accepting run

The arbitrary-start engine in `EngineFrom` discharges the soundness and zero-red
analysis; this file instantiates it at `mInit` and isolates the remaining
eventual activity and tracking premises.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- Min-even acceptance of the modular priority sequence started from an
    arbitrary macro-state. -/
def mDPAAcceptsFrom (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (s0 : MacroState Q σ) : Prop :=
  ∃ e : ℕ, Even e ∧
    (∃ᶠ n in atTop, mPrio nba (mRun nba σs dec s0 w n) (w n) dec = e) ∧
    ∀ p < e, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec s0 w n) (w n) dec = p

/-- A finite time shift does not change frequent occurrence. -/
lemma frequently_add_iff (p : ℕ → Prop) (N : ℕ) :
    (∃ᶠ n in Filter.atTop, p (n + N)) ↔ (∃ᶠ n in Filter.atTop, p n) := by
  rw [Filter.frequently_atTop, Filter.frequently_atTop]
  constructor
  · intro h M
    obtain ⟨n, hnM, hn⟩ := h M
    exact ⟨n + N, by omega, hn⟩
  · intro h M
    obtain ⟨m, hm, hmp⟩ := h (M + N)
    refine ⟨m - N, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact hmp

/-- **Finite-prefix invariance of DPA acceptance:** accepting the original word
    is equivalent to min-even acceptance of the priority sequence started at the
    macro-state reached after `N` steps on the dropped word. -/
theorem mDPA_accepts_iff_shift [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (N : ℕ) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔
      mDPAAcceptsFrom nba σ σs dec (ωSequence.drop N w)
        (mRun nba σs dec (mInit nba σ) w N) := by
  change (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop, (mDPA nba σ dec σs).prioSeq w n = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop, (mDPA nba σ dec σs).prioSeq w n = p) ↔
    (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = p)
  simp only [mDPA_prioSeq]
  let s0 := mRun nba σs dec (mInit nba σ) w N
  let x := ωSequence.drop N w
  have hprio : ∀ t, mPrio nba (mRun nba σs dec (mInit nba σ) w (N + t))
      (w (N + t)) dec = mPrio nba (mRun nba σs dec s0 x t) (x t) dec :=
    fun t => mPrio_shift nba σ σs dec (mInit nba σ) w N t
  constructor
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = e) N).mpr hfreq
      simpa only [Nat.add_comm, hprio] using h
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, hprio] using hf
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = e) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, hprio] using hfreq
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) N).mpr hf
      simpa only [Nat.add_comm, hprio] using h

/-- **Finite-prefix invariance from an arbitrary macro-state.** -/
theorem mDPAAcceptsFrom_shift [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (s0 : MacroState Q σ) (N : ℕ) :
    mDPAAcceptsFrom nba σ σs dec w s0 ↔
      mDPAAcceptsFrom nba σ σs dec (ωSequence.drop N w)
        (mRun nba σs dec s0 w N) := by
  unfold mDPAAcceptsFrom
  constructor
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = e) N).mpr hfreq
      simpa only [Nat.add_comm, mPrio_shift] using h
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = p) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, mPrio_shift] using hf
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = e) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, mPrio_shift] using hfreq
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = p) N).mpr hf
      simpa only [Nat.add_comm, mPrio_shift] using h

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

/-- Event activity at hits transfers from the original run to the shifted run. -/
lemma mEvents_hits_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ)
    (h : ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k →
      (mEvents nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec).Nonempty := by
  let p : ℕ → Prop := fun n =>
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
    (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty
  have hshift : ∀ᶠ n in Filter.atTop, p (n + N) :=
    (eventually_add_iff p N).mpr h
  filter_upwards [hshift] with n hn
  simpa only [p, Nat.add_comm, mK_shift, mEvents_shift] using hn

/-- Non-redness at hits transfers from the shifted run back to the original. -/
lemma mRed_hits_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ)
    (h : ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k →
      k ∉ mRed nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
  let p : ℕ → Prop := fun n =>
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
    k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
  have hshift : ∀ᶠ n in Filter.atTop, p (n + N) := by
    filter_upwards [h] with n hn
    simpa only [p, Nat.add_comm, mK_shift, mRed_shift] using hn
  have hpre : ∀ᶠ n in Filter.atTop, p (n + N) := hshift
  simpa only [p] using (eventually_add_iff p N).mp hpre

/-- **Language equivalence from tracking and the pool bound.**  This is the
    activity-free form of `modular_language_of_tracked_run`: the pool bound
    supplies prune domination, density, hit-local event nonemptiness, and the
    uniform rank bound. -/
theorem modular_language_of_tracked_run_of_pool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m) (k N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hdom : ∀ n ≥ N, k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hpool : ∀ n ≥ N, k ≤ (mState nba σ σs w n).poolSize) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  let M := max N 1
  have hM : 1 ≤ M := by simp [M]
  have ht := mRun_tracks nba σ σs (ambientDec Q) hstart hrun
  have hQs : u 0 ∈ (mInit nba σ).Qs := by simpa using ht.1 0
  have hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j →
      u 0 ∈ ((mInit nba σ).comps j).Qt := by
    intro j hj
    simpa using ht.2 0 j hj
  have hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q) :=
    fun n hn => hdom n (by omega)
  have hp : ∀ n, M ≤ n → k ≤ (mState nba σ σs w n).poolSize :=
    fun n hn => hpool n (by omega)
  have hklt : k < rankBound Q σ := by
    have hkM := hp M le_rfl
    have hle := mRun_poolSize_le nba σ σs (ambientDec Q) w (n := M) hM
    change k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w M).poolSize at hkM
    rw [rankBound]
    omega
  have hnred : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
        ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
    filter_upwards [EngineFrom.mRun_k_never_red_global_pack_of_pool nba σ σs w u i
      (mInit nba σ) hQs hinit hrun hprt k M hM hk hp hinf] with n hn
    intro hmk
    rw [hmk]
    exact hn
  have hev := mRun_hev_at_hits_of_pool nba σ σs w k N hpool
  have hzero := EngineFrom.mRun_hzero_red nba σ σs w u i (mInit nba σ) hQs hinit
    hrun hprt
  exact modular_language nba σ σs w hne htotal hSCC k hklt
    (Filter.eventually_atTop.mpr ⟨N, hdom⟩) hhits hnred hev hzero

/-- **Modular language equivalence from a tracked accepting run.**  The global
    engine proves `hnred` and `hzero_red`; activity of the run tuple supplies
    `hev`.  The only remaining analytic inputs are the run's permanent tuple
    tracking and its eventual prune activity. -/
theorem modular_language_of_tracked_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hA : ∀ᶠ n in atTop,
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ []) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  obtain ⟨k, hklt, hdom, hhits⟩ := exists_mK_event nba σ σs (ambientDec Q) w
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
  have hev : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty :=
    (mRun_hev_of_active nba σ σs w i hA).mono fun _ h _ => h
  obtain ⟨Np, hp⟩ := mRun_poolSize_ge_of_hev_hits nba σ σs w i hdom hhits hev
  exact modular_language_of_tracked_run_of_pool nba σ σs w hne htotal hSCC u i k
    (max N Np) hstart hrun hprt hinf (fun n hn => hN n (by omega)) hhits
    (fun n hn => hp n (by omega))

/-- **Language equivalence from tracking and event activity at hits.**  The
    hit-local event set yields the pool bound, so no permanent prune activity is
    needed. -/
theorem modular_language_of_tracked_run_of_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m) (k N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hdom : ∀ n ≥ N, k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hev : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  obtain ⟨Np, hp⟩ := mRun_poolSize_ge_of_hev_hits nba σ σs w i
    (Filter.eventually_atTop.mpr ⟨N, hdom⟩) hhits hev
  refine modular_language_of_tracked_run_of_pool nba σ σs w hne htotal hSCC u i k
    (max N Np) hstart hrun hprt hinf (fun n hn => hdom n (by omega)) hhits
    (fun n hn => hp n (by omega))

end LeanNbadet.Determinize
