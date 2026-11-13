/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoKNeverRed
public import LeanNbadet.Determinize.Modular.TailTransfer

/-!
# Language equivalence from a tracked accepting run

The global never-red engine discharges the soundness and zero-red analysis.  This
file isolates the remaining eventual activity and tracking premises.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

variable {Q Symbol : Type*}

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
  obtain ⟨NA, hNA⟩ := Filter.eventually_atTop.mp hA
  let M := max N (max NA 1)
  have hM : 1 ≤ M := by simp [M]
  have hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q) :=
    fun n hn => hN n (by omega)
  have hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [] :=
    fun n hn => hNA n (by omega)
  have hnred := mRun_hnred_of_pack nba σ σs w u i hstart hrun hprt k M hM hk hA_ev hinf
  have hev : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty :=
    (mRun_hev_of_active nba σ σs w i hA).mono fun _ h _ => h
  have hzero := mRun_hzero_red nba σ σs w u i hstart hrun hprt
  exact modular_language nba σ σs w hne htotal hSCC k hklt hdom hhits hnred hev hzero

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
    filter_upwards [mRun_k_never_red_global_pack_of_pool nba σ σs w u i hstart hrun hprt
      k M hM hk hp hinf] with n hn
    intro hmk
    rw [hmk]
    exact hn
  have hev := mRun_hev_at_hits_of_pool nba σ σs w k N hpool
  have hzero := mRun_hzero_red nba σ σs w u i hstart hrun hprt
  exact modular_language nba σ σs w hne htotal hSCC k hklt
    (Filter.eventually_atTop.mpr ⟨N, hdom⟩) hhits hnred hev hzero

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
