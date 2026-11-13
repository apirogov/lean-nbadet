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

end LeanNbadet.Determinize
