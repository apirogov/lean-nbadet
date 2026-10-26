/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.AcceptingRun

/-!
# Completeness analysis with the settled-tuple `r = 0` obligation

`tailComplete_of_accepts_of_settled` assumes `hzero_red` for every tuple in
which rank `0` is green infinitely often.  That universal form is not provable
(a tuple can be empty at some steps).  This module restates the analysis so the
`r = 0` branch only needs the *terminal facts*: for each tuple with rank `0`
green i.o., the tuple is eventually settled (`Wᵢ` avoided, `S_new = ∅`) and
eventually non-empty.  Rank-`0` non-redness then follows from
`eventually_zero_not_red_of_eventually_settled`, so no `hsettled`/`hΔ` or
accepting-run extraction is needed.

All statements are for `ambientDec`, matching the `mState`-based regime lemmas.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **Completeness analysis (settled-tuple form).**  If, for every tuple in which
    rank `0` is green infinitely often, the tuple is eventually settled and
    eventually non-empty, then DPA acceptance yields `TailComplete`. -/
theorem tailComplete_of_accepts_of_settled_regime [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w)
    (hsettled : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).green) →
      ∀ᶠ n in atTop,
        (∀ e ∈ ((mStep nba (mState nba σ σs w n) (w n)).comps i).toPreSlice,
          e.s ⊆ (Relocate.Wi σ (mStep nba (mState nba σ σs w n) (w n)).comps i)ᶜ)
        ∧ Relocate.Snew σ (mStep nba (mState nba σ σs w n) (w n)).comps
            (nba.setImage (mState nba σ σs w n).buffer (w n)) i = ∅)
    (hnonempty : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).green) →
      ∀ᶠ n in atTop, 0 < ((mState nba σ σs w n).comps i).arity) :
    ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ (ambientDec Q) σs w i j r :=
  tailComplete_of_accepts_of_settled nba σ σs (ambientDec Q) w hne htotal hacc
    (fun i hgi =>
      eventually_zero_not_red_of_eventually_settled nba σ σs w i htotal
        (hnonempty i hgi)
        ((hsettled i hgi).mono fun _n h => h.1)
        ((hsettled i hgi).mono fun _n h => h.2))

end LeanNbadet.Determinize
