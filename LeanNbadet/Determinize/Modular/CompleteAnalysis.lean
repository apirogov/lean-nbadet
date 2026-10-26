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

/-- `SCCPreserving` covers all states: `⋃ prt = Q` (each state's SCC lies in
    some responsibility set). -/
lemma sccPreserving_univ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hSCC : SCCPreserving nba σ) : ∀ q : Q, q ∈ Relocate.U σ := by
  intro q
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact Set.mem_iUnion.mpr ⟨i, hi q rfl⟩

/-- Under `SCCPreserving` the buffer is empty (it must avoid `⋃ prt = Q`). -/
lemma buffer_eq_empty_of_scc (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hSCC : SCCPreserving nba σ) (s : MacroState Q σ) : s.buffer = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  exact (s.buffer_subset hq) (by simpa [Relocate.U] using sccPreserving_univ nba σ hSCC q)

/-- If `Qs` is non-empty (and the buffer is empty) then some tuple is non-empty,
    so the total arity is positive. -/
lemma totalArity_pos_of_Qs_nonempty (s : MacroState Q σ) (hb : s.buffer = ∅)
    (hQs : s.Qs.Nonempty) : 0 < s.totalArity := by
  obtain ⟨q, hq⟩ := hQs
  rw [MacroState.mem_Qs] at hq
  rcases hq with hbq | ⟨i, hi⟩
  · rw [hb] at hbq; exact absurd hbq (Set.notMem_empty q)
  · have har := MComponent.arity_pos_of_Qt_nonempty (c := s.comps i) ⟨q, hi⟩
    have hle := s.offset_add_arity_le_total i
    omega

/-- The step pool is always positive under `SCCPreserving` and a non-empty run:
    some tuple is non-empty, so `totalArity > 0`. -/
lemma mStep_poolSize_pos_of_scc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSCC : SCCPreserving nba σ) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ᶠ t in atTop, 0 < (mStep nba (mState nba σ σs w t) (w t)).poolSize := by
  refine Filter.Eventually.of_forall (fun t => ?_)
  have hb := buffer_eq_empty_of_scc nba σ hSCC (mState nba σ σs w t)
  have hQs := mRun_Qs_nonempty nba σ σs (ambientDec Q) w hne htotal t
  have ht := totalArity_pos_of_Qs_nonempty (mState nba σ σs w t) hb hQs
  change 0 < (mState nba σ σs w t).poolSize + (mState nba σ σs w t).totalArity
  omega


/-- **Completeness analysis (settled-tuple form).**  If, for every tuple in which
    rank `0` is green infinitely often, the tuple is eventually settled and
    eventually non-empty, then DPA acceptance yields `TailComplete`. -/
theorem tailComplete_of_accepts_of_settled_regime [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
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
    :
    ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ (ambientDec Q) σs w i j r :=
  tailComplete_of_accepts_of_settled nba σ σs (ambientDec Q) w hne htotal hacc
    (fun i hgi =>
      eventually_zero_not_red_of_eventually_settled nba σ σs w i htotal
        (mStep_poolSize_pos_of_scc nba σ σs w hSCC hne htotal)
        ((hsettled i hgi).mono fun _n h => h.1)
        ((hsettled i hgi).mono fun _n h => h.2))

end LeanNbadet.Determinize
