/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.FamilySettling
public import LeanNbadet.Determinize.Modular.AnalysisDefs
public import LeanNbadet.Determinize.Correctness.Soundness.BoundedMinimum
public import LeanNbadet.Determinize.Correctness.Profile.Boundaries

/-!
# Family-level terminal-transfer interface

This file lifts the modular terminal-transfer predicates (`SoundnessCondition`,
`CompletenessCondition`) from the base macro-state construction to arbitrary
`PluginFamily` instances.  The generic completion theorem takes the per-tuple
soundness/completeness analysis and transfer obligations as hypotheses; the
tuple-type case split (standard / breakpoint / deterministic / ranked buffer)
is then discharged by the corresponding component theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}


/-- **Generic family completion theorem.**  All construction-specific work is
    isolated in the per-tuple analysis/transfer hypotheses. -/
theorem pluginDPAFam_complete [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w →
      ∃ i : Fin σ.m, ∃ N : ℕ, SoundnessConditionFam p nba dec σs w i N)
    (hSoundTransfer : ∀ (i : Fin σ.m) (N : ℕ),
      SoundnessConditionFam p nba dec σs w i N →
        ωAcceptor.Accepts (pluginDPAFamFaithfulWithDec p nba dec σs) w)
    (hCompleteAnalysis : ωAcceptor.Accepts
        (pluginDPAFamFaithfulWithDec p nba dec σs) w →
      ∃ (i : Fin σ.m) (j r : ℕ), CompletenessConditionFam p nba dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      CompletenessConditionFam p nba dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (pluginDPAFamFaithfulWithDec p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  constructor
  · intro hacc
    obtain ⟨i, j, r, hT⟩ := hCompleteAnalysis hacc
    exact hCompleteTransfer i j r hT
  · intro hacc
    obtain ⟨i, N, hS⟩ := hSoundAnalysis hacc
    exact hSoundTransfer i N hS

lemma pluginDPAFam_accepts_of_soundnessConditionFam [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ)
    (h : SoundnessConditionFam p nba dec σs w i N) :
    ωAcceptor.Accepts (pluginDPAFamFaithfulWithDec p nba dec σs) w := by
  obtain ⟨_hRun, k, hdom, hhits, hgreen⟩ := h
  have hfreq : ∃ᶠ n in atTop,
      (pluginDPAFamFaithfulWithDec p nba dec σs).prioSeq w n = 2 * k + 2 := by
    refine (hhits.and_eventually hgreen).mono ?_
    intro n hn
    rw [pluginDPAFamFaithfulWithDec_prioSeq]
    obtain ⟨hmk, hg⟩ := hn
    have hg' := hg hmk
    simp [RawState.prioFamFaithful, hmk, hg']
  refine ⟨2 * k + 2, ⟨k + 1, by omega⟩, hfreq, ?_⟩
  intro q hq hfreqq
  -- q < 2*(k+1) occurs infinitely often; contradict hdom/hgreen
  rw [Filter.frequently_atTop] at hfreqq
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.mp hdom
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp hgreen
  obtain ⟨n, hn, hqn⟩ := hfreqq (max N (max Nd Ng))
  have hNn : N ≤ n := by omega
  have hNdn : Nd ≤ n := by omega
  have hNgn : Ng ≤ n := by omega
  have hdomn := hNd n hNdn
  have hgreenn := hNg n hNgn
  rw [pluginDPAFamFaithfulWithDec_prioSeq] at hqn
  by_cases hg : (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec
        ∈ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec
  · simp [RawState.prioFamFaithful, hg] at hqn
    omega
  · simp [RawState.prioFamFaithful, hg] at hqn
    by_cases hmk : (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k
    · have hkg := hgreenn hmk
      rw [← hmk] at hkg
      exact hg hkg
    · omega

end LeanNbadet.Determinize
