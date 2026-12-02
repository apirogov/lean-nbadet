/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Admissibility
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Soundness

/-!
# Admissible-family deterministic rank chain

Generic deterministic-rule rank monotonicity and stabilization for any
`PluginFamily`, separated from `Admissibility.lean` to avoid importing the
heavy soundness module from the base interface.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- From-`N` deterministic rank chain: the rank attached to a tracked run is
non-increasing on its tracked tail for any family using the deterministic rule. -/
lemma detRunRankNonincreaseFromOfGenericRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j) :
    ∃ r : ℕ → ℕ,
      (∀ n ≥ N, ∃ k : Fin ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps j).arity,
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val) ∧
      ∀ n ≥ N, r (n + 1) ≤ r n := by
  have hex : ∀ n, N ≤ n → ∃ k : Fin ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).arity,
      u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps j).sets k :=
    fun n hn => (MComponent.mem_Qt (c := (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j)).mp (htrack n hn)
  let posOf : ∀ n, N ≤ n → Fin ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).arity :=
    fun n hn => Classical.choose (hex n hn)
  have hposOf : ∀ n (hn : N ≤ n),
      u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps j).sets (posOf n hn) :=
    fun n hn => Classical.choose_spec (hex n hn)
  let r : ℕ → ℕ := fun n =>
    if hn : N ≤ n then (((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).rank (posOf n hn)).val else 0
  have hr : ∀ n (hn : N ≤ n),
      r n = (((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps j).rank (posOf n hn)).val := by
    intro n hn
    simp only [r, dite_eq_left hn]
  refine ⟨r, ?_, ?_⟩
  · intro n hn
    exact ⟨posOf n hn, hposOf n hn, hr n hn⟩
  · intro n hn
    have hmono : ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps j).RankMono := by
      have := detRunRankMonoOfRule p nba dec σs w j hrule n
      simpa using this
    obtain ⟨m, hmem, hrank⟩ :=
      detFinalStepTrackedRankLeOfRule p nba (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n) (w n) j hrule dec σs
        (posOf n hn) hmono (hposOf n hn) (hrun n) (hprt (n + 1) (by omega))
    have hmeq : m = posOf (n + 1) (by omega) := by
      by_contra hne
      have hdisj := ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w (n + 1)).comps j).disjoint m
        (posOf (n + 1) (by omega)) hne
      exact (Set.disjoint_left.mp hdisj hmem) (hposOf (n + 1) (by omega))
    rw [hr (n + 1) (by omega), hr n hn]
    simpa [hmeq] using hrank

/-- From-`N` deterministic rank stabilization for a generic family. -/
lemma detRunRankEventuallyConstantFromOfGenericRule [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j) :
    ∃ r : ℕ → ℕ, ∃ N' ≥ N,
      (∀ n ≥ N, ∃ k : Fin ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps j).arity,
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val) ∧
      ∀ n ≥ N', r (n + 1) = r n := by
  obtain ⟨r, hr, hmono⟩ :=
    detRunRankNonincreaseFromOfGenericRule p nba dec σs w j hrule N htrack hrun hprt
  obtain ⟨N', hN', hconst⟩ := eventually_constant_of_nonincreasing_from hmono
  exact ⟨r, N', hN', hr, hconst⟩

/-- For an admissible family the global red set is exactly the union of the
ordinary prune red sets. -/
lemma redFamOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleFamily nba σ p) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ} :
    k ∈ s.redFam p nba x dec ↔
      ∃ i, k ∈ (s.pruneCompFam p nba x dec i).red := by
  rw [RawState.redFam]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
    · rw [hstd] at hi
      simpa [standardComponentRule] using hi
    · rw [hdet] at hi
      simpa [deterministicComponentRule] using hi
    · rw [hbrk] at hi
      simpa [acceptingBreakpointComponentRule, deterministicComponentRule] using hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
    · rw [hstd]
      simpa [standardComponentRule] using hi
    · rw [hdet]
      simpa [deterministicComponentRule] using hi
    · rw [hbrk]
      simpa [acceptingBreakpointComponentRule, deterministicComponentRule] using hi

end LeanNbadet.Determinize
