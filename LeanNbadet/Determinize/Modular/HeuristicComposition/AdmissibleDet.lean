/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Admissibility
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Soundness

/-!
# Admissible-family deterministic rank chain

Generic deterministic-rule rank monotonicity and stabilization for any
`PluginFamily`, separated from `Admissibility.lean` to avoid importing the
heavy soundness module from the base interface.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.GenericHeuristic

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
  rw [RawState.redFam_eq]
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

/-- A red rank of an admissible family is not a final pooled rank. -/
lemma redFam_not_mem_allRanksOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleFamily nba σ p) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {k : ℕ}
    (hred : k ∈ s.redFam p nba x dec) :
    k ∉ s.allRanksFam p nba x dec σs := by
  obtain ⟨i, hi⟩ := (redFamOfAdmissible nba h s x dec).mp hred
  have hreloc_i : k ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r) :=
    prune_red_mem_input_ranks (ps := (s.relocCompFam p nba x i).toPreSlice) hi
  have hnot_i : k ∉ (s.pruneCompFam p nba x dec i).slice.map (·.r) :=
    ((red_iff _ k).mp hi).2
  have hklt_i : k < s.stepPool + σ.m := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hreloc_i
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval : ((s.relocCompFam p nba x i).rank j).val = k := her
    have := ((s.relocCompFam p nba x i).rank j).isLt
    omega
  intro hk
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq, List.mem_flatten] at hk
  obtain ⟨l, hl, hkl⟩ := hk
  obtain ⟨i', rfl⟩ := List.mem_ofFn.mp hl
  have hpr : k ∈ (s.pruneCompFam p nba x dec i').slice.map (·.r) :=
    RawState.mergedRanksSubsetFam s p nba x dec σs i' k hkl
  have hreloc_i' : k ∈ (s.relocCompFam p nba x i').toPreSlice.map (·.r) :=
    prune_slice_ranks_subset _ (dec := dec) k hpr
  have hklt_i' : k < s.stepPool + σ.m := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hreloc_i'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval : ((s.relocCompFam p nba x i').rank j).val = k := her
    have := ((s.relocCompFam p nba x i').rank j).isLt
    omega
  have hii : i' = i := by
    by_contra hne
    have hdisj := RawState.relocCompFam_rank_disjoint p nba s x
      (RawState.stepCompFam_rank_disjoint p nba s x
        (fun i j hij => s.rank_disjoint i j hij)) i' i hne
    exact (Set.disjoint_left.mp hdisj
      (mem_rankSet_of_mem_ranks hreloc_i' hklt_i'))
      (mem_rankSet_of_mem_ranks hreloc_i hklt_i)
  exact hnot_i (hii ▸ hpr)

/-- Stable tracked rank forces the survivor rank for a generic deterministic
tuple. -/
lemma detStablePruneRankOfGenericRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} (p : PluginFamily Q Symbol σ)
    (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {u u' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hpos : u ∈ (s.comps j).sets pos) (htr : nba.Tr u x u')
    (hprt : u' ∈ σ.prt j)
    (R : ℕ) (hR : ((s.comps j).rank pos).val = R)
    (pos' : Fin ((s.finalStepFam p nba x dec σs).comps j).arity)
    (hpos' : u' ∈ ((s.finalStepFam p nba x dec σs).comps j).sets pos')
    (hR' : (((s.finalStepFam p nba x dec σs).comps j).rank pos').val = R) :
    ∃ (l : Fin ((s.pruneCompFam p nba x dec j).slice.length)),
      u' ∈ ((s.pruneCompFam p nba x dec j).slice.get l).s ∧
      ((s.pruneCompFam p nba x dec j).slice.get l).r = R := by
  obtain ⟨l, hlmem, hlq⟩ :=
    detPruneRankLeOfRule p nba s x j hrule dec pos hmono hpos htr hprt
  obtain ⟨m, hmmem, hmq⟩ :=
    detMergedLeOfPrunedOfFamily p nba s x j dec σs (List.get_mem _ l) hlmem
  let m' : Fin ((s.finalStepFam p nba x dec σs).comps j).arity :=
    ⟨m.val, by
      change m.val < (s.mergedFam p nba x dec σs j).length
      exact m.isLt⟩
  have hmem' : u' ∈ ((s.finalStepFam p nba x dec σs).comps j).sets m' := by
    simp only [RawState.finalStepFam, RawState.finalCompCFam]
    exact hmmem
  have hm'eq : m' = pos' := by
    by_contra hne
    have hdisj := ((s.finalStepFam p nba x dec σs).comps j).disjoint m' pos' hne
    exact (Set.disjoint_left.mp hdisj hmem') hpos'
  have hrankEq : rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs j).get m).r = R := by
    rw [← hR', ← hm'eq]
    rfl
  have hnod := RawState.allRanksFam_nodup p nba s x dec σs
  have hshift_le : rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs j).get m).r
        ≤ ((s.mergedFam p nba x dec σs j).get m).r :=
    rankShift_le_self_of_nodup hnod _
  have hqle : ((s.pruneCompFam p nba x dec j).slice.get l).r ≤ R := by
    rw [← hR]
    exact hlq
  have hmle : ((s.mergedFam p nba x dec σs j).get m).r ≤ R :=
    le_trans hmq hqle
  have hy : ((s.mergedFam p nba x dec σs j).get m).r = R := by omega
  have hq : ((s.pruneCompFam p nba x dec j).slice.get l).r = R := by omega
  exact ⟨l, hlmem, hq⟩

/-- Stable tracked rank yields raw rank density for a generic deterministic
tuple. -/
lemma detStableAllRanksOfGenericRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} (p : PluginFamily Q Symbol σ)
    (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {u u' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hpos : u ∈ (s.comps j).sets pos) (htr : nba.Tr u x u')
    (hprt : u' ∈ σ.prt j)
    (R : ℕ) (hR : ((s.comps j).rank pos).val = R)
    (pos' : Fin ((s.finalStepFam p nba x dec σs).comps j).arity)
    (hpos' : u' ∈ ((s.finalStepFam p nba x dec σs).comps j).sets pos')
    (hR' : (((s.finalStepFam p nba x dec σs).comps j).rank pos').val = R) :
    ∀ k ≤ R, k ∈ s.allRanksFam p nba x dec σs := by
  obtain ⟨l, hlmem, hlR⟩ :=
    detStablePruneRankOfGenericRule nba p s x j hrule dec σs pos hmono hpos htr hprt
      R hR pos' hpos' hR'
  obtain ⟨m, hmmem, hmq⟩ :=
    detMergedLeOfPrunedOfFamily p nba s x j dec σs (List.get_mem _ l) hlmem
  let m' : Fin ((s.finalStepFam p nba x dec σs).comps j).arity :=
    ⟨m.val, by
      change m.val < (s.mergedFam p nba x dec σs j).length
      exact m.isLt⟩
  have hmem' : u' ∈ ((s.finalStepFam p nba x dec σs).comps j).sets m' := by
    simp only [RawState.finalStepFam, RawState.finalCompCFam]
    exact hmmem
  have hm'eq : m' = pos' := by
    by_contra hne
    have hdisj := ((s.finalStepFam p nba x dec σs).comps j).disjoint m' pos' hne
    exact (Set.disjoint_left.mp hdisj hmem') hpos'
  have hrankEq : rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs j).get m).r = R := by
    rw [← hR', ← hm'eq]
    rfl
  have hmle : ((s.mergedFam p nba x dec σs j).get m).r ≤ R := by
    exact hmq.trans (by rw [hlR])
  have hnod := RawState.allRanksFam_nodup p nba s x dec σs
  have hshift_le : rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs j).get m).r
        ≤ ((s.mergedFam p nba x dec σs j).get m).r :=
    rankShift_le_self_of_nodup hnod _
  have hy : ((s.mergedFam p nba x dec σs j).get m).r = R := by omega
  have hRshift : rankShift (s.allRanksFam p nba x dec σs) R = R := by
    rw [← hy]
    rw [← hy] at hrankEq
    exact hrankEq
  have hRmem : R ∈ s.allRanksFam p nba x dec σs := by
    rw [← hy]
    exact RawState.memAllRanksGetFam s p nba x dec σs j m
  have hdense := mem_lt_of_rankShift_self hnod hRshift
  intro k hk
  rcases lt_or_eq_of_le hk with hklt | rfl
  · exact hdense k hklt
  · exact hRmem

/-- From-`N` red-event elimination on a tracked deterministic tail. -/
lemma detRunRedRankGtFromOfGenericRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleFamily nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).arity,
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) {k : ℕ}
    (hred : k ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).redFam p nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n hnN
  obtain ⟨pos', hpos', hrpos'⟩ := hr (n + 1) (by omega)
  have hmono : ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).RankMono := by
    have := detRunRankMonoOfRule p nba dec σs w j hrule n
    simpa using this
  have hR : (((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).rank pos).val = r n := hrpos.symm
  have hR' : (((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w (n + 1)).comps j).rank pos').val = r n := by
    rw [← hrpos', hconst n hn]
  have hall := detStableAllRanksOfGenericRule nba p
    (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n) (w n) j hrule
    dec σs pos hmono hpos (hrun n) (hprt (n + 1) (by omega)) (r n) hR pos' hpos' hR'
  exact redFam_not_mem_allRanksOfAdmissible nba h
    (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n) (w n) dec σs
    hred (hall k hkR)

/-- From-`N` green witness on a tracked deterministic tail. -/
lemma detRunGreenMemFromOfGenericRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} (p : PluginFamily Q Symbol σ)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).arity,
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) (hacc : u (n + 1) ∈ nba.accept) :
    r n ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec := by
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n hnN
  obtain ⟨pos', hpos', hrpos'⟩ := hr (n + 1) (by omega)
  have hmono : ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).RankMono := by
    have := detRunRankMonoOfRule p nba dec σs w j hrule n
    simpa using this
  have hR : (((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).rank pos).val = r n := hrpos.symm
  have hR' : (((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w (n + 1)).comps j).rank pos').val = r n := by
    rw [← hrpos', hconst n hn]
  obtain ⟨l, hlmem, hlR⟩ := detStablePruneRankOfGenericRule nba p
    (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n) (w n) j hrule
    dec σs pos hmono hpos (hrun n) (hprt (n + 1) (by omega)) (r n) hR pos' hpos' hR'
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hrule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨((RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n).pruneCompFam
    p nba (w n) dec j).slice.get l, List.get_mem _ l, hlR, u (n + 1), hlmem, hacc⟩

/-- From-`N` deterministic event-green condition from a stable rank. -/
lemma detEventGreenFromOfStableOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleFamily nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).arity,
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k →
      k ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec := by
  let R : ℕ := r M
  have hrconst : ∀ n ≥ M, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hconst n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M'
    obtain ⟨m, hmM, hacc⟩ := hinf (max M M' + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnM : M ≤ m - 1 := by omega
    have hgreen := detRunGreenMemFromOfGenericRule nba p dec σs w j hrule N hr hrun
      hprt hM hconst hnM hacc
    rwa [hrconst (m - 1) hnM] at hgreen
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events p nba
        (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n) (w n) dec
        (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM', hle⟩ := hRfreq (max M' M)
    have hdomn : k ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec :=
      hM' n (le_trans (le_max_left _ _) hnM')
    omega
  refine Filter.eventually_atTop.2 ⟨M, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n (le_trans hM hn)
  have hRpool : R < (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).poolSize := by
    rw [← hrn, hrpos]
    exact (((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).rank pos).isLt
  have hstep_le : (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).poolSize
      ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).stepPool :=
    runFam_poolSize_le_stepPool p nba dec σs w n
  have hRlt : R < (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).stepPool + σ.m + 1 := by omega
  have hmemKF : (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec
      ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).eventsFam p nba (w n) dec :=
    mKFam_mem_events_of_le p nba
      (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam_eq, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := detRunRedRankGtFromOfGenericRule nba h dec σs w j hrule N hr hrun hprt
      hM hconst hn hrred
    omega

/-- From-`N` deterministic event-green from tracking alone. -/
lemma detEventGreenFromOfTrackedOfAdmissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleFamily nba σ p)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k →
      k ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec := by
  obtain ⟨r, M, hM, hr, hconst⟩ :=
    detRunRankEventuallyConstantFromOfGenericRule p nba dec σs w j hrule N htrack hrun hprt
  exact detEventGreenFromOfStableOfAdmissible nba h dec σs w j hrule N hr hrun hinf
    hprt hM hconst hdom

/-- Deterministic terminal-regime reduction for an admissible family. -/
lemma detTailSoundFamOfTrackedOfAdmissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleFamily nba σ p)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin σ.m) (N : ℕ)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j) :
    TailSoundFam p nba dec σs w j N := by
  obtain ⟨k, _hkbound, hdom, hhits⟩ := existsMKFamEventOfAdmissible nba h dec σs w
  exact tailSoundFamOfEventGreen p nba dec σs w j N hstart hrun hinf htrack k hdom hhits
    (detEventGreenFromOfTrackedOfAdmissible nba h dec σs w j hrule N htrack hrun hinf
      hprt hdom)

/-- Deterministic SCC sound analysis from an accepting run settling in its
responsibility. -/
lemma detSoundAnalysisOfSettlesOfAdmissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (hSCC : SCCPreserving nba σ)
    (h : AdmissibleFamily nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (j : Fin σ.m) (N : ℕ)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt j) :
    TailSoundFam p nba dec σs w j (N + 1) := by
  have htrack := runTrackedFromOfMemPrtOfAdmissible nba hSCC h dec σs w j N
    (Or.inl hrule) hstart hrun hprt
  exact detTailSoundFamOfTrackedOfAdmissible nba h dec σs w j (N + 1) hrule hstart
    hrun hinf htrack (fun n hn => hprt n (by omega))

end LeanNbadet.Determinize
