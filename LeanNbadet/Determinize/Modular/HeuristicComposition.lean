/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.DeterministicSCC

/-!
# Thesis heuristic family over the extended setup

This file defines the concrete per-SCC heuristic family used by the modular
composition proof.  Every non-rejecting SCC is assigned to a ranked tuple of
`extSetup`; rejecting SCCs are the only states in the ranked buffer.  Following
the thesis SCC heuristics, the component rule of a tuple is chosen per SCC:

* rejecting SCCs (the buffer tuple): `standardComponentRule`;
* deterministic SCCs: `deterministicComponentRule`;
* all-accepting SCCs (every state accepting): `acceptingBreakpointComponentRule`;
* mixed SCCs: `standardComponentRule`.

The accepting-SCC heuristic in `optimizations.tex` is explicitly restricted to
accepting SCCs with no rejecting runs, i.e. SCCs where each state can be assumed
accepting; mixed SCCs therefore stay on the standard rule.  The background store
is the thesis all-state background store.  No correctness claim is made in this
file; it is the construction interface for the thesis-faithful composition
proof.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- The per-SCC heuristic family over `extSetup`, following the thesis SCC
heuristics: the buffer (rejecting SCCs) uses the standard rule, deterministic
SCCs use the deterministic rule, all-accepting SCCs (every state accepting) use
the accepting breakpoint rule, and mixed SCCs use the standard rule.  The
accepting-SCC heuristic in `optimizations.tex` is explicitly restricted to SCCs
with no rejecting runs, i.e. to SCCs where every state can be assumed
accepting. -/
noncomputable def heuristicFamily [Fintype Q] (nba : NA.Buchi Q Symbol) :
    PluginFamily Q Symbol (extSetup nba) := by
  classical
  exact
    { component := ⟨fun j =>
        if j = extBufferIndex nba then standardComponentRule
        else if DeterministicOnIn nba ((extSetup nba).prt j) then
          deterministicComponentRule
        else if (extSetup nba).prt j ⊆ nba.accept then
          acceptingBreakpointComponentRule ((extSetup nba).prt j)
        else standardComponentRule⟩
      store := backgroundStoreRule (Set.univ : Set Q) }

@[simp] lemma heuristicFamily_store [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (heuristicFamily nba).store = backgroundStoreRule (Set.univ : Set Q) := rfl

/-- The rejecting buffer tuple uses the standard rule. -/
lemma heuristicFamily_ruleOf_buffer [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (heuristicFamily nba).component.ruleOf (extBufferIndex nba) = standardComponentRule := by
  classical
  unfold heuristicFamily
  dsimp only
  exact ite_eq_left rfl

/-- A deterministic active SCC uses the deterministic rule. -/
lemma heuristicFamily_ruleOf_active_of_det [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : DeterministicOnIn nba ((extSetup nba).prt j)) :
    (heuristicFamily nba).component.ruleOf j = deterministicComponentRule := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  exact ite_eq_left hd

/-- A non-deterministic, all-accepting active SCC uses the accepting breakpoint
rule. -/
lemma heuristicFamily_ruleOf_active_of_not_det [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : ¬ DeterministicOnIn nba ((extSetup nba).prt j))
    (hacc : (extSetup nba).prt j ⊆ nba.accept) :
    (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j) := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  rw [ite_eq_right hd]
  exact ite_eq_left hacc

/-- A non-deterministic, mixed active SCC uses the standard rule. -/
lemma heuristicFamily_ruleOf_active_of_not_det_of_not_acc [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : ¬ DeterministicOnIn nba ((extSetup nba).prt j))
    (hacc : ¬ (extSetup nba).prt j ⊆ nba.accept) :
    (heuristicFamily nba).component.ruleOf j = standardComponentRule := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  rw [ite_eq_right hd]
  exact ite_eq_right hacc

/-- Every tuple rule of the heuristic family is standard, deterministic, or the
accepting breakpoint rule on an all-accepting responsibility set. -/
lemma heuristicFamily_ruleOf_cases [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) :
    (heuristicFamily nba).component.ruleOf j = standardComponentRule ∨
      (heuristicFamily nba).component.ruleOf j = deterministicComponentRule ∨
      ((extSetup nba).prt j ⊆ nba.accept ∧
        (heuristicFamily nba).component.ruleOf j
          = acceptingBreakpointComponentRule ((extSetup nba).prt j)) := by
  classical
  by_cases hi : j = extBufferIndex nba
  · exact Or.inl (by simpa [hi] using heuristicFamily_ruleOf_buffer nba)
  · by_cases hd : DeterministicOnIn nba ((extSetup nba).prt j)
    · exact Or.inr (Or.inl (heuristicFamily_ruleOf_active_of_det nba j hi hd))
    · by_cases hacc : (extSetup nba).prt j ⊆ nba.accept
      · exact Or.inr (Or.inr ⟨hacc,
          heuristicFamily_ruleOf_active_of_not_det nba j hi hd hacc⟩)
      · exact Or.inl (heuristicFamily_ruleOf_active_of_not_det_of_not_acc nba j hi hd hacc)

/-- The heuristic family has bounded observable signal ranks. -/
lemma heuristicSignalsBounded [Fintype Q] (nba : NA.Buchi Q Symbol) :
    SignalsBounded (heuristicFamily nba) nba := by
  intro s x dec i r hr
  have hinput : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) →
      r < s.stepPool + (extSetup nba).m := by
    intro hr'
    obtain ⟨e, he, her⟩ := List.mem_map.mp hr'
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
    have hk' : k < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      have hlen := MComponent.toPreSlice_length
        (s.relocCompFam (heuristicFamily nba) nba x i)
      omega
    have hlt : e.r < s.stepPool + (extSetup nba).m := by
      rw [← hek, toPreSlice_getElem]
      exact ((s.relocCompFam (heuristicFamily nba) nba x i).rank ⟨k, hk'⟩).isLt
    simpa [← her] using hlt
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [hstd] at hr
    simp only [standardComponentRule] at hr
    rcases hr with hg | hred
    · exact hinput (prune_green_mem_input_ranks (ps :=
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hg))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · rw [hdet] at hr
    simp only [deterministicComponentRule] at hr
    rcases hr with hg | hred
    · obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · rw [hbrk] at hr
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule] at hr
    rcases hr with hg | hred
    · obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))


/-- The heuristic family's run has a smallest infinitely-often event with an
    explicit finite bound. -/
lemma heuristicExistsMKFamEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∃ k : ℕ, k < 2 * (extSetup nba).m * max 1 (Fintype.card Q)
        + (extSetup nba).m + 2 ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam (heuristicFamily nba) nba dec σs
          (RawState.initFam (heuristicFamily nba).store nba
            (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam (heuristicFamily nba) nba dec σs
          (RawState.initFam (heuristicFamily nba).store nba
            (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec = k) :=
  runFam_exists_mKFam_event (heuristicFamily nba) nba dec σs w
    (heuristicSignalsBounded nba)

/-- **Terminal-regime reduction for the heuristic family.**  Once an accepting
    run is tracked from `N` in tuple `i`, the event regime plus the terminal
    green condition gives `TailSoundFam`. -/
lemma heuristicTailSoundFamOfEventGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps i).Qt)
    (k : ℕ)
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec)
    (hhits : ∃ᶠ n in Filter.atTop,
      (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec = k)
    (hgreen : ∀ᶠ n in Filter.atTop,
      (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).greenFam (heuristicFamily nba) nba (w n) dec) :
    TailSoundFam (heuristicFamily nba) nba dec σs w i N :=
  ⟨⟨u, hstart, hrun, hinf, htrack⟩, k, hdom, hhits, hgreen⟩
lemma heuristicRelocCompQtOfMemCompOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · exact RawState.relocCompFamQtOfMemCompOfMemPrtOfStandard
      (heuristicFamily nba) nba s x i hstd hq htr hprt
  · exact relocCompFamQtOfMemCompOfMemPrtOfDeterministic
      (heuristicFamily nba) nba s x i hdet hq htr hprt
  · exact RawState.relocCompFamQtOfMemCompOfMemPrt
      (heuristicFamily nba) nba s ((extSetup nba).prt i) x i hbrk hq htr hprt


lemma heuristicMemStoreOfDeferred [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q : Q} (h : q ∈ (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.1) :
    q ∈ (s.relocStateFam (heuristicFamily nba) nba x).store := by
  unfold RawState.relocStateFam
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)

lemma heuristicRelocCompOfReleased [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    {q : Q} (h : q ∈ ⋃ i, (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.2) :
    ∃ j : Fin (extSetup nba).m,
      q ∈ (s.relocCompFam (heuristicFamily nba) nba x j).Qt := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [RawState.relocCompStoreFam, hstd] at hi
    simp [standardComponentRule] at hi
  · rw [RawState.relocCompStoreFam, hdet] at hi
    simp [deterministicComponentRule] at hi
  · exact ⟨i, RawState.relocCompFamQtOfReleased (heuristicFamily nba) nba s
      ((extSetup nba).prt i) x i hbrk hi⟩







lemma heuristicStepCompOfMemComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') :
    q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [RawState.stepCompFam, hstd]
    simp only [standardComponentRule, MComponent.step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  · rw [RawState.stepCompFam, hdet, deterministicComponentRule_step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  · rw [RawState.stepCompFam, hbrk]
    simp only [acceptingBreakpointComponentRule, MComponent.step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩




lemma heuristicSnewRelocOrStore [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    {q : Q} (hnew : q ∈ s.SnewFam (heuristicFamily nba) nba x j) :
    q ∈ (s.relocCompFam (heuristicFamily nba) nba x j).Qt ∨
      q ∈ (s.relocStateFam (heuristicFamily nba) nba x).store := by
  rcases heuristicFamily_ruleOf_cases nba j with hstd | hdet | ⟨hacc, hbrk⟩
  · left
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x j)
      (s.WiFam (heuristicFamily nba) nba x j) (s.SnewFam (heuristicFamily nba) nba x j)
      (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
    exact Or.inr hnew
  · left
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x j)
      (s.WiFam (heuristicFamily nba) nba x j) (s.SnewFam (heuristicFamily nba) nba x j)
      (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
    exact Or.inr hnew
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
    · left
      rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty ((extSetup nba).prt j)
        (s.stepCompFam (heuristicFamily nba) nba x j)
        (s.WiFam (heuristicFamily nba) nba x j)
        (s.SnewFam (heuristicFamily nba) nba x j)
        (s.stepStoreFam (heuristicFamily nba) nba x)
        (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) (by have := j.isLt; omega)
        (by omega) (by omega) _ hQt]
      exact Or.inl hnew
    · right
      apply heuristicMemStoreOfDeferred nba s x j
      rw [RawState.relocCompStoreFam, hbrk]
      simp only [acceptingBreakpointComponentRule]
      rw [acceptingBreakpointRelocateStore_deferred_of_nonempty ((extSetup nba).prt j)
        (s.stepCompFam (heuristicFamily nba) nba x j)
        (s.WiFam (heuristicFamily nba) nba x j)
        (s.SnewFam (heuristicFamily nba) nba x j)
        (s.stepStoreFam (heuristicFamily nba) nba x)
        (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) (by have := j.isLt; omega)
        (by omega) (by omega) _ hQt]
      exact Or.inr hnew




lemma heuristicRelocCompOfMemStepOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    {q' : Q} (hj : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt)
    (hprt : q' ∈ (extSetup nba).prt j) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x j).Qt := by
  rcases heuristicFamily_ruleOf_cases nba j with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x j)
      (s.WiFam (heuristicFamily nba) nba x j) (s.SnewFam (heuristicFamily nba) nba x j)
      (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
    exact Or.inl ⟨hj, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x j)
      (s.WiFam (heuristicFamily nba) nba x j) (s.SnewFam (heuristicFamily nba) nba x j)
      (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
    exact Or.inl ⟨hj, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
    · exact absurd hj (by simp [hQt])
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty ((extSetup nba).prt j)
        (s.stepCompFam (heuristicFamily nba) nba x j)
        (s.WiFam (heuristicFamily nba) nba x j)
        (s.SnewFam (heuristicFamily nba) nba x j)
        (s.stepStoreFam (heuristicFamily nba) nba x)
        (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) (by have := j.isLt; omega)
        (by omega) (by omega) _ hQt]
      exact ⟨hj, fun hqW => hqW.2 hprt⟩


lemma heuristicTrackedStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam (heuristicFamily nba) nba x dec σs).Tracked := by
  rw [RawState.mem_tracked] at hq ⊢
  rcases hq with hst | ⟨i, hi⟩
  · have hstepStore : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
      rw [RawState.stepStoreFam, heuristicFamily_store]
      simpa [backgroundStoreRule] using LTS.mem_setImage.mpr ⟨q, hst, htr⟩
    by_cases hrel : q' ∈ ⋃ i, (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.2
    · obtain ⟨j, hj⟩ := heuristicRelocCompOfReleased nba s x hrel
      exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam
        (heuristicFamily nba) nba s x dec σs j hj⟩
    · exact Or.inl (by
        unfold RawState.finalStepFam RawState.relocStateFam
        exact Or.inl ⟨hstepStore, hrel⟩)
  · have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt :=
      heuristicStepCompOfMemComp nba s x i hi htr
    by_cases hprt : q' ∈ (extSetup nba).prt i
    · exact Or.inr ⟨i, RawState.relocCompFam_Qt_subset_finalCompCFam
        (heuristicFamily nba) nba s x dec σs i
        (heuristicRelocCompQtOfMemCompOfMemPrt nba s x i hi htr hprt)⟩
    · have hwall : q' ∈ s.WallFam (heuristicFamily nba) nba x := by
        rw [RawState.WallFam]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, by
          rw [RawState.WiFam]
          exact ⟨hstep, hprt⟩⟩)
      obtain ⟨j, hjprt⟩ := extSetup_prt_covers nba q'
      by_cases hstepj : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt
      · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam
          (heuristicFamily nba) nba s x dec σs j
          (heuristicRelocCompOfMemStepOfMemPrt nba s x j hstepj hjprt)⟩
      · have hnew : q' ∈ s.SnewFam (heuristicFamily nba) nba x j := by
          rw [RawState.SnewFam]
          exact ⟨⟨hwall, hjprt⟩, hstepj⟩
        rcases heuristicSnewRelocOrStore nba s x j hnew with hcomp | hstore
        · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam
            (heuristicFamily nba) nba s x dec σs j hcomp⟩
        · exact Or.inl (by simpa [RawState.finalStepFam] using hstore)


/-- Every run state of the heuristic family is tracked by some component or the
    background store. -/
lemma heuristicRunTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).Tracked := by
  intro n
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := extSetup_prt_covers nba (u 0)
    rw [RawState.runFam_zero, RawState.mem_tracked]
    right
    refine ⟨i, ?_⟩
    simp [RawState.initFam, MComponent.Qt, hstart, hi]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact heuristicTrackedStep nba _ (w n) dec σs ih (hrun n)
lemma heuristicRelocCompQtSubsetPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m) :
    (s.relocCompFam (heuristicFamily nba) nba x j).Qt ⊆ (extSetup nba).prt j := by
  rcases heuristicFamily_ruleOf_cases nba j with hstd | hdet | ⟨hacc, hbrk⟩
  · exact relocCompFamQtSubsetPrtOfNoDeferral (heuristicFamily nba) nba s x j (Or.inl hstd)
  · exact relocCompFamQtSubsetPrtOfNoDeferral (heuristicFamily nba) nba s x j (Or.inr hdet)
  · intro q hq
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hbrk] at hq
    simp only [acceptingBreakpointComponentRule] at hq
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty ((extSetup nba).prt j)
        (s.stepCompFam (heuristicFamily nba) nba x j)
        (s.WiFam (heuristicFamily nba) nba x j)
        (s.SnewFam (heuristicFamily nba) nba x j)
        (s.stepStoreFam (heuristicFamily nba) nba x)
        (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) (by have := j.isLt; omega)
        (by omega) (by omega) _ hQt] at hq
      rcases hq with h | h
      · exact h.1.2
      · exact h.2
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty ((extSetup nba).prt j)
        (s.stepCompFam (heuristicFamily nba) nba x j)
        (s.WiFam (heuristicFamily nba) nba x j)
        (s.SnewFam (heuristicFamily nba) nba x j)
        (s.stepStoreFam (heuristicFamily nba) nba x)
        (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) (by have := j.isLt; omega)
        (by omega) (by omega) _ hQt] at hq
      by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)


lemma heuristicRunCompsQtSubsetPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) :
    ∀ n, ((RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps j).Qt
      ⊆ (extSetup nba).prt j := by
  intro n
  induction n with
  | zero =>
    intro q hq
    simp only [RawState.runFam_zero, RawState.initFam, MComponent.Qt] at hq
    simp only [Set.mem_iUnion] at hq
    obtain ⟨a, ha⟩ := hq
    have ha' : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
    subst ha'
    simpa using ha.2
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact Set.Subset.trans
      (RawState.finalCompCFam_Qt_subset_relocCompFam (heuristicFamily nba) nba _ (w n) dec σs j)
      (heuristicRelocCompQtSubsetPrt nba _ (w n) j)


lemma heuristicRunMemCompOfMemPrtFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q (extSetup nba)) {u : ℕ → Q}
    (i : Fin (extSetup nba).m) (N : ℕ)
    (hN : u N ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w N).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps i).Qt := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ m hm ih =>
    rw [show RawState.runFam (heuristicFamily nba) nba dec σs s0 w (m + 1)
        = (RawState.runFam (heuristicFamily nba) nba dec σs s0 w m).finalStepFam
            (heuristicFamily nba) nba (w m) dec σs from rfl]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact heuristicRelocCompQtOfMemCompOfMemPrt nba _ (w m) i ih (hrun m)
      (hprt (m + 1) (by omega))



/-- A run staying in the terminal responsibility set is, at every late step,
    either in its own ranked tuple or in the background store. -/
lemma heuristicRunMemCompOrStoreOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (i : Fin (extSetup nba).m) (N : ℕ)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∀ n ≥ N,
      u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps i).Qt ∨
      u n ∈ (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).store := by
  intro n hn
  have htr := heuristicRunTracked nba dec σs w hstart hrun n
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨j, hj⟩
  · exact Or.inr hst
  · left
    have hjprt : u n ∈ (extSetup nba).prt j :=
      heuristicRunCompsQtSubsetPrt nba dec σs w j n hj
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp ((extSetup nba).prt_disjoint j i hne) hjprt) (hprt n hn)
    subst hji
    exact hj
lemma heuristicRightChildSubsetWi [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (p : Fin (s.comps j).arity) :
    (s.comps j).rightChild nba p x ⊆ s.WiFam (heuristicFamily nba) nba x j := by
  intro q hq
  rw [RawState.WiFam]
  refine ⟨?_, ?_⟩
  · rw [RawState.stepCompFam, hbrk]
    simp only [acceptingBreakpointComponentRule, MComponent.step_Qt]
    have himg : q ∈ nba.setImage ((s.comps j).sets p) x := hq.1.1
    obtain ⟨r, hr, htr⟩ := LTS.mem_setImage.mp himg
    exact LTS.mem_setImage.mpr ⟨r, (MComponent.mem_Qt (c := s.comps j)).mpr ⟨p, hr⟩, htr⟩
  · exact fun hqprt => hq.2 (hprt_acc hqprt)


lemma heuristicSecondMappedEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (h1 : (s.comps j).arity ≤ 1) :
    ∀ (hlen : 1 < ((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
        PreEntry Q))).length),
      ¬ (((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
          PreEntry Q)))[1]'hlen).s.Nonempty := by
  intro hlen hne
  have hlenStep : 1 < (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length := by
    simpa using hlen
  have hstepLen : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length
      = (s.comps j).arity * 2 := by
    simp only [MComponent.toPreSlice_length, RawState.stepCompFam, hbrk,
      acceptingBreakpointComponentRule, MComponent.step]
  have har : (s.comps j).arity = 1 := by omega
  have harpos : 0 < (s.comps j).arity := by omega
  let p : Fin (s.comps j).arity := ⟨0, harpos⟩
  have hgetStep : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice[1]'hlenStep =
      (⟨(s.comps j).rightChild nba p x, ((s.comps j).rank p).val⟩ : PreEntry Q) := by
    have h := step_entry_odd nba (s.comps j) x (s.offset j) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j) p
    simpa only [RawState.stepCompFam, hbrk, acceptingBreakpointComponentRule, p] using h
  have hmapget : ((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
        PreEntry Q)))[1]'hlen
      = (⟨(s.comps j).rightChild nba p x
            \ s.WiFam (heuristicFamily nba) nba x j, ((s.comps j).rank p).val⟩ :
          PreEntry Q) := by
    rw [List.getElem_map, hgetStep]
  rw [hmapget] at hne
  obtain ⟨q, hq⟩ := hne
  exact hq.2 (heuristicRightChildSubsetWi nba s x j hbrk hprt_acc p hq.1)


lemma heuristicBreakpointToPreSliceOfNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt ≠ ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q)) := by
  rw [RawState.relocCompFam, RawState.relocCompStoreFam, hbrk]
  simp only [acceptingBreakpointComponentRule]
  rw [acceptingBreakpointRelocateStore_fst_of_nonempty (A := (extSetup nba).prt j)
    (c := s.stepCompFam (heuristicFamily nba) nba x j)
    (wrong := s.WiFam (heuristicFamily nba) nba x j)
    (incoming := s.SnewFam (heuristicFamily nba) nba x j)
    (store := s.stepStoreFam (heuristicFamily nba) nba x)
    (freshRank := s.stepPool + j.val) (poolSize' := s.stepPool + (extSetup nba).m)
    (hfresh := by have := j.isLt; omega) (hle := by omega) (hpoolFresh := by omega) _ hQt]
  exact toPreSlice_removeWrong (by omega) _ _


lemma heuristicToPreSliceOfEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x j
              ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt j),
            s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam, RawState.relocCompStoreFam, hbrk]
  simp only [acceptingBreakpointComponentRule]
  rw [acceptingBreakpointRelocateStore_fst_of_empty (A := (extSetup nba).prt j)
    (c := s.stepCompFam (heuristicFamily nba) nba x j)
    (wrong := s.WiFam (heuristicFamily nba) nba x j)
    (incoming := s.SnewFam (heuristicFamily nba) nba x j)
    (store := s.stepStoreFam (heuristicFamily nba) nba x)
    (freshRank := s.stepPool + j.val) (poolSize' := s.stepPool + (extSetup nba).m)
    (hfresh := by have := j.isLt; omega) (hle := by omega) (hpoolFresh := by omega) _ hQt]
  exact toPreSlice_standardRelocate (s.stepCompFam (heuristicFamily nba) nba x j)
    (s.WiFam (heuristicFamily nba) nba x j)
    (s.SnewFam (heuristicFamily nba) nba x j ∪
      (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt j))
    (s.stepPool + j.val) (s.stepPool + (extSetup nba).m)
    (by have := j.isLt; omega) (by omega) (by omega) _


lemma heuristicFilterEmptyOfStepEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅) :
    (((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
        PreEntry Q))).filter (·.s.Nonempty)) = [] := by
  classical
  rw [List.filter_eq_nil_iff]
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hset0 : e0.s = ∅ := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he0
    have hk' : k < (s.stepCompFam (heuristicFamily nba) nba x j).arity := by
      simpa [MComponent.toPreSlice_length] using hk
    rw [toPreSlice_getElem]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hmem : q ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt :=
      Set.mem_iUnion.mpr ⟨⟨k, hk'⟩, hq⟩
    rw [hQt] at hmem
    exact hmem
  simp [hset0]



/-- A breakpoint tuple of arity at most one has pruned slice length at most
    one, provided its responsibility set is uniformly accepting. -/
lemma heuristicPruneLengthLeOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h1 : (s.comps j).arity ≤ 1) :
    (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.length ≤ 1 := by
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
  · rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      heuristicToPreSliceOfEmpty nba s x j hbrk hQt, List.filter_append,
      heuristicFilterEmptyOfStepEmpty nba s x j hQt, List.nil_append]
    rw [List.filter_cons, List.filter_nil]
    split <;> simp
  · rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt]
    apply filter_nonempty_length_le_one_of_second_empty
    · have hstepLen : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length
          = (s.comps j).arity * 2 := by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, hbrk,
          acceptingBreakpointComponentRule, MComponent.step]
      simp only [List.length_map, hstepLen]
      omega
    · intro hlen
      exact heuristicSecondMappedEmpty nba s x j hbrk hprt_acc h1 hlen


/-- One heuristic transition keeps an arity-one breakpoint tuple arity one. -/
lemma heuristicBreakpointFinalStepArityLeOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h1 : (s.comps j).arity ≤ 1) :
    ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity ≤ 1 := by
  change (s.finalCompCFam (heuristicFamily nba) nba x dec σs j).arity ≤ 1
  exact le_trans
    (finalCompCFam_arity_le_prune (heuristicFamily nba) nba s x dec σs j)
    (heuristicPruneLengthLeOne nba s x j hbrk hprt_acc dec h1)

/-- An arity-one breakpoint tuple keeps arity one along the whole run. -/
lemma heuristicBreakpointRunArityLeOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hprt_acc : (extSetup nba).prt i ⊆ nba.accept) :
    ∀ n, ((RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps i).arity
        ≤ 1 := by
  intro n
  induction n with
  | zero => simp [RawState.initFam]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact heuristicBreakpointFinalStepArityLeOne nba _ (w n) i hbrk hprt_acc dec σs ih
lemma heuristicBreakpointPruneSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (h1 : (s.comps j).arity = 1)
    {q q' : Q} (hq : q ∈ (s.comps j).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ nba.accept)
    (hqprt : q' ∈ (extSetup nba).prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    ∃ e : PreEntry Q,
      (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice = [e] ∧
      q' ∈ e.s ∧ e.s.Nonempty ∧ e.r = ((s.comps j).rank ⟨0, by omega⟩).val := by
  let j0 : Fin (s.comps j).arity := ⟨0, by omega⟩
  have hqQt : q ∈ (s.comps j).Qt := (MComponent.mem_Qt (c := s.comps j)).mpr ⟨j0, hq⟩
  have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt :=
    heuristicStepCompOfMemComp nba s x j hqQt htr
  have hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hstep⟩
  let ps := (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
  let e0 : PreEntry Q :=
    ⟨(s.comps j).leftChild nba j0 x \ s.WiFam (heuristicFamily nba) nba x j,
      s.poolSize + (s.offset j) + 0⟩
  let e1 : PreEntry Q :=
    ⟨(s.comps j).rightChild nba j0 x \ s.WiFam (heuristicFamily nba) nba x j,
      ((s.comps j).rank j0).val⟩
  have hpslen : ps.length = 2 := by
    have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt
    have hstepLen : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length = 2 := by
      simp only [MComponent.toPreSlice_length, RawState.stepCompFam, hbrk,
        acceptingBreakpointComponentRule, MComponent.step]
      omega
    rw [show ps = _ from hpre, List.length_map, hstepLen]
  have hlen0 : 0 < ps.length := by omega
  have hlen1 : 1 < ps.length := by omega
  have hsome0 : ps[0]? = some e0 := by
    dsimp only [ps]
    rw [heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt, List.getElem?_map]
    have hsomeStep : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice[0]? =
        some (⟨(s.comps j).leftChild nba j0 x,
          s.poolSize + (s.offset j) + 0⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem (by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, hbrk,
          acceptingBreakpointComponentRule, MComponent.step]
        omega)]
      exact congrArg some (by
        simpa only [RawState.stepCompFam, hbrk, acceptingBreakpointComponentRule, j0,
          Nat.mul_zero] using
          step_entry_even nba (s.comps j) x (s.offset j) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j) j0)
    rw [hsomeStep]
    rfl
  have hsome1 : ps[1]? = some e1 := by
    dsimp only [ps]
    rw [heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt, List.getElem?_map]
    have hsomeStep : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice[1]? =
        some (⟨(s.comps j).rightChild nba j0 x,
          ((s.comps j).rank j0).val⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem (by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, hbrk,
          acceptingBreakpointComponentRule, MComponent.step]
        omega)]
      exact congrArg some (by
        simpa only [RawState.stepCompFam, hbrk, acceptingBreakpointComponentRule, j0,
          Nat.mul_zero, Nat.zero_add] using
          step_entry_odd nba (s.comps j) x (s.offset j) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j) j0)
    rw [hsomeStep]
    rfl
  have hentry0 : ps[0]'hlen0 = e0 := by
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hsome0
    simpa using he
  have hentry1 : ps[1]'hlen1 = e1 := by
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hsome1
    simpa using he
  have hq'e0 : q' ∈ e0.s := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hqA⟩
      rw [MComponent.reducedSucc]
      refine ⟨LTS.mem_setImage.mpr ⟨q, hq, htr⟩, ?_⟩
      rw [MComponent.leftUnion_zero _ (by omega), LTS.setImage_empty]
      simp
    · rw [RawState.WiFam]
      exact fun hqW => hqW.2 hqprt
  have h0ne : e0.s.Nonempty := ⟨q', hq'e0⟩
  have h1empty : ¬ e1.s.Nonempty := by
    intro hne
    obtain ⟨q'', hq''⟩ := hne
    exact hq''.2 (heuristicRightChildSubsetWi nba s x j hbrk hprt_acc j0 hq''.1)
  have hrank : e1.r ≤ e0.r := by
    simp only [e0, e1]
    have := j0.isLt
    omega
  have hps_eq : ps = [e0, e1] := by
    apply List.ext_getElem
    · simp [hpslen]
    · intro k _ hk2
      have hk : k = 0 ∨ k = 1 := by
        simp only [List.length_cons, List.length_nil] at hk2
        omega
      rcases hk with rfl | rfl
      · simpa using hentry0
      · simpa using hentry1
  have hslice : (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice
      = [(⟨e0.s, e1.r⟩ : PreEntry Q)] := by
    change (prune ps).slice = [(⟨e0.s, e1.r⟩ : PreEntry Q)]
    rw [hps_eq]
    exact prunePairSlice e0 e1 h0ne h1empty hrank
  exact ⟨⟨e0.s, e1.r⟩, hslice, hq'e0, h0ne, by simp only [e1, j0]⟩


lemma heuristicBreakpointFinalHeadRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (h1 : (s.comps j).arity = 1)
    {q q' : Q} (hq : q ∈ (s.comps j).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ nba.accept)
    (hqprt : q' ∈ (extSetup nba).prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    ∃ har : 0 < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).rank ⟨0, har⟩).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            (((s.comps j).rank ⟨0, by omega⟩).val) := by
  let p := heuristicFamily nba
  obtain ⟨e, hsl, _hqe, hne, hr⟩ :=
    heuristicBreakpointPruneSlice nba s x j hbrk hprt_acc h1 hq htr hqA hqprt dec
  have h0 : 0 < (s.pruneCompFam p nba x dec j).slice.length := by rw [hsl]; simp
  have hms : s.mergedFam p nba x dec σs j = [e] := by
    rw [RawState.mergedPosFam s p nba x dec σs j h0]
    rw [mergeSlice_transport hsl]
    exact mergeSliceSingleton e _
  have hlen : 0 < (s.mergedFam p nba x dec σs j).length := by rw [hms]; simp
  have har : 0 < ((s.finalStepFam p nba x dec σs).comps j).arity := by
    change 0 < (s.mergedFam p nba x dec σs j).length
    exact hlen
  refine ⟨har, ?_⟩
  have hval : (((s.finalStepFam p nba x dec σs).comps j).rank ⟨0, har⟩).val
      = rankShift (s.allRanksFam p nba x dec σs) e.r := by
    change ((s.finalCompCFam p nba x dec σs j).rank ⟨0, har⟩).val
      = rankShift (s.allRanksFam p nba x dec σs) e.r
    simp only [RawState.finalCompCFam]
    simp [hms]
  rw [hval, hr]


/-- The rank profile of the tracked accepting run in an arity-one breakpoint
    tuple, from an arbitrary raw start. -/
noncomputable def heuristicBreakpointProfileFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m) {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).Qt)
    (n : ℕ) : List ℕ :=
  ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).toRankTuple.rankProfileOf
    (u n) (hu n)

/-- On an arity-one breakpoint tuple the profile is the singleton rank list. -/
lemma heuristicBreakpointProfileEqSingleton [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m) {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).Qt)
    (h1 : ∀ n, ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).arity = 1)
    (n : ℕ) :
    heuristicBreakpointProfileFrom nba dec σs s0 w j hu n =
      [((((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).rank
        ⟨0, by have := h1 n; omega⟩ :
          Fin ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).poolSize)) : ℕ)] :=
  MComponent.rankProfileOf_arity_one _ (h1 n) (hu n)


/-- **Fresh-restart stabilization for a per-SCC breakpoint tuple.**  From any
    raw state that already tracks the accepting run, the singleton breakpoint
    profile stabilizes in every `k`-cut. -/
lemma heuristicBreakpointProfileLEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps j).Qt) (h0le : (s0.comps j).arity ≤ 1)
    (hA : ∀ n, u n ∈ nba.accept) (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k n : ℕ) :
    Soundness.profileLEk k
      (heuristicBreakpointProfileFrom nba dec σs s0 w j
        (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
          (fun n _ => hprt n) hrun m (Nat.zero_le m)) (n + 1))
      (heuristicBreakpointProfileFrom nba dec σs s0 w j
        (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
          (fun n _ => hprt n) hrun m (Nat.zero_le m)) n) := by
  let S : ℕ → RawState Q (extSetup nba) := fun n =>
    RawState.runFam (heuristicFamily nba) nba dec σs s0 w n
  have hu : ∀ n, u n ∈ ((S n).comps j).Qt := fun n =>
    heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0 (fun m _ => hprt m) hrun n
      (Nat.zero_le n)
  have h1 : ∀ n, ((S n).comps j).arity = 1 := by
    intro n
    have hle : ∀ m, ((S m).comps j).arity ≤ 1 := by
      intro m
      induction m with
      | zero => simpa [S] using h0le
      | succ m ih =>
        rw [show S (m + 1) = (S m).finalStepFam (heuristicFamily nba) nba (w m) dec σs from rfl]
        exact heuristicBreakpointFinalStepArityLeOne nba (S m) (w m) j hbrk hprt_acc dec σs ih
    have hpos : 0 < ((S n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (S n).comps j) ⟨u n, hu n⟩
    exact le_antisymm (hle n) hpos
  rw [heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 (n + 1),
      heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 n]
  apply Soundness.profileLEk_of_pointwise_le (hlen := by simp)
  intro i
  have hmem := hu n
  have hq : u n ∈ ((S n).comps j).sets ⟨0, by have := h1 n; omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one (c := (S n).comps j) (h1 n) hmem
    simpa using this
  obtain ⟨har', hval⟩ :=
    heuristicBreakpointFinalHeadRank nba (S n) (w n) j hbrk hprt_acc (h1 n)
      hq (hrun n) (hA (n + 1)) (hprt (n + 1)) dec σs
  have hnod : ((S n).allRanksFam (heuristicFamily nba) nba (w n) dec σs).Nodup :=
    RawState.allRanksFam_nodup (heuristicFamily nba) nba (S n) (w n) dec σs
  have hle : rankShift ((S n).allRanksFam (heuristicFamily nba) nba (w n) dec σs)
      (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val
      ≤ (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val :=
    rankShift_le_self_of_nodup hnod _
  have hval' : ((((S n).finalStepFam (heuristicFamily nba) nba (w n) dec σs).comps j).rank
      ⟨0, by have := h1 (n + 1); omega⟩).val
      = rankShift ((S n).allRanksFam (heuristicFamily nba) nba (w n) dec σs)
          (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val := by
    simpa using hval
  simp only [List.get_eq_getElem, List.getElem_singleton]
  change ((((S n).finalStepFam (heuristicFamily nba) nba (w n) dec σs).comps j).rank
      ⟨0, _⟩).val ≤ ((((S n).comps j).rank ⟨0, _⟩).val)
  rw [hval']
  exact hle



lemma heuristicBreakpointProfileStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps j).Qt) (h0le : (s0.comps j).arity ≤ 1)
    (hA : ∀ n, u n ∈ nba.accept) (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k : ℕ) :
    ∃ i₀, ∀ n ≥ i₀,
      Soundness.profileEqk k
        (heuristicBreakpointProfileFrom nba dec σs s0 w j
          (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
            (fun n _ => hprt n) hrun m (Nat.zero_le m)) n)
        (heuristicBreakpointProfileFrom nba dec σs s0 w j
          (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
            (fun n _ => hprt n) hrun m (Nat.zero_le m)) (n + 1)) := by
  let S : ℕ → RawState Q (extSetup nba) := fun n =>
    RawState.runFam (heuristicFamily nba) nba dec σs s0 w n
  have hu : ∀ n, u n ∈ ((S n).comps j).Qt := fun n =>
    heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0 (fun m _ => hprt m) hrun n
      (Nat.zero_le n)
  have h1 : ∀ n, ((S n).comps j).arity = 1 := by
    intro n
    have hle : ∀ m, ((S m).comps j).arity ≤ 1 := by
      intro m
      induction m with
      | zero => simpa [S] using h0le
      | succ m ih =>
        rw [show S (m + 1) = (S m).finalStepFam (heuristicFamily nba) nba (w m) dec σs
          from rfl]
        exact heuristicBreakpointFinalStepArityLeOne nba (S m) (w m) j hbrk hprt_acc dec σs ih
    have hpos : 0 < ((S n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (S n).comps j) ⟨u n, hu n⟩
    exact le_antisymm (hle n) hpos
  let rAt : ℕ → ℕ := fun n =>
    (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val
  have hprof : ∀ n, heuristicBreakpointProfileFrom nba dec σs s0 w j hu n = [rAt n] := by
    intro n
    exact heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 n
  have hstepLE : ∀ n, Soundness.profileLEk k [rAt (n + 1)] [rAt n] := by
    intro n
    have h := heuristicBreakpointProfileLEk nba dec σs s0 w j hbrk hprt_acc h0 h0le
      hA hprt hrun k n
    rwa [hprof (n + 1), hprof n] at h
  have hrankLE : ∀ n, rAt (n + 1) ≤ rAt n := by
    intro n
    have h := hstepLE n
    unfold Soundness.profileLEk at h
    rw [Soundness.kcut_singleton, Soundness.kcut_singleton] at h
    rcases h with hlt | heq
    · exact le_of_lt (Soundness.profileLT_singleton.mp hlt)
    · exact le_of_eq (by simpa using heq)
  have hrle0 : ∀ n, rAt n ≤ rAt 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hrankLE n).trans ih
  have hbounded : ∀ i,
      (Soundness.kcut k [rAt i]).length ≤ max 1 (rAt 0) ∧
      ∀ r ∈ Soundness.kcut k [rAt i], r ≤ max 1 (rAt 0) + k := by
    intro i
    rw [Soundness.kcut_singleton]
    refine ⟨by simp, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    have := hrle0 i
    omega
  obtain ⟨i₀, hstab⟩ := Soundness.profile_stabilizes
    (fun n => [rAt n]) k (max 1 (rAt 0)) hstepLE hbounded
  refine ⟨i₀, ?_⟩
  intro n hn
  rw [hprof n, hprof (n + 1)]
  exact hstab n hn





lemma detRelocCompFamEqStandardOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) :
    s.relocCompFam p nba x j
      = standardRelocate (s.stepCompFam p nba x j)
          (s.WiFam p nba x j) (s.SnewFam p nba x j)
          (s.stepPool + j.val) (s.stepPool + σ.m)
          (by have := j.isLt; omega) (by omega) (by omega)
          (by
            rw [RawState.SnewFam]
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            exact hq.2 hq') := by
  rw [RawState.relocCompFam, RawState.relocCompStoreFam, hrule]
  simp only [deterministicComponentRule]

lemma detRelocPreSliceOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) :
    (s.relocCompFam p nba x j).toPreSlice
      = (s.stepCompFam p nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam p nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam p nba x j, s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [detRelocCompFamEqStandardOfRule p nba s x j hrule, toPreSlice_standardRelocate]


lemma detStepRankMonoOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (hmono : (s.comps j).RankMono) :
    (s.stepCompFam p nba x j).RankMono := by
  rw [RawState.stepCompFam, hrule]
  intro a b hab
  simp only [deterministicComponentRule, Fin.val_castLE]
  exact hmono a b hab

lemma detRelocPreSliceEntryRankLeOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (k : Fin (s.comps j).arity)
      (hk : k.val < (s.relocCompFam p nba x j).toPreSlice.length),
      q' ∈ ((s.relocCompFam p nba x j).toPreSlice[k.val]'hk).s ∧
      ((s.relocCompFam p nba x j).toPreSlice[k.val]'hk).r
        ≤ ((s.comps j).rank pos).val := by
  obtain ⟨k, hp, hple⟩ := existsReducedSuccLeOfMemSet nba (s.comps j) x pos hq htr
  let hb : s.poolSize + s.offset j + (s.comps j).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j
  let sc : MComponent Q s.stepPool :=
    deterministicComponentRule.step nba (s.comps j) x (s.offset j) s.stepPool hb
  have hstepEq : s.stepCompFam p nba x j = sc := by
    unfold RawState.stepCompFam
    rw [hrule]
  have hstepEntry : q' ∈ sc.sets k := by
    rw [show sc.sets k = (s.comps j).reducedSucc nba k x from rfl]
    exact hp
  have hstepLen : (s.stepCompFam p nba x j).toPreSlice.length = (s.comps j).arity := by
    rw [MComponent.toPreSlice_length]
    rw [hstepEq]; rfl
  have hscLen : sc.toPreSlice.length = (s.comps j).arity := by
    rw [MComponent.toPreSlice_length]
    rfl
  have hstepEntryPs : q' ∈ (sc.toPreSlice[k.val]'(by rw [hscLen]; exact k.isLt)).s := by
    rw [toPreSlice_getElem]
    change q' ∈ sc.sets k
    exact hstepEntry
  have hstepRank : (sc.toPreSlice[k.val]'(by rw [hscLen]; exact k.isLt)).r
      = ((s.comps j).rank k).val := by
    rw [toPreSlice_getElem]
    rfl
  have hlen : k.val < (s.relocCompFam p nba x j).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    have har : (s.relocCompFam p nba x j).arity = (s.comps j).arity + 1 := by
      rw [detRelocCompFamEqStandardOfRule p nba s x j hrule]
      simp only [standardRelocate]
      rw [show (s.stepCompFam p nba x j).arity = (s.comps j).arity from by
        rw [hstepEq]; rfl]
    rw [har]
    omega
  refine ⟨k, hlen, ?_, ?_⟩
  · simp only [detRelocPreSliceOfRule p nba s x j hrule, hstepEq]
    rw [List.getElem_append_left (by
      rw [List.length_map, MComponent.toPreSlice_length]
      exact k.isLt)]
    rw [List.getElem_map]
    exact ⟨hstepEntryPs, fun hqW => hqW.2 hprt⟩
  · simp only [detRelocPreSliceOfRule p nba s x j hrule, hstepEq]
    rw [List.getElem_append_left (by
      rw [List.length_map, MComponent.toPreSlice_length]
      exact k.isLt)]
    rw [List.getElem_map]
    rw [hstepRank]
    rcases Nat.lt_or_eq_of_le hple with hlt | heq
    · exact le_of_lt (hmono k pos hlt)
    · have hkEq : k = pos := Fin.ext heq
      subst hkEq
      exact le_rfl


lemma detRelocCompFamRankMonoOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (hmono : (s.comps j).RankMono) :
    (s.relocCompFam p nba x j).RankMono := by
  rw [detRelocCompFamEqStandardOfRule p nba s x j hrule]
  refine standardRelocate_rankMono _ _ _ _ _ _ _ _ _
    (detStepRankMonoOfRule p nba s x j hrule hmono) ?_
  intro k
  have := (s.stepCompFam p nba x j).rank k |>.isLt
  omega



lemma detPruneRankLeOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (l : Fin ((s.pruneCompFam p nba x dec j).slice).length),
      q' ∈ (((s.pruneCompFam p nba x dec j).slice).get l).s ∧
      (((s.pruneCompFam p nba x dec j).slice).get l).r ≤ ((s.comps j).rank pos).val := by
  obtain ⟨k, hk, hq'ps, hrps⟩ :=
    detRelocPreSliceEntryRankLeOfRule p nba s x j hrule pos hmono hq htr hprt
  let ps := (s.relocCompFam p nba x j).toPreSlice
  have hmonoPs : PreSliceRankMono ps :=
    MComponent.rankMono_toPreSlice _ (detRelocCompFamRankMonoOfRule p nba s x j hrule hmono)
  have hne : (ps[k.val]'hk).s.Nonempty := ⟨q', hq'ps⟩
  obtain ⟨e, he, hes, her⟩ := prune_survivor_rank_eq_of_rankMono ps
    (toPreSlice_pairwise_disjoint _) hmonoPs k.val hk hne
  have hq'e : q' ∈ e.s := by rw [hes]; exact hq'ps
  have he_pr : e ∈ (s.pruneCompFam p nba x dec j).slice := by
    simpa [ps, RawState.pruneCompFam] using he
  have her_le : e.r ≤ ((s.comps j).rank pos).val := by rw [her]; exact hrps
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he_pr
  refine ⟨⟨l, hl⟩, ?_, ?_⟩
  · rw [List.get_eq_getElem, hle]; exact hq'e
  · rw [List.get_eq_getElem, hle]; exact her_le


/-- The merged entry containing a pruned survivor's state has rank at most that
    survivor's rank. -/
lemma detMergedLeOfPrunedOfFamily [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {e : PreEntry Q} {q' : Q}
    (he : e ∈ (s.pruneCompFam (p) nba x dec i).slice)
    (hq' : q' ∈ e.s) :
    ∃ (j : Fin (s.mergedFam (p) nba x dec σs i).length),
      q' ∈ ((s.mergedFam (p) nba x dec σs i).get j).s ∧
      ((s.mergedFam (p) nba x dec σs i).get j).r ≤ e.r := by
  let pr := (s.pruneCompFam (p) nba x dec i).slice
  have hm : 0 < pr.length := List.length_pos_of_mem he
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he
  let lf : Fin pr.length := ⟨l, hl⟩
  let σm : MergeSpec pr (s.mKFam (p) nba x dec) :=
    σs.choose pr (s.mKFam (p) nba x dec)
      (s.greenFam (p) nba x dec) hm
  let slot : Fin (σm.grpMax + 1) := ⟨σm.grp lf, mergeSlotOf_lt_grpMax σm lf⟩
  have hmsEq : s.mergedFam (p) nba x dec σs i
      = mergeSlice pr σm := by
    rw [RawState.mergedPosFam s (p) nba x dec σs i hm]
  have hlenM : (s.mergedFam (p) nba x dec σs i).length
      = (mergeSlice pr σm).length := congrArg List.length hmsEq
  let jm : Fin (mergeSlice pr σm).length :=
    ⟨slot.val, by rw [mergeSlice_length]; exact slot.isLt⟩
  have hgetSlice : (mergeSlice pr σm).get jm = mergedEntry pr σm slot := by
    rw [List.get_eq_getElem]
    change (List.ofFn (mergedEntry pr σm))[jm.val] = mergedEntry pr σm slot
    rw [List.getElem_ofFn]
  let j : Fin (s.mergedFam (p) nba x dec σs i).length :=
    ⟨slot.val, by rw [hlenM]; exact jm.isLt⟩
  have hget : (s.mergedFam (p) nba x dec σs i).get j
      = mergedEntry pr σm slot := by
    simpa [hmsEq] using hgetSlice
  refine ⟨j, ?_, ?_⟩
  · rw [hget, mem_mergedEntry_s]
    have hpr : pr[lf] = e := by simpa [lf] using hle
    exact ⟨lf, rfl, by rw [hpr]; exact hq'⟩
  · rw [hget]
    have hle_rank : (mergedEntry pr σm slot).r ≤ pr[lf].r :=
      mergedEntry_rank_le_of_grp' σm lf slot rfl
    have hle_e : pr[lf].r = e.r := by
      simpa [lf] using congrArg PreEntry.r hle
    rw [hle_e] at hle_rank
    exact hle_rank


lemma detPruneMergedRankLeOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (m : Fin (s.mergedFam p nba x dec σs j).length),
      q' ∈ ((s.mergedFam p nba x dec σs j).get m).s ∧
      ((s.mergedFam p nba x dec σs j).get m).r ≤ ((s.comps j).rank pos).val := by
  obtain ⟨l, hq'e, hle⟩ := detPruneRankLeOfRule p nba s x j hrule dec pos hmono hq htr hprt
  have he : ((s.pruneCompFam p nba x dec j).slice).get l
      ∈ (s.pruneCompFam p nba x dec j).slice := List.get_mem _ l
  obtain ⟨m, hmem, hmle⟩ :=
    detMergedLeOfPrunedOfFamily p nba s x j dec σs he hq'e
  exact ⟨m, hmem, hmle.trans hle⟩




lemma detFinalStepTrackedRankLeOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (m : Fin (((s.finalStepFam p nba x dec σs).comps j).arity)),
      q' ∈ ((s.finalStepFam p nba x dec σs).comps j).sets m ∧
      (((s.finalStepFam p nba x dec σs).comps j).rank m).val ≤ ((s.comps j).rank pos).val := by
  obtain ⟨jm, hmem, hrank⟩ :=
    detPruneMergedRankLeOfRule p nba s x j hrule dec σs pos hmono hq htr hprt
  have hnod : (s.allRanksFam p nba x dec σs).Nodup :=
    RawState.allRanksFam_nodup p nba s x dec σs
  let m : Fin (((s.finalStepFam p nba x dec σs).comps j).arity) :=
    ⟨jm.val, by
      change jm.val < (s.mergedFam p nba x dec σs j).length
      exact jm.isLt⟩
  refine ⟨m, ?_, ?_⟩
  · change q' ∈ ((s.mergedFam p nba x dec σs j).get jm).s
    exact hmem
  · change (rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs j).get jm).r) ≤ ((s.comps j).rank pos).val
    exact (rankShift_le_self_of_nodup hnod _).trans hrank



lemma detFinalStepRankMonoOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hmono : (s.comps j).RankMono) :
    ((s.finalStepFam p nba x dec σs).comps j).RankMono := by
  have hreloc := detRelocCompFamRankMonoOfRule p nba s x j hrule hmono
  have hrelocPs : PreSliceRankMono (s.relocCompFam p nba x j).toPreSlice :=
    MComponent.rankMono_toPreSlice _ hreloc
  have hprune : PreSliceRankMono
      (s.pruneCompFam p nba x dec j).slice := by
    rw [RawState.pruneCompFam]
    exact prune_slice_rankMono_of_rankMono _
      (toPreSlice_pairwise_disjoint _) hrelocPs
  have hmerged : PreSliceRankMono (s.mergedFam p nba x dec σs j) := by
    by_cases hm : 0 < (s.pruneCompFam p nba x dec j).slice.length
    · rw [RawState.mergedPosFam s p nba x dec σs j hm]
      exact mergeSlice_rankMono _ hprune
    · rw [RawState.mergedNegFam s p nba x dec σs j hm]
      intro a b ha hb
      simp at ha
  exact finalCompCFam_rankMono p nba s x dec σs j hmerged


lemma detRunRankMonoOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) :
    ∀ n, ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).RankMono := by
  intro n
  induction n with
  | zero =>
    have har : ((RawState.initFam p.store nba σ).comps j).arity ≤ 1 := by
      simp [RawState.initFam]
    exact MComponent.rankMono_of_arity_le_one _ har
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact detFinalStepRankMonoOfRule p nba _ (w n) j hrule dec σs ih


lemma detRunRankNonincreaseOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt j) :
    ∃ r : ℕ → ℕ,
      (∀ n, ∃ k : Fin (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).arity),
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val) ∧
      ∀ n, r (n + 1) ≤ r n := by
  let S : ℕ → RawState Q σ := fun n =>
    RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n
  have hex : ∀ n, ∃ k : Fin ((S n).comps j).arity, u n ∈ ((S n).comps j).sets k :=
    fun n => (MComponent.mem_Qt (c := (S n).comps j)).mp (htrack n)
  let posOf : ∀ n, Fin ((S n).comps j).arity := fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((S n).comps j).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  let r : ℕ → ℕ := fun n => (((S n).comps j).rank (posOf n)).val
  refine ⟨r, fun n => ⟨posOf n, hposOf n, rfl⟩, ?_⟩
  intro n
  have hmono : ((S n).comps j).RankMono := by
    have := detRunRankMonoOfRule p nba dec σs w j hrule n
    simpa [S] using this
  obtain ⟨m, hmem, hrank⟩ := detFinalStepTrackedRankLeOfRule p nba (S n) (w n) j hrule dec σs
    (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1))
  have hmeq : m = posOf (n + 1) := by
    by_contra hne
    have hdisj := ((S (n + 1)).comps j).disjoint m (posOf (n + 1)) hne
    exact (Set.disjoint_left.mp hdisj hmem) (hposOf (n + 1))
  have hrank' : (((S (n + 1)).comps j).rank (posOf (n + 1))).val
      ≤ (((S n).comps j).rank (posOf n)).val := by
    simpa [hmeq, S] using hrank
  exact hrank'



/-- The deterministic-tuple rank attached to the tracked run is eventually
    constant. -/
lemma detRunRankEventuallyConstantOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt j) :
    ∃ r : ℕ → ℕ, ∃ N : ℕ,
      (∀ n, ∃ k : Fin (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).arity),
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val) ∧
      ∀ n ≥ N, r (n + 1) = r n := by
  obtain ⟨r, hr, hmono⟩ := detRunRankNonincreaseOfRule p nba dec σs w j hrule htrack hrun hprt
  obtain ⟨N, hN⟩ := eventually_constant_of_nonincreasing r hmono
  exact ⟨r, N, hr, hN⟩
/-- If a rank below `r` is present in `ranks` but absent from `ranks'`, and
    every `ranks'` element below `r` is also in `ranks`, then the dense count of
    `ranks'` below `r` is strictly smaller. -/
lemma rankShift_lt_of_mem_not_mem {ranks ranks' : List ℕ} {r k : ℕ}
    (hnod : ranks.Nodup) (hnod' : ranks'.Nodup)
    (hkr : k < r) (hk : k ∈ ranks) (hk' : k ∉ ranks')
    (hsub : ∀ x, x ∈ ranks' → x < r → x ∈ ranks) :
    rankShift ranks' r < rankShift ranks r := by
  unfold rankShift
  let p : ℕ → Bool := fun x => decide (x < r)
  have hfilt_sub : (ranks'.filter p).toFinset ⊆ (ranks.filter p).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_filter] at hx ⊢
    exact ⟨hsub x hx.1 (by simpa [p] using of_decide_eq_true hx.2), hx.2⟩
  have hk_old : k ∈ ranks.filter p := by
    rw [List.mem_filter]
    exact ⟨hk, by simp [p, hkr]⟩
  have hk_new : k ∉ ranks'.filter p := by
    rw [List.mem_filter]
    exact fun h => hk' h.1
  have hproper : (ranks'.filter p).toFinset ⊂ (ranks.filter p).toFinset := by
    refine ssubset_iff_subset_ne.mpr ⟨hfilt_sub, ?_⟩
    intro heq
    have : k ∈ (ranks'.filter p).toFinset := by
      rw [heq]
      exact List.mem_toFinset.mpr hk_old
    exact hk_new (List.mem_toFinset.mp this)
  have hcard := Finset.card_lt_card hproper
  rw [List.toFinset_card_of_nodup (hnod'.filter p),
    List.toFinset_card_of_nodup (hnod.filter p)] at hcard
  exact hcard


/-- The flattened ranks of all current component positions. -/
noncomputable def RawState.currentRanks (s : RawState Q σ) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.comps i).toPreSlice.map (·.r)).flatten

/-- Current component ranks are duplicate-free: ranks are injective inside each
    component and globally disjoint across components. -/
lemma currentRanks_nodup (s : RawState Q σ) :
    s.currentRanks.Nodup := by
  rw [RawState.currentRanks, List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact toPreSlice_ranks_nodup _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_left]
    intro r hr hs
    have hi' : i < σ.m := by simpa using hi
    have hj' : j < σ.m := by simpa using hj
    let ii : Fin σ.m := ⟨i, hi'⟩
    let jj : Fin σ.m := ⟨j, hj'⟩
    have hri : r ∈ ((s.comps ii).toPreSlice.map (·.r)) := by simpa [ii] using hr
    have hrj : r ∈ ((s.comps jj).toPreSlice.map (·.r)) := by simpa [jj] using hs
    obtain ⟨e, he, her⟩ := List.mem_map.mp hri
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
    obtain ⟨e', he', her'⟩ := List.mem_map.mp hrj
    obtain ⟨k', hk', hek'⟩ := List.mem_iff_getElem.mp he'
    let ki : Fin (s.comps ii).arity := ⟨k, by simpa using hk⟩
    let kj : Fin (s.comps jj).arity := ⟨k', by simpa using hk'⟩
    have hkval : ((s.comps ii).rank ki).val = r := by
      rw [← her, ← hek, toPreSlice_getElem]
    have hkval' : ((s.comps jj).rank kj).val = r := by
      rw [← her', ← hek', toPreSlice_getElem]
    have hne : ii ≠ jj := by
      intro h
      have hvals : i = j := by simpa [ii, jj] using congrArg Fin.val h
      omega
    have heq : (s.comps ii).rank ki = (s.comps jj).rank kj :=
      Fin.ext (hkval.trans hkval'.symm)
    exact (Set.disjoint_left.mp (s.rank_disjoint ii jj hne) (Set.mem_range_self _))
      ⟨kj, heq.symm⟩



/-- Every current component rank is below the current pool size. -/
lemma currentRanks_lt_poolSize (s : RawState Q σ) {r : ℕ}
    (hr : r ∈ s.currentRanks) : r < s.poolSize := by
  rw [RawState.currentRanks, List.mem_flatten] at hr
  obtain ⟨l, hl, hrl⟩ := hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨e, he, her⟩ := List.mem_map.mp hrl
  obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
  rw [← her, ← hek, toPreSlice_getElem]
  exact (s.comps i).rank ⟨k, by simpa using hk⟩ |>.isLt
/-- The sum of tuple arities is the raw offset total. -/
lemma sum_arities_eq_rawOffsetNatOf {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) :
    ∀ n (hn : n ≤ σ.m),
      (∑ i : Fin n, (comps ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).arity)
        = rawOffsetNatOf comps n hn := by
  intro n
  induction n with
  | zero => intro hn; simp [rawOffsetNatOf]
  | succ n ih =>
    intro hn
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hn)]
    rfl

/-- The flattened current rank list has length equal to the raw total arity. -/
lemma currentRanks_length_eq_totalArity {σ : ModularSetup Q} (s : RawState Q σ) :
    s.currentRanks.length = s.totalArity := by
  rw [RawState.currentRanks, List.length_flatten]
  have hmap : (List.ofFn fun i : Fin σ.m => (s.comps i).toPreSlice.map (·.r)).map List.length
      = List.ofFn fun i : Fin σ.m => (s.comps i).arity := by
    rw [List.ofFn_eq_map, List.map_map]
    conv_rhs => rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    simp [MComponent.toPreSlice_length]
  rw [hmap, List.sum_ofFn]
  exact sum_arities_eq_rawOffsetNatOf (s.comps) σ.m le_rfl


/-- A family transition's pool size equals its total arity: both are the sum of
    the merged tuple lengths. -/
lemma finalStepFam_poolSize_eq_totalArity [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.finalStepFam p nba x dec σs).poolSize
      = (s.finalStepFam p nba x dec σs).totalArity := by
  have hpool : (s.finalStepFam p nba x dec σs).poolSize
      = ∑ i : Fin σ.m, (s.mergedFam p nba x dec σs i).length := by
    rw [show (s.finalStepFam p nba x dec σs).poolSize
        = (s.allRanksFam p nba x dec σs).length from rfl]
    rw [RawState.allRanksFam, List.length_flatten, List.map_ofFn, List.sum_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, List.length_map]
  have htot : (s.finalStepFam p nba x dec σs).totalArity
      = ∑ i : Fin σ.m, (s.mergedFam p nba x dec σs i).length := by
    rw [show (s.finalStepFam p nba x dec σs).totalArity
        = rawOffsetNatOf (fun i => s.finalCompCFam p nba x dec σs i) σ.m le_rfl
          from rfl]
    rw [← sum_arities_eq_rawOffsetNatOf (fun i => s.finalCompCFam p nba x dec σs i)
      σ.m le_rfl]
    rfl
  rw [hpool, htot]

/-- The family initial state's pool size equals its total arity. -/
lemma initFam_poolSize_eq_totalArity (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) :
    (RawState.initFam p.store nba σ).poolSize
      = (RawState.initFam p.store nba σ).totalArity := by
  have htot : (RawState.initFam p.store nba σ).totalArity
      = ∑ _i : Fin σ.m, 1 := by
    rw [show (RawState.initFam p.store nba σ).totalArity
        = rawOffsetNatOf (fun i => (RawState.initFam p.store nba σ).comps i)
            σ.m le_rfl from rfl]
    rw [← sum_arities_eq_rawOffsetNatOf
      (fun i => (RawState.initFam p.store nba σ).comps i) σ.m le_rfl]
    simp [RawState.initFam]
  rw [htot]
  simp [RawState.initFam]

/-- Along a family run the pool size equals the total arity at every step. -/
lemma runFam_poolSize_eq_totalArity [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).poolSize
      = (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).totalArity := by
  intro n
  induction n with
  | zero => exact initFam_poolSize_eq_totalArity p nba
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact finalStepFam_poolSize_eq_totalArity p nba _ (w n) dec σs

/-- Under the dense-pool invariant `poolSize = totalArity`, the flattened
    current ranks are exactly `0 … poolSize-1`, so `rankShift` fixes every
    rank below the pool size. -/
lemma currentRanks_rankShift_self (s : RawState Q σ)
    (hpool : s.poolSize = s.totalArity) {r : ℕ} (hr : r < s.poolSize) :
    rankShift s.currentRanks r = r := by
  have hnod := currentRanks_nodup s
  have hcard : s.currentRanks.toFinset.card = s.poolSize := by
    rw [List.toFinset_card_of_nodup hnod, currentRanks_length_eq_totalArity, hpool]
  have hsub : s.currentRanks.toFinset ⊆ Finset.range s.poolSize := by
    intro x hx
    exact Finset.mem_range.mpr
      (currentRanks_lt_poolSize s (List.mem_toFinset.mp hx))
  have heq : s.currentRanks.toFinset = Finset.range s.poolSize := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard]
  have hfilter : (s.currentRanks.filter (fun x => decide (x < r))).toFinset
      = Finset.range r := by
    rw [List.toFinset_filter, heq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hxr⟩
      exact of_decide_eq_true hxr
    · intro hx
      exact ⟨lt_trans hx hr, decide_eq_true hx⟩
  rw [rankShift, ← List.toFinset_card_of_nodup (hnod.filter _), hfilter, Finset.card_range]

/-- Under the dense-pool invariant, every rank below the pool size occurs in
    the flattened current ranks. -/
lemma currentRanks_dense (s : RawState Q σ)
    (hpool : s.poolSize = s.totalArity) :
    ∀ x < s.poolSize, x ∈ s.currentRanks := by
  intro x hx
  have hnod := currentRanks_nodup s
  have hcard : s.currentRanks.toFinset.card = s.poolSize := by
    rw [List.toFinset_card_of_nodup hnod, currentRanks_length_eq_totalArity, hpool]
  have hsub : s.currentRanks.toFinset ⊆ Finset.range s.poolSize := by
    intro y hy
    exact Finset.mem_range.mpr
      (currentRanks_lt_poolSize s (List.mem_toFinset.mp hy))
  have heq : s.currentRanks.toFinset = Finset.range s.poolSize := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard]
  exact List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hx)

/-- **Dense-rank counting excludes red ranks below a stable rank:** a rank
    `k < R` present in the current rank pool but absent from the next rank pool
    contradicts the density of both pools when `R` is below both pool sizes. -/
lemma no_red_below_of_dense (s s' : RawState Q σ)
    (hs : s.poolSize = s.totalArity) (hs' : s'.poolSize = s'.totalArity)
    {R k : ℕ} (hR : R < s.poolSize) (hR' : R < s'.poolSize)
    (hkR : k < R) (hk : k ∈ s.currentRanks) (hk' : k ∉ s'.currentRanks) :
    False := by
  have hsub : ∀ x ∈ s'.currentRanks, x < R → x ∈ s.currentRanks := by
    intro x _ hxR
    exact currentRanks_dense s hs x (lt_trans hxR hR)
  have hlt := rankShift_lt_of_mem_not_mem (currentRanks_nodup s)
    (currentRanks_nodup s') hkR hk hk' hsub
  rw [currentRanks_rankShift_self s hs hR,
    currentRanks_rankShift_self s' hs' hR'] at hlt
  exact lt_irrefl R hlt

/-- A natural occurring in a component's pre-slice ranks is one of its rank
    values. -/
lemma mem_rankSet_of_mem_ranks {poolSize : ℕ} {c : MComponent Q poolSize} {k : ℕ}
    (hk : k ∈ c.toPreSlice.map (·.r)) (hpool : k < poolSize) :
    (⟨k, hpool⟩ : Fin poolSize) ∈ c.rankSet := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hk
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact Set.mem_range.mpr ⟨j, Fin.ext her⟩

/-- A relocated rank below the old pool size is an old component rank: fresh
    step and relocation ranks always start at the old pool size. -/
lemma relocCompFam_rank_origin (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {r : ℕ}
    (hsp : s.poolSize ≤ s.stepPool)
    (hr : r ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r))
    (hpool : r < s.poolSize) :
    r ∈ (s.comps i).toPreSlice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  have hreloc := (p.component.ruleOf i).relocateStore_rank_old_or_fresh
    (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) j
  rcases hreloc with hold | hfresh
  · obtain ⟨k, hk⟩ := hold
    have hkr : ((s.stepCompFam p nba x i).rank k).val = r := hk.trans her
    simp only [RawState.stepCompFam] at hkr
    have hstep := (p.component.ruleOf i).step_rank_old_or_fresh nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) k
    rcases hstep with hold' | hfresh'
    · obtain ⟨l, hl⟩ := hold'
      have hlr : ((s.comps i).rank l).val = r := hl.trans hkr
      rw [← hlr]
      exact MComponent.mem_ranks_toPreSlice (s.comps i) l
    · obtain ⟨hb, _⟩ := hfresh'
      omega
  · have hr_eq : r = s.stepPool + i.val := by
      rw [← her]
      exact hfresh
    omega

/-- A pruned rank below the old pool size is an old component rank. -/
lemma pruneCompFam_rank_origin [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (hsp : s.poolSize ≤ s.stepPool)
    (hr : r ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r))
    (hpool : r < s.poolSize) :
    r ∈ (s.comps i).toPreSlice.map (·.r) :=
  relocCompFam_rank_origin p nba s x i hsp
    (prune_slice_ranks_subset _ (dec := dec) r hr) hpool

/-- Red membership for the heuristic family reduces to a prune-red rank of one
    of its tuples (all three rules use the prune red set). -/
lemma heuristicRedFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ} :
    k ∈ s.redFam (heuristicFamily nba) nba x dec ↔
      ∃ i, k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
  rw [RawState.redFam]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases heuristicFamily_ruleOf_cases nba i with h | h | ⟨hacc, h⟩
    · rw [h] at hi
      exact hi
    · rw [h] at hi
      exact hi
    · rw [h] at hi
      exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases heuristicFamily_ruleOf_cases nba i with h | h | ⟨hacc, h⟩
    · rw [h]
      exact hi
    · rw [h]
      exact hi
    · rw [h]
      exact hi

/-- A red rank of a heuristic-family step disappears from the next raw merged
    rank pool: merged ranks come from pruned ranks, and relocated rank pools of
    distinct tuples are disjoint. -/
lemma heuristicRedFam_not_mem_allRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {k : ℕ}
    (hred : k ∈ s.redFam (heuristicFamily nba) nba x dec) :
    k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  obtain ⟨i, hi⟩ := (heuristicRedFam nba s x dec).mp hred
  have hreloc_i : k ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) :=
    prune_red_mem_input_ranks (ps := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) hi
  have hnot_i : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    ((red_iff _ k).mp hi).2
  have hklt_i : k < s.stepPool + (extSetup nba).m := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hreloc_i
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval : ((s.relocCompFam (heuristicFamily nba) nba x i).rank j).val = k := her
    have := ((s.relocCompFam (heuristicFamily nba) nba x i).rank j).isLt
    omega
  intro hk
  rw [RawState.allRanksFam, List.mem_flatten] at hk
  obtain ⟨l, hl, hkl⟩ := hk
  obtain ⟨i', rfl⟩ := List.mem_ofFn.mp hl
  have hpr : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i').slice.map (·.r) :=
    RawState.mergedRanksSubsetFam s (heuristicFamily nba) nba x dec σs i' k hkl
  have hreloc_i' : k ∈ (s.relocCompFam (heuristicFamily nba) nba x i').toPreSlice.map (·.r) :=
    prune_slice_ranks_subset _ (dec := dec) k hpr
  have hklt_i' : k < s.stepPool + (extSetup nba).m := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hreloc_i'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    have hval : ((s.relocCompFam (heuristicFamily nba) nba x i').rank j).val = k := her
    have := ((s.relocCompFam (heuristicFamily nba) nba x i').rank j).isLt
    omega
  have hii : i' = i := by
    by_contra hne
    have hdisj := RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (fun i j hij => s.rank_disjoint i j hij)) i' i hne
    exact (Set.disjoint_left.mp hdisj
      (mem_rankSet_of_mem_ranks hreloc_i' hklt_i'))
      (mem_rankSet_of_mem_ranks hreloc_i hklt_i)
  exact hnot_i (hii ▸ hpr)

/-- A nodup natural list whose dense rank count at `R` is `R` contains every
    value below `R`. -/
lemma mem_lt_of_rankShift_self {l : List ℕ} (hnod : l.Nodup) {R : ℕ}
    (hR : rankShift l R = R) :
    ∀ k < R, k ∈ l := by
  have hnodf : (l.filter (fun x => decide (x < R))).Nodup := hnod.filter _
  have hcard : (l.filter (fun x => decide (x < R))).toFinset.card = R := by
    rw [List.toFinset_card_of_nodup hnodf]
    exact hR
  have hsub : (l.filter (fun x => decide (x < R))).toFinset ⊆ Finset.range R := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact Finset.mem_range.mpr (of_decide_eq_true hx.2)
  have heq : (l.filter (fun x => decide (x < R))).toFinset = Finset.range R := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard]
  intro k hk
  have hmem : k ∈ (l.filter (fun x => decide (x < R))).toFinset := by
    rw [heq]
    exact Finset.mem_range.mpr hk
  exact (List.mem_filter.mp (List.mem_toFinset.mp hmem)).1

/-- **Stable tracked rank forces the survivor rank:** if the tracked position's
    rank equals `R` both before and after a deterministic step, then the pruned
    survivor carrying the tracked successor has rank exactly `R`. -/
lemma detStablePruneRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {u u' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hpos : u ∈ (s.comps j).sets pos) (htr : nba.Tr u x u')
    (hprt : u' ∈ (extSetup nba).prt j)
    (R : ℕ) (hR : ((s.comps j).rank pos).val = R)
    (pos' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity)
    (hpos' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets pos')
    (hR' : (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).rank pos').val = R) :
    ∃ (l : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.length)),
      u' ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).s ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).r = R := by
  obtain ⟨l, hlmem, hlq⟩ :=
    detPruneRankLeOfRule (heuristicFamily nba) nba s x j hrule dec pos hmono hpos htr hprt
  obtain ⟨m, hmmem, hmq⟩ :=
    detMergedLeOfPrunedOfFamily (heuristicFamily nba) nba s x j dec σs
      (List.get_mem _ l) hlmem
  let m' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity :=
    ⟨m.val, by
      change m.val < (s.mergedFam (heuristicFamily nba) nba x dec σs j).length
      exact m.isLt⟩
  have hmem' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets m' := by
    simp only [RawState.finalStepFam, RawState.finalCompCFam]
    exact hmmem
  have hm'eq : m' = pos' := by
    by_contra hne
    have hdisj := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).disjoint m' pos' hne
    exact (Set.disjoint_left.mp hdisj hmem') hpos'
  have hrankEq : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    rw [← hR', ← hm'eq]
    rfl
  have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs
  have hshift_le : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r
        ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r :=
    rankShift_le_self_of_nodup hnod _
  have hqle : ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).r ≤ R := by
    rw [← hR]
    exact hlq
  have hmle : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r ≤ R :=
    le_trans hmq hqle
  have hy : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    omega
  have hq : ((s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.get l).r = R := by
    omega
  exact ⟨l, hlmem, hq⟩

/-- **Stable tracked rank yields raw rank density:** under the hypotheses of
    `detStablePruneRank`, every rank at most `R` occurs in the step's raw merged
    rank pool. -/
lemma detStableAllRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {u u' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hpos : u ∈ (s.comps j).sets pos) (htr : nba.Tr u x u')
    (hprt : u' ∈ (extSetup nba).prt j)
    (R : ℕ) (hR : ((s.comps j).rank pos).val = R)
    (pos' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity)
    (hpos' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets pos')
    (hR' : (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).rank pos').val = R) :
    ∀ k ≤ R, k ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  obtain ⟨l, hlmem, hlR⟩ :=
    detStablePruneRank nba s x j hrule dec σs pos hmono hpos htr hprt R hR pos' hpos' hR'
  obtain ⟨m, hmmem, hmq⟩ :=
    detMergedLeOfPrunedOfFamily (heuristicFamily nba) nba s x j dec σs
      (List.get_mem _ l) hlmem
  let m' : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity :=
    ⟨m.val, by
      change m.val < (s.mergedFam (heuristicFamily nba) nba x dec σs j).length
      exact m.isLt⟩
  have hmem' : u' ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).sets m' := by
    simp only [RawState.finalStepFam, RawState.finalCompCFam]
    exact hmmem
  have hm'eq : m' = pos' := by
    by_contra hne
    have hdisj := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).disjoint m' pos' hne
    exact (Set.disjoint_left.mp hdisj hmem') hpos'
  have hrankEq : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    rw [← hR', ← hm'eq]
    rfl
  have hmle : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r ≤ R := by
    exact hmq.trans (by rw [hlR])
  have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs
  have hshift_le : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r
        ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r :=
    rankShift_le_self_of_nodup hnod _
  have hy : ((s.mergedFam (heuristicFamily nba) nba x dec σs j).get m).r = R := by
    omega
  have hRshift : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) R = R := by
    rw [← hy]
    rw [← hy] at hrankEq
    exact hrankEq
  have hRmem : R ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
    rw [← hy]
    exact RawState.memAllRanksGetFam s (heuristicFamily nba) nba x dec σs j m
  have hdense := mem_lt_of_rankShift_self hnod hRshift
  intro k hk
  rcases lt_or_eq_of_le hk with hklt | rfl
  · exact hdense k hklt
  · exact hRmem


/-- Along a family run, the current pool never exceeds the step pool. -/
lemma runFam_poolSize_le_stepPool {σ : ModularSetup Q} [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).poolSize
      ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).stepPool := by
  intro n
  induction n with
  | zero =>
    simp [RawState.initFam]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact Nat.le_add_right _ _


/-- The heuristic family's run started from its canonical initial state. -/
noncomputable def heuristicRun [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) : ℕ → RawState Q (extSetup nba) :=
  fun n => RawState.runFam (heuristicFamily nba) nba dec σs
    (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n

@[simp] lemma heuristicRun_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    heuristicRun nba dec σs w 0
      = RawState.initFam (heuristicFamily nba).store nba (extSetup nba) := rfl

@[simp] lemma heuristicRun_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    heuristicRun nba dec σs w (n + 1)
      = (heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
          nba (w n) dec σs := rfl

/-- **Deterministic red-event elimination:** once the tracked deterministic
    rank is constant, every red rank of the global family at a step is strictly
    above that rank.  Red ranks vanish from the next raw rank pool, while the
    stable tracked rank forces all raw ranks up to it to be present. -/
lemma detRunRedRankGtOfStable [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    {N : ℕ} (hN : ∀ n ≥ N, r (n + 1) = r n)
    {n : ℕ} (hn : N ≤ n) {k : ℕ}
    (hred : k ∈ (heuristicRun nba dec σs w n).redFam (heuristicFamily nba) nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hex : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k :=
    fun n => (MComponent.mem_Qt (c := (heuristicRun nba dec σs w n).comps j)).mp (htrack n)
  let posOf : ∀ n, Fin ((heuristicRun nba dec σs w n).comps j).arity :=
    fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  have hrpos : ∀ n, r n = (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val := by
    intro n
    obtain ⟨k, hk, hrk⟩ := hr n
    have hkpos : k = posOf n := by
      by_contra hne
      have hdisj := ((heuristicRun nba dec σs w n).comps j).disjoint k (posOf n) hne
      exact (Set.disjoint_left.mp hdisj hk) (hposOf n)
    rw [hrk, hkpos]
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val = r n :=
    (hrpos n).symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank
      (posOf (n + 1))).val = r n := by
    rw [← hrpos (n + 1), hN n hn]
  have hall := detStableAllRanks nba (heuristicRun nba dec σs w n) (w n) j hrule dec σs
    (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1)) (r n) hR
    (posOf (n + 1)) (by simpa [heuristicRun] using hposOf (n + 1)) hR'
  exact heuristicRedFam_not_mem_allRanks nba (heuristicRun nba dec σs w n) (w n) dec σs
    hred (hall k hkR)

/-- **Stable deterministic green witness:** once the tracked deterministic rank
    is constant, an accepting tracked successor makes that rank a green event of
    the global family at the step. -/
lemma detRunGreenMemOfSuccAccept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    {N : ℕ} (hN : ∀ n ≥ N, r (n + 1) = r n)
    {n : ℕ} (hn : N ≤ n) (hacc : u (n + 1) ∈ nba.accept) :
    r n ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  have hex : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k :=
    fun n => (MComponent.mem_Qt (c := (heuristicRun nba dec σs w n).comps j)).mp (htrack n)
  let posOf : ∀ n, Fin ((heuristicRun nba dec σs w n).comps j).arity :=
    fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  have hrpos : ∀ n, r n = (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val := by
    intro n
    obtain ⟨k, hk, hrk⟩ := hr n
    have hkpos : k = posOf n := by
      by_contra hne
      have hdisj := ((heuristicRun nba dec σs w n).comps j).disjoint k (posOf n) hne
      exact (Set.disjoint_left.mp hdisj hk) (hposOf n)
    rw [hrk, hkpos]
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank (posOf n)).val = r n :=
    (hrpos n).symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank
      (posOf (n + 1))).val = r n := by
    rw [← hrpos (n + 1), hN n hn]
  obtain ⟨l, hlmem, hlR⟩ := detStablePruneRank nba (heuristicRun nba dec σs w n) (w n)
    j hrule dec σs (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1)) (r n) hR
    (posOf (n + 1)) (by simpa [heuristicRun] using hposOf (n + 1)) hR'
  rw [RawState.greenFam]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hrule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba) nba (w n)
    dec j).slice.get l, List.get_mem _ l, hlR, u (n + 1), hlmem, hacc⟩

/-- A dominating rank below the empty-event sentinel is a genuine event. -/
lemma mKFam_mem_events_of_le [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {R : ℕ}
    (hle : s.mKFam p nba x dec ≤ R)
    (hR : R < s.stepPool + σ.m + 1) :
    s.mKFam p nba x dec ∈ s.eventsFam p nba x dec := by
  classical
  unfold RawState.mKFam at hle ⊢
  by_cases hne : (s.eventsFam p nba x dec).Nonempty
  · rw [dite_eq_left hne]
    exact Nat.sInf_mem hne
  · rw [dite_eq_right hne] at hle
    omega

/-- **Deterministic event-green condition:** if an accepting run is tracked in a
    deterministic tuple and its attached rank is eventually constant, then the
    minimal infinitely-often dominating rank is green whenever it occurs. -/
lemma detEventGreenOfStable [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    {N : ℕ} (hN : ∀ n ≥ N, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  let R : ℕ := r N
  have hrconst : ∀ n ≥ N, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hN n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M
    obtain ⟨m, hmM, hacc⟩ := hinf (max M N + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnN : N ≤ m - 1 := by omega
    have h := detRunGreenMemOfSuccAccept nba dec σs w j hrule htrack hrun hprt hr hN hnN hacc
    rwa [hrconst (m - 1) hnN] at h
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM, hle⟩ := hRfreq (max M N)
    have hdomn : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec :=
      hM n (le_trans (le_max_left _ _) hnM)
    omega
  refine Filter.eventually_atTop.2 ⟨N, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n
  have hRpool : R < (heuristicRun nba dec σs w n).poolSize := by
    rw [← hrn, hrpos]
    exact (((heuristicRun nba dec σs w n).comps j).rank pos).isLt
  have hstep_le : (heuristicRun nba dec σs w n).poolSize
      ≤ (heuristicRun nba dec σs w n).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
  have hRlt : R < (heuristicRun nba dec σs w n).stepPool + (extSetup nba).m + 1 := by
    omega
  have hmemKF : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec :=
    mKFam_mem_events_of_le (heuristicFamily nba) nba (heuristicRun nba dec σs w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := detRunRedRankGtOfStable nba dec σs w j hrule htrack hrun hprt hr hN hn hrred
    omega

/-- **Deterministic event-green from tracking alone:** a tracked accepting run
    in a deterministic tuple satisfies the event-green condition for any rank
    that is eventually a lower bound of the dominating rank. -/
lemma detEventGreenOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  obtain ⟨r, N, hr, hN⟩ :=
    detRunRankEventuallyConstantOfRule (heuristicFamily nba) nba dec σs w j hrule htrack hrun hprt
  exact detEventGreenOfStable nba dec σs w j hrule htrack hrun hinf hprt
    (by simpa [heuristicRun] using hr) hN hdom

/-- A sequence that is non-increasing from `N` on is eventually constant. -/
lemma eventually_constant_of_nonincreasing_from {r : ℕ → ℕ} {N : ℕ}
    (h : ∀ n ≥ N, r (n + 1) ≤ r n) :
    ∃ M ≥ N, ∀ n ≥ M, r (n + 1) = r n := by
  let r' : ℕ → ℕ := fun m => r (N + m)
  have h' : ∀ m, r' (m + 1) ≤ r' m := by
    intro m
    have e1 : N + (m + 1) = m + N + 1 := by omega
    have e2 : N + m = m + N := by omega
    simpa [r', e1, e2] using h (m + N) (by omega)
  obtain ⟨M, hM⟩ := eventually_constant_of_nonincreasing r' h'
  refine ⟨M + N, by omega, ?_⟩
  intro n hn
  have h1 : r' ((n - N) + 1) = r' (n - N) := hM (n - N) (by omega)
  have h2 : N + ((n - N) + 1) = n + 1 := by omega
  have h3 : N + (n - N) = n := by omega
  simpa [r', h2, h3] using h1

/-- **From-`N` deterministic rank chain:** if the tracked run is known to stay
    in the tuple only from `N` on, the attached rank is still non-increasing
    from `N` on. -/
lemma detRunRankNonincreaseFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ r : ℕ → ℕ,
      (∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val) ∧
      ∀ n ≥ N, r (n + 1) ≤ r n := by
  have hex : ∀ n, N ≤ n → ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k :=
    fun n hn => (MComponent.mem_Qt (c := (heuristicRun nba dec σs w n).comps j)).mp (htrack n hn)
  let posOf : ∀ n, N ≤ n → Fin ((heuristicRun nba dec σs w n).comps j).arity :=
    fun n hn => Classical.choose (hex n hn)
  have hposOf : ∀ n (hn : N ≤ n),
      u n ∈ ((heuristicRun nba dec σs w n).comps j).sets (posOf n hn) :=
    fun n hn => Classical.choose_spec (hex n hn)
  let r : ℕ → ℕ := fun n =>
    if hn : N ≤ n then (((heuristicRun nba dec σs w n).comps j).rank (posOf n hn)).val else 0
  have hr : ∀ n (hn : N ≤ n),
      r n = (((heuristicRun nba dec σs w n).comps j).rank (posOf n hn)).val := by
    intro n hn
    simp only [r, dite_eq_left hn]
  refine ⟨r, ?_, ?_⟩
  · intro n hn
    exact ⟨posOf n hn, hposOf n hn, hr n hn⟩
  · intro n hn
    have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
      have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
      simpa [heuristicRun] using this
    obtain ⟨m, hmem, hrank⟩ :=
      detFinalStepTrackedRankLeOfRule (heuristicFamily nba) nba (heuristicRun nba dec σs w n)
        (w n) j hrule dec σs (posOf n hn) hmono (hposOf n hn) (hrun n) (hprt (n + 1) (by omega))
    have hmeq : m = posOf (n + 1) (by omega) := by
      by_contra hne
      have hdisj := ((heuristicRun nba dec σs w (n + 1)).comps j).disjoint m
        (posOf (n + 1) (by omega)) hne
      exact (Set.disjoint_left.mp hdisj hmem) (hposOf (n + 1) (by omega))
    rw [hr (n + 1) (by omega), hr n hn]
    simpa [hmeq, heuristicRun] using hrank

/-- **From-`N` rank stabilization:** a tracked deterministic run has an
    eventually constant attached rank on its tracked tail. -/
lemma detRunRankEventuallyConstantFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ r : ℕ → ℕ, ∃ N' ≥ N,
      (∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val) ∧
      ∀ n ≥ N', r (n + 1) = r n := by
  obtain ⟨r, hr, hmono⟩ :=
    detRunRankNonincreaseFromOfRule nba dec σs w j hrule N htrack hrun hprt
  obtain ⟨N', hN', hconst⟩ := eventually_constant_of_nonincreasing_from hmono
  exact ⟨r, N', hN', hr, hconst⟩

/-- **From-`N` red-event elimination:** on the tracked tail of a deterministic
    tuple, every red rank is strictly above the stable tracked rank. -/
lemma detRunRedRankGtFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) {k : ℕ}
    (hred : k ∈ (heuristicRun nba dec σs w n).redFam (heuristicFamily nba) nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n hnN
  obtain ⟨pos', hpos', hrpos'⟩ := hr (n + 1) (by omega)
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank pos).val = r n := hrpos.symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank pos').val = r n := by
    rw [← hrpos', hconst n hn]
  have hall := detStableAllRanks nba (heuristicRun nba dec σs w n) (w n) j hrule dec σs
    pos hmono hpos (hrun n) (hprt (n + 1) (by omega)) (r n) hR pos' hpos' hR'
  exact heuristicRedFam_not_mem_allRanks nba (heuristicRun nba dec σs w n) (w n) dec σs
    hred (hall k hkR)

/-- **From-`N` green witness:** on the tracked tail of a deterministic tuple, an
    accepting tracked successor makes the stable rank a green event. -/
lemma detRunGreenMemFromOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) (hacc : u (n + 1) ∈ nba.accept) :
    r n ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n hnN
  obtain ⟨pos', hpos', hrpos'⟩ := hr (n + 1) (by omega)
  have hmono : ((heuristicRun nba dec σs w n).comps j).RankMono := by
    have := detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w j hrule n
    simpa [heuristicRun] using this
  have hR : (((heuristicRun nba dec σs w n).comps j).rank pos).val = r n := hrpos.symm
  have hR' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank pos').val = r n := by
    rw [← hrpos', hconst n hn]
  obtain ⟨l, hlmem, hlR⟩ := detStablePruneRank nba (heuristicRun nba dec σs w n) (w n)
    j hrule dec σs pos hmono hpos (hrun n) (hprt (n + 1) (by omega)) (r n) hR pos' hpos' hR'
  rw [RawState.greenFam]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hrule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba) nba (w n)
    dec j).slice.get l, List.get_mem _ l, hlR, u (n + 1), hlmem, hacc⟩

/-- **From-`N` deterministic event-green condition:** the stable rank of a
    tracked accepting run in a deterministic tuple gives the event-green
    condition for the global minimal dominating rank. -/
lemma detEventGreenFromOfStable [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ) {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ k : Fin ((heuristicRun nba dec σs w n).comps j).arity,
        u n ∈ ((heuristicRun nba dec σs w n).comps j).sets k ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank k).val)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  let R : ℕ := r M
  have hrconst : ∀ n ≥ M, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hconst n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M'
    obtain ⟨m, hmM, hacc⟩ := hinf (max M M' + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnM : M ≤ m - 1 := by omega
    have h := detRunGreenMemFromOfRule nba dec σs w j hrule N hr hrun hprt hM hconst hnM hacc
    rwa [hrconst (m - 1) hnM] at h
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM', hle⟩ := hRfreq (max M' M)
    have hdomn : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec :=
      hM' n (le_trans (le_max_left _ _) hnM')
    omega
  refine Filter.eventually_atTop.2 ⟨M, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨pos, hpos, hrpos⟩ := hr n (le_trans hM hn)
  have hRpool : R < (heuristicRun nba dec σs w n).poolSize := by
    rw [← hrn, hrpos]
    exact (((heuristicRun nba dec σs w n).comps j).rank pos).isLt
  have hstep_le : (heuristicRun nba dec σs w n).poolSize
      ≤ (heuristicRun nba dec σs w n).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
  have hRlt : R < (heuristicRun nba dec σs w n).stepPool + (extSetup nba).m + 1 := by
    omega
  have hmemKF : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec :=
    mKFam_mem_events_of_le (heuristicFamily nba) nba (heuristicRun nba dec σs w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := detRunRedRankGtFromOfRule nba dec σs w j hrule N hr hrun hprt hM hconst hn hrred
    omega

/-- **From-`N` deterministic event-green from tracking alone.** -/
lemma detEventGreenFromOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  obtain ⟨r, M, hM, hr, hconst⟩ :=
    detRunRankEventuallyConstantFromOfRule nba dec σs w j hrule N htrack hrun hprt
  exact detEventGreenFromOfStable nba dec σs w j hrule N hr hrun hinf hprt hM hconst hdom

/-- **Deterministic terminal-regime reduction:** an accepting run tracked from
    `N` in a deterministic tuple yields `TailSoundFam` for the heuristic family. -/
lemma detTailSoundFamOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    TailSoundFam (heuristicFamily nba) nba dec σs w j N := by
  obtain ⟨k, _hkbound, hdom, hhits⟩ := heuristicExistsMKFamEvent nba dec σs w
  exact heuristicTailSoundFamOfEventGreen nba dec σs w j N hstart hrun hinf htrack k hdom hhits
    (detEventGreenFromOfTracked nba dec σs w j hrule N htrack hrun hinf hprt hdom)


/-- **Breakpoint rank stabilization:** the (singleton) rank of a tracked
    arity-one breakpoint tuple is eventually constant. -/
lemma heuristicBreakpointRankStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps j).Qt) (h0le : (s0.comps j).arity ≤ 1)
    (hA : ∀ n, u n ∈ nba.accept) (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ r : ℕ → ℕ,
      (∀ n, heuristicBreakpointProfileFrom nba dec σs s0 w j
        (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
          (fun n _ => hprt n) hrun m (Nat.zero_le m)) n = [r n]) ∧
      ∃ i₀, ∀ n ≥ i₀, r (n + 1) = r n := by
  let S : ℕ → RawState Q (extSetup nba) := fun n =>
    RawState.runFam (heuristicFamily nba) nba dec σs s0 w n
  have hu : ∀ n, u n ∈ ((S n).comps j).Qt := fun n =>
    heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0 (fun m _ => hprt m) hrun n
      (Nat.zero_le n)
  have h1 : ∀ n, ((S n).comps j).arity = 1 := by
    intro n
    have hle : ∀ m, ((S m).comps j).arity ≤ 1 := by
      intro m
      induction m with
      | zero => simpa [S] using h0le
      | succ m ih =>
        rw [show S (m + 1) = (S m).finalStepFam (heuristicFamily nba) nba (w m) dec σs
          from rfl]
        exact heuristicBreakpointFinalStepArityLeOne nba (S m) (w m) j hbrk hprt_acc dec σs ih
    have hpos : 0 < ((S n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (S n).comps j) ⟨u n, hu n⟩
    exact le_antisymm (hle n) hpos
  let rAt : ℕ → ℕ := fun n =>
    (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val
  have hprof : ∀ n, heuristicBreakpointProfileFrom nba dec σs s0 w j hu n = [rAt n] := by
    intro n
    exact heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 n
  obtain ⟨i₀, hstab⟩ :=
    heuristicBreakpointProfileStabilizes nba dec σs s0 w j hbrk hprt_acc h0 h0le hA hprt hrun 0
  refine ⟨rAt, hprof, i₀, ?_⟩
  intro n hn
  have h := hstab n hn
  unfold Soundness.profileEqk at h
  rw [hprof n, hprof (n + 1), Soundness.kcut_singleton,
    Soundness.kcut_singleton] at h
  exact ((List.cons.inj h).1).symm

/-- **From-`N` breakpoint rank chain:** the singleton rank of a tracked
    breakpoint tuple is non-increasing from `N` on and eventually constant. -/
lemma heuristicBreakpointRankFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ r : ℕ → ℕ, ∃ M ≥ N,
      (∀ n ≥ N, ∃ h : 0 < ((heuristicRun nba dec σs w n).comps j).arity,
        ((heuristicRun nba dec σs w n).comps j).arity = 1 ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank ⟨0, h⟩).val) ∧
      ∀ n ≥ M, r (n + 1) = r n := by
  have hle : ∀ n, ((heuristicRun nba dec σs w n).comps j).arity ≤ 1 :=
    heuristicBreakpointRunArityLeOne nba dec σs w j hbrk hprt_acc
  have h1 : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps j).arity = 1 := by
    intro n hn
    have hpos : 0 < ((heuristicRun nba dec σs w n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (heuristicRun nba dec σs w n).comps j)
        ⟨u n, htrack n hn⟩
    exact le_antisymm (hle n) hpos
  let r : ℕ → ℕ := fun n =>
    if hn : N ≤ n then
      (((heuristicRun nba dec σs w n).comps j).rank
        ⟨0, by have := h1 n hn; omega⟩).val
    else 0
  have hr : ∀ n (hn : N ≤ n), r n
      = (((heuristicRun nba dec σs w n).comps j).rank
          ⟨0, by have := h1 n hn; omega⟩).val := by
    intro n hn
    simp only [r, dite_eq_left hn]
  have hnoninc : ∀ n ≥ N, r (n + 1) ≤ r n := by
    intro n hn
    have hn1 : N ≤ n + 1 := by omega
    rw [hr (n + 1) hn1, hr n hn]
    have h1n : ((heuristicRun nba dec σs w n).comps j).arity = 1 := h1 n hn
    have hq : u n ∈ ((heuristicRun nba dec σs w n).comps j).sets
        ⟨0, by have := h1n; omega⟩ := by
      have := weak_mem_sets_zero_of_arity_one (c := (heuristicRun nba dec σs w n).comps j)
        h1n (htrack n hn)
      simpa using this
    obtain ⟨har', hval⟩ :=
      heuristicBreakpointFinalHeadRank nba (heuristicRun nba dec σs w n) (w n) j hbrk
        hprt_acc h1n hq (hrun n) (hprt_acc (hprt (n + 1) (by omega)))
        (hprt (n + 1) (by omega)) dec σs
    have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec σs
    have hshift : rankShift ((heuristicRun nba dec σs w n).allRanksFam
        (heuristicFamily nba) nba (w n) dec σs)
        (((heuristicRun nba dec σs w n).comps j).rank
          ⟨0, by have := h1n; omega⟩).val
        ≤ (((heuristicRun nba dec σs w n).comps j).rank
          ⟨0, by have := h1n; omega⟩).val :=
      rankShift_le_self_of_nodup hnod _
    have hval' : (((heuristicRun nba dec σs w (n + 1)).comps j).rank
        ⟨0, by have := h1 (n + 1) hn1; omega⟩).val
        = rankShift ((heuristicRun nba dec σs w n).allRanksFam
            (heuristicFamily nba) nba (w n) dec σs)
          (((heuristicRun nba dec σs w n).comps j).rank
            ⟨0, by have := h1n; omega⟩).val := by
      simpa [heuristicRun] using hval
    rw [hval']
    exact hshift
  obtain ⟨M, hM, hconst⟩ := eventually_constant_of_nonincreasing_from hnoninc
  refine ⟨r, M, hM, ?_, hconst⟩
  intro n hn
  exact ⟨by have := h1 n hn; omega, h1 n hn, hr n hn⟩

/-- A tracked breakpoint tuple whose singleton rank is `r n` has that rank as a
    green event at an accepting tracked successor. -/
lemma heuristicBreakpointGreenMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (n : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (h1n : ((heuristicRun nba dec σs w n).comps j).arity = 1)
    {r : ℕ → ℕ}
    (hrn : r n = (((heuristicRun nba dec σs w n).comps j).rank
      ⟨0, by have := h1n; omega⟩).val)
    (hq : u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (htr : nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : u (n + 1) ∈ (extSetup nba).prt j) :
    r n ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  have hq0 : u n ∈ ((heuristicRun nba dec σs w n).comps j).sets
      ⟨0, by have := h1n; omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one (c := (heuristicRun nba dec σs w n).comps j)
      h1n hq
    simpa using this
  obtain ⟨e, hsl, hqe, _hne, her⟩ :=
    heuristicBreakpointPruneSlice nba (heuristicRun nba dec σs w n) (w n) j hbrk hprt_acc
      h1n hq0 htr (hprt_acc hprt) hprt dec
  rw [RawState.greenFam]
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨e, hsl ▸ List.mem_singleton_self e, her.trans hrn.symm, u (n + 1), hqe,
    hprt_acc hprt⟩

/-- **Breakpoint red-event elimination:** on the tracked tail, every red rank of
    the global family is strictly above the stable breakpoint rank. -/
lemma heuristicBreakpointRedRankGt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ h : 0 < ((heuristicRun nba dec σs w n).comps j).arity,
        ((heuristicRun nba dec σs w n).comps j).arity = 1 ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank ⟨0, h⟩).val)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {n : ℕ} (hn : M ≤ n) {k : ℕ}
    (hred : k ∈ (heuristicRun nba dec σs w n).redFam (heuristicFamily nba) nba (w n) dec) :
    r n < k := by
  by_contra hle
  have hkR : k ≤ r n := by omega
  have hnN : N ≤ n := le_trans hM hn
  obtain ⟨hpos, h1n, hrn⟩ := hr n hnN
  have hn1 : N ≤ n + 1 := by omega
  obtain ⟨_hpos1, h1n1, _hrn1⟩ := hr (n + 1) hn1
  have hq0 : u n ∈ ((heuristicRun nba dec σs w n).comps j).sets
      ⟨0, by omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one (c := (heuristicRun nba dec σs w n).comps j)
      h1n (htrack n hnN)
    simpa using this
  obtain ⟨e, hsl, hqe, _hne, her⟩ :=
    heuristicBreakpointPruneSlice nba (heuristicRun nba dec σs w n) (w n) j hbrk hprt_acc
      h1n hq0 (hrun n) (hprt_acc (hprt (n + 1) (by omega)))
      (hprt (n + 1) (by omega)) dec
  -- final rank = rankShift of the old singleton rank
  obtain ⟨_har, hval⟩ :=
    heuristicBreakpointFinalHeadRank nba (heuristicRun nba dec σs w n) (w n) j hbrk hprt_acc
      h1n hq0 (hrun n) (hprt_acc (hprt (n + 1) (by omega))) (hprt (n + 1) (by omega)) dec σs
  have hval' : r (n + 1)
      = rankShift ((heuristicRun nba dec σs w n).allRanksFam (heuristicFamily nba) nba
          (w n) dec σs) (r n) := by
    rw [show r (n + 1) = (((heuristicRun nba dec σs w (n + 1)).comps j).rank
        ⟨0, by omega⟩).val from _hrn1]
    rw [show (((heuristicRun nba dec σs w (n + 1)).comps j).rank
        ⟨0, by omega⟩).val
        = rankShift ((heuristicRun nba dec σs w n).allRanksFam (heuristicFamily nba) nba
            (w n) dec σs) (((heuristicRun nba dec σs w n).comps j).rank
              ⟨0, by omega⟩).val from by simpa [heuristicRun] using hval]
    rw [hrn]
  have hRshift : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) (r n) = r n := by
    rw [← hval', hconst n hn]
  -- r n is in the raw merged pool
  have hms : (heuristicRun nba dec σs w n).mergedFam (heuristicFamily nba) nba (w n) dec σs j
      = [e] := by
    have h0 : 0 < ((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba)
        nba (w n) dec j).slice.length := by rw [hsl]; simp
    rw [RawState.mergedPosFam (heuristicRun nba dec σs w n) (heuristicFamily nba)
      nba (w n) dec σs j h0]
    rw [mergeSlice_transport hsl]
    exact mergeSliceSingleton e _
  have hRmem : r n ∈ (heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs := by
    rw [RawState.allRanksFam]
    refine List.mem_flatten.mpr ⟨[e.r], ?_, ?_⟩
    · rw [List.mem_ofFn]
      refine ⟨j, ?_⟩
      rw [hms]
      rfl
    · simp [her, hrn]
  have hnod := RawState.allRanksFam_nodup (heuristicFamily nba) nba
    (heuristicRun nba dec σs w n) (w n) dec σs
  have hdense := mem_lt_of_rankShift_self hnod hRshift
  have hkall : k ∈ (heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs := by
    rcases lt_or_eq_of_le hkR with hklt | rfl
    · exact hdense k hklt
    · exact hRmem
  exact heuristicRedFam_not_mem_allRanks nba (heuristicRun nba dec σs w n) (w n) dec σs
    hred hkall

/-- **Breakpoint event-green condition:** a tracked accepting run in an
    accepting-SCC breakpoint tuple gives the event-green condition for the
    global minimal dominating rank once the singleton rank stabilizes. -/
lemma heuristicBreakpointEventGreenFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {r : ℕ → ℕ}
    (hr : ∀ n ≥ N, ∃ h : 0 < ((heuristicRun nba dec σs w n).comps j).arity,
        ((heuristicRun nba dec σs w n).comps j).arity = 1 ∧
        r n = (((heuristicRun nba dec σs w n).comps j).rank ⟨0, h⟩).val)
    {M : ℕ} (hM : M ≥ N) (hconst : ∀ n ≥ M, r (n + 1) = r n)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  let R : ℕ := r M
  have hrconst : ∀ n ≥ M, r n = R := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hconst n hn, ih]
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      R ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro M'
    obtain ⟨m, hmM, hacc⟩ := hinf (max M M' + 1)
    refine ⟨m - 1, by omega, ?_⟩
    have hstep : m - 1 + 1 = m := by omega
    rw [← hstep] at hacc
    have hnM : M ≤ m - 1 := by omega
    have hnN : N ≤ m - 1 := le_trans hM hnM
    obtain ⟨hpos, h1n, hrn⟩ := hr (m - 1) hnN
    have hprt' : u (m - 1 + 1) ∈ (extSetup nba).prt j := by
      rw [hstep]
      exact hprt m (by omega)
    have h := heuristicBreakpointGreenMem nba dec σs w j (m - 1) hbrk hprt_acc
      h1n hrn (htrack (m - 1) hnN) (hrun (m - 1)) hprt'
    rwa [hrconst (m - 1) hnM] at h
  have hRfreq : ∃ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec ≤ R :=
    hgreenfreq.mono fun n hn =>
      RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec (Set.mem_union_left _ hn)
  have hkR : k ≤ R := by
    by_contra hlt
    have hlt' : R < k := by omega
    obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp hdom
    rw [Filter.frequently_atTop] at hRfreq
    obtain ⟨n, hnM', hle⟩ := hRfreq (max M' M)
    have hdomn : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec :=
      hM' n (le_trans (le_max_left _ _) hnM')
    omega
  refine Filter.eventually_atTop.2 ⟨M, fun n hn hmk => ?_⟩
  have hrn : r n = R := hrconst n hn
  obtain ⟨hpos, h1n, hr0⟩ := hr n (le_trans hM hn)
  have hRpool : R < (heuristicRun nba dec σs w n).poolSize := by
    rw [← hrn, hr0]
    exact (((heuristicRun nba dec σs w n).comps j).rank ⟨0, hpos⟩).isLt
  have hstep_le : (heuristicRun nba dec σs w n).poolSize
      ≤ (heuristicRun nba dec σs w n).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
  have hRlt : R < (heuristicRun nba dec σs w n).stepPool + (extSetup nba).m + 1 := by
    omega
  have hmemKF : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec :=
    mKFam_mem_events_of_le (heuristicFamily nba) nba (heuristicRun nba dec σs w n) (w n) dec
      (by rw [hmk]; exact hkR) hRlt
  rw [hmk] at hmemKF
  rw [RawState.eventsFam, Set.mem_union] at hmemKF
  rcases hmemKF with hg | hrred
  · exact hg
  · have := heuristicBreakpointRedRankGt nba dec σs w j N hbrk hprt_acc htrack hrun hprt
      hr hM hconst hn hrred
    omega

/-- **From-`N` breakpoint event-green from tracking alone.** -/
lemma heuristicBreakpointEventGreenOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q}
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j)
    {k : ℕ}
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec) :
    ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
  obtain ⟨r, M, hM, hr, hconst⟩ :=
    heuristicBreakpointRankFrom nba dec σs w j N hbrk hprt_acc htrack hrun hprt
  exact heuristicBreakpointEventGreenFrom nba dec σs w j N hbrk hprt_acc htrack hrun hinf
    hprt hr hM hconst hdom

/-- **Breakpoint terminal-regime reduction:** an accepting run tracked from `N`
    in an accepting-SCC breakpoint tuple yields `TailSoundFam`. -/
lemma heuristicBreakpointTailSoundFamOfTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    TailSoundFam (heuristicFamily nba) nba dec σs w j N := by
  obtain ⟨k, _hkbound, hdom, hhits⟩ := heuristicExistsMKFamEvent nba dec σs w
  exact heuristicTailSoundFamOfEventGreen nba dec σs w j N hstart hrun hinf htrack k hdom hhits
    (heuristicBreakpointEventGreenOfTracked nba dec σs w j N hbrk hprt_acc htrack hrun hinf
      hprt hdom)

/-- A successor of a background-store state that stays in a
    deterministic/standard tuple's responsibility set is relocated into that
    tuple: the store step puts it in the relocation wall. -/
lemma heuristicRelocQtOfMemStoreOfPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule ∨
      (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {q q' : Q} (hstore : q ∈ s.store) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  have hstepStore : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
    rw [RawState.stepStoreFam, heuristicFamily_store, backgroundStoreRule_step]
    exact ⟨LTS.mem_setImage.mpr ⟨q, hstore, htr⟩, Set.mem_univ _⟩
  have hU : q' ∈ Relocate.U (extSetup nba) := by
    rw [Relocate.U]
    exact Set.mem_iUnion.mpr ⟨i, hprt⟩
  have hwall : q' ∈ s.WallFam (heuristicFamily nba) nba x := by
    rw [RawState.WallFam]
    exact Set.mem_union_left _ ⟨by simpa using hstepStore, hU⟩
  by_cases hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt
  · rcases hrule with h | h
    · rw [RawState.relocCompFam, RawState.relocCompStoreFam, h]
      simp only [deterministicComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩
    · rw [RawState.relocCompFam, RawState.relocCompStoreFam, h]
      simp only [standardComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩
  · have hnew : q' ∈ s.SnewFam (heuristicFamily nba) nba x i := ⟨⟨hwall, hprt⟩, hstep⟩
    rcases hrule with h | h
    · rw [RawState.relocCompFam, RawState.relocCompStoreFam, h]
      simp only [deterministicComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inr hnew
    · rw [RawState.relocCompFam, RawState.relocCompStoreFam, h]
      simp only [standardComponentRule]
      rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
        (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
        (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
      exact Or.inr hnew

/-- **Settling implies tracking (deterministic/standard tuples):** a run that
    stays in `prt i` from `N` is tracked by tuple `i` from `N+1` on.  At `N+1`
    the successor comes either from the tracked tuple or from the background
    store, and both roads lead into the relocated tuple. -/
lemma heuristicRunTrackedFromOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (N : ℕ)
    (hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule ∨
      (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∀ n ≥ N + 1, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt := by
  have hbase : u (N + 1) ∈ ((heuristicRun nba dec σs w (N + 1)).comps i).Qt := by
    rw [heuristicRun_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    have hN := heuristicRunMemCompOrStoreOfMemPrt nba dec σs w hstart hrun i N hprt N le_rfl
    rcases hN with hmem | hstore
    · rcases hrule with h | h
      · exact relocCompFamQtOfMemCompOfMemPrtOfDeterministic (heuristicFamily nba)
          nba _ (w N) i h (by simpa [heuristicRun] using hmem) (hrun N)
          (hprt (N + 1) (by omega))
      · exact RawState.relocCompFamQtOfMemCompOfMemPrtOfStandard (heuristicFamily nba) nba _
          (w N) i h (by simpa [heuristicRun] using hmem) (hrun N)
          (hprt (N + 1) (by omega))
    · exact heuristicRelocQtOfMemStoreOfPrt nba _ (w N) i hrule
        (by simpa [heuristicRun] using hstore) (hrun N) (hprt (N + 1) (by omega))
  exact heuristicRunMemCompOfMemPrtFrom nba dec σs w
    (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) i (N + 1) hbase
    (fun n hn => hprt n (by omega)) hrun

/-- **Deterministic SCC sound analysis:** an accepting run that settles in a
    deterministic tuple's responsibility set yields `TailSoundFam` from the next
    step on. -/
lemma heuristicDetTailSoundFamOfSettles [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (j : Fin (extSetup nba).m) (N : ℕ)
    (hrule : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    TailSoundFam (heuristicFamily nba) nba dec σs w j (N + 1) := by
  have htrack := heuristicRunTrackedFromOfMemPrt nba dec σs w j N (Or.inl hrule)
    hstart hrun hprt
  exact detTailSoundFamOfTracked nba dec σs w j (N + 1) hrule hstart hrun hinf htrack
    (fun n hn => hprt n (by omega))

/-- **Sound analysis on all-deterministic active SCCs:** if every active SCC is
    deterministic, an accepting NBA run settling in its SCC yields a
    `TailSoundFam` for the heuristic family. -/
lemma heuristicSoundAnalysisDetOfAllDet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hdet : ∀ j : Fin (extSetup nba).m, j ≠ extBufferIndex nba →
      DeterministicOnIn nba ((extSetup nba).prt j))
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept) :
    ∃ (i : Fin (extSetup nba).m) (N : ℕ),
      TailSoundFam (heuristicFamily nba) nba dec σs w i N := by
  obtain ⟨N, i, hprt⟩ :=
    family_eventually_mem_prt nba (extSetup nba) (extSetup_sccPreserving nba) hrun
  by_cases hi : i = extBufferIndex nba
  · exfalso
    have hrej : ∀ q ∈ rejectingStates nba, q ∉ nba.accept := fun q hq => hq q rfl
    have hprtR : ∀ n ≥ N, u n ∈ rejectingStates nba := fun n hn => by
      have := hprt n hn
      rwa [hi, extSetup_buffer_prt] at this
    have htrail : ∀ᶠ n in Filter.atTop, u n ∈ rejectingStates nba :=
      Filter.eventually_atTop.2 ⟨N, hprtR⟩
    obtain ⟨n, hacc, hrejq⟩ := (hinf.and_eventually htrail).exists
    exact hrej (u n) hrejq hacc
  · have hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule :=
      heuristicFamily_ruleOf_active_of_det nba i hi (hdet i hi)
    exact ⟨i, N + 1,
      heuristicDetTailSoundFamOfSettles nba dec σs w i N hrule hstart hrun hinf hprt⟩

/-- **NBA-to-DPA inclusion on all-deterministic active SCCs.** -/
lemma heuristicDPAFam_accepts_of_nba_allDet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hdet : ∀ j : Fin (extSetup nba).m, j ≠ extBufferIndex nba →
      DeterministicOnIn nba ((extSetup nba).prt j)) :
    ωAcceptor.Accepts nba w →
      ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w := by
  rintro ⟨u, ⟨hstart, hrun⟩, hinf⟩
  obtain ⟨i, N, hS⟩ :=
    heuristicSoundAnalysisDetOfAllDet nba dec σs w hdet hstart hrun hinf
  exact pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N hS

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- A stepped-store state has a stored predecessor. -/
lemma heuristicExistsPredOfMemStepStore [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) {q' : Q}
    (hq : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x) :
    ∃ q ∈ s.store, nba.Tr q x q' := by
  rw [RawState.stepStoreFam, heuristicFamily_store, backgroundStoreRule_step] at hq
  obtain ⟨q, hq, htr⟩ := LTS.mem_setImage.mp hq.1
  exact ⟨q, hq, htr⟩

/-- A relocation-wall state has a tracked predecessor. -/
lemma heuristicExistsPredOfMemWall [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) {q' : Q}
    (hq : q' ∈ s.WallFam (heuristicFamily nba) nba x) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  rw [RawState.WallFam] at hq
  rcases hq with ⟨hstore, _hU⟩ | hWi
  · obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepStore nba s x hstore
    exact ⟨q, RawState.mem_tracked.mpr (Or.inl hq), htr⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hWi
    have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt := hi.1
    have hpred : q' ∈ nba.setImage (s.comps i).Qt x := by
      rw [RawState.stepCompFam] at hstep
      rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
      · rw [hstd, standardComponentRule, MComponent.step_Qt] at hstep
        exact hstep
      · rw [hdet, deterministicComponentRule_step_Qt] at hstep
        exact hstep
      · rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt] at hstep
        exact hstep
    obtain ⟨q, hq, htr⟩ := LTS.mem_setImage.mp hpred
    exact ⟨q, RawState.mem_tracked.mpr (Or.inr ⟨i, hq⟩), htr⟩





/-- Tracked set of a breakpoint tuple at an empty step: the new incoming set
    plus the released background. -/
lemma heuristicRelocCompFam_Qt_breakpoint_of_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x i).Qt =
      s.SnewFam (heuristicFamily nba) nba x i
        ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  unfold RawState.relocCompFam RawState.relocCompStoreFam
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_fst_Qt_of_empty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

/-- Tracked set of a breakpoint tuple at a nonempty step: the stepped set with
    wrong states removed. -/
lemma heuristicRelocCompFam_Qt_breakpoint_of_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x i).Qt =
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt
        \ s.WiFam (heuristicFamily nba) nba x i := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  unfold RawState.relocCompFam RawState.relocCompStoreFam
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_fst_Qt_of_nonempty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt





/-- A stepped tuple state has a tuple predecessor. -/
lemma heuristicExistsPredOfMemStepComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q' : Q} (hq : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt) :
    ∃ q ∈ (s.comps i).Qt, nba.Tr q x q' := by
  have hpred : q' ∈ nba.setImage (s.comps i).Qt x := by
    rw [RawState.stepCompFam] at hq
    rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
    · rw [hstd, standardComponentRule, MComponent.step_Qt] at hq
      exact hq
    · rw [hdet, deterministicComponentRule_step_Qt] at hq
      exact hq
    · rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt] at hq
      exact hq
  exact LTS.mem_setImage.mp hpred





/-- Every relocated heuristic-family tuple state has a tracked predecessor. -/
lemma heuristicExistsPredOfMemReloc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q' : Q} (hq : q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  have hstepTracked : ∀ {q' : Q}, q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt →
      ∃ q ∈ s.Tracked, nba.Tr q x q' := by
    intro q' hq'
    obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepComp nba s x i hq'
    exact ⟨q, RawState.mem_tracked.mpr (Or.inr ⟨i, hq⟩), htr⟩
  have hnewTracked : ∀ {q' : Q}, q' ∈ s.SnewFam (heuristicFamily nba) nba x i →
      ∃ q ∈ s.Tracked, nba.Tr q x q' := by
    intro q' hq'
    apply heuristicExistsPredOfMemWall nba s x
    rw [RawState.SnewFam] at hq'
    exact hq'.1.1
  have hstoreTracked : ∀ {q' : Q}, q' ∈ s.stepStoreFam (heuristicFamily nba) nba x →
      ∃ q ∈ s.Tracked, nba.Tr q x q' := by
    intro q' hq'
    obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepStore nba s x hq'
    exact ⟨q, RawState.mem_tracked.mpr (Or.inl hq), htr⟩
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd] at hq
    simp only [standardComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
      (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _] at hq
    rcases hq with ⟨hstep, _⟩ | hnew
    · exact hstepTracked hstep
    · exact hnewTracked hnew
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hdet] at hq
    simp only [deterministicComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x i)
      (s.WiFam (heuristicFamily nba) nba x i) (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepPool + i.val) (s.stepPool + (extSetup nba).m) _ _ _ _] at hq
    rcases hq with ⟨hstep, _⟩ | hnew
    · exact hstepTracked hstep
    · exact hnewTracked hnew
  · by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [heuristicRelocCompFam_Qt_breakpoint_of_empty nba s x i hbrk hQt] at hq
      rcases hq with hnew | hstore
      · exact hnewTracked hnew
      · exact hstoreTracked hstore.1
    · rw [heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x i hbrk hQt] at hq
      exact hstepTracked hq.1





/-- A breakpoint tuple defers nothing at an empty step. -/
lemma heuristicRelocCompStoreFam_deferred_of_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅) :
    (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.1 = ∅ := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  unfold RawState.relocCompStoreFam
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_deferred_of_empty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt

/-- A breakpoint tuple defers the wrong and incoming sets at a nonempty step. -/
lemma heuristicRelocCompStoreFam_deferred_of_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅) :
    (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.1 =
      s.WiFam (heuristicFamily nba) nba x i
        ∪ s.SnewFam (heuristicFamily nba) nba x i := by
  have hin : Disjoint (s.SnewFam (heuristicFamily nba) nba x i)
      (s.stepCompFam (heuristicFamily nba) nba x i).Qt := by
    rw [RawState.SnewFam]
    exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')
  unfold RawState.relocCompStoreFam
  rw [hbrk]
  simp only [acceptingBreakpointComponentRule]
  exact acceptingBreakpointRelocateStore_deferred_of_nonempty ((extSetup nba).prt i)
    (s.stepCompFam (heuristicFamily nba) nba x i)
    (s.WiFam (heuristicFamily nba) nba x i)
    (s.SnewFam (heuristicFamily nba) nba x i)
    (s.stepStoreFam (heuristicFamily nba) nba x)
    (s.stepPool + i.val) (s.stepPool + (extSetup nba).m)
    (by have := i.isLt; omega) (by omega) (by omega) hin hQt





/-- **One-step predecessor for the heuristic family:** every tracked successor
    state has a tracked predecessor. -/
lemma heuristicExistsPredOfMemFinalStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {q' : Q}
    (hq : q' ∈ (s.finalStepFam (heuristicFamily nba) nba x dec σs).Tracked) :
    ∃ q ∈ s.Tracked, nba.Tr q x q' := by
  rw [RawState.mem_tracked] at hq
  rcases hq with hstore | ⟨i, hi⟩
  · change q' ∈ ((s.stepStoreFam (heuristicFamily nba) nba x \
      ⋃ j, (s.relocCompStoreFam (heuristicFamily nba) nba x j).2.2)
      ∪ ⋃ j, (s.relocCompStoreFam (heuristicFamily nba) nba x j).2.1) at hstore
    rcases hstore with hstep | hdefer
    · obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepStore nba s x hstep.1
      exact ⟨q, RawState.mem_tracked.mpr (Or.inl hq), htr⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hdefer
      rcases heuristicFamily_ruleOf_cases nba j with hstd | hdet | ⟨hacc, hbrk⟩
      · rw [RawState.relocCompStoreFam, hstd] at hj
        simp at hj
      · rw [RawState.relocCompStoreFam, hdet] at hj
        simp at hj
      · by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
        · rw [heuristicRelocCompStoreFam_deferred_of_empty nba s x j hbrk hQt] at hj
          exact absurd hj (by simp)
        · rw [heuristicRelocCompStoreFam_deferred_of_nonempty nba s x j hbrk hQt] at hj
          rcases hj with hwrong | hincoming
          · obtain ⟨q, hq, htr⟩ := heuristicExistsPredOfMemStepComp nba s x j
              (hq := hwrong.1)
            exact ⟨q, RawState.mem_tracked.mpr (Or.inr ⟨j, hq⟩), htr⟩
          · apply heuristicExistsPredOfMemWall nba s x
            rw [RawState.SnewFam] at hincoming
            exact hincoming.1.1
  · have hrel := RawState.finalCompCFam_Qt_subset_relocCompFam
      (heuristicFamily nba) nba s x dec σs i hi
    exact heuristicExistsPredOfMemReloc nba s x i hrel





/-- **Reachability of heuristic-family tracked states:** every tracked state of
    the heuristic run is reachable by an NBA run prefix. -/
theorem heuristicTrackedRunReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q}
    (hq : q ∈ (heuristicRun nba dec σs w n).Tracked) :
    BreakpointReach.ReachAt nba w n q := by
  induction n generalizing q with
  | zero =>
    refine ⟨fun _ => q, ?_, ?_, rfl⟩
    · have hinit : q ∈ (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
          nba (extSetup nba)).Tracked := by
        simpa [heuristicRun_zero, heuristicFamily_store] using hq
      rwa [RawState.initFam_tracked nba (extSetup nba) (Set.univ : Set Q)] at hinit
    · intro k hk
      omega
  | succ n ih =>
    have hq' : q ∈ ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
        nba (w n) dec σs).Tracked := by
      simpa only [heuristicRun_succ] using hq
    obtain ⟨p, hp, htr⟩ :=
      heuristicExistsPredOfMemFinalStep nba (heuristicRun nba dec σs w n) (w n) dec σs hq'
    obtain ⟨u, hu0, hustep, hun⟩ := ih hp
    refine ⟨fun k => if k ≤ n then u k else q, ?_, ?_, ?_⟩
    · simpa using hu0
    · intro k hk
      by_cases hkn : k < n
      · have h1 : k ≤ n := le_of_lt hkn
        have h2 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
        simpa [h1, h2] using hustep k hkn
      · have hk_eq : k = n := by omega
        subst k
        have h1 : n ≤ n := le_rfl
        have h2 : ¬ n + 1 ≤ n := by omega
        simpa [h1, h2, hun] using htr
    · have h : ¬ n + 1 ≤ n := by omega
      simp [h]

/-- A nonempty heuristic-family green set at a step yields a reachable NBA
    state at the next time. -/
lemma heuristicGreenFam_reach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ)
    (hgreen : ((heuristicRun nba dec σs w n).greenFam
      (heuristicFamily nba) nba (w n) dec).Nonempty) :
    ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q := by
  obtain ⟨a, ha⟩ := hgreen
  rw [RawState.greenFam] at ha
  simp only [Set.mem_iUnion] at ha
  obtain ⟨i, hi⟩ := ha
  have hfinish : ∀ {q : Q}, q ∈ ((heuristicRun nba dec σs w n).relocCompFam
      (heuristicFamily nba) nba (w n) i).Qt →
      ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q := by
    intro q hq
    have hqfinal : q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact RawState.relocCompFam_Qt_subset_finalCompCFam (heuristicFamily nba)
        nba (heuristicRun nba dec σs w n) (w n) dec σs i hq
    refine ⟨q, heuristicTrackedRunReach nba dec σs w (n + 1) ?_⟩
    rw [RawState.mem_tracked]
    exact Or.inr ⟨i, hqfinal⟩
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [hstd] at hi
    simp only [standardComponentRule] at hi
    obtain ⟨himg, _⟩ := (green_iff_in_slice_and_ranksAtEmpty
      ((heuristicRun nba dec σs w n).relocCompFam (heuristicFamily nba) nba (w n) i).toPreSlice
      a).mp (by simpa [RawState.pruneCompFam] using hi)
    obtain ⟨e, he, her⟩ := List.mem_map.mp himg
    have hne : e.s.Nonempty := prune_keeps_nonempty _ e he
    obtain ⟨q, hq⟩ := hne
    exact hfinish (q := q) (RawState.pruneCompFam_entry_mem_reloc (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec i (by simpa [RawState.pruneCompFam] using he) hq)
  · rw [hdet] at hi
    simp only [deterministicComponentRule, Set.mem_ofPred_eq] at hi
    obtain ⟨e, he, _her, q, hq, _hacc⟩ := hi
    exact hfinish (q := q) (RawState.pruneCompFam_entry_mem_reloc (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec i (by simpa [RawState.pruneCompFam] using he) hq)
  · rw [hbrk] at hi
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule,
      Set.mem_ofPred_eq] at hi
    obtain ⟨e, he, _her, q, hq, _hacc⟩ := hi
    exact hfinish (q := q) (RawState.pruneCompFam_entry_mem_reloc (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec i (by simpa [RawState.pruneCompFam] using he) hq)

/-- **DPA soundness on all-accepting NBAs:** if every state is accepting, an
    accepting run of the heuristic DPA yields an infinite (hence accepting) NBA
    run, via infinitely many green events and reachability. -/
theorem heuristicDPAFam_sound_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w →
      ωAcceptor.Accepts nba w := by
  intro h
  obtain ⟨e, heven, hinf, _hmin⟩ := h
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      ((heuristicRun nba dec σs w n).greenFam
        (heuristicFamily nba) nba (w n) dec).Nonempty := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    obtain ⟨n, hn, hpn⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpn' : (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = e := by
      have h' := hpn
      rw [pluginDPAFamFaithful_prioSeq] at h'
      simpa [heuristicRun] using h' 
    have heven' : Even ((heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) := by
      rw [hpn']
      exact heven
    exact Set.nonempty_of_mem
      ((RawState.even_prioFamFaithful_iff (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec).mp heven')
  have hreachfreq : ∃ᶠ n in Filter.atTop,
      ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q :=
    hgreenfreq.mono (fun n hn => heuristicGreenFam_reach nba dec σs w n hn)
  have hreachfreq' : ∃ᶠ m in Filter.atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q := by
    rw [Filter.frequently_atTop] at hreachfreq ⊢
    intro N
    obtain ⟨n, hn, q, hq⟩ := hreachfreq (N + 1)
    exact ⟨n + 1, by omega, q, hq⟩
  obtain ⟨u, hu0, hustep⟩ :=
    BreakpointSound.exists_infinite_run_of_frequently_reach nba w hreachfreq'
  refine ⟨u, ⟨hu0, hustep⟩, ?_⟩
  exact Filter.Frequently.of_forall (fun n => by simp [hacc])

/-- **Language theorem on the all-accepting, all-deterministic class:** the
    heuristic family DPA recognizes exactly the NBA language when every state is
    accepting and every active SCC is deterministic. -/
theorem heuristicDPAFam_language_all_accept_allDet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ)
    (hdet : ∀ j : Fin (extSetup nba).m, j ≠ extBufferIndex nba →
      DeterministicOnIn nba ((extSetup nba).prt j)) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  ⟨heuristicDPAFam_sound_of_all_accept nba dec σs w hacc,
   heuristicDPAFam_accepts_of_nba_allDet nba dec σs w hdet⟩

/-- A `TailSoundFam` for the heuristic family makes its faithful DPA accept the
    word; this is the transfer half of the soundness assembly. -/
lemma heuristicTailSoundTransfer [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (N : ℕ)
    (h : TailSoundFam (heuristicFamily nba) nba dec σs w i N) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w :=
  pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N h

/-- **Breakpoint persistence:** a tracked breakpoint-tuple successor that stays
    in the tuple's responsibility set remains in the relocated tuple. -/
lemma heuristicRelocCompFamQtOfMemCompOfMemPrtOfBreakpoint [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (x : Symbol)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt :=
    heuristicStepCompOfMemComp nba s x i hq htr
  have hne : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hstep⟩
  rw [heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x i hbrk hne]
  refine ⟨hstep, ?_⟩
  rw [RawState.WiFam]
  exact fun hqW => hqW.2 hprt

/-- **Breakpoint set iteration:** at a nonempty step, the next breakpoint tuple
    is exactly the successor image of the current set, intersected with the
    responsibility set. -/
lemma heuristicBreakpointFinalCompQt_eq_image [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hne : (s.stepCompFam (heuristicFamily nba) nba x j).Qt.Nonempty)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).Qt)
      = nba.setImage ((s.comps j).Qt) x ∩ (extSetup nba).prt j := by
  have hsub1 : (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).Qt)
      ⊆ (s.relocCompFam (heuristicFamily nba) nba x j).Qt :=
    RawState.finalCompCFam_Qt_subset_relocCompFam (heuristicFamily nba) nba s x dec σs j
  have hsub2 : (s.relocCompFam (heuristicFamily nba) nba x j).Qt
      ⊆ (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).Qt) :=
    RawState.relocCompFam_Qt_subset_finalCompCFam (heuristicFamily nba) nba s x dec σs j
  have hreloc := heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x j hbrk
    (Set.Nonempty.ne_empty hne)
  have hstep : ((s.stepCompFam (heuristicFamily nba) nba x j).Qt)
      = nba.setImage ((s.comps j).Qt) x := by
    rw [RawState.stepCompFam]
    rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt]
  ext q
  constructor
  · intro hq
    have hqreloc := hsub1 hq
    rw [hreloc] at hqreloc
    refine ⟨?_, ?_⟩
    · rw [hstep] at hqreloc
      exact hqreloc.1
    · by_contra hprt
      exact hqreloc.2 (by rw [RawState.WiFam]; exact ⟨hqreloc.1, hprt⟩)
  · rintro ⟨himg, hprt⟩
    apply hsub2
    rw [hreloc, hstep]
    exact ⟨himg, fun hqW => hqW.2 hprt⟩

/-- **Breakpoint release:** a stored successor in the responsibility set enters
    the tuple at a breakpoint. -/
lemma heuristicStoreSuccMemRelocOfBreakpoint [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅)
    {q q' : Q} (hstore : q ∈ s.store) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  have hstepStore : q' ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
    rw [RawState.stepStoreFam, heuristicFamily_store, backgroundStoreRule_step]
    exact ⟨LTS.mem_setImage.mpr ⟨q, hstore, htr⟩, Set.mem_univ _⟩
  rw [heuristicRelocCompFam_Qt_breakpoint_of_empty nba s x i hbrk hQt]
  exact Or.inr ⟨hstepStore, hprt⟩

lemma heuristicBreakpointTrackedFromBreakpoint [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (N n : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hn : N ≤ n)
    (hQt : ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) i).Qt = ∅)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ m, nba.Tr (u m) (w m) (u (m + 1)))
    (hprt : ∀ m ≥ N, u m ∈ (extSetup nba).prt i) :
    ∀ m ≥ n + 1, u m ∈ ((heuristicRun nba dec σs w m).comps i).Qt := by
  have hbase : u (n + 1) ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
    have hNn : N ≤ n := hn
    have hor := heuristicRunMemCompOrStoreOfMemPrt nba dec σs w hstart hrun i N hprt n hNn
    rw [heuristicRun_succ]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    rcases hor with hmem | hstore
    · have hstep : u (n + 1) ∈
          ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) i).Qt :=
        heuristicStepCompOfMemComp nba _ (w n) i hmem (hrun n)
      rw [hQt] at hstep
      exact absurd hstep (by simp)
    · exact heuristicStoreSuccMemRelocOfBreakpoint nba _ (w n) i hbrk hQt
        hstore (hrun n) (hprt (n + 1) (by omega))
  exact heuristicRunMemCompOfMemPrtFrom nba dec σs w
    (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) i (n + 1) hbase
    (fun m hm => hprt m (by omega)) hrun

/-- The stepped component's tracked set is the successor image of the current
    tuple set, uniformly across the three rules. -/
lemma heuristicStepCompQt_eq_image [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).Qt)
      = nba.setImage ((s.comps i).Qt) x := by
  rw [RawState.stepCompFam]
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [hstd, standardComponentRule, MComponent.step_Qt]
  · rw [hdet, deterministicComponentRule_step_Qt]
  · rw [hbrk, acceptingBreakpointComponentRule, MComponent.step_Qt]

lemma heuristicBreakpointCompsNonemptyOfNoBreakpoints [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hnobrk : ∀ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt.Nonempty) :
    ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps j).Qt.Nonempty := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    by_contra h
    have hempty : ((heuristicRun nba dec σs w N).comps j).Qt = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    have hstep : ((heuristicRun nba dec σs w N).stepCompFam
        (heuristicFamily nba) nba (w N) j).Qt = ∅ := by
      rw [heuristicStepCompQt_eq_image, hempty, LTS.setImage_empty]
    exact (Set.not_nonempty_iff_eq_empty.mpr hstep) (hnobrk N le_rfl)
  | succ m hm ih =>
    by_contra h
    have hempty : ((heuristicRun nba dec σs w (m + 1)).comps j).Qt = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp h
    have hstep : ((heuristicRun nba dec σs w (m + 1)).stepCompFam
        (heuristicFamily nba) nba (w (m + 1)) j).Qt = ∅ := by
      rw [heuristicStepCompQt_eq_image, hempty, LTS.setImage_empty]
    exact (Set.not_nonempty_iff_eq_empty.mpr hstep) (hnobrk (m + 1) (by omega))

/-- **König extraction for a never-breaking breakpoint tuple:** a breakpoint
    tuple whose set stays nonempty and whose step is never empty contains an
    infinite tracked accepting run. -/
lemma heuristicBreakpointTrackedRunOfNoBreakpoints [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hne : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps j).Qt.Nonempty)
    (hstep : ∀ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt.Nonempty)
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
      (∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt) ∧
      (∀ n ≥ N, u n ∈ nba.accept) := by
  let S : ℕ → Set Q := fun m => ((heuristicRun nba dec σs w (N + m)).comps j).Qt
  let R : ℕ → Q → Q → Prop := fun m q q' => nba.Tr q (w (N + m)) q'
  have hS : ∀ m, (S m).Nonempty := fun m => hne (N + m) (by omega)
  have hSfin : ∀ m, (S m).Finite := fun m => (S m).toFinite
  have hR : ∀ m q', q' ∈ S (m + 1) → ∃ q ∈ S m, R m q q' := by
    intro m q' hq'
    have hsucc : S (m + 1)
        = ((((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
            nba (w (N + m)) dec σs).comps j).Qt) := by
      dsimp only [S]
      rw [show N + (m + 1) = (N + m) + 1 from by omega, heuristicRun_succ]
    rw [hsucc] at hq'
    have heq := heuristicBreakpointFinalCompQt_eq_image nba
      (heuristicRun nba dec σs w (N + m)) (w (N + m)) j hbrk
      (hstep (N + m) (by omega)) dec σs
    rw [heq] at hq'
    obtain ⟨q, hq, htr⟩ := LTS.mem_setImage.mp hq'.1
    exact ⟨q, hq, htr⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite S R hS hSfin hR
  have hf0tracked : f 0 ∈ (heuristicRun nba dec σs w N).Tracked := by
    rw [RawState.mem_tracked]
    exact Or.inr ⟨j, hfS 0⟩
  obtain ⟨v, hv0, hvstep, hvN⟩ := heuristicTrackedRunReach nba dec σs w N hf0tracked
  let u : ℕ → Q := fun n => if n ≤ N then v n else f (n - N)
  have hu_zero : u 0 = v 0 := by simp [u]
  have hu_N : u N = f 0 := by
    have h : u N = v N := by simp [u]
    rw [h, hvN]
  have hu_step : ∀ n, nba.Tr (u n) (w n) (u (n + 1)) := by
    intro n
    by_cases hn : n < N
    · have h1 : n ≤ N := le_of_lt hn
      have h2 : n + 1 ≤ N := Nat.succ_le_of_lt hn
      have hu : u n = v n := by simp [u, h1]
      have hu' : u (n + 1) = v (n + 1) := by simp [u, h2]
      rw [hu, hu']
      exact hvstep n hn
    · by_cases hnN : n = N
      · subst n
        have h2 : ¬ N + 1 ≤ N := by omega
        have hu : u N = f 0 := hu_N
        have hu' : u (N + 1) = f (N + 1 - N) := by simp [u, h2]
        rw [hu, hu', show N + 1 - N = 1 from by omega]
        simpa [R] using hfR 0
      · have hgt : N < n := by omega
        have h1 : ¬ n ≤ N := by omega
        have h2 : ¬ n + 1 ≤ N := by omega
        have hu : u n = f (n - N) := by simp [u, h1]
        have hu' : u (n + 1) = f (n + 1 - N) := by simp [u, h2]
        rw [hu, hu', show n + 1 - N = (n - N) + 1 from by omega]
        have h := hfR (n - N)
        simpa [R, show N + (n - N) = n from by omega] using h
  have hu_track : ∀ n ≥ N, u n ∈ S (n - N) := by
    intro n hn
    by_cases hnN : n = N
    · subst n
      rw [hu_N]
      simpa using hfS 0
    · have h1 : ¬ n ≤ N := by omega
      have hu : u n = f (n - N) := by simp [u, h1]
      rw [hu]
      exact hfS (n - N)
  refine ⟨u, ?_, hu_step, ?_, ?_⟩
  · rw [hu_zero]; exact hv0
  · intro n hn
    have h := hu_track n hn
    have hidx : N + (n - N) = n := by omega
    rwa [show S (n - N) = ((heuristicRun nba dec σs w n).comps j).Qt from by
      dsimp only [S]; rw [hidx]] at h
  · intro n hn
    have hmem : u n ∈ ((heuristicRun nba dec σs w n).comps j).Qt := by
      have h := hu_track n hn
      have hidx : N + (n - N) = n := by omega
      rwa [show S (n - N) = ((heuristicRun nba dec σs w n).comps j).Qt from by
        dsimp only [S]; rw [hidx]] at h
    exact hprt_acc (heuristicRunCompsQtSubsetPrt nba dec σs w j n hmem)

/-- **Breakpoint sound analysis from settling:** an accepting run settling in an
    all-accepting breakpoint tuple yields `TailSoundFam`, either because the
    first breakpoint releases it into the tuple, or because a never-breaking
    tuple contains an infinite tracked accepting run by König extraction. -/
lemma heuristicBreakpointTailSoundFamOfSettlesAcc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) (N : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt j) :
    ∃ M, TailSoundFam (heuristicFamily nba) nba dec σs w j M := by
  by_cases hbrkEv : ∃ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt = ∅
  · obtain ⟨n, hn, hQt⟩ := hbrkEv
    have htrack := heuristicBreakpointTrackedFromBreakpoint nba dec σs w j N n hbrk hn hQt
      hstart hrun hprt
    exact ⟨n + 1, heuristicBreakpointTailSoundFamOfTracked nba dec σs w j (n + 1) hbrk
      hprt_acc hstart hrun hinf htrack (fun m hm => hprt m (by omega))⟩
  · push Not at hbrkEv
    have hstepne : ∀ n ≥ N,
        ((heuristicRun nba dec σs w n).stepCompFam (heuristicFamily nba) nba (w n) j).Qt.Nonempty :=
      hbrkEv
    have hne := heuristicBreakpointCompsNonemptyOfNoBreakpoints nba dec σs w j N hstepne
    obtain ⟨v, hv0, hvrun, hvtrack, hvacc⟩ :=
      heuristicBreakpointTrackedRunOfNoBreakpoints nba dec σs w j N hbrk hne hstepne hprt_acc
    have hvinf : ∃ᶠ n in Filter.atTop, v n ∈ nba.accept :=
      (Filter.eventually_atTop.2 ⟨N, hvacc⟩).frequently
    exact ⟨N, heuristicBreakpointTailSoundFamOfTracked nba dec σs w j N hbrk hprt_acc
      hv0 hvrun hvinf hvtrack
      (fun n hn => heuristicRunCompsQtSubsetPrt nba dec σs w j n (hvtrack n hn))⟩

/-- **Sound analysis on the deterministic-or-all-accepting class:** if every
    active SCC is either deterministic or entirely accepting, an accepting NBA
    run yields a `TailSoundFam` for the heuristic family. -/
lemma heuristicSoundAnalysisOfDetOrAcc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hgood : ∀ j : Fin (extSetup nba).m, j ≠ extBufferIndex nba →
      DeterministicOnIn nba ((extSetup nba).prt j) ∨ (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept) :
    ∃ (i : Fin (extSetup nba).m) (N : ℕ),
      TailSoundFam (heuristicFamily nba) nba dec σs w i N := by
  obtain ⟨N, i, hprt⟩ :=
    family_eventually_mem_prt nba (extSetup nba) (extSetup_sccPreserving nba) hrun
  by_cases hi : i = extBufferIndex nba
  · exfalso
    have hrej : ∀ q ∈ rejectingStates nba, q ∉ nba.accept := fun q hq => hq q rfl
    have hprtR : ∀ n ≥ N, u n ∈ rejectingStates nba := fun n hn => by
      have := hprt n hn
      rwa [hi, extSetup_buffer_prt] at this
    have htrail : ∀ᶠ n in Filter.atTop, u n ∈ rejectingStates nba :=
      Filter.eventually_atTop.2 ⟨N, hprtR⟩
    obtain ⟨n, hacc, hrejq⟩ := (hinf.and_eventually htrail).exists
    exact hrej (u n) hrejq hacc
  · by_cases hd : DeterministicOnIn nba ((extSetup nba).prt i)
    · have hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule :=
        heuristicFamily_ruleOf_active_of_det nba i hi hd
      exact ⟨i, N + 1,
        heuristicDetTailSoundFamOfSettles nba dec σs w i N hrule hstart hrun hinf hprt⟩
    · have hacc : (extSetup nba).prt i ⊆ nba.accept := (hgood i hi).resolve_left hd
      have hbrk : (heuristicFamily nba).component.ruleOf i
          = acceptingBreakpointComponentRule ((extSetup nba).prt i) :=
        heuristicFamily_ruleOf_active_of_not_det nba i hi hd hacc
      obtain ⟨M, hM⟩ :=
        heuristicBreakpointTailSoundFamOfSettlesAcc nba dec σs w i N hbrk hacc hstart hrun hinf hprt
      exact ⟨i, M, hM⟩

/-- **NBA-to-DPA inclusion on the deterministic-or-all-accepting class.** -/
lemma heuristicDPAFam_accepts_of_nba_detOrAcc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hgood : ∀ j : Fin (extSetup nba).m, j ≠ extBufferIndex nba →
      DeterministicOnIn nba ((extSetup nba).prt j) ∨ (extSetup nba).prt j ⊆ nba.accept) :
    ωAcceptor.Accepts nba w →
      ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w := by
  rintro ⟨u, ⟨hstart, hrun⟩, hinf⟩
  obtain ⟨i, N, hS⟩ :=
    heuristicSoundAnalysisOfDetOrAcc nba dec σs w hgood hstart hrun hinf
  exact pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N hS

/-- **Language theorem on all-accepting NBAs (no determinism assumption):**
    the heuristic family DPA recognizes exactly the NBA language when every
    state of the NBA is accepting. -/
theorem heuristicDPAFam_language_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  ⟨heuristicDPAFam_sound_of_all_accept nba dec σs w hacc,
   heuristicDPAFam_accepts_of_nba_detOrAcc nba dec σs w
     (fun j _ => Or.inr (by rw [hacc]; exact Set.subset_univ _))⟩

/-- Without mixed SCCs, every active responsibility set consists of accepting
    states. -/
lemma extSetup_active_prt_subset_accept_of_noMixed [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hnoMixed : ∀ c : NbaSCC nba, ¬ RejectingSCC nba c → AcceptingSCC nba c)
    (j : Fin (extSetup nba).m) (hj : j ≠ extBufferIndex nba) :
    (extSetup nba).prt j ⊆ nba.accept := by
  classical
  intro q hq
  have hjlt : j.val < Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) := by
    have hlt := j.isLt
    change j.val < Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) + 1 at hlt
    have hbuf := extBufferIndex_val (Q := Q) (Symbol := Symbol) nba
    have hne : j.val ≠ Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) := by
      intro h
      exact hj (Fin.ext (by rw [h, hbuf]))
    omega
  let i : Fin (Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba)) := ⟨j.val, hjlt⟩
  have hjeq : j = extActiveIndex nba i := Fin.ext rfl
  rw [hjeq, extSetup_active_prt] at hq
  exact hnoMixed (q : NbaSCC nba) hq.1 q rfl

theorem heuristicDPAFam_accepts_of_nba_noMixed [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hnoMixed : ∀ c : NbaSCC nba, ¬ RejectingSCC nba c → AcceptingSCC nba c) :
    ωAcceptor.Accepts nba w →
      ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w :=
  heuristicDPAFam_accepts_of_nba_detOrAcc nba dec σs w
    (fun j hj => Or.inr (extSetup_active_prt_subset_accept_of_noMixed nba hnoMixed j hj))

/-- The final heuristic-family language theorem, reduced to the two remaining
    per-tuple analyses: sound analysis (NBA accepts → `TailSoundFam`) and
    complete analysis/transfer (DPA accepts → `TailCompleteFam` → NBA accepts).
    The sound transfer is discharged by `pluginDPAFam_accepts_of_tailSoundFam`. -/
theorem heuristicDPAFam_language_of_analyses [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w →
      ∃ (i : Fin (extSetup nba).m) (N : ℕ),
        TailSoundFam (heuristicFamily nba) nba dec σs w i N)
    (hCompleteAnalysis : ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w →
      ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
        TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  pluginDPAFam_complete (heuristicFamily nba) nba dec σs w hSoundAnalysis
    (fun i N hS => pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N hS)
    hCompleteAnalysis hCompleteTransfer

/-- **Family `stepRegime` ingredient:** a tracked successor inside the
    responsibility set makes the prune slice nonempty. -/
lemma heuristicPruneSliceNonemptyOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {u u' : Q} (hq : u ∈ (s.comps i).Qt) (htr : nba.Tr u x u')
    (hprt : u' ∈ (extSetup nba).prt i) :
    0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
  have hrel := heuristicRelocCompQtOfMemCompOfMemPrt nba s x i hq htr hprt
  have hqU : u' ∈ ⋃ j : Fin ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).get j).s := by
    rwa [← MacroState.toPreSlice_Qt] at hrel
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hqU
  obtain ⟨e', he', _⟩ := nonempty_entry_survives_prune
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).get j)
    (List.get_mem _ _) ⟨u', hj⟩
  exact List.length_pos_iff_exists_mem.mpr ⟨e', by simpa [RawState.pruneCompFam] using he'⟩

/-- Run-level `stepRegime` ingredient: the tracked standard tuple has a
    nonempty prune slice at every tracked step. -/
lemma heuristicStepRegimeHlenFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N n : ℕ)
    (hn : N ≤ n)
    (htrack : ∀ m ≥ N, u m ∈ ((heuristicRun nba dec σs w m).comps i).Qt)
    (hprt : ∀ m ≥ N, u m ∈ (extSetup nba).prt i)
    (hrun : ∀ m, nba.Tr (u m) (w m) (u (m + 1))) :
    0 < ((heuristicRun nba dec σs w n).pruneCompFam (heuristicFamily nba)
      nba (w n) dec i).slice.length :=
  heuristicPruneSliceNonemptyOfMemPrt nba (heuristicRun nba dec σs w n) (w n) i dec
    (htrack n hn) (hrun n) (hprt (n + 1) (by omega))

/-- Global rank profile of a tracked run in the heuristic family, indexed from
    the settling time `N`. -/
noncomputable def heuristicProfileFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (m : ℕ) : List ℕ :=
  ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple.rankProfileOf
    (u (N + m)) (htrack (N + m) (by omega))

lemma heuristicProfileFrom_eq_rankProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (m : ℕ) :
    ∃ pos : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
      ((heuristicRun nba dec σs w (N + m)).comps i).idxOf (u (N + m)) = some pos ∧
      heuristicProfileFrom nba dec σs w i N htrack m
        = RankTuple.rankProfile
            ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  have hmem : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  · unfold heuristicProfileFrom
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u (N + m)) _ pos hpos

/-- Uniform pool-size bound along the heuristic run. -/
lemma heuristicRun_poolSize_le_card [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, (heuristicRun nba dec σs w n).poolSize
      ≤ (extSetup nba).m * max 1 (Fintype.card Q) := by
  intro n
  induction n with
  | zero =>
    simp only [heuristicRun_zero, RawState.initFam]
    exact Nat.le_mul_of_pos_right _ (le_max_left 1 (Fintype.card Q))
  | succ n ih =>
    rw [heuristicRun_succ]
    exact (finalStepFam_poolSize_le_card (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec σs).trans
      (Nat.mul_le_mul_left _ (le_max_right 1 (Fintype.card Q)))

/-- Boundedness of the family global profiles. -/
lemma heuristicProfileFrom_hbounded [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (k : ℕ) :
    ∃ bound : ℕ, ∀ m,
      (Soundness.kcut k (heuristicProfileFrom nba dec σs w i N htrack m)).length ≤ bound ∧
      ∀ r ∈ Soundness.kcut k (heuristicProfileFrom nba dec σs w i N htrack m),
        r ≤ bound + k := by
  let B := (extSetup nba).m * max 1 (Fintype.card Q)
  refine ⟨max (k + 1) B, ?_⟩
  intro m
  obtain ⟨pos, _hidx, hprof⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
  have hpool : (heuristicRun nba dec σs w (N + m)).poolSize ≤ B :=
    heuristicRun_poolSize_le_card nba dec σs w (N + m)
  constructor
  · rw [hprof]
    exact (Soundness.kcut_length_le_of_pairwise_lt (RankTuple.rankProfile_strictly_increasing
      ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos)).trans
      (le_max_left _ _)
  · intro r hr
    rw [hprof] at hr
    have hlt := RankTuple.rankProfile_elements_lt_poolSize
      ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos r
      (Soundness.kcut_elements_mem r hr)
    have hB : B ≤ max (k + 1) B := le_max_right _ _
    omega

/-- The family profile at the next shifted step is the rank profile of the
    immediate successor position in the final component. -/
lemma heuristicProfileFrom_succ_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt) (m : ℕ) :
    ∃ h : u (N + m + 1) ∈ (((heuristicRun nba dec σs w (N + m)).finalStepFam
        (heuristicFamily nba) nba (w (N + m)) dec σs).comps i).Qt,
      heuristicProfileFrom nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfileOf
            (((heuristicRun nba dec σs w (N + m)).finalStepFam
              (heuristicFamily nba) nba (w (N + m)) dec σs).comps i).toRankTuple
            (u (N + m + 1)) h := by
  have hstep : N + (m + 1) = (N + m) + 1 := by omega
  refine ⟨?_, ?_⟩
  · simpa [heuristicRun_succ] using htrack (N + m + 1) (by omega)
  · unfold heuristicProfileFrom
    rfl

/-- The final component of a tracked standard-tuple step has positive arity. -/
lemma heuristicFinalCompArityPosFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (m : ℕ) :
    0 < ((((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
      nba (w (N + m)) dec σs).comps i).arity) := by
  have hprune : 0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.length :=
    heuristicPruneSliceNonemptyOfMemPrt nba (heuristicRun nba dec σs w (N + m))
      (w (N + m)) i dec (htrack (N + m) (by omega)) (hrun (N + m))
      (hprt (N + m + 1) (by omega))
  have hmerged : 0 < ((heuristicRun nba dec σs w (N + m)).mergedFam
      (heuristicFamily nba) nba (w (N + m)) dec σs i).length := by
    rw [RawState.mergedPosFam (heuristicRun nba dec σs w (N + m))
      (heuristicFamily nba) nba (w (N + m)) dec σs i hprune]
    rw [mergeSlice_length]
    omega
  change 0 < ((heuristicRun nba dec σs w (N + m)).mergedFam
    (heuristicFamily nba) nba (w (N + m)) dec σs i).length
  exact hmerged

/-- The distinguished leftmost position of the final component in the family
standard-tuple engine (`mRunDlt` analogue). -/
noncomputable def heuristicRunDlt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (m : ℕ) :
    Fin ((((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
      nba (w (N + m)) dec σs).comps i).arity) :=
  ⟨0, heuristicFinalCompArityPosFrom nba dec σs w i N htrack hprt hrun m⟩

/-- **Family `hmono_step`:** the single-step profile comparison reduces to the
    successor-profile comparison at the leftmost claiming reduced-successor
    position.  This is the family counterpart of `MacroState.hmono_step_global`;
    the remaining input `hstep_mono` is the local step/prune/merge profile
    monotonicity for the standard rule. -/
lemma heuristicHmonoStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (k m : ℕ)
    (hstep_mono : ∀ p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
        u (N + m + 1) ∈ MComponent.reducedSucc nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)) →
        Soundness.profileLEk k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
          (RankTuple.rankProfile
            ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)) :
    Soundness.profileLEk k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  have h_rc_i : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_tr := hrun (N + m)
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
  have h_pos_i : u (N + m) ∈ c.sets pos_n := by
    rw [MComponent.mem_Qt] at h_rc_i
    obtain ⟨j, hj⟩ := h_rc_i
    have h1 := RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hj
    have h2 : j = pos_n := Option.some.inj (h1.symm.trans hidx_n)
    rwa [h2] at hj
  have h_img_pos : u (N + m + 1) ∈ nba.setImage (c.sets pos_n) (w (N + m)) := by
    rw [LTS.mem_setImage]
    exact ⟨u (N + m), h_pos_i, h_tr⟩
  have h_img_qt : u (N + m + 1) ∈ nba.setImage c.Qt (w (N + m)) := by
    rw [LTS.mem_setImage]
    exact ⟨u (N + m), h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin c.arity, MComponent.reducedSucc nba c j (w (N + m)))
      = nba.setImage c.Qt (w (N + m)) := MComponent.reducedSucc_union_eq_image nba c (w (N + m))
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos_n : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_n : ℕ) < p := by omega
    have h_subset : c.sets pos_n ⊆ c.leftUnion p := by
      intro q hq
      simp only [MComponent.leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_n, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c.sets pos_n) (w (N + m))
        ⊆ nba.setImage (c.leftUnion p) (w (N + m)) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    rw [MComponent.reducedSucc] at hp_reduced
    exact absurd (h_img_subset h_img_pos) hp_reduced.2
  have h_step_mono := hstep_mono p hp_reduced
  have hq_p_mem : (c.sets p).Nonempty := by
    rw [MComponent.reducedSucc] at hp_reduced
    obtain ⟨h1, _⟩ := hp_reduced
    rw [LTS.mem_setImage] at h1
    obtain ⟨s, hs, _⟩ := h1
    exact ⟨s, hs⟩
  obtain ⟨q_p, hq_p_mem⟩ := hq_p_mem
  have hq_p_qt : q_p ∈ c.Qt := by
    rw [MComponent.mem_Qt]; exact ⟨p, hq_p_mem⟩
  have h_rc_i' : u (N + m) ∈ c.toRankTuple.Qt := h_rc_i
  have hq_p_qt' : q_p ∈ c.toRankTuple.Qt := hq_p_qt
  have h_at_q_p : RankTuple.rankProfileOf c.toRankTuple q_p hq_p_qt'
      = RankTuple.rankProfile c.toRankTuple p :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) q_p hq_p_qt' p hq_p_mem
  have h_at_rho : RankTuple.rankProfileOf c.toRankTuple (u (N + m)) h_rc_i'
      = RankTuple.rankProfile c.toRankTuple pos_n :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u (N + m)) h_rc_i' pos_n h_pos_i
  have h_pos_mono : Soundness.profileLEk k (RankTuple.rankProfile c.toRankTuple p)
      (RankTuple.rankProfile c.toRankTuple pos_n) := by
    have h_mono := RankTuple.profile_monotone c.toRankTuple k h_rc_i' hq_p_qt'
      pos_n h_pos_i p hq_p_mem hp_le
    rwa [h_at_rho, h_at_q_p] at h_mono
  rw [← h_at_n] at h_pos_mono
  exact Soundness.profileLEk_trans k h_step_mono h_pos_mono

/-- **Family `mK ≤ domRank` bridge for the standard rule:** the global
    dominating rank is below the standard tuple's prune `domRank` whenever its
    active-rank list is nonempty. -/
lemma mKFam_le_pruneDomRankOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hA : pruneA ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) ≠ []) :
    s.mKFam (heuristicFamily nba) nba x dec
      ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank := by
  apply RawState.mKFam_le_of_mem_events
  rw [RawState.eventsFam, Set.mem_union, RawState.greenFam, RawState.redFam]
  have hmem : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank
      ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green
        ∪ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
    have h1 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank
        ∈ pruneA ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) := by
      rw [show (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank
          = (pruneA ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)).minD
              (2 * Fintype.card Q + 1) from prune_domRank' _]
      exact minD_mem_of_ne_nil hA
    exact (mem_pruneA ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) _).mp h1
  rcases hmem with hg | hr
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, by rw [hrule]; simpa [standardComponentRule] using hg⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, by rw [hrule]; simpa [standardComponentRule] using hr⟩)

/-- The standard-rule relocated pre-slice: the stepped entries with wrong states
    removed, followed by the fresh incoming entry. -/
lemma heuristicStandardRelocPreSliceOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf j = standardComponentRule) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x j,
            s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
  simp only [standardComponentRule]
  rw [toPreSlice_standardRelocate]

/-- **Weakened right-child nonemptiness for the standard rule:** a position of
    rank `< k` (with `k ≤ domRank`) has a nonempty `Wᵢ`-weakened right child. -/
lemma heuristicRcWeakenedNonemptyOfRankLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hp : (((s.comps i).rank p : Fin s.poolSize) : ℕ) < k) :
    (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := by
  have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
          s.stepPool (by
            simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, hstd]
    rfl
  have hentryStep : (⟨MComponent.rightChild nba (s.comps i) p x,
      ((s.comps i).rank p).val⟩ : PreEntry Q)
      ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [hstepEq]
    have hlen : 2 * (p : ℕ) + 1
        < (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool (by simpa [RawState.offset, RawState.rawOffsetNat] using
              s.stepPool_bound i)).toPreSlice.length := by
      simp only [MComponent.toPreSlice_length, MComponent.step]
      omega
    have hget := step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) p
    rw [← hget]
    exact List.getElem_mem _
  have hentry : (⟨MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p).val⟩ : PreEntry Q)
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [hpre]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hentryStep, rfl⟩)
  have hr_dom : ((s.comps i).rank p).val
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank := hp.trans_le kdom
  exact nonempty_of_rank_lt_domRank ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    _ hentry (by simpa [RawState.pruneCompFam] using hr_dom)

/-- The weakened right-child entry of a standard tuple occurs in the relocated
    pre-slice. -/
lemma heuristicStandardRelocEntryRightMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity) :
    (⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p).val⟩ : PreEntry Q)
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice := by
  have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
          s.stepPool (by
            simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, hstd]
    rfl
  have hentryStep : (⟨MComponent.rightChild nba (s.comps i) p x,
      ((s.comps i).rank p).val⟩ : PreEntry Q)
      ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [hstepEq]
    have hlen : 2 * (p : ℕ) + 1
        < (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool (by
              simpa [RawState.offset, RawState.rawOffsetNat] using
                s.stepPool_bound i)).toPreSlice.length := by
      simp only [MComponent.toPreSlice_length, MComponent.step]
      omega
    have hget := step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) p
    rw [← hget]
    exact List.getElem_mem _
  rw [hpre]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hentryStep, rfl⟩)

/-- **Weakened right-child survivor for the standard rule:** when nonempty,
    the weakened right child survives prune at a concrete position with the
    same set and rank at most the source rank. -/
lemma heuristicRightChildSurvivorPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
        = (MComponent.rightChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
        ≤ ((s.comps i).rank p).val := by
  have hentry := heuristicStandardRelocEntryRightMem nba s x i hstd p
  obtain ⟨e', he', hset, hrank⟩ := nonempty_entry_survives_prune_rank_le
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (⟨MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p).val⟩ : PreEntry Q)
    hentry hne
  obtain ⟨a, ha, heq⟩ := List.mem_iff_getElem.mp (by
    simpa [RawState.pruneCompFam] using he')
  have ha' : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    simpa [RawState.pruneCompFam] using ha
  have hget : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha' = e' := by
    simpa [RawState.pruneCompFam] using heq
  refine ⟨a, ha', ?_, ?_⟩
  · rw [hget]
    simpa using hset
  · rw [hget]
    exact hrank

/-- The final component's arity is the merge spec's `grpMax + 1`. -/
lemma finalCompCFam_arity_eq_grpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
  change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = _
  rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos,
    mergeSlice_length]

/-- Family `mhpsiR`: the merge-spec group of the surviving weakened right child. -/
noncomputable def heuristicMhpsiR [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grpMax
        + 1) :=
  ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
    ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose,
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)
        ).grp_le_grpMax _)⟩

/-- Family `mhpsiF`: `mhpsiR` cast to the final-component arity. -/
noncomputable def heuristicMhpsiF [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
  Fin.cast (finalCompCFam_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).symm
    (heuristicMhpsiR nba s x dec σs i hstd p hne)

@[simp] lemma heuristicMhpsiF_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMhpsiF nba s x dec σs i hstd p hne).val
      = (heuristicMhpsiR nba s x dec σs i hstd p hne).val := rfl

/-- The surviving weakened right child has a prune entry with its exact source rank. -/
lemma heuristicPruneOfRcSurvivorRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hjk : ((s.comps i).rank p : ℕ) < k)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∃ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i)
      ∧ e'.r = ((s.comps i).rank p : ℕ) := by
  let e : PreEntry Q := ⟨MComponent.rightChild nba (s.comps i) p x
    \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
  have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
    heuristicStandardRelocEntryRightMem nba s x i hstd p
  have hunique : ∀ e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e'.s = e.s → e'.r = e.r := by
    intro e' he' hs'
    have heq := pairwise_set_entry_eq
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (toPreSlice_pairwise_disjoint _) e e' he_mem he' hne hs'.symm
    rw [← heq]
  have hr_lt : e.r < (prune ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)).domRank :=
    lt_of_lt_of_le hjk (by simpa [RawState.pruneCompFam] using hdom)
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_preserves_low_rank_nonempty ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
      e he_mem hne hunique hr_lt
  exact ⟨e', by simpa [RawState.pruneCompFam] using he'mem, he's, he'r⟩

/-- The merged entry at `mhpsiR p` is exactly the surviving weakened right-child entry. -/
lemma heuristicMhpsiR_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose))
        (heuristicMhpsiR nba s x dec σs i hstd p hne)
      = (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose]'
        (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose := by
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  have hle := hsp.choose_spec.choose_spec.2
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).r < k := lt_of_le_of_lt hle hjk
  rw [heuristicMhpsiR]
  exact mergedEntry_of_lt_k (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm) hk
    ⟨hsp.choose, hsp.choose_spec.choose⟩ hlt

/-- **`hmerged_at` for the family standard rule:** the merged rank at
    `mhpsiR p` is exactly the source rank of `p` when `rank p < k`. -/
lemma heuristicMhpsiR_mergedEntry_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose))
        (heuristicMhpsiR nba s x dec σs i hstd p hne)).r
      = ((s.comps i).rank p : ℕ) := by
  classical
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne with hhsp
  have hme := heuristicMhpsiR_mergedEntry nba s x dec σs i hstd hk p hne hjk
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    heuristicPruneOfRcSurvivorRank nba s x i dec hstd k kdom p hjk hne
  have ha_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s
      = (MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i) :=
    hsp.choose_spec.choose_spec.1
  have hpw : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have ha_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose) = e' := by
    obtain ⟨b, hb_len, hb_eq⟩ := List.mem_iff_getElem.mp (by
      simpa [RawState.pruneCompFam] using he'mem)
    have hb_len' : b < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
      simpa [RawState.pruneCompFam] using hb_len
    have hb_eq' : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb_len' = e' := by
      simpa [RawState.pruneCompFam] using hb_eq
    have hleft : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
        hsp.choose_spec.choose).s = e'.s := ha_set.trans he's.symm
    have hright : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb_len').s
        = e'.s := congrArg PreEntry.s hb_eq'
    have h : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
        hsp.choose_spec.choose).s
        = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb_len').s :=
      hleft.trans hright.symm
    have hinj := prune_slice_set_injective
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) hpw
      hsp.choose b hsp.choose_spec.choose hb_len' h
    subst hinj
    exact hb_eq'
  rw [hme, ha_eq]
  exact he'r

/-- The merged-family rank at a merge-spec group equals the merged-entry rank. -/
lemma heuristicMergedFam_rank_eq_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1)) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(g0 : ℕ), by
          have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos) g0).r := by
  rw [List.get_eq_getElem]
  simp only [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos]
  rw [mergeSlice_getElem]

/-- Total family ψ-map: `mhpsiF` on nonempty weakened right children, a default
    otherwise. -/
noncomputable def heuristicMhpsiFOr [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity) :
    Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
  if h : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
  then heuristicMhpsiF nba s x dec σs i hstd p h else dflt

@[simp] lemma heuristicMhpsiFOr_of_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (h : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    heuristicMhpsiFOr nba s x dec σs i hstd dflt p
      = heuristicMhpsiF nba s x dec σs i hstd p h := by
  unfold heuristicMhpsiFOr
  rw [dite_eq_left h]

/-- **Merged-family rank transport:** for any get index (not necessarily the
    constructed merge-spec index), the merged rank equals the merge-entry rank.
    Uses `getElem?` transport to avoid dependent `List.get` rewriting. -/
lemma heuristicMergedFam_get_rank_eq_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (j : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hj : (j : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(j : ℕ), hj⟩).r := by
  have hL : s.mergedFam (heuristicFamily nba) nba x dec σs i
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos) :=
    RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
  have hsomeL : (s.mergedFam (heuristicFamily nba) nba x dec σs i)[(j : ℕ)]?
      = some ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j) := by
    rw [List.get_eq_getElem, List.getElem?_eq_getElem]
  have hsomeM : (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos))[(j : ℕ)]?
      = some (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(j : ℕ), hj⟩) := by
    rw [mergeSlice_eq, List.getElem?_ofFn]
    simp [hj]
  have hsomeLM : (s.mergedFam (heuristicFamily nba) nba x dec σs i)[(j : ℕ)]?
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos))[(j : ℕ)]? :=
    congrArg (fun L => L[(j : ℕ)]?) hL
  have hsome : some ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j)
      = some (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(j : ℕ), hj⟩) := by
    rw [← hsomeL, hsomeLM, hsomeM]
  exact congrArg PreEntry.r (Option.some.inj hsome)

/-- **ψ-map rank bound:** the final rank at `mhpsiF p` is at most the source
    rank of `p` for `rank p < k`. -/
lemma heuristicMhpsiF_rank_le [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have hval : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMhpsiF nba s x dec σs i hstd p hne)).r := rfl
  rw [hval]
  have hj : (heuristicMhpsiF nba s x dec σs i hstd p hne).val
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
    exact (heuristicMhpsiF nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hpos
    (heuristicMhpsiF nba s x dec σs i hstd p hne) hj]
  have hfin : (⟨(heuristicMhpsiF nba s x dec σs i hstd p hne).val, hj⟩
      : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
      = heuristicMhpsiR nba s x dec σs i hstd p hne := by
    apply Fin.ext
    rfl
  rw [show (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        ⟨(heuristicMhpsiF nba s x dec σs i hstd p hne).val, hj⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        (heuristicMhpsiR nba s x dec σs i hstd p hne)).r from by rw [hfin]]
  rw [heuristicMhpsiR_mergedEntry_rank nba s x dec σs i hstd hk kdom p hne hjk]
  exact rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _

/-- **Step rank shape for the standard rule:** a stepped entry rank is either
    fresh (`≥ poolSize`) or an inherited old component rank. -/
lemma heuristicStepRankShape [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q)
    (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice) :
    s.poolSize ≤ e.r
      ∨ ∃ p : Fin (s.comps i).arity, e.r = ((s.comps i).rank p : ℕ) := by
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
          s.stepPool (by
            simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, hstd]
    rfl
  have he' : e ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
      s.stepPool (by
        simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)).toPreSlice := by
    rwa [hstepEq] at he
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he'
  rw [toPreSlice_getElem]
  simp only [MComponent.step]
  let p : Fin ((s.comps i).arity * 2) := ⟨n, by
    have h' := hn
    rw [MComponent.toPreSlice_length,
      show (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
        s.stepPool (by
          simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)).arity
        = (s.comps i).arity * 2 from rfl] at h'
    exact h'⟩
  change s.poolSize ≤ ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val
    ∨ ∃ q : Fin (s.comps i).arity,
        ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val = ((s.comps i).rank q : ℕ)
  by_cases hb : ((s.comps i).stepSplit p).2.val = 0
  · left
    rw [MComponent.stepRank_left (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := _) hb]
    change s.poolSize ≤ s.poolSize + s.offset i + ↑((s.comps i).stepSplit p).1
    omega
  · right
    rw [MComponent.stepRank_right (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := _) hb]
    exact ⟨((s.comps i).stepSplit p).1, rfl⟩

/-- **Origin of a low standard-pruned rank:** a pruned rank `r < k` is either
    an old component rank or fresh (`poolSize ≤ r`). -/
lemma heuristicPrunedLtDomRankOrigin [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) (k : ℕ)
    (hdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (r : ℕ) (hr_mem : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hrk : r < k) :
    (∃ m : Fin (s.comps i).arity, r = ((s.comps i).rank m : ℕ)) ∨ s.poolSize ≤ r := by
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hprune : s.pruneCompFam (heuristicFamily nba) nba x dec i = prune ps (dec := dec) := by
    rw [hps]
    rfl
  rw [hprune] at hdom hr_mem
  have hr_dom : r < (prune ps (dec := dec)).domRank := hrk.trans_le hdom
  obtain ⟨e, he_mem, _he_ne, he_r⟩ :=
    surviving_rank_below_domRank_from_nonempty ps r hr_mem hr_dom
  rw [hps, heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he_mem
  rcases List.mem_append.mp he_mem with hmap | hsingle
  · obtain ⟨e0, he0_mem, he0_eq⟩ := List.mem_map.mp hmap
    have he0_r : e0.r = r := (congrArg PreEntry.r he0_eq).trans he_r
    rcases heuristicStepRankShape nba s x i hstd e0 he0_mem with hfresh | hold
    · right; rw [he0_r] at hfresh; exact hfresh
    · left; obtain ⟨m, hm⟩ := hold; exact ⟨m, he0_r ▸ hm⟩
  · rw [List.mem_singleton] at hsingle
    right
    rw [← he_r, hsingle]
    change s.poolSize ≤ s.stepPool + i.val
    omega

/-- **Family merged-slice injectivity:** distinct merged positions have distinct
    ranks. -/
lemma heuristicMergedFam_get_inj [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    {g₁ g₂ : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length}
    (h : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g₁).r
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g₂).r) : g₁ = g₂ := by
  by_contra hne
  have hnod := RawState.mergedRanksNodupFam s (heuristicFamily nba) nba x dec σs i
  have hvm : g₁.val ≠ g₂.val := fun hh => hne (Fin.ext hh)
  have hb₁ : g₁.val < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).map (·.r)).length := by
    rw [List.length_map]; exact g₁.isLt
  have hb₂ : g₂.val < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).map (·.r)).length := by
    rw [List.length_map]; exact g₂.isLt
  have := pointwise_ne_of_nodup hnod g₁.val g₂.val hb₁ hb₂ hvm
  apply this
  simp only [List.getElem_map]
  simpa only [List.get_eq_getElem] using h

/-- The value of `heuristicMhpsiR` is the merge-spec group value of the
    survivor position. -/
@[simp] lemma heuristicMhpsiR_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMhpsiR nba s x dec σs i hstd p hne).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose,
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩ := rfl

/-- **Relocated right-child set:** at index `2j+1` the standard relocated
    pre-slice carries the `Wᵢ`-weakened right child of `j`. -/
lemma heuristicRelocSetRight [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hlen : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlen).s
      = MComponent.rightChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    rw [RawState.stepCompFam, hstd]
    rfl
  let f : PreEntry Q → PreEntry Q := fun e =>
    (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  let mapped : List (PreEntry Q) := (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map f
  have hpre : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
          s.stepPool + i.val⟩ : PreEntry Q)] :=
    heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hlen' : 2 * (j : ℕ) + 1 < mapped.length := by
    dsimp only [mapped, f]
    rw [List.length_map, hstepEq, MComponent.toPreSlice_length]
    change 2 * (j : ℕ) + 1 < (s.comps i).arity * 2
    have := j.isLt
    omega
  have hsomeL : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]?
      = some ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlen) :=
    List.getElem?_eq_getElem hlen
  have hsomeM : (mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
        s.stepPool + i.val⟩ : PreEntry Q)])[2 * (j : ℕ) + 1]?
      = some (mapped[2 * (j : ℕ) + 1]'hlen') := by
    rw [List.getElem?_append_left hlen']
    exact List.getElem?_eq_getElem hlen'
  have hget? : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]?
      = (mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
          s.stepPool + i.val⟩ : PreEntry Q)])[2 * (j : ℕ) + 1]? :=
    congrArg (fun L => L[2 * (j : ℕ) + 1]?) hpre
  have hval : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlen
      = mapped[2 * (j : ℕ) + 1]'hlen' := by
    have : some ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlen)
        = some (mapped[2 * (j : ℕ) + 1]'hlen') := by
      rw [← hsomeL, hget?, hsomeM]
    exact Option.some.inj this
  have hlenStep : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    dsimp only [mapped] at hlen'
    rwa [List.length_map] at hlen'
  have hsomeStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]?
      = some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlenStep) :=
    List.getElem?_eq_getElem hlenStep
  have hmap? : mapped[2 * (j : ℕ) + 1]?
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]?).map f := by
    dsimp only [mapped]
    rw [List.getElem?_map]
  have hvalMap : mapped[2 * (j : ℕ) + 1]'hlen'
      = f ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlenStep) := by
    have : some (mapped[2 * (j : ℕ) + 1]'hlen')
        = some (f ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (j : ℕ) + 1]'hlenStep)) := by
      rw [← List.getElem?_eq_getElem hlen', hmap?, hsomeStep]
      rfl
    exact Option.some.inj this
  have hlenStep' : 2 * (j : ℕ) + 1 < stepC.toPreSlice.length := by
    have h := hlenStep
    rw [hstepEq] at h
    exact h
  have hgetStep? : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]?
      = stepC.toPreSlice[2 * (j : ℕ) + 1]? :=
    congrArg (fun C : MComponent Q s.stepPool => C.toPreSlice[2 * (j : ℕ) + 1]?) hstepEq
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlenStep
      = stepC.toPreSlice[2 * (j : ℕ) + 1]'hlenStep' := by
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlenStep)
        = some (stepC.toPreSlice[2 * (j : ℕ) + 1]'hlenStep') := by
      rw [← hsomeStep, hgetStep?, List.getElem?_eq_getElem hlenStep']
    exact Option.some.inj this
  rw [hval, hvalMap]
  dsimp only [f]
  rw [hvalStep]
  dsimp only [stepC]
  rw [step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) j]

/-- **ψ slot monotonicity:** for `< k` positions, the ψ survivor group is
    strictly ordered by the source position order. -/
lemma heuristicMhpsiR_pos_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hr₁ : ((s.comps i).rank j₁ : ℕ) < k) (hr₂ : ((s.comps i).rank j₂ : ℕ) < k) :
    (heuristicMhpsiR nba s x dec σs i hstd j₁ hne₁).val
      < (heuristicMhpsiR nba s x dec σs i hstd j₂ hne₂).val := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  set a₁ := (heuristicRightChildSurvivorPos nba s x i dec hstd j₁ hne₁).choose
  set a₂ := (heuristicRightChildSurvivorPos nba s x i dec hstd j₂ hne₂).choose
  have ha₁ := (heuristicRightChildSurvivorPos nba s x i dec hstd j₁ hne₁).choose_spec.choose
  have hs₁ := (heuristicRightChildSurvivorPos nba s x i dec hstd j₁ hne₁).choose_spec.choose_spec.1
  have hr₁' := (heuristicRightChildSurvivorPos nba s x i dec hstd j₁ hne₁).choose_spec.choose_spec.2
  have ha₂ := (heuristicRightChildSurvivorPos nba s x i dec hstd j₂ hne₂).choose_spec.choose
  have hs₂ := (heuristicRightChildSurvivorPos nba s x i dec hstd j₂ hne₂).choose_spec.choose_spec.1
  have hr₂' := (heuristicRightChildSurvivorPos nba s x i dec hstd j₂ hne₂).choose_spec.choose_spec.2
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have h₁len : 2 * (j₁ : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]
    have := j₁.isLt; omega
  have h₂len : 2 * (j₂ : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]
    have := j₂.isLt; omega
  have hgi₁ : (ps[2 * (j₁ : ℕ) + 1]'h₁len).s
      = MComponent.rightChild nba (s.comps i) j₁ x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd j₁ (by simpa [hps] using h₁len)
  have hgi₂ : (ps[2 * (j₂ : ℕ) + 1]'h₂len).s
      = MComponent.rightChild nba (s.comps i) j₂ x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd j₂ (by simpa [hps] using h₂len)
  have hne₁' : (ps[2 * (j₁ : ℕ) + 1]'h₁len).s.Nonempty := by rw [hgi₁]; exact hne₁
  have hne₂' : (ps[2 * (j₂ : ℕ) + 1]'h₂len).s.Nonempty := by rw [hgi₂]; exact hne₂
  obtain ⟨b₁, b₂, hb₁, hb₂, hb₁_s, hb₂_s, hab⟩ :=
    prune_slice_s_order ps (2 * (j₁ : ℕ) + 1) (2 * (j₂ : ℕ) + 1) h₁len h₂len (by omega)
      hne₁' hne₂'
  have hpw : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have ha₁' : a₁ < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := ha₁
  have ha₂' : a₂ < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := ha₂
  have hs₁' : ((prune ps).slice[a₁]'ha₁').s
      = MComponent.rightChild nba (s.comps i) j₁ x
          \ s.WiFam (heuristicFamily nba) nba x i := hs₁
  have hs₂' : ((prune ps).slice[a₂]'ha₂').s
      = MComponent.rightChild nba (s.comps i) j₂ x
          \ s.WiFam (heuristicFamily nba) nba x i := hs₂
  have h₁eq : ((prune ps).slice[b₁]'hb₁).s = ((prune ps).slice[a₁]'ha₁').s := by
    rw [hb₁_s, hs₁', hgi₁]
  have h₂eq : ((prune ps).slice[b₂]'hb₂).s = ((prune ps).slice[a₂]'ha₂').s := by
    rw [hb₂_s, hs₂', hgi₂]
  have hb₁a₁ := prune_slice_set_injective ps hpw b₁ a₁ hb₁ ha₁' h₁eq
  have hb₂a₂ := prune_slice_set_injective ps hpw b₂ a₂ hb₂ ha₂' h₂eq
  have hlt : a₁ < a₂ := by rw [← hb₁a₁, ← hb₂a₂]; exact hab
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)
  have hle : σm.grp ⟨a₁, ha₁⟩ ≤ σm.grp ⟨a₂, ha₂⟩ :=
    mergeSlotOf_le σm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (Nat.le_of_lt hlt)
  have hne_slot : σm.grp ⟨a₁, ha₁⟩ ≠ σm.grp ⟨a₂, ha₂⟩ := by
    intro heq
    have hpw' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice).Pairwise
        (fun a b => Disjoint a.s b.s) := by
      rw [show (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice = (prune ps).slice from rfl]
      exact prune_slice_pairwise_disjoint ps hpw
    have hne_all : ∀ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice, e.s.Nonempty :=
      prune_keeps_nonempty ps
    have hr₁'' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a₁]'ha₁).r < k :=
      lt_of_le_of_lt hr₁' hr₁
    have hr₂'' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a₂]'ha₂).r < k :=
      lt_of_le_of_lt hr₂' hr₂
    have hinj := mergeSlotOf_inj_of_lt_k (σ := σm) hpw' hne_all ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      (lt_of_lt_of_le hr₁'' hk) (lt_of_lt_of_le hr₂'' hk) heq
    have h2 : a₁ = a₂ := hinj
    omega
  have hv₁ : (heuristicMhpsiR nba s x dec σs i hstd j₁ hne₁).val
      = σm.grp ⟨a₁, ha₁⟩ := by
    rw [heuristicMhpsiR_val]
  have hv₂ : (heuristicMhpsiR nba s x dec σs i hstd j₂ hne₂).val
      = σm.grp ⟨a₂, ha₂⟩ := by
    rw [heuristicMhpsiR_val]
  rw [hv₁, hv₂]
  omega

/-- **ψ order injectivity:** strict order of ψ survivor groups reflects the
    source position order. -/
lemma heuristicMhpsiR_lt_of_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (j m : Fin (s.comps i).arity)
    (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (h : (heuristicMhpsiR nba s x dec σs i hstd j hne_j).val
      < (heuristicMhpsiR nba s x dec σs i hstd m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  by_contra hne
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne) with hmlt | hmeq
  · have := heuristicMhpsiR_pos_lt nba s x dec σs i hstd hk m j hmlt hne_m hne_j hmk hjk
    omega
  · have hmj : m = j := Fin.ext hmeq
    subst hmj
    omega

lemma heuristicMhpsiF_lt_of_val_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (j m : Fin (s.comps i).arity)
    (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (h : (heuristicMhpsiF nba s x dec σs i hstd j hne_j).val
      < (heuristicMhpsiF nba s x dec σs i hstd m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  rw [heuristicMhpsiF_val, heuristicMhpsiF_val] at h
  exact heuristicMhpsiR_lt_of_lt nba s x dec σs i hstd hk j m hjk hmk hne_j hne_m h

/-- **Final-rank comparison:** on the global dense ranking, final ranks
    compare exactly as the underlying merged ranks. -/
lemma heuristicFinalCompRankLtIff [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    {j k : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity} :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k
      ↔ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).r
        < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k).r := by
  have hj := RawState.memAllRanksGetFam s (heuristicFamily nba) nba x dec σs i j
  have hk := RawState.memAllRanksGetFam s (heuristicFamily nba) nba x dec σs i k
  have hval : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r := fun g => rfl
  constructor
  · intro h
    rw [Fin.lt_def, hval j, hval k] at h
    exact (rankShift_lt_iff_of_mem hj hk).mp h
  · intro h
    rw [Fin.lt_def, hval j, hval k]
    exact (rankShift_lt_iff_of_mem hj hk).mpr h

/-- The merged rank at `mhpsiF p` equals the source rank (family `hmergedj`). -/
lemma heuristicMhpsiF_mergedEntry_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (heuristicMhpsiF nba s x dec σs i hstd p hne)).r = ((s.comps i).rank p : ℕ) := by
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have hj : (heuristicMhpsiF nba s x dec σs i hstd p hne).val
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
    exact (heuristicMhpsiF nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hpos
    (heuristicMhpsiF nba s x dec σs i hstd p hne) hj]
  have hfin : (⟨(heuristicMhpsiF nba s x dec σs i hstd p hne).val, hj⟩
      : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
      = heuristicMhpsiR nba s x dec σs i hstd p hne := by
    apply Fin.ext
    rfl
  rw [show (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        ⟨(heuristicMhpsiF nba s x dec σs i hstd p hne).val, hj⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        (heuristicMhpsiR nba s x dec σs i hstd p hne)).r from by rw [hfin]]
  exact heuristicMhpsiR_mergedEntry_rank nba s x dec σs i hstd hk kdom p hne hjk

/-- **ψ position monotonicity:** the ψ-map preserves the strict source order
    on `< k` positions. -/
lemma heuristicMhpsiF_pos_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hr₁ : ((s.comps i).rank j₁ : ℕ) < k) (hr₂ : ((s.comps i).rank j₂ : ℕ) < k) :
    (heuristicMhpsiF nba s x dec σs i hstd j₁ hne₁).val
      < (heuristicMhpsiF nba s x dec σs i hstd j₂ hne₂).val := by
  rw [heuristicMhpsiF_val, heuristicMhpsiF_val]
  exact heuristicMhpsiR_pos_lt nba s x dec σs i hstd hk j₁ j₂ hjj hne₁ hne₂ hr₁ hr₂

/-- **Family ψ parent correspondence:** for a `< k` position, the final-component
    parent of `mhpsiFOr j` is the `mhpsiFOr`-image of the original parent. -/
lemma heuristicMhpsiFOr_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hjk : ((s.comps i).rank j : ℕ) < k) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt j)
      = Option.map (heuristicMhpsiFOr nba s x dec σs i hstd dflt)
          ((s.comps i).parent j) := by
  classical
  have hne_j := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hjk
  have hpsiOr_j : heuristicMhpsiFOr nba s x dec σs i hstd dflt j
      = heuristicMhpsiF nba s x dec σs i hstd j hne_j :=
    heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt j hne_j
  rw [hpsiOr_j]
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd j hne_j).choose_spec.choose
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hmergedj : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (heuristicMhpsiF nba s x dec σs i hstd j hne_j)).r = ((s.comps i).rank j : ℕ) :=
    heuristicMhpsiF_mergedEntry_rank nba s x dec σs i hstd hk kdom j hne_j hjk
  have hlej : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd j hne_j)).val
      ≤ ((s.comps i).rank j : ℕ) :=
    heuristicMhpsiF_rank_le nba s x dec σs i hstd hk kdom j hne_j hjk
  by_cases hpar : (s.comps i).parent j = none
  · rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMhpsiF nba s x dec σs i hstd j hne_j) = some z' := hz'.symm
    have h_psi_lt_z : (heuristicMhpsiF nba s x dec σs i hstd j hne_j).val < (z' : ℕ) :=
      RankTuple.parent_right_of
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hz'_eq
    have h_rk_z_lt : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z'
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMhpsiF nba s x dec σs i hstd j hne_j) :=
      RankTuple.parent_rank_lt
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hz'_eq
    have hmerged_z_lt : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z').r
        < ((s.comps i).rank j : ℕ) := by
      have h := (heuristicFinalCompRankLtIff nba s x dec σs i).mp h_rk_z_lt
      rwa [hmergedj] at h
    have hme_z_lt : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨(z' : ℕ), hgtop z'⟩).r < s.mKFam (heuristicFamily nba) nba x dec := by
      rw [← hget_me z']; omega
    obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(z' : ℕ), hgtop z'⟩
    have ha_lt_k : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
        < k := by
      rw [← ha_eq, ← hget_me z']; omega
    rcases heuristicPrunedLtDomRankOrigin nba s x i dec hstd hsp k kdom
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
        (List.mem_map.mpr ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt,
          List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
      have hne_m := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom m hm_lt_k
      have hz_rank : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z').r
          = ((s.comps i).rank m : ℕ) := by
        rw [hget_me z', ha_eq, hm_rk]
      have hz_eq_m : z' = heuristicMhpsiF nba s x dec σs i hstd m hne_m :=
        heuristicMergedFam_get_inj nba s x dec σs i
          (hz_rank.trans
            (heuristicMhpsiF_mergedEntry_rank nba s x dec σs i hstd hk kdom m hne_m hm_lt_k).symm)
      have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
        have hlt : (heuristicMhpsiF nba s x dec σs i hstd j hne_j).val
            < (heuristicMhpsiF nba s x dec σs i hstd m hne_m).val := by
          rw [← hz_eq_m]; exact h_psi_lt_z
        exact heuristicMhpsiF_lt_of_val_lt nba s x dec σs i hstd hk j m hjk hm_lt_k hne_j hne_m hlt
      have hle := RankTuple.parent_none_no_smaller
        (c := (s.comps i).toRankTuple) hpar h_j_lt_m
      have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
        rw [← hm_rk, ← ha_eq, ← hget_me z']
        exact hmerged_z_lt
      rw [Fin.le_def] at hle
      omega
    · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
      have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
        have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
            < ((s.comps i).rank j : ℕ) := by
          rw [← ha_eq, ← hget_me z']; exact hmerged_z_lt
        omega
      exact absurd hlt (lt_irrefl _)
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    have hpar_eq : (s.comps i).parent j = some q := hq.symm
    rw [hpar_eq, Option.map_some]
    have hj_lt_q : (j : ℕ) < (q : ℕ) :=
      RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar_eq
    have hq_rk_lt : (s.comps i).rank q < (s.comps i).rank j :=
      RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar_eq
    have hq_lt_k : ((s.comps i).rank q : ℕ) < k := by
      rw [Fin.lt_def] at hq_rk_lt; omega
    have hne_q := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hq_lt_k
    have hpsiOr_q : heuristicMhpsiFOr nba s x dec σs i hstd dflt q
        = heuristicMhpsiF nba s x dec σs i hstd q hne_q :=
      heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt q hne_q
    have h_psi_lt : (heuristicMhpsiF nba s x dec σs i hstd j hne_j).val
        < (heuristicMhpsiF nba s x dec σs i hstd q hne_q).val :=
      heuristicMhpsiF_pos_lt nba s x dec σs i hstd hk j q hj_lt_q hne_j hne_q hjk hq_lt_k
    have h_rk_q_lt_j : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd q hne_q)
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMhpsiF nba s x dec σs i hstd j hne_j) := by
      rw [heuristicFinalCompRankLtIff,
        heuristicMhpsiF_mergedEntry_rank nba s x dec σs i hstd hk kdom q hne_q hq_lt_k,
        heuristicMhpsiF_mergedEntry_rank nba s x dec σs i hstd hk kdom j hne_j hjk]
      exact hq_rk_lt
    have hmin : ∀ (k' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
        (heuristicMhpsiF nba s x dec σs i hstd j hne_j).val < (k' : ℕ) →
        (k' : ℕ) < (heuristicMhpsiF nba s x dec σs i hstd q hne_q).val →
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMhpsiF nba s x dec σs i hstd j hne_j)).val
          ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val := by
      intro k' hkj' hkq'
      by_contra hcon
      have hrk' : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
          < ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMhpsiF nba s x dec σs i hstd j hne_j)).val := by omega
      have hlt_dense : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r
          < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMhpsiF nba s x dec σs i hstd j hne_j)).r :=
        (heuristicFinalCompRankLtIff nba s x dec σs i).mp (Fin.lt_def.mpr hrk')
      rw [hmergedj] at hlt_dense
      have hme_k_lt : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(k' : ℕ), hgtop k'⟩).r < s.mKFam (heuristicFamily nba) nba x dec := by
        rw [← hget_me k']; omega
      obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(k' : ℕ), hgtop k'⟩
      have ha_lt_k : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
          < k := by
        rw [← ha_eq, ← hget_me k']; omega
      rcases heuristicPrunedLtDomRankOrigin nba s x i dec hstd hsp k kdom
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
          (List.mem_map.mpr ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt,
            List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
      · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
        have hne_m := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom m hm_lt_k
        have hk'_rank : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r
            = ((s.comps i).rank m : ℕ) := by
          rw [hget_me k', ha_eq, hm_rk]
        have hk'_eq_m : k' = heuristicMhpsiF nba s x dec σs i hstd m hne_m :=
          heuristicMergedFam_get_inj nba s x dec σs i
            (hk'_rank.trans
              (heuristicMhpsiF_mergedEntry_rank nba s x dec σs i hstd hk kdom m hne_m hm_lt_k).symm)
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          have hlt : (heuristicMhpsiF nba s x dec σs i hstd j hne_j).val
              < (heuristicMhpsiF nba s x dec σs i hstd m hne_m).val := by
            rw [← hk'_eq_m]; exact hkj'
          exact heuristicMhpsiF_lt_of_val_lt nba s x dec σs i hstd hk j m hjk hm_lt_k
            hne_j hne_m hlt
        have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
          have hlt : (heuristicMhpsiF nba s x dec σs i hstd m hne_m).val
              < (heuristicMhpsiF nba s x dec σs i hstd q hne_q).val := by
            rw [← hk'_eq_m]; exact hkq'
          exact heuristicMhpsiF_lt_of_val_lt nba s x dec σs i hstd hk m q hm_lt_k hq_lt_k
            hne_m hne_q hlt
        have hle := RankTuple.parent_interval (c := (s.comps i).toRankTuple) hpar_eq
          h_j_lt_m h_m_lt_q
        have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
          rw [← hm_rk, ← ha_eq, ← hget_me k']
          exact hlt_dense
        rw [Fin.le_def] at hle
        omega
      · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
        have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
          have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
              < ((s.comps i).rank j : ℕ) := by
            rw [← ha_eq, ← hget_me k']; exact hlt_dense
          omega
        exact absurd hlt (lt_irrefl _)
    rw [RankTuple.parent_eq_some
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      h_psi_lt h_rk_q_lt_j hmin]
    simp only [hpsiOr_q]

/-- **Family single-step ψ profile monotonicity:** the successor profile at the
    `mhpsiFOr`-image of a `< k` source position is `profileLEk`-dominated by the
    source position's profile. -/
lemma heuristicStepProfileMonoMhpsiFOr [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    Soundness.profileLEk k
      (RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt p))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    (fun q => heuristicMhpsiFOr nba s x dec σs i hstd dflt q)
    (fun q => ((s.comps i).rank q : ℕ) < k)
    (fun q hq => by
      have hne_q := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hq
      rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt q hne_q]
      exact heuristicMhpsiF_rank_le nba s x dec σs i hstd hk kdom q hne_q hq)
    (fun q hq => heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dflt hq)
    (fun q hq q' hq' => by
      have hlt := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
      rw [Fin.lt_def] at hlt
      omega)
    k p hp

/-- **Relocated left-child set:** at index `2j` the standard relocated
    pre-slice carries the `Wᵢ`-weakened left child of `j`. -/
lemma heuristicRelocSetLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hlen : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    rw [RawState.stepCompFam, hstd]
    rfl
  let f : PreEntry Q → PreEntry Q := fun e =>
    (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  let mapped : List (PreEntry Q) := (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map f
  have hpre : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
          s.stepPool + i.val⟩ : PreEntry Q)] :=
    heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hlen' : 2 * (j : ℕ) < mapped.length := by
    dsimp only [mapped, f]
    rw [List.length_map, hstepEq, MComponent.toPreSlice_length]
    change 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt
    omega
  have hsomeL : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?
      = some ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen) :=
    List.getElem?_eq_getElem hlen
  have hsomeM : (mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
        s.stepPool + i.val⟩ : PreEntry Q)])[2 * (j : ℕ)]?
      = some (mapped[2 * (j : ℕ)]'hlen') := by
    rw [List.getElem?_append_left hlen']
    exact List.getElem?_eq_getElem hlen'
  have hget? : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?
      = (mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
          s.stepPool + i.val⟩ : PreEntry Q)])[2 * (j : ℕ)]? :=
    congrArg (fun L => L[2 * (j : ℕ)]?) hpre
  have hval : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen
      = mapped[2 * (j : ℕ)]'hlen' := by
    have : some ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen)
        = some (mapped[2 * (j : ℕ)]'hlen') := by
      rw [← hsomeL, hget?, hsomeM]
    exact Option.some.inj this
  have hlenStep : 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    dsimp only [mapped] at hlen'
    rwa [List.length_map] at hlen'
  have hsomeStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?
      = some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep) :=
    List.getElem?_eq_getElem hlenStep
  have hmap? : mapped[2 * (j : ℕ)]?
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?).map f := by
    dsimp only [mapped]
    rw [List.getElem?_map]
  have hvalMap : mapped[2 * (j : ℕ)]'hlen'
      = f ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep) := by
    have : some (mapped[2 * (j : ℕ)]'hlen')
        = some (f ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (j : ℕ)]'hlenStep)) := by
      rw [← List.getElem?_eq_getElem hlen', hmap?, hsomeStep]
      rfl
    exact Option.some.inj this
  have hlenStep' : 2 * (j : ℕ) < stepC.toPreSlice.length := by
    have h := hlenStep
    rw [hstepEq] at h
    exact h
  have hgetStep? : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?
      = stepC.toPreSlice[2 * (j : ℕ)]? :=
    congrArg (fun C : MComponent Q s.stepPool => C.toPreSlice[2 * (j : ℕ)]?) hstepEq
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep
      = stepC.toPreSlice[2 * (j : ℕ)]'hlenStep' := by
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep)
        = some (stepC.toPreSlice[2 * (j : ℕ)]'hlenStep') := by
      rw [← hsomeStep, hgetStep?, List.getElem?_eq_getElem hlenStep']
    exact Option.some.inj this
  rw [hval, hvalMap]
  dsimp only [f]
  rw [hvalStep]
  dsimp only [stepC]
  rw [step_entry_even nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) j]

/-- A merged entry's states occur in the corresponding final-component set. -/
lemma heuristicFinalComp_sets_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
    {q : Q} (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos) g0).s) :
    q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(g0 : ℕ), by
        rw [show (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.mKFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 from
          finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
        exact g0.isLt⟩ := by
  rw [show (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(g0 : ℕ), by
        rw [show (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.mKFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 from
          finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
        exact g0.isLt⟩
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
          ⟨(g0 : ℕ), by
            have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
            rw [hms, mergeSlice_length]
            exact g0.isLt⟩).s from rfl]
  rw [List.get_eq_getElem]
  simp only [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos]
  rw [mergeSlice_getElem]
  exact hq

/-- The surviving weakened right child is contained in the final-component set
    at `mhpsiF p`. -/
lemma heuristicMhpsiF_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i)
      ⊆ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
          (heuristicMhpsiF nba s x dec σs i hstd p hne) := by
  intro q hq
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1) :=
    heuristicMhpsiR nba s x dec σs i hstd p hne with hg0
  have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (heuristicMhpsiR_val nba s x dec σs i hstd p hne).symm
  have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [heuristicMhpsiF_val, hg0]

/-- **Left-child merge group bound:** an accepting left-child successor survives
    in a final-component position at or left of `mhpsiF p`. -/
lemma heuristicLeftChildGroupLeMhpsiF [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    ∃ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g ∧
      (g : ℕ) ≤ (heuristicMhpsiF nba s x dec σs i hstd p
        (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom p hp) : ℕ) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1 = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length, harity]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; have := p.isLt; omega
  have hp21 : 2 * (p : ℕ) + 1 < ps.length := by rw [hlen]; have := p.isLt; omega
  have hsetL : (ps[2 * (p : ℕ)]'hp2).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hp2)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hp21).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom p hp
  have hne_rc' : (ps[2 * (p : ℕ) + 1]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (2 * (p : ℕ) + 1) hp2 hp21 (by omega) hne_lc hne_rc'
  have hsL' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).s
      = (ps[2 * (p : ℕ)]'hp2).s := hsL
  have hsR' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = (ps[2 * (p : ℕ) + 1]'hp21).s := hsR
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hsetRsp : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s = (ps[2 * (p : ℕ) + 1]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (heuristicMhpsiF nba s x dec σs i hstd p hne_rc : ℕ)
        = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (heuristicMhpsiF nba s x dec σs i hstd p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [heuristicMhpsiF_val]
        exact heuristicMhpsiR_val nba s x dec σs i hstd p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (heuristicMhpsiF nba s x dec σs i hstd p hne_rc : ℕ)
    omega

/-- **Left-child profile bridge:** an accepting successor profile is
    `profileLEk`-dominated by the `mhpsiFOr` position profile. -/
lemma heuristicLeftChildProfileLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hqt : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    Soundness.profileLEk k
      (RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt p)) := by
  obtain ⟨elem, helem⟩ :=
    heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom p hp
  obtain ⟨g, hmem_g, hgle⟩ :=
    heuristicLeftChildGroupLeMhpsiF nba s x dec σs i hstd kdom p hp q hq hqW
  have hsub := heuristicMhpsiF_subset nba s x dec σs i hstd p ⟨elem, helem⟩
  have helem_set : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      (heuristicMhpsiF nba s x dec σs i hstd p ⟨elem, helem⟩) := hsub helem
  have helem_qt : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k helem_qt hqt
    (heuristicMhpsiF nba s x dec σs i hstd p ⟨elem, helem⟩) helem_set g hmem_g hgle
  have helem_prof : RankTuple.rankProfileOf
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple elem helem_qt
      = RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p ⟨elem, helem⟩) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) elem helem_qt
      (heuristicMhpsiF nba s x dec σs i hstd p ⟨elem, helem⟩) helem_set
  have hor : heuristicMhpsiFOr nba s x dec σs i hstd dflt p
      = heuristicMhpsiF nba s x dec σs i hstd p ⟨elem, helem⟩ :=
    heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt p ⟨elem, helem⟩
  rw [hor, ← helem_prof]
  exact hmono

/-- **Right-child successor profile:** a non-accepting tracked successor's
    profile equals the `mhpsiF` position profile. -/
lemma heuristicProfileFromSuccEqRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (m : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hne : (MComponent.rightChild nba ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
      \ (heuristicRun nba dec σs w (N + m)).WiFam (heuristicFamily nba) nba (w (N + m)) i).Nonempty)
    (hu : u (N + m + 1) ∈ MComponent.rightChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉
      (heuristicRun nba dec σs w (N + m)).WiFam (heuristicFamily nba) nba (w (N + m)) i) :
    heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
          (((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
            nba (w (N + m)) dec σs).comps i).toRankTuple
          (heuristicMhpsiF nba (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec σs i
            hstd p hne) := by
  obtain ⟨h, heq⟩ :=
    heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  rw [heq]
  have hmem : u (N + m + 1) ∈
      (((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
        nba (w (N + m)) dec σs).comps i).sets
        (heuristicMhpsiF nba (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec σs i
          hstd p hne) :=
    heuristicMhpsiF_subset nba (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec σs i
      hstd p hne ⟨hu, huW⟩
  exact RankTuple.rankProfileOf_eq_of_mem
    (c := (((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
      nba (w (N + m)) dec σs).comps i).toRankTuple)
    (u (N + m + 1)) h
    (heuristicMhpsiF nba (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec σs i
      hstd p hne) hmem

/-- **Family one-step successor profile monotonicity:** for any reduced-successor
    claimer of a `< k` position, the next profile is `profileLEk`-dominated by
    the claimer's profile. -/
lemma heuristicStepProfileMonoSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hq_mem : u (N + m + 1) ∈
      ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt := by
    have h := htrack (N + m + 1) (by omega)
    have hstate : heuristicRun nba dec σs w (N + m + 1)
        = (heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
            nba (w (N + m)) dec σs := by
      rw [heuristicRun_succ]
    dsimp only [s, x]
    rwa [hstate] at h
  have huW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
    intro hW
    exact hW.2 (hprt (N + m + 1) (by omega))
  by_cases hacc : u (N + m + 1) ∈ nba.accept
  · have hleft : u (N + m + 1) ∈ MComponent.leftChild nba (s.comps i) p x := ⟨hu, hacc⟩
    have hle1 := heuristicLeftChildProfileLe nba s x dec σs i hstd kdom
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hp
      (u (N + m + 1)) hq_mem hleft huW
    have hle2 := heuristicStepProfileMonoMhpsiFOr nba s x dec σs i hstd hsp hk kdom
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hp
    obtain ⟨h, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
    rw [heq]
    exact Soundness.profileLEk_trans k hle1 hle2
  · have hright : u (N + m + 1) ∈ MComponent.rightChild nba (s.comps i) p x := ⟨hu, hacc⟩
    have hne : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨_, hright, huW⟩
    have heq := heuristicProfileFromSuccEqRightChild nba dec σs w i N htrack m hstd
      p hne hright huW
    rw [heq, ← heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hne]
    exact heuristicStepProfileMonoMhpsiFOr nba s x dec σs i hstd hsp hk kdom
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hp

/-- **Unconditional ψ rank bound:** the final rank at `mhpsiF p` is at most the
    source rank, without any `< k` hypothesis. -/
lemma heuristicMhpsiF_rank_le' [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have hj : (heuristicMhpsiF nba s x dec σs i hstd p hne).val
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
    exact (heuristicMhpsiF nba s x dec σs i hstd p hne).isLt
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMhpsiF nba s x dec σs i hstd p hne)).r from rfl]
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hpos
    (heuristicMhpsiF nba s x dec σs i hstd p hne) hj]
  have hfin : (⟨(heuristicMhpsiF nba s x dec σs i hstd p hne).val, hj⟩
      : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
      = heuristicMhpsiR nba s x dec σs i hstd p hne := by
    apply Fin.ext
    rfl
  rw [show (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        ⟨(heuristicMhpsiF nba s x dec σs i hstd p hne).val, hj⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        (heuristicMhpsiR nba s x dec σs i hstd p hne)).r from by rw [hfin]]
  calc
    rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          (heuristicMhpsiR nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          (heuristicMhpsiR nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose]'
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose,
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩
          (heuristicMhpsiR nba s x dec σs i hstd p hne)
          (heuristicMhpsiR_val nba s x dec σs i hstd p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) :=
        (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.2

/-- **`rank ≥ k` root seam:** a parentless source position's profile dominates
    the ψ position profile at level `k`. -/
lemma heuristicMhpsiF_profileLEk_ge_root [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    Soundness.profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p
    (heuristicMhpsiF nba s x dec σs i hstd p hneP) hpar hge
    (heuristicMhpsiF_rank_le' nba s x dec σs i hstd p hneP)

/-- **Dense rank counting:** if every value below `k` occurs in a nodup rank
    list, then the dense shift at `k` is exactly `k`. -/
lemma rankShift_eq_of_dense {ranks : List ℕ} (hnod : ranks.Nodup) {k : ℕ}
    (hdense : ∀ v < k, v ∈ ranks) : rankShift ranks k = k := by
  unfold rankShift
  have hnodf : (ranks.filter (fun x => decide (x < k))).Nodup := hnod.filter _
  have hcard : (ranks.filter (fun x => decide (x < k))).toFinset.card = k := by
    rw [List.toFinset_filter]
    have hsub : Finset.range k ⊆ ranks.toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      exact List.mem_toFinset.mpr (hdense v hv)
    have hle : Finset.range k ⊆ ranks.toFinset.filter (fun x => decide (x < k)) := by
      intro v hv
      rw [Finset.mem_filter]
      rw [Finset.mem_range] at hv
      exact ⟨hsub (Finset.mem_range.mpr hv), decide_eq_true hv⟩
    have hge : ranks.toFinset.filter (fun x => decide (x < k)) ⊆ Finset.range k := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_range]
      exact of_decide_eq_true hv.2
    have heq : ranks.toFinset.filter (fun x => decide (x < k)) = Finset.range k := by
      apply Finset.eq_of_subset_of_card_le hge
      rw [Finset.card_range]
      simpa using Finset.card_le_card hle
    rw [heq, Finset.card_range]
  rw [← List.toFinset_card_of_nodup hnodf]
  exact hcard

/-- **Dense-shift lower bound:** if `allRanks` is dense below `k`, then the
    shifted value of any `xv ≥ k` is still `≥ k`. -/
lemma heuristicRankShiftGeOfDense [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {k xv : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hx : k ≤ xv) :
    k ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) xv := by
  have hk : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) k = k :=
    rankShift_eq_of_dense
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hdense
  have hmono : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) k
      ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) xv := rankShift_mono hx
  omega

/-- **`rank ≥ k` ψ floor:** if `rank p ≥ k` and all ranks below `k` occur in
    `allRanks`, then the ψ position's final rank is still `≥ k`. -/
lemma heuristicMhpsiF_rank_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMhpsiF nba s x dec σs i hstd p hneP)).val := by
  classical
  let e : PreEntry Q := ⟨MComponent.rightChild nba (s.comps i) p x
    \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
  have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
    heuristicStandardRelocEntryRightMem nba s x i hstd p
  have hdisj : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have huniq : ∀ e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e'.s = e.s → e'.r = e.r := by
    intro e' he' hs'
    have := pairwise_set_entry_eq (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      hdisj e e' he_mem he' hneP hs'.symm
    exact (congrArg PreEntry.r this).symm
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hneP with hhsp
  have haP := hsp.choose_spec.choose
  have haP_s := hsp.choose_spec.choose_spec.1
  have hpr_ge_k : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      hsp.choose]'haP).r := by
    by_cases hcons : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
        hsp.choose]'haP).r = ((s.comps i).rank p : ℕ)
    · rw [hcons]; exact hge
    · have hdom := consolidated_green_floor
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) e he_mem hneP huniq
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'haP)
        (List.getElem_mem haP) haP_s hcons
      have hkdom : k ≤ (prune
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)).domRank := by
        simpa [RawState.pruneCompFam] using kdom
      omega
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hu_val : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨hsp.choose, haP⟩ :=
    (heuristicMhpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd p hneP)
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (heuristicMhpsiF nba s x dec σs i hstd p hneP).val →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.mKFam (heuristicFamily nba) nba x dec
    · have hsingle := σm.lt_k_single i' hlt ⟨hsp.choose, haP⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨hsp.choose, haP⟩
          : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
        Fin.ext hsingle.symm
      rw [show ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
          = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'haP).r from by
        rw [hEq]; rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneP)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩ k hmem
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMhpsiF nba s x dec σs i hstd p hneP)).r from rfl]
  rw [hget_me (heuristicMhpsiF nba s x dec σs i hstd p hneP)]
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1

/-- **Parent-side ψ order:** if `q` is the parent of `p`, `rank q < k` and the
    dense floor hypothesis holds, then the ψ position of `p` lies strictly left
    of the ψ position of `q`. -/
lemma heuristicMhpsiF_lt_mhpsiFOr_of_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val := by
  classical
  have hneQ := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hqk
  rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt q hneQ]
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) + 1 with hJp
  set Jq := 2 * (q : ℕ) + 1 with hJq
  have hlenP : Jp < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity, hJp]
    have := p.isLt; omega
  have hlenQ : Jq < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity, hJq]
    have := q.isLt; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hlenP)
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd q (by simpa [hps] using hlenQ)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have haP := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have haP_s := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have haP_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).s
      = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose haP haP_s'
  have haQ := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose
  have haQ_s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'haQ).s
      = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose haQ haQ_s'
  have hanchor : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'haQ).r
      < s.mKFam (heuristicFamily nba) nba x dec := by
    have h1 := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.2
    omega
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≤ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
      ≤ (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
    omega
  have hne_slot : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≠ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ hanchor
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ heq
    have hs : ((heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
        = (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose := hsingle
    omega
  have hval : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMhpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd p hneP)
  have hvalQ : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ :=
    (heuristicMhpsiF_val nba s x dec σs i hstd q hneQ).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot

/-- **Rank preservation under standard relocation:** a step entry keeps its
    rank in the relocated pre-slice. -/
lemma heuristicStandardRelocPreSliceRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (m : ℕ)
    (hm : m < (s.stepCompFam (heuristicFamily nba) nba x i).arity)
    (hlen : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hlen).r
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'
          (by rw [MComponent.toPreSlice_length]; exact hm)).r := by
  have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hlenStep : m < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hm
  set f : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q) with hf
  set mapped : List (PreEntry Q) :=
    (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map f with hmap
  have hlenM : m < mapped.length := by
    rw [hmap, List.length_map]; exact hlenStep
  have hsome1 : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]?
      = some ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hlen) :=
    List.getElem?_eq_getElem hlen
  have hsome2 : (mapped ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
        s.stepPool + i.val⟩ : PreEntry Q)])[m]? = some (mapped[m]'hlenM) := by
    rw [List.getElem?_append_left hlenM, List.getElem?_eq_getElem hlenM]
  have hval : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hlen
      = mapped[m]'hlenM := by
    have : some ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hlen)
        = some (mapped[m]'hlenM) := by
      rw [← hsome1, hpre, hsome2]
    exact Option.some.inj this
  rw [hval]
  simp [hmap, hf]


/-- **ζ-phase window rank bound (standard family rule):** every relocated
    pre-slice entry strictly between `2p+1` and `2q+1` has rank `≥ rank p`. -/
lemma heuristicRelocWindowRankGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 2 * (p : ℕ) + 1 < m) (hm2 : m < 2 * (q : ℕ) + 1)
    (hmlen : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ)
      ≤ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hmlen).r := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have hmstep2 : m < (s.comps i).arity * 2 := by
    have h2 := q.isLt
    omega
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    dsimp only [stepC]
    rw [RawState.stepCompFam, hstd]
    rfl
  have hmstep : m < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
    rw [hstepEq]; exact hmstep2
  have hlenStep : m < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hmstep
  have hlenStepC : m < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hmstep2
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hlenStep
      = stepC.toPreSlice[m]'hlenStepC := by
    have hsome1 := List.getElem?_eq_getElem hlenStep
    have hsome2 := List.getElem?_eq_getElem hlenStepC
    have hpreS : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[m]?
        = stepC.toPreSlice[m]? := by rw [hstepEq]
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hlenStep)
        = some (stepC.toPreSlice[m]'hlenStepC) := by
      rw [← hsome1, hpreS, hsome2]
    exact Option.some.inj this
  rw [heuristicStandardRelocPreSliceRank nba s x i hstd m hmstep hmlen,
    hvalStep, toPreSlice_getElem]
  change ((s.comps i).rank p : ℕ)
    ≤ (((s.comps i).stepRank (s.offset i) s.stepPool hstepb ⟨m, hmstep2⟩)).val
  by_cases hb : ((s.comps i).stepSplit ⟨m, hmstep2⟩).2.val = 0
  · rw [MComponent.stepRank_left (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := hstepb) hb]
    change ((s.comps i).rank p : ℕ)
      ≤ s.poolSize + s.offset i + (((s.comps i).stepSplit ⟨m, hmstep2⟩).1 : ℕ)
    have h1 : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
    omega
  · rw [MComponent.stepRank_right (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := hstepb) hb]
    set j := ((s.comps i).stepSplit ⟨m, hmstep2⟩).1 with hj
    set b := ((s.comps i).stepSplit ⟨m, hmstep2⟩).2 with hbdef
    have hb1 : b.val = 1 := by
      have h2 := b.isLt; omega
    have hval : m = b.val + 2 * (j : ℕ) := by
      have hsplit : (s.comps i).stepSplit ⟨m, hmstep2⟩ = (j, b) := rfl
      have h1 : (s.comps i).stepSplit
          ⟨b.val + 2 * (j : ℕ), by have := b.isLt; have := j.isLt; omega⟩ = (j, b) :=
        MComponent.stepSplit_eq_prod (s.comps i) (j : ℕ) j.isLt b
      have heq : (⟨b.val + 2 * (j : ℕ),
          by have := b.isLt; have := j.isLt; omega⟩ : Fin ((s.comps i).arity * 2))
          = ⟨m, hmstep2⟩ :=
        MComponent.stepSplit_injective (s.comps i) (h1.trans hsplit.symm)
      exact (congrArg Fin.val heq).symm
    have hpl : (p : ℕ) < (j : ℕ) := by omega
    have hpr : (j : ℕ) < (q : ℕ) := by omega
    have hle := RankTuple.parent_interval (c := (s.comps i).toRankTuple) hpar hpl hpr
    change ((s.comps i).rank p : ℕ) ≤ ((s.comps i).rank j : ℕ)
    exact hle

/-- **ζ-phase window minimality (family):** for `k'` strictly between the
    `mhpsiF` group of `p` and that of its parent `q` (rank `< k`),
    `rank u ≤ rank k'`. -/
lemma heuristicMhpsiF_min_window [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∀ (k' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (heuristicMhpsiF nba s x dec σs i hstd p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hneP)).val
        ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hqk
  rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt q hneQ] at h2
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) + 1 with hJp
  set Jq := 2 * (q : ℕ) + 1 with hJq
  have hlenP : Jp < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]
    have := p.isLt; omega
  have hlenQ : Jq < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]
    have := q.isLt; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd q (by simpa [hps] using hlenQ)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]
    exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- p's survivor count
  have haP := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have haP_s := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hlenP)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).s
      = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose haP haP_s'
  have haQ := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose
  have haQ_s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'haQ).s
      = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose haQ haQ_s'
  -- merge spec
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  -- u.val = grp aP = grp (count Jp)
  have hu_val : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMhpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
        = σm.grp ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose,
            haQ⟩ :=
      (heuristicMhpsiF_val nba s x dec σs i hstd q hneQ).trans
        (heuristicMhpsiR_val nba s x dec σs i hstd q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
  -- k' as a group
  have hk'bound : (k' : ℕ) < σm.grpMax + 1 := hgtop k'
  obtain ⟨m', hm'⟩ := σm.grp_surj (k' : ℕ) (by omega)
  have hcnt_gt : ((ps.take Jp).filter (·.s.Nonempty)).length < (m' : ℕ) := by
    by_contra hle
    have hmono := σm.mono m' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle)
    rw [hm'] at hmono
    rw [hu_cnt] at h1
    omega
  have hcnt_lt' : (m' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
    by_contra hle
    have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ m'
      (Nat.le_of_not_lt hle)
    rw [hq_val] at h2
    omega
  have hB_win : ∀ (j : ℕ), Jp < j → j < Jq → ∀ hj : j < ps.length,
      ((s.comps i).rank p : ℕ) ≤ (ps[j]'hj).r :=
    fun j hj1 hj2 hj => heuristicRelocWindowRankGe nba s x i hstd p q hpar j hj1 hj2 hj
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    have hi1 : ((ps.take Jp).filter (·.s.Nonempty)).length < (i' : ℕ) := by
      by_contra hle
      have hmono := σm.mono i' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hu_cnt] at h1
      omega
    have hi2 : (i' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
      by_contra hle
      have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ i'
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hq_val] at h2
      omega
    exact prune_slice_rank_ge_between_slots ps hdisj ((s.comps i).rank p : ℕ) Jp Jq
      hlenP hlenQ (by omega) hneQ' hB_win i'.val i'.isLt hi1 hi2
  have hM1 : ((s.comps i).rank p : ℕ)
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
            ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.2
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiF nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMhpsiF nba s x dec σs i hstd p hneP)).r from rfl]
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r from rfl]
  apply rankShift_mono
  rw [hget_me (heuristicMhpsiF nba s x dec σs i hstd p hneP), hget_me k']
  exact le_trans hvu hM1

/-- **`rank ≥ k` parent seam (family):** if `q` is the parent of `p`,
    `rank q < k` and `rank p ≥ k`, then the ψ position of `p` dominates the
    source profile at level `k`. -/
lemma heuristicMhpsiF_profileLEk_ge_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    Soundness.profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt j
      (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)]
    exact heuristicMhpsiF_rank_le' nba s x dec σs i hstd j
      (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt j)
        = Option.map (heuristicMhpsiFOr nba s x dec σs i hstd dflt)
            ((s.comps i).parent j) :=
    fun j hj => heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this
    omega
  have hu_lt : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val :=
    heuristicMhpsiF_lt_mhpsiFOr_of_parent nba s x dec σs i hstd hk kdom dflt p q hpar hqk hneP
  have hmin := heuristicMhpsiF_min_window nba s x dec σs i hstd kdom dflt p q hpar hqk hneP
  have hge₁ : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMhpsiF nba s x dec σs i hstd p hneP)).val :=
    heuristicMhpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge
  have hle₁ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMhpsiF nba s x dec σs i hstd p hneP)).val
        ≤ ((s.comps i).rank p : ℕ) :=
    heuristicMhpsiF_rank_le' nba s x dec σs i hstd p hneP
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p q
    (heuristicMhpsiF nba s x dec σs i hstd p hneP) (heuristicMhpsiFOr nba s x dec σs i hstd dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **`finalCompCFam.toPreSlice.get` rank bridge.** -/
lemma heuristicFinalCompToPreSliceGetRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hb : (g : ℕ) < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.length) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get ⟨(g : ℕ), hb⟩).r
      = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val := by
  rw [List.get_eq_getElem, toPreSlice_getElem]

/-- **Slot-map value bound:** the display image of a pruned slot is below the
    final arity. -/
lemma heuristicMhpsiF_mergeSlotMapω_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (m : ℕ) (hm_len : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :
    mergeSlotMapω
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) m
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
  unfold mergeSlotMapω
  rw [dite_eq_left hm_len]
  have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨m, hm_len⟩
  have h2 := finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  omega



/-- **`hD_le` bundle field (family):** the display slice at a slot-map image
    is `≤` the pruned rank. -/
lemma heuristicMhpsiF_bundleDLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (m : ℕ) (hm_len : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω
            (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.mKFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hm) m,
          (by
            rw [MComponent.toPreSlice_length]
            exact heuristicMhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len)⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm_len).r := by
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hωgrp : mergeSlotMapω σm m = σm.grp ⟨m, hm_len⟩ := by
    unfold mergeSlotMapω; rw [dite_eq_left hm_len]
  have hωlt : mergeSlotMapω σm m
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    heuristicMhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
  have hgrp_lt : σm.grp ⟨m, hm_len⟩
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
    rw [hωgrp] at hωlt; exact hωlt
  let g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    ⟨mergeSlotMapω σm m, hωlt⟩
  let g' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    ⟨σm.grp ⟨m, hm_len⟩, hgrp_lt⟩
  have hgg : g = g' := Fin.ext hωgrp
  have hgtop : ∀ (f : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (f : ℕ) < σm.grpMax + 1 := by
    intro f; rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]; exact f.isLt
  have hget_me : ∀ (f : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get f).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(f : ℕ), hgtop f⟩).r := by
    intro f
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm f (hgtop f)
  have heqfin : (⟨(g : ℕ), hgtop g⟩ : Fin (σm.grpMax + 1))
      = ⟨(g' : ℕ), hgtop g'⟩ := by
    apply Fin.ext
    exact hωgrp
  change ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω σm m, by rw [MComponent.toPreSlice_length]; exact hωlt⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm_len).r
  calc ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get
          ⟨mergeSlotMapω σm m, by rw [MComponent.toPreSlice_length]; exact hωlt⟩).r
      = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val :=
        heuristicFinalCompToPreSliceGetRank nba s x dec σs i g _
    _ = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r := rfl
    _ = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r) := by
        rw [hget_me g]
    _ = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g' : ℕ), hgtop g'⟩).r) := by
        rw [show (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
              ⟨(g : ℕ), hgtop g⟩).r
            = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
              ⟨(g' : ℕ), hgtop g'⟩).r from
          congrArg (fun f : Fin (σm.grpMax + 1) =>
            (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm f).r) heqfin]
    _ ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(g' : ℕ), hgtop g'⟩).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm_len).r := by
        apply mergedEntry_rank_le_of_grp' σm ⟨m, hm_len⟩ ⟨(g' : ℕ), hgtop g'⟩
        rfl

/-- **Survivor slot identification (family):** the `mhpsiF` group of position
    `p` equals the merge-slot-map image of the filter-count of its RC
    position `2p+1`. -/
lemma heuristicMhpsiF_slotEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
      = mergeSlotMapω
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
            (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  let a := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose
  let ha := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have ha_s := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) + 1 < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (p : ℕ) + 1]'hlen).s
      = MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hlen)
  have hneP' : (ps[2 * (p : ℕ) + 1]'hlen).s.Nonempty := by rw [hset]; exact hneP
  have ha_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
      = (ps[2 * (p : ℕ) + 1]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps
      (toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i))
      (2 * (p : ℕ) + 1) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [heuristicMhpsiF_val, heuristicMhpsiR_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Slot prelude (family):** a final position of rank `< k` is the merge
    image of a pruned-slice slot carrying rank `< k`. -/
lemma heuristicMhpsiF_slotPrelude [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hj'k : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j').val < k) :
    ∃ (l : ℕ) (hl : l < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨l, hl⟩ = (j' : ℕ)
      ∧ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[l]'hl).r < k := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g; rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]; exact g.isLt
  have hget_me : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hj'le : (j' : ℕ) ≤ σm.grpMax := by
    have h1 : (j' : ℕ) < σm.grpMax + 1 := by
      rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
      exact j'.isLt
    exact Nat.le_of_lt_succ h1
  obtain ⟨l, hl⟩ := σm.grp_surj (j' : ℕ) hj'le
  refine ⟨l, l.isLt, hl, ?_⟩
  by_contra hge'
  have hge'k : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[l]'l.isLt).r :=
    Nat.le_of_not_lt hge'
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = σm.grp ⟨l.val, l.isLt⟩ →
        k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_contra hlt
    have hlt' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r < k :=
      Nat.lt_of_not_le hlt
    have hsingle := σm.lt_k_single i' (Nat.lt_of_lt_of_le hlt' hk)
      ⟨l.val, l.isLt⟩ (hi'.symm)
    have hEq : (⟨l.val, l.isLt⟩
        : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) = i' :=
      Fin.ext hsingle
    subst hEq
    exact absurd hge'k hlt
  have hM1 := mergedEntry_ge_of_members_ge σm
    ⟨σm.grp l, by have := σm.grp_le_grpMax l; omega⟩ k hmem
  have hfin : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j').val := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j').val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j').r from rfl,
      hget_me j']
    have hme_eq : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨(j' : ℕ), hgtop j'⟩).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨σm.grp l, by have := σm.grp_le_grpMax l; omega⟩).r := by
      exact congrArg (fun f : Fin (σm.grpMax + 1) =>
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm f).r)
        (Fin.ext hl.symm)
    rw [hme_eq]
    exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1
  omega

/-- **Step pre-slice rank at a right-child index `1 + 2j`.** -/
lemma heuristicStepPreSliceRightRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [RawState.stepCompFam, hstd]
            simp [MComponent.step]]
          have := j.isLt; omega)).r
      = ((s.comps i).rank j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    dsimp only [stepC]
    rw [RawState.stepCompFam, hstd]
    rfl
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [hstepEq]; rfl
  have hlenStep : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hlenC : 1 + 2 * (j : ℕ) < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 1 + 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt; omega
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j : ℕ)]'hlenStep
      = stepC.toPreSlice[1 + 2 * (j : ℕ)]'hlenC := by
    have hsome1 := List.getElem?_eq_getElem hlenStep
    have hsome2 := List.getElem?_eq_getElem hlenC
    have hpreS : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]?
        = stepC.toPreSlice[1 + 2 * (j : ℕ)]? := by rw [hstepEq]
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
          1 + 2 * (j : ℕ)]'hlenStep)
        = some (stepC.toPreSlice[1 + 2 * (j : ℕ)]'hlenC) := by
      rw [← hsome1, hpreS, hsome2]
    exact Option.some.inj this
  rw [hvalStep, toPreSlice_getElem]
  dsimp only [stepC]
  change ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
    ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).val = ((s.comps i).rank j : ℕ)
  have hsplit : (s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨1, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) j j.isLt ⟨1, by omega⟩
  have hvalR : ¬ ((s.comps i).stepSplit
      ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]; simp
  have hp1 : ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
    rw [hsplit]
  unfold MComponent.stepRank
  rw [ite_eq_right hvalR]
  change ((s.comps i).rank
    ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).1).val
    = ((s.comps i).rank j : ℕ)
  rw [hp1]

/-- **Exact relocated entry at a right-child index `1 + 2j` (family).** -/
lemma heuristicRelocEntryRight [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpos : 1 + 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity) :
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.rightChild nba (s.comps i) j x
            \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hhlen : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    have : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ) := by omega
    omega
  have hset : ((s.relocCompFam (heuristicFamily nba) nba x i).sets
      ⟨1 + 2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩)
      = MComponent.rightChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
    have h := heuristicRelocSetRight nba s x i hstd j hhlen
    have hget := toPreSlice_getElem (s.relocCompFam (heuristicFamily nba) nba x i)
      (2 * (j : ℕ) + 1) hhlen
    have hsets2 : ((s.relocCompFam (heuristicFamily nba) nba x i).sets
        ⟨2 * (j : ℕ) + 1, by simpa [MComponent.toPreSlice] using hhlen⟩)
        = MComponent.rightChild nba (s.comps i) j x
            \ s.WiFam (heuristicFamily nba) nba x i := by
      have h2 := congrArg PreEntry.s hget
      exact h2.symm.trans h
    have hidx : (⟨1 + 2 * (j : ℕ),
        by simpa [MComponent.toPreSlice] using hpos⟩
        : Fin (s.relocCompFam (heuristicFamily nba) nba x i).arity)
        = ⟨2 * (j : ℕ) + 1,
          by simpa [MComponent.toPreSlice] using hhlen⟩ := Fin.ext (by simp [Nat.add_comm])
    rw [hidx]
    exact hsets2
  rw [hset]
  have hrankEq : ((s.relocCompFam (heuristicFamily nba) nba x i).rank
      ⟨1 + 2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
          1 + 2 * (j : ℕ)]'(
          by
            rw [MComponent.toPreSlice_length]
            rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
                = (s.comps i).arity * 2 from by
              rw [RawState.stepCompFam, hstd]
              simp [MComponent.step]]
            have := j.isLt; omega)).r := by
    have hmstep : 1 + 2 * (j : ℕ)
        < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
          = (s.comps i).arity * 2 from by
        rw [RawState.stepCompFam, hstd]
        simp [MComponent.step]]
      have := j.isLt; omega
    calc ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨1 + 2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            1 + 2 * (j : ℕ)]'(
            by rw [MComponent.toPreSlice_length]; exact hpos)).r :=
          (congrArg PreEntry.r (toPreSlice_getElem (s.relocCompFam (heuristicFamily nba)
            nba x i) (1 + 2 * (j : ℕ))
            (by rw [MComponent.toPreSlice_length]; exact hpos))).symm
      _ = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            1 + 2 * (j : ℕ)]'(
            by rw [MComponent.toPreSlice_length]; exact hmstep)).r :=
          heuristicStandardRelocPreSliceRank nba s x i hstd (1 + 2 * (j : ℕ)) hmstep _
  rw [hrankEq]
  simp only [PreEntry.mk.injEq]
  exact ⟨trivial, heuristicStepPreSliceRightRank nba s x i hstd j⟩

/-- **Exact survivor rank of the weakened right child (family).** If
    `rank p < k ≤ domRank` and the weakened right child of `p` is nonempty, its
    survivor has set `rightChild(p) \ Wᵢ` and EXACT rank `(s.comps i).rank p`. -/
lemma heuristicMhpsiFRcSurvivorRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity) (hjk : ((s.comps i).rank p : ℕ) < k)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∃ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice, e'.s
      = (MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i)
      ∧ e'.r = ((s.comps i).rank p : ℕ) := by
  have hpos : 1 + 2 * (p : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
        = (s.comps i).arity * 2 + 1 := by
      rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, hstd]
      simp [MComponent.step]
    rw [harity]
    have := p.isLt; omega
  have hentry := heuristicRelocEntryRight nba s x i hstd p hpos
  have he_mem : (⟨MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      ((s.comps i).rank p : ℕ)⟩ : PreEntry Q)
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [← hentry]; exact List.getElem_mem _
  have hunique : ∀ e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e'.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) →
      e'.r = ((s.comps i).rank p : ℕ) := by
    intro e' he' hs'
    have heq := pairwise_set_entry_eq
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (toPreSlice_pairwise_disjoint _)
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i,
        ((s.comps i).rank p : ℕ)⟩
      e' he_mem he' hne hs'.symm
    rw [← heq]
  have hr_lt : ((s.comps i).rank p : ℕ)
      < (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).domRank :=
    lt_of_lt_of_le hjk hdom
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_preserves_low_rank_nonempty _
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i,
        ((s.comps i).rank p : ℕ)⟩ he_mem hne hunique hr_lt
  exact ⟨e', he'mem, he's, he'r⟩

/-- **RC survivor exact rank at its filter-count (family):** for a `< k`
    position `m`, the pruned entry at `#(nonempty in take (2m+1))` carries
    exactly the rank `(s.comps i).rank m`. -/
lemma heuristicMhpsiFRcSurvivorRankAtCount [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (m : Fin (s.comps i).arity) (hmk : ((s.comps i).rank m : ℕ) < k) :
    ∃ (hm : (List.filter (fun e => e.s.Nonempty)
        (List.take (2 * (m : ℕ) + 1)
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice))).length
        < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
        ⟨(List.filter (fun e => e.s.Nonempty)
          (List.take (2 * (m : ℕ) + 1)
            ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice))).length, hm⟩).r
        = ((s.comps i).rank m : ℕ) := by
  classical
  have hne := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom m hmk
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    heuristicMhpsiFRcSurvivorRank nba s x dec i hstd k kdom m hmk hne
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp he'mem
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hpos : 2 * (m : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
        = (s.comps i).arity * 2 + 1 := by
      rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, hstd]
      simp [MComponent.step]
    rw [harity]
    have := m.isLt; omega
  have hlen : 2 * (m : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (m : ℕ) + 1]'hlen).s
      = MComponent.rightChild nba (s.comps i) m x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd m (by simpa [hps] using hlen)
  have hne' : (ps[2 * (m : ℕ) + 1]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
      = (ps[2 * (m : ℕ) + 1]'hlen).s := by
    rw [hae, he's, hset]
  have hcnt : a = ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps
      (toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i))
      (2 * (m : ℕ) + 1) hlen hne' a ha ha_s
  have hcnt' : a = (List.filter (fun e => e.s.Nonempty)
      (List.take (2 * (m : ℕ) + 1)
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice))).length := hcnt
  refine ⟨hcnt' ▸ ha, ?_⟩
  have hFin : (⟨(List.filter (fun e => e.s.Nonempty)
        (List.take (2 * (m : ℕ) + 1)
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice))).length,
        hcnt' ▸ ha⟩
        : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) = ⟨a, ha⟩ :=
    Fin.ext hcnt'.symm
  rw [hFin, List.get_eq_getElem, hae]
  exact he'r

/-- **Exact relocated entry at a right-child index `2j+1` (family).** -/
lemma heuristicRelocEntryRightOdd [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) + 1 < (s.relocCompFam (heuristicFamily nba) nba x i).arity) :
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.rightChild nba (s.comps i) j x
            \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank j : ℕ)⟩ : PreEntry Q) := by
  have hpos' : 1 + 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    omega
  have h := heuristicRelocEntryRight nba s x i hstd j hpos'
  convert h using 2
  omega

/-- **Regime-(ii) seam (`all` profile entries `≥ k`), family port.**  If the
    parent's source profile is entirely `≥ k`, then the slot-mapped profile of
    the ψ-position dominates the source profile extended by `rank p`. -/
lemma heuristicGekRegimeAllGe {poolSizeN : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p : Fin (s.comps i).arity) (u : Fin c₁.arity) (J : ℕ)
    (ωs : SlotMap (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice k)
    (hω_lt : ∀ m : ℕ, m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm).r)
    (hpar_p : ((s.comps i).parent p = some parent_p))
    (hall_ge : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple parent_p, k ≤ x)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hslot_ω : u.val = ωs.ω
      (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
        (·.s.Nonempty)).length)
    (hJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J) (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : ps.length = (s.comps i).arity * 2 + 1 := by
    change (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1
    rw [MComponent.toPreSlice_length]
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hp_lt_q : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar_p
  obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
    RankTuple.rankProfile_head_le (s.comps i).toRankTuple parent_p
  obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
    RankTuple.rankProfile_head_le c₁ u
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono ps
  have hj021 : 2 * (j₀ : ℕ) + 1 < ps.length := by rw [harity]; omega
  have hpos0 : 2 * (j₀ : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [← MComponent.toPreSlice_length (s.relocCompFam (heuristicFamily nba) nba x i)]
    exact hj021
  have hrc_j0 : (ps[2 * (j₀ : ℕ) + 1]'hj021)
      = ⟨MComponent.rightChild nba (s.comps i) j₀ x
          \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank j₀ : ℕ)⟩ :=
    heuristicRelocEntryRightOdd nba s x i hstd j₀ hpos0
  have hRC_mem : (⟨MComponent.rightChild nba (s.comps i) j₀ x
      \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank j₀ : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hrc_j0]; exact List.getElem_mem _
  have h₁_le : h₁ ≤ r₀ := by
    by_cases hne_j0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).s.Nonempty
    · obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps (ps[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem_mem _) hne_j0
      have he's' : e'.s = (ps[2 * (j₀ : ℕ) + 1]'hj021).s := he's
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u (2 * (j₀ : ℕ) + 1)
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hj021 hne_j0
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J (2 * (j₀ : ℕ) + 1) (by omega) hj021))
        e' he'mem he's'
      have hb := hbound_new z hzu
      have hrj0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).r = ((s.comps i).rank j₀ : ℕ) := by
        rw [hrc_j0]
      omega
    · obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (j₀ : ℕ) + 1) (by omega) hj021 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (j₀ : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q) (ps[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem?_eq_getElem hiM_len) (List.getElem?_eq_getElem hj021)
          (by omega) hwin_empty hxs_get hne_j0
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u iM
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hb := hbound_new z hzu
      have hrj0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).r = ((s.comps i).rank j₀ : ℕ) := by
        rw [hrc_j0]
      omega
  have hall_p : ∀ x ∈ (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]), k ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall_ge x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hge
  have hL_old : (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]) = r₀ :: (tR ++ [((s.comps i).rank p : ℕ)]) := by
    rw [hrp_old, List.cons_append]
  have hcut_old : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]) = [r₀] := by
    rw [hL_old]
    exact kcut_cons_ge _ (hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self))
  obtain ⟨t₁, hcut_new⟩ := kcut_cons_head (k := k) (h := h₁) tN
  simp only [profileLEk]
  rcases Nat.lt_or_eq_of_le h₁_le with hlt | heq
  · refine Or.inl ?_
    rw [hrp_new, hcut_new, hcut_old]
    exact profileLT_cons_singleton t₁ hlt
  · refine Or.inr ?_
    rw [hcut_old, hrp_new]
    rw [kcut_cons_ge tN (by
      have hk0 : k ≤ r₀ := hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self)
      omega)]
    rw [heq]

/-- **Regime-(i) seam (`parent` chain descends below `k`), family port.** -/
lemma heuristicGekRegimeGap {poolSizeN : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p t₀ child : Fin (s.comps i).arity)
    (u : Fin c₁.arity) (J : ℕ)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (hb : b < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length), a ≠ b →
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
        ≠ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb).r)
    (ωs : SlotMap (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice k)
    (hω_lt : ∀ m : ℕ, m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm).r)
    (ψ : Fin (s.comps i).arity → Fin c₁.arity)
    (hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ ((s.comps i).rank j : ℕ))
    (hψ_parent : ∀ j, ((s.comps i).rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ ((s.comps i).parent j))
    (h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q : Fin (s.comps i).arity, (s.comps i).parent j = some q → ((s.comps i).rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ)
      (hz : z < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r < k →
      (∃ m : Fin (s.comps i).arity,
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r
          = ((s.comps i).rank m : ℕ))
        ∨ s.poolSize ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r)
    (hpar_p : (s.comps i).parent p = some parent_p)
    (hq_ge : k ≤ ((s.comps i).rank parent_p : ℕ))
    (ht₀_ge : (parent_p : ℕ) ≤ (t₀ : ℕ))
    (ht₀_k : ((s.comps i).rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin (s.comps i).arity, (parent_p : ℕ) < (m : ℕ) → (m : ℕ) < (t₀ : ℕ) →
      k ≤ ((s.comps i).rank m : ℕ))
    (hchild_ge : (parent_p : ℕ) ≤ (child : ℕ))
    (hchild_lt : (child : ℕ) < (t₀ : ℕ))
    (hchild_par : (s.comps i).parent child = some t₀)
    (hchild_k : k ≤ ((s.comps i).rank child : ℕ))
    (hchild_chain : ∃ rest : List ℕ,
      RankTuple.rankProfile (s.comps i).toRankTuple parent_p
        = RankTuple.rankProfile (s.comps i).toRankTuple child ++ rest)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω
      (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
        (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
      (ψ j').val = ωs.ω
        (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take (2 * (j':ℕ) + 1)).filter
          (·.s.Nonempty)).length)
    (hJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  have harityArity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length]
    exact harityArity
  have hdisj_ps : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hpos_child : 2 * (child : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harityArity]
    omega
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let pr := prune ps
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono ps
  -- (α) the RC(t₀) survivor anchor: the pruned entry at σ(2t₀ + 1) has rank t₀
  have hq21 : 2 * (t₀ : ℕ) + 1 < ps.length := by
    rw [harity]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    heuristicMhpsiFRcSurvivorRankAtCount nba s x dec i hstd kdom t₀ ht₀_k
  -- (γ) position order: u < ψ t₀ (right-anchored strictness at the anchor)
  have h_p_lt_t0 : (p : ℕ) < (t₀ : ℕ) :=
    Nat.lt_of_lt_of_le (RankTuple.parent_right_of (s.comps i).toRankTuple hpar_p) ht₀_ge
  obtain ⟨haJ, haJ_len, -, haJ_count⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have huJ_len : ((ps.take J).filter (·.s.Nonempty)).length
      < (prune ps).slice.length := haJ_count ▸ haJ_len
  have hu_lt_ψt0 : u.val < (ψ t₀).val := by
    rw [hslot_ω, hψt0_sigma]
    exact ωs.noskip_at ⟨_, huJ_len⟩ ⟨_, hct₀⟩
      (filter_nonempty_position_lt ps J (2 * (t₀ : ℕ) + 1) hJ hq21 (by omega) hJne)
      (lt_of_eq_of_lt ht₀rank ht₀_k)
  have hu_lt_ψt0' : (u : ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
  -- (δ)+(ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k —
  -- via the pipeline prelude (a <k slot has a <k pruned position in the
  -- slot map's image) and the shared classify/pinning core
  have hexcl_c1 : ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) := by
    intro j' huj' hj't₀
    by_contra hlt_k
    obtain ⟨l, hl_len, hl_img, hl_r⟩ := hpre_lt_k j' (by omega)
    -- place l in the pruned window [σ(J), σ(2t₀ + 1))
    have hJl : ((ps.take J).filter (·.s.Nonempty)).length ≤ l := by
      by_contra hgt
      have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
        (Nat.le_of_lt (by omega))
      rw [hl_img, ← hslot_ω] at h1
      omega
    have hlt₀ : l < ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length := by
      by_contra hge'
      have h1 := ωs.mono ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length l
        (Nat.le_of_not_lt hge')
      rw [← hψt0_sigma, hl_img] at h1
      omega
    -- classify l: its pruned rank < k is some component m's rank, or fresh
    rcases hclassify l hl_len hl_r with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact hl_r
      -- the survivor of RC(m) sits at σ(2m + 1) with exactly rank m
      have hm21 : 2 * (m : ℕ) + 1 < ps.length := by
        rw [harity]; omega
      obtain ⟨hmm, hmrank⟩ :=
        heuristicMhpsiFRcSurvivorRankAtCount nba s x dec i hstd kdom m hm_lt_k
      have hlm : l = ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length := by
        by_contra hne
        exact h_inj l ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length
          hl_len hmm hne (by rw [hm_rk]; exact hmrank.symm)
      -- the ψ-order pinnings
      have hψm_img := hψ_img m hm_lt_k
      have hu_lt_ψm : u.val < (ψ m).val := by
        rw [hψm_img, ← hlm, hl_img]; exact huj'
      have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by
        rw [hψm_img, ← hlm, hl_img]; exact hj't₀
      -- m < t₀: else σ(2t₀ + 1) ≤ l and monotonicity flips the order
      have h_m_lt_t0 : (m : ℕ) < (t₀ : ℕ) := by
        by_contra hge2
        have h1 := ωs.mono ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length l
          (by rw [hlm]; exact hcount_mono (2 * (t₀ : ℕ) + 1) (2 * (m : ℕ) + 1) (by omega) hm21)
        rw [← hψt0_sigma, hl_img] at h1
        omega
      -- m > p: else l ≤ σ(J) and monotonicity flips the order
      have h_m_gt_p : (p : ℕ) < (m : ℕ) := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · exfalso
          have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
            (by rw [hlm]; exact hcount_mono (2 * (m : ℕ) + 1) J (by omega) hJ)
          rw [hl_img, ← hslot_ω] at h1
          omega
        · exfalso
          have hmp : m = p := Fin.eq_of_val_eq heq
          rw [hmp] at hm_lt_k
          omega
      -- m ∈ (p, t₀): excluded (m = parent_p, parent_interval, hexcl_t₀)
      by_cases hmp2 : (m : ℕ) = (parent_p : ℕ)
      · have hme : m = parent_p := Fin.eq_of_val_eq hmp2
        rw [hme] at hm_lt_k
        have hq := hq_ge
        omega
      rcases Nat.lt_or_ge (m : ℕ) (parent_p : ℕ) with hmlt | hmge
      · have hrk_p_le_m := RankTuple.parent_interval (s.comps i).toRankTuple hpar_p
          (k := m) (by omega) (by omega)
        omega
      · have hexcl' := hexcl_t₀ m (by omega) (by omega)
        omega
    · -- fresh: the slot's pruned rank ≥ s.poolSize > rank p ≥ k — contra
      have hfresh' : s.poolSize ≤ ((prune ps).slice.get ⟨l, hl_len⟩).r :=
        hfresh
      have h1 : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      have hthis : s.poolSize < ((s.comps i).rank p : ℕ) :=
        lt_of_le_of_lt hfresh' (lt_of_lt_of_le hl_r hge)
      exact absurd hthis (not_lt.mpr (le_of_lt h1))
  -- (η) old side: parent_p's chain down to t₀; child lies on the chain
  obtain ⟨tail₀, hsplit₀, htail₀_k⟩ :=
    RankTuple.chain_split_of_bounded_candidate (s.comps i).toRankTuple k parent_p t₀
      hq_ge ht₀_k ht₀_ge
      hexcl_t₀
  obtain ⟨rest₀, hchain_child⟩ := hchild_chain
  have hrp_child : RankTuple.rankProfile (s.comps i).toRankTuple child
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++ [((s.comps i).rank child : ℕ)] :=
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hchild_par
  have hA0_lt : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple t₀, x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le (s.comps i).toRankTuple t₀ x hx
    omega
  have hcut_old : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)])
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++ [((s.comps i).rank child : ℕ)] := by
    have h1 : RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]
        = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++
            (((s.comps i).rank child : ℕ) :: (rest₀ ++ [((s.comps i).rank p : ℕ)])) := by
      rw [hchain_child, hrp_child]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [h1]
    exact kcut_append_ge_cons (rest₀ ++ [((s.comps i).rank p : ℕ)]) hA0_lt hchild_k
  -- (θ) new side: chain split of rp c₁ u at ψ t₀ (with the head bound)
  have hc1_t0_lt : (c₁.rank (ψ t₀) : ℕ) < k := by
    have h1 := hψ_rank t₀ ht₀_k
    omega
  obtain ⟨b, tailN, hsplitN, hb_k, htailN_k, hhead_bound⟩ :=
    RankTuple.chain_split_head_le c₁ k u (ψ t₀) hge₁ hc1_t0_lt hu_lt_ψt0'
      hexcl_c1
  have hA1_lt : ∀ x ∈ RankTuple.rankProfile c₁ (ψ t₀), x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c₁ (ψ t₀) x hx
    omega
  have hcut_new : kcut k (RankTuple.rankProfile c₁ u)
      = RankTuple.rankProfile c₁ (ψ t₀) ++ [b] := by
    rw [hsplitN]
    exact kcut_append_ge_cons tailN hA1_lt hb_k
  -- (ι) the <k prefixes correspond (cross-component chain at t₀)
  have h_chain_t0 : profileLEk k (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile (s.comps i).toRankTuple t₀) :=
    RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple c₁ ψ
      (fun j => ((s.comps i).rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k t₀ ht₀_k
  have hkcX : kcut k (RankTuple.rankProfile c₁ (ψ t₀))
      = RankTuple.rankProfile c₁ (ψ t₀) := kcut_of_all_lt hA1_lt
  have hkcY : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple t₀)
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ :=
    kcut_of_all_lt hA0_lt
  have hkc_chain : profileLT (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile (s.comps i).toRankTuple t₀) ∨
      RankTuple.rankProfile c₁ (ψ t₀) = RankTuple.rankProfile (s.comps i).toRankTuple t₀ := by
    have h2' := h_chain_t0
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  -- (κ) the boundary crux: b ≤ rank child, via the survivor slot of
  -- the RC(child) step entry (its own survivor if nonempty, else the
  -- nearest absorber to its left, per prune_absorb_empty_rank_le)
  have hp_lt_pp : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (s.comps i).toRankTuple hpar_p
  have hp_lt_child : (p : ℕ) < (child : ℕ) := by omega
  have hc21 : 2 * (child : ℕ) + 1 < ps.length := by
    rw [harity]; omega
  have hrc_child_s : (ps[2 * (child : ℕ) + 1]'hc21).s
      = MComponent.rightChild nba (s.comps i) child x \ s.WiFam (heuristicFamily nba) nba x i :=
    congrArg PreEntry.s (heuristicRelocEntryRightOdd nba s x i hstd child hpos_child)
  have hrj_child : (ps[2 * (child : ℕ) + 1]'hc21).r = ((s.comps i).rank child : ℕ) :=
    congrArg PreEntry.r (heuristicRelocEntryRightOdd nba s x i hstd child hpos_child)
  have hmem_child : (ps[2 * (child : ℕ) + 1]'hc21) ∈ ps := List.getElem_mem hc21
  have hcrux : b ≤ ((s.comps i).rank child : ℕ) := by
    by_cases hne_rcc : (ps[2 * (child : ℕ) + 1]'hc21).s.Nonempty
    · -- RC(child) survives on its own
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          (ps[2 * (child : ℕ) + 1]'hc21) hmem_child hne_rcc
      have hσlt : ωs.ω ((ps.take (2 * (child : ℕ) + 1)).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps (2 * (child : ℕ) + 1) hc21 hne_rcc
        have hcc : ((ps.take (2 * (child : ℕ) + 1)).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩
          (filter_nonempty_position_lt ps (2 * (child : ℕ) + 1) (2 * (t₀ : ℕ) + 1)
            hc21 hq21 (by omega) hne_rcc)
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
        u (2 * (child : ℕ) + 1) ωs hω_lt D hD_len hrk hD_le hdisj_ps
        hc21 hne_rcc
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (2 * (child : ℕ) + 1) (by omega) hc21))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσlt
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · -- z = u: b ≤ c₁.rank u = c₁.rank z ≤ e'.r ≤ rank child
        have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := RankTuple.rankProfile_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
    · -- RC(child) is empty: the nearest survivor absorbs it
      -- (packaged `last_nonempty_before` idiom)
      obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (child : ℕ) + 1)
          (by omega) hc21 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (child : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q)
          (ps[2 * (child : ℕ) + 1]'hc21)
          (List.getElem?_eq_getElem hiM_len)
          (List.getElem?_eq_getElem hc21)
          (by omega)
          hwin_empty
          hxs_get hne_rcc
      -- σ(iM) bounds: u.val ≤ σ(iM) < ψ t₀ (strict step at iM)
      have hσltM : ωs.ω ((ps.take iM).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps iM hiM_len hxs_get
        have hcc : ((ps.take iM).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        have hstep : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (iM + 1)).filter (·.s.Nonempty)).length :=
          filter_nonempty_position_lt ps iM (iM + 1) hiM_len
            (by omega) (by omega) hxs_get
        have hmono2 := hcount_mono (iM + 1) (2 * (t₀ : ℕ) + 1) (by omega) hq21
        have hbcM : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length := by omega
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩ hbcM
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
        u iM ωs hω_lt D hD_len hrk hD_le hdisj_ps
        hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσltM
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := RankTuple.rankProfile_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
  -- (λ) finish: compare the decomposed k-cuts
  simp only [profileLEk]
  rw [hcut_new, hcut_old]
  exact profileLT_append_boundaries hA1_lt hA0_lt hb_k hchild_k hkc_chain
    hcrux



/-- **Full right-child `rank ≥ k` seam (family).**  Dispatches root /
    `parent<k` / regime-i / regime-ii with the constructed slot-map bundle. -/
lemma heuristicMhpsiF_profileLEk_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
  obtain ⟨a0, ha0, _, _⟩ := heuristicRightChildSurvivorPos nba s x i dec hstd p hneP
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · exact heuristicMhpsiF_profileLEk_ge_root nba s x dec σs i hstd p hneP hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact heuristicMhpsiF_profileLEk_ge_parent nba s x dec σs i hstd hk kdom hdense dlt
        p q hq.symm hqk hneP hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec) :=
        σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm
      let ωs : SlotMap (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice k :=
        mergeSlotMap σm hk
      let J := 2 * (p : ℕ) + 1
      have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
          = (s.comps i).arity * 2 + 1 := by
        rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
        simp only [standardComponentRule]
        change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
          = (s.comps i).arity * 2 + 1
        rw [RawState.stepCompFam, hstd]
        simp [MComponent.step]
      have hJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by rw [harity]; omega
      have hJset : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s
          = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
        heuristicRelocSetRight nba s x i hstd p hJ
      have hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hneP
      have hJp₁ : 2 * (p : ℕ) ≤ J := by omega
      have hJp₂ : J ≤ 2 * (p : ℕ) + 1 := by omega
      have hωlt : ∀ m : ℕ, m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length →
          ωs.ω m < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
        intro m hm_len
        change mergeSlotMapω σm m < _
        exact heuristicMhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
      have hDlen : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
          = (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.length :=
        (MComponent.toPreSlice_length _).symm
      have hrk : ∀ i' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
          ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank i' : ℕ)
            = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get
                ⟨i'.val, (by rw [← hDlen]; exact i'.isLt)⟩).r := by
        intro i'
        exact (heuristicFinalCompToPreSliceGetRank nba s x dec σs i i'
          (by rw [MComponent.toPreSlice_length]; exact i'.isLt)).symm
      have hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k →
          ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMhpsiFOr nba s x dec σs i hstd dlt j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt j
          (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)]
        exact heuristicMhpsiF_rank_le' nba s x dec σs i hstd j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
            (heuristicMhpsiFOr nba s x dec σs i hstd dlt j)
            = Option.map (heuristicMhpsiFOr nba s x dec σs i hstd dlt) ((s.comps i).parent j) :=
        fun j hj => heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj
      have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
          ((s.comps i).rank q' : ℕ) < k := by
        intro j hj q' hq'
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
        rw [Fin.lt_def] at this; omega
      have hclassify : ∀ (z : ℕ)
          (hz : z < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r < k →
          (∃ m : Fin (s.comps i).arity,
            ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r
              = ((s.comps i).rank m : ℕ))
          ∨ s.poolSize ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r := by
        intro z hz hlt
        exact heuristicPrunedLtDomRankOrigin nba s x i dec hstd hsp k kdom _
          (List.mem_map.mpr ⟨_, List.getElem_mem hz, rfl⟩) hlt
      have hpre_lt_k : ∀ j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
          ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j').val < k →
          ∃ (l : ℕ) (hl : l < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
            ωs.ω l = (j' : ℕ) ∧
            ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get ⟨l, hl⟩).r < k := by
        intro j' hj'
        obtain ⟨l, hl, hgrp, hr⟩ := heuristicMhpsiF_slotPrelude nba s x dec σs i hk hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
          = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
              (·.s.Nonempty)).length :=
        heuristicMhpsiF_slotEq nba s x dec σs i hstd hm p hneP
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt j').val
            = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
                (2 * (j':ℕ) + 1)).filter (·.s.Nonempty)).length := by
        intro j' hj'
        rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt j'
          (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j' hj')]
        exact heuristicMhpsiF_slotEq nba s x dec σs i hstd hm j' _
      have h_inj : ∀ (a b : ℕ)
          (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
          (hb : b < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length), a ≠ b →
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
            ≠ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb).r :=
        ranks_injective_of_map_nodup (prune_ranks_nodup _
          (toPreSlice_ranks_nodup (s.relocCompFam (heuristicFamily nba) nba x i)))
      rcases RankTuple.chain_descent_lt_split (s.comps i).toRankTuple k q hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par, hchild_k,
            hchild_chain⟩ | hall_ge
      · exact heuristicGekRegimeGap nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q t₀ child (heuristicMhpsiF nba s x dec σs i hstd p hneP) J kdom h_inj ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm)
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (heuristicMhpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact heuristicGekRegimeAllGe nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q (heuristicMhpsiF nba s x dec σs i hstd p hneP) J ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω
          hJ hJne hJp₁ hJp₂


/-- **Left-child group bound (given nonempty right child).** -/
lemma heuristicLeftChildGroupLeMhpsiFOfNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    ∃ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g ∧
      (g : ℕ) ≤ (heuristicMhpsiF nba s x dec σs i hstd p hneP : ℕ) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1 = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length, harity]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; have := p.isLt; omega
  have hp21 : 2 * (p : ℕ) + 1 < ps.length := by rw [hlen]; have := p.isLt; omega
  have hsetL : (ps[2 * (p : ℕ)]'hp2).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hp2)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hp21).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := hneP
  have hne_rc' : (ps[2 * (p : ℕ) + 1]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (2 * (p : ℕ) + 1) hp2 hp21 (by omega) hne_lc hne_rc'
  have hsL' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).s
      = (ps[2 * (p : ℕ)]'hp2).s := hsL
  have hsR' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = (ps[2 * (p : ℕ) + 1]'hp21).s := hsR
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hsetRsp : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s = (ps[2 * (p : ℕ) + 1]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (heuristicMhpsiF nba s x dec σs i hstd p hne_rc : ℕ)
        = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (heuristicMhpsiF nba s x dec σs i hstd p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [heuristicMhpsiF_val]
        exact heuristicMhpsiR_val nba s x dec σs i hstd p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (heuristicMhpsiF nba s x dec σs i hstd p hne_rc : ℕ)
    omega


/-- **Left-child `rank ≥ k` seam (family):** for an accepting successor
    `q ∈ leftChild p` (with weakened right child nonempty) and `rank p ≥ k`,
    the successor profile is `profileLEk k`-dominated by the source profile. -/
lemma heuristicMhpsiF_profileLEk_ge_leftChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    profileLEk k
      (RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  obtain ⟨g, hqmem, hgle⟩ :=
    heuristicLeftChildGroupLeMhpsiFOfNonempty nba s x dec σs i hstd p hneP q hq hqW
  have hsub := heuristicMhpsiF_subset nba s x dec σs i hstd p hneP
  have hneP' := hneP
  obtain ⟨elem, helem⟩ := hneP'
  have helem_set : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      (heuristicMhpsiF nba s x dec σs i hstd p hneP) := hsub helem
  have helem_qt : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k
    helem_qt hqt (heuristicMhpsiF nba s x dec σs i hstd p hneP) helem_set g hqmem hgle
  have helem_prof : RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        elem helem_qt
      = RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneP) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      elem helem_qt (heuristicMhpsiF nba s x dec σs i hstd p hneP) helem_set
  rw [helem_prof] at hmono
  exact profileLEk_trans k hmono
    (heuristicMhpsiF_profileLEk_ge nba s x dec σs i hstd hk kdom hdense dlt p hneP hge)

/-- **Step pre-slice rank at a left-child index `2j`.** -/
lemma heuristicStepPreSliceLeftRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [RawState.stepCompFam, hstd]
            simp [MComponent.step]]
          have := j.isLt; omega)).r
      = s.poolSize + s.offset i + (j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    dsimp only [stepC]
    rw [RawState.stepCompFam, hstd]
    rfl
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [hstepEq]; rfl
  have hlenStep : 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hlenC : 2 * (j : ℕ) < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt; omega
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ)]'hlenStep
      = stepC.toPreSlice[2 * (j : ℕ)]'hlenC := by
    have hsome1 := List.getElem?_eq_getElem hlenStep
    have hsome2 := List.getElem?_eq_getElem hlenC
    have hpreS : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?
        = stepC.toPreSlice[2 * (j : ℕ)]? := by rw [hstepEq]
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
          2 * (j : ℕ)]'hlenStep)
        = some (stepC.toPreSlice[2 * (j : ℕ)]'hlenC) := by
      rw [← hsome1, hpreS, hsome2]
    exact Option.some.inj this
  rw [hvalStep, toPreSlice_getElem]
  dsimp only [stepC]
  change ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
    ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).val
    = s.poolSize + s.offset i + (j : ℕ)
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) := by
    have hprod := MComponent.stepSplit_eq_prod (s.comps i) (j : ℕ) j.isLt ⟨0, by omega⟩
    have hfin : (⟨(⟨0, by omega⟩ : Fin 2).val + 2 * (j : ℕ),
        by have := j.isLt; omega⟩ : Fin ((s.comps i).arity * 2))
        = ⟨2 * (j : ℕ), by have := j.isLt; omega⟩ := by
      apply Fin.ext; simp
    rwa [hfin] at hprod
  have hvalL : ((s.comps i).stepSplit
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    simp [hsplit]
  have hp1 : ((s.comps i).stepSplit
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
    rw [hsplit]
  unfold MComponent.stepRank
  rw [ite_eq_left hvalL]
  change s.poolSize + s.offset i
    + (((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 : ℕ)
    = s.poolSize + s.offset i + (j : ℕ)
  rw [hp1]

/-- **Exact relocated entry at a left-child index `2j` (family).** -/
lemma heuristicRelocEntryLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity) :
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.leftChild nba (s.comps i) j x
            \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hhlen : 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hset : ((s.relocCompFam (heuristicFamily nba) nba x i).sets
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩)
      = MComponent.leftChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
    have h := heuristicRelocSetLeft nba s x i hstd j hhlen
    have hget := toPreSlice_getElem (s.relocCompFam (heuristicFamily nba) nba x i)
      (2 * (j : ℕ)) hhlen
    have h2 := congrArg PreEntry.s hget
    exact h2.symm.trans h
  rw [hset]
  have hrankEq : ((s.relocCompFam (heuristicFamily nba) nba x i).rank
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
          by
            rw [MComponent.toPreSlice_length]
            rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
                = (s.comps i).arity * 2 from by
              rw [RawState.stepCompFam, hstd]
              simp [MComponent.step]]
            have := j.isLt; omega)).r := by
    have hmstep : 2 * (j : ℕ) < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
          = (s.comps i).arity * 2 from by
        rw [RawState.stepCompFam, hstd]
        simp [MComponent.step]]
      have := j.isLt; omega
    calc ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
            by rw [MComponent.toPreSlice_length]; exact hpos)).r :=
          (congrArg PreEntry.r (toPreSlice_getElem (s.relocCompFam (heuristicFamily nba)
            nba x i) (2 * (j : ℕ))
            (by rw [MComponent.toPreSlice_length]; exact hpos))).symm
      _ = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
            by rw [MComponent.toPreSlice_length]; exact hmstep)).r :=
          heuristicStandardRelocPreSliceRank nba s x i hstd (2 * (j : ℕ)) hmstep _
  rw [hrankEq]
  simp only [PreEntry.mk.injEq]
  exact ⟨trivial, heuristicStepPreSliceLeftRank nba s x i hstd j⟩

/-- **Survivor position of the weakened left child (family).** -/
lemma heuristicLeftChildSurvivorPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
        = (MComponent.leftChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
        ≤ s.poolSize + s.offset i + (p : ℕ) := by
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
        = (s.comps i).arity * 2 + 1 := by
      rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, hstd]
      simp [MComponent.step]
    rw [harity]
    have := p.isLt; omega
  have hentry := heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q)
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [← hentry]; exact List.getElem_mem _
  obtain ⟨e', he', hset, hrank⟩ := nonempty_entry_survives_prune_rank_le
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) he_mem hne
  obtain ⟨a, ha, heq⟩ := List.mem_iff_getElem.mp (by
    simpa [RawState.pruneCompFam] using he')
  have ha' : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    simpa [RawState.pruneCompFam] using ha
  have hget : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha' = e' := by
    simpa [RawState.pruneCompFam] using heq
  refine ⟨a, ha', ?_, ?_⟩
  · rw [hget]
    simpa using hset
  · rw [hget]
    exact hrank

/-- Family `mlpsiR`: the merge-spec group of the surviving weakened left child. -/
noncomputable def heuristicMlpsiR [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grpMax
      + 1) :=
  ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
    ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp_le_grpMax
        _)⟩

/-- The merge-spec group value of `heuristicMlpsiR`. -/
@[simp] lemma heuristicMlpsiR_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiR nba s x dec σs i hstd p hne : ℕ)
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
        ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩ := rfl

/-- The `finalCompCFam`-typed left-child ψ-group. -/
noncomputable def heuristicMlpsiF [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
  Fin.cast (finalCompCFam_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).symm
    (heuristicMlpsiR nba s x dec σs i hstd p hne)

/-- The value of `heuristicMlpsiF` is the merge-spec group value of
    `heuristicMlpsiR`. -/
@[simp] lemma heuristicMlpsiF_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = (heuristicMlpsiR nba s x dec σs i hstd p hne).val := rfl

/-- **The weakened left child lies in the `mlpsiF` group.** -/
lemma heuristicMlpsiF_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i)
      ⊆ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
          (heuristicMlpsiF nba s x dec σs i hstd p hne) := by
  intro q hq
  set hsp := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1) :=
    heuristicMlpsiR nba s x dec σs i hstd p hne with hg0
  have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      hsp.choose]'hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (heuristicMlpsiR_val nba s x dec σs i hstd p hne).symm
  have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [heuristicMlpsiF_val, hg0]

/-- **The merged rank at `heuristicMlpsiF p` is `≤` the left-child fresh rank
    `poolSize + offset + p`.** -/
lemma heuristicMlpsiF_rank_le' [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      ≤ s.poolSize + s.offset i + (p : ℕ) := by
  set hsp := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    heuristicMlpsiR nba s x dec σs i hstd p hne with hg0
  have htop : (heuristicMlpsiF nba s x dec σs i hstd p hne).val < σm.grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact (heuristicMlpsiF nba s x dec σs i hstd p hne).isLt
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl]
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    (heuristicMlpsiF nba s x dec σs i hstd p hne) htop]
  rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, htop⟩
      : Fin (σm.grpMax + 1)) = g0 from by
    apply Fin.ext
    rw [heuristicMlpsiF_val, hg0]]
  calc rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          hsp.choose]'hsp.choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          σm ⟨hsp.choose, hsp.choose_spec.choose⟩
          (heuristicMlpsiR nba s x dec σs i hstd p hne)
          (heuristicMlpsiR_val nba s x dec σs i hstd p hne).symm
    _ ≤ s.poolSize + s.offset i + (p : ℕ) := hsp.choose_spec.choose_spec.2

/-- **`mlpsiF` rank bound against the source rank when the right child is empty.** -/
lemma heuristicMlpsiF_rank_le_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hposR : 2 * (p : ℕ) + 1 < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have hentryR : (ps[2 * (p : ℕ) + 1]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryRightOdd nba s x i hstd p (by omega)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p hlen2p1
  have he_empty : ¬ (ps[2 * (p : ℕ) + 1]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [heuristicRelocSetLeft nba s x i hstd p hlen2p]; exact hne
  -- the absorbing survivor
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (2 * (p : ℕ) + 1)
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  -- identify the absorbing survivor with the canonical left survivor
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    hset_L
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hpr_le : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
      ≤ ((s.comps i).rank p : ℕ) := by
    have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
      have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
      rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
        ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
    have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := rfl
    calc ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := h1
      _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
      _ = e'.r := congrArg PreEntry.r hw_eq
      _ ≤ ((s.comps i).rank p : ℕ) := he'r
  -- now bound the finalComp rank via rankShift ≤ mergedEntry ≤ pruned rank
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl]
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    heuristicMlpsiR nba s x dec σs i hstd p hne with hg0
  have htop : (heuristicMlpsiF nba s x dec σs i hstd p hne).val < σm.grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact (heuristicMlpsiF nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    (heuristicMlpsiF nba s x dec σs i hstd p hne) htop]
  rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, htop⟩
      : Fin (σm.grpMax + 1)) = g0 from by
    apply Fin.ext
    rw [heuristicMlpsiF_val, hg0]]
  calc rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r :=
        mergedEntry_rank_le_of_grp' σm ⟨aL, haL_lt⟩
          (heuristicMlpsiR nba s x dec σs i hstd p hne)
          (heuristicMlpsiR_val nba s x dec σs i hstd p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hpr_le

/-- **Left-child `≥k` seam, root branch (family).** -/
lemma heuristicMlpsiF_profileLEk_ge_root [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p
    (heuristicMlpsiF nba s x dec σs i hstd p hne)
    hpar hge (heuristicMlpsiF_rank_le_rank nba s x dec σs i hstd p hne hrc_empty)

/-- **`mlpsiF p` lies left of `mhpsiFOr q`** for `p`'s parent `q` of rank `< k`. -/
lemma heuristicMlpsiF_lt_mhpsiFOr_of_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val := by
  classical
  have hneQ := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hqk
  rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt q hneQ]
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 2 * (q : ℕ) + 1 with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity, hJp]; omega
  have hposQ : Jq < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlenP)
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd q (by simpa only [hps, hJq] using hlenQ)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- survivors and their count identifications
  have haP := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have haP_s :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose haP haP_s'
  have haQ := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose
  have haQ_s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'haQ).r
      < s.mKFam (heuristicFamily nba) nba x dec := by
    have h1 := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≤ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
      ≤ (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
    omega
  have hne_slot : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≠ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ hanchor
      ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ heq
    have hs : ((heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
        = (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose := hsingle
    omega
  have hval : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ := by
    exact (heuristicMlpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneP)
  have hvalQ : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    exact (heuristicMhpsiF_val nba s x dec σs i hstd q hneQ).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot


/-- **Left survivor's pruned rank `≤ c.rank p` when the right child is empty.** -/
lemma heuristicMlpsiFSurvivorPrunedRankLeEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hposR : 2 * (p : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have hentryR : (ps[2 * (p : ℕ) + 1]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryRightOdd nba s x i hstd p (by omega)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p hlen2p1
  have he_empty : ¬ (ps[2 * (p : ℕ) + 1]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [heuristicRelocSetLeft nba s x i hstd p hlen2p]; exact hne
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (2 * (p : ℕ) + 1)
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
    have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
    rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
      ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
  have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
      = ((prune ps).slice[aL]'haL_ps).r := rfl
  calc ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      = ((prune ps).slice[aL]'haL_ps).r := h1
    _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
    _ = e'.r := congrArg PreEntry.r hw_eq
    _ ≤ ((s.comps i).rank p : ℕ) := he'r



/-- **Window rank bound from the left slot (family).** -/
lemma heuristicRelocWindowRankGeLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 2 * (p : ℕ) < m) (hm2 : m < 2 * (q : ℕ) + 1)
    (hmlen : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ)
      ≤ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hmlen).r := by
  rcases Nat.lt_or_ge m (2 * (p : ℕ) + 1) with hlt | hge
  · -- m = 2p + 1 is impossible (m > 2p and m < 2p+1); so m ∈ (2p, 2p+1) empty
    omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · -- m = 2p+1: the right-child entry of p, rank = c.rank p
      have hm : m = 2 * (p : ℕ) + 1 := heq.symm
      subst hm
      have hposR : 2 * (p : ℕ) + 1
          < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
        have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
            = (s.comps i).arity * 2 + 1 := by
          rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
          simp only [standardComponentRule]
          change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
            = (s.comps i).arity * 2 + 1
          rw [RawState.stepCompFam, hstd]
          simp [MComponent.step]
        rw [harity]
        have h2 := q.isLt
        have hpq : (p : ℕ) < (q : ℕ) :=
          RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
        omega
      have hentry := heuristicRelocEntryRightOdd nba s x i hstd p hposR
      have hlen : 2 * (p : ℕ) + 1
          < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length]; exact hposR
      have hget : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (p : ℕ) + 1]'hmlen)
          = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (p : ℕ) + 1]'hlen) := rfl
      rw [hget, hentry]
    · -- m > 2p+1: defer to the right-child window lemma
      exact heuristicRelocWindowRankGe nba s x i hstd p q hpar m hgt hm2 hmlen



/-- **`mlpsiF`-window minimality (family).** -/
lemma heuristicMlpsiF_min_window [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∀ (k' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (heuristicMlpsiF nba s x dec σs i hstd p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val
        ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hqk
  rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt q hneQ] at h2
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 2 * (q : ℕ) + 1 with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd q (by simpa [hps, hJq] using hlenQ)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- p's survivor count
  have haP := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have haP_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlenP)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((prune ps).slice[(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose haP haP_s'
  have haQ := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose
  have haQ_s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose haQ haQ_s'
  -- merge spec
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i)).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hu_val : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
        = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
            ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ :=
      (heuristicMhpsiF_val nba s x dec σs i hstd q hneQ).trans
        (heuristicMhpsiR_val nba s x dec σs i hstd q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
  have hk'bound : (k' : ℕ) < σm.grpMax + 1 := hgtop k'
  obtain ⟨m', hm'⟩ := σm.grp_surj (k' : ℕ) (by omega)
  have hcnt_gt : ((ps.take Jp).filter (·.s.Nonempty)).length < (m' : ℕ) := by
    by_contra hle
    have hmono := σm.mono m' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle)
    rw [hm'] at hmono
    rw [hu_cnt] at h1
    omega
  have hcnt_lt' : (m' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
    by_contra hle
    have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ m'
      (Nat.le_of_not_lt hle)
    rw [hq_val] at h2
    omega
  have hB_win : ∀ (j : ℕ), Jp < j → j < Jq → ∀ hj : j < ps.length,
      ((s.comps i).rank p : ℕ) ≤ (ps[j]'hj).r :=
    fun j hj1 hj2 hj => heuristicRelocWindowRankGeLeft nba s x i hstd p q hpar j hj1 hj2 hj
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    have hi1 : ((ps.take Jp).filter (·.s.Nonempty)).length < (i' : ℕ) := by
      by_contra hle
      have hmono := σm.mono i' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hu_cnt] at h1
      omega
    have hi2 : (i' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
      by_contra hle
      have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ i'
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hq_val] at h2
      omega
    exact prune_slice_rank_ge_between_slots ps hdisj ((s.comps i).rank p : ℕ) Jp Jq
      hlenP hlenQ (by omega) hneQ' hB_win i'.val i'.isLt hi1 hi2
  have hM1 : ((s.comps i).rank p : ℕ)
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
            ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          heuristicMlpsiFSurvivorPrunedRankLeEmpty nba s x dec i hstd p hneP hrc_empty
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hneP)).r from rfl,
    show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r from rfl]
  apply rankShift_mono
  rw [hget_me (heuristicMlpsiF nba s x dec σs i hstd p hneP), hget_me k']
  exact le_trans hvu hM1




/-- **Left-child rank floor (`≥ k`, family).** -/
lemma heuristicMlpsiF_rank_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen2p)
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · have hlt : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      have hkdom : k ≤ (prune ps).domRank := by
        simpa [hps, RawState.pruneCompFam] using kdom
      omega
  -- merge spec + get bridge
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i)).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hu_val : (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = σm.grp ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hne).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hne)
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (heuristicMlpsiF nba s x dec σs i hstd p hne).val →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.mKFam (heuristicFamily nba) nba x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
            haL_lt⟩ : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
        Fin.ext hsingle.symm
      rw [show ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
          = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val,
        hgtop (heuristicMlpsiF nba s x dec σs i hstd p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, hgtop _⟩ k hmem
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl,
    hget_me (heuristicMlpsiF nba s x dec σs i hstd p hne)]
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1




/-- **Left-child `≥k` seam, `parent < k` branch (RC-empty, family).** -/
lemma heuristicMlpsiF_profileLEk_ge_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dflt j
      (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)]
    exact heuristicMhpsiF_rank_le' nba s x dec σs i hstd j
      (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMhpsiFOr nba s x dec σs i hstd dflt j)
        = Option.map (heuristicMhpsiFOr nba s x dec σs i hstd dflt)
            ((s.comps i).parent j) :=
    fun j hj => heuristicMhpsiFOr_parent nba s x dec σs i hstd (by
      have h := s.stepPool_bound i
      omega) hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this; omega
  have hu_lt : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val :=
    heuristicMlpsiF_lt_mhpsiFOr_of_parent nba s x dec σs i hstd hk kdom dflt p q hpar hqk hneP
  have hmin := heuristicMlpsiF_min_window nba s x dec σs i hstd kdom dflt p q hpar hqk
    hneP hrc_empty
  have hge₁ : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val :=
    heuristicMlpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge
  have hle₁ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val
        ≤ ((s.comps i).rank p : ℕ) :=
    heuristicMlpsiF_rank_le_rank nba s x dec σs i hstd p hneP hrc_empty
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p q
    (heuristicMlpsiF nba s x dec σs i hstd p hneP)
    (heuristicMhpsiFOr nba s x dec σs i hstd dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **The left-child group's slot form (family).** -/
lemma heuristicMlpsiF_slotEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = mergeSlotMapω
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
            (2 * (p : ℕ))).filter (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  let a := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose
  let ha := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have ha_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (p : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen)
  have hneP' : (ps[2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
      = (ps[2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps
      (toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i))
      (2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [heuristicMlpsiF_val, heuristicMlpsiR_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Left-child `≥k` seam (all branches, family).** -/
lemma heuristicMlpsiF_profileLEk_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
  obtain ⟨a0, ha0, _, _⟩ := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · -- root branch: dense-rank bound from the absorb/green-floor dichotomy
    exact heuristicMlpsiF_profileLEk_ge_root nba s x dec σs i hstd p hne hrc_empty hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact heuristicMlpsiF_profileLEk_ge_parent nba s x dec σs i hstd hk kdom hdense dlt
        p q hq.symm hqk hne hrc_empty hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec) :=
        σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm
      let ωs : SlotMap (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice k :=
        mergeSlotMap σm hk
      let J := 2 * (p : ℕ)
      have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
          = (s.comps i).arity * 2 + 1 := by
        rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
        simp only [standardComponentRule]
        change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
          = (s.comps i).arity * 2 + 1
        rw [RawState.stepCompFam, hstd]
        simp [MComponent.step]
      have hJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by rw [harity]; omega
      have hJset : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s
          = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
        heuristicRelocSetLeft nba s x i hstd p (by simpa using hJ)
      have hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hne
      have hJp₁ : 2 * (p : ℕ) ≤ J := by omega
      have hJp₂ : J ≤ 2 * (p : ℕ) + 1 := by omega
      have hωlt : ∀ m : ℕ, m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length →
          ωs.ω m < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
        intro m hm_len
        change mergeSlotMapω σm m < _
        exact heuristicMhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
      have hDlen : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
          = (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.length :=
        (MComponent.toPreSlice_length _).symm
      have hrk : ∀ i' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
          ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank i' : ℕ)
            = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get
                ⟨i'.val, (by rw [← hDlen]; exact i'.isLt)⟩).r := by
        intro i'
        exact (heuristicFinalCompToPreSliceGetRank nba s x dec σs i i'
          (by rw [MComponent.toPreSlice_length]; exact i'.isLt)).symm
      have hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k →
          ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMhpsiFOr nba s x dec σs i hstd dlt j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt j
          (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)]
        exact heuristicMhpsiF_rank_le' nba s x dec σs i hstd j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
            (heuristicMhpsiFOr nba s x dec σs i hstd dlt j)
            = Option.map (heuristicMhpsiFOr nba s x dec σs i hstd dlt) ((s.comps i).parent j) :=
        fun j hj => heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj
      have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
          ((s.comps i).rank q' : ℕ) < k := by
        intro j hj q' hq'
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
        rw [Fin.lt_def] at this; omega
      have hclassify : ∀ (z : ℕ)
          (hz : z < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r < k →
          (∃ m : Fin (s.comps i).arity,
            ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r
              = ((s.comps i).rank m : ℕ))
          ∨ s.poolSize ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r := by
        intro z hz hlt
        exact heuristicPrunedLtDomRankOrigin nba s x i dec hstd hsp k kdom _
          (List.mem_map.mpr ⟨_, List.getElem_mem hz, rfl⟩) hlt
      have hpre_lt_k : ∀ j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
          ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j').val < k →
          ∃ (l : ℕ) (hl : l < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
            ωs.ω l = (j' : ℕ) ∧
            ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get ⟨l, hl⟩).r < k := by
        intro j' hj'
        obtain ⟨l, hl, hgrp, hr⟩ := heuristicMhpsiF_slotPrelude nba s x dec σs i hk hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (heuristicMlpsiF nba s x dec σs i hstd p hne).val
          = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
              (·.s.Nonempty)).length :=
        heuristicMlpsiF_slotEq nba s x dec σs i hstd hm p hne
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt j').val
            = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
                (2 * (j':ℕ) + 1)).filter (·.s.Nonempty)).length := by
        intro j' hj'
        rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt j'
          (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j' hj')]
        exact heuristicMhpsiF_slotEq nba s x dec σs i hstd hm j' _
      have h_inj : ∀ (a b : ℕ)
          (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
          (hb : b < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length), a ≠ b →
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
            ≠ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb).r :=
        ranks_injective_of_map_nodup (prune_ranks_nodup _
          (toPreSlice_ranks_nodup (s.relocCompFam (heuristicFamily nba) nba x i)))
      rcases RankTuple.chain_descent_lt_split (s.comps i).toRankTuple k q hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par, hchild_k,
            hchild_chain⟩ | hall_ge
      · exact heuristicGekRegimeGap nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q t₀ child (heuristicMlpsiF nba s x dec σs i hstd p hne) J kdom h_inj ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm)
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (heuristicMlpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hne hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact heuristicGekRegimeAllGe nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q (heuristicMlpsiF nba s x dec σs i hstd p hne) J ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω
          hJ hJne hJp₁ hJp₂




/-- **Left-child `≥k` seam, `hneP`-free (both RC cases, family).** -/
lemma heuristicLeftChildProfileLEkGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    profileLEk k
      (RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨q, hq, hqW⟩
  by_cases hrc : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
  · exact heuristicMhpsiF_profileLEk_ge_leftChild nba s x dec σs i hstd hk kdom hdense dlt
      p hrc hge q hqt hq hqW
  · have hqset : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
        (heuristicMlpsiF nba s x dec σs i hstd p hne) :=
      heuristicMlpsiF_subset nba s x dec σs i hstd p hne ⟨hq, hqW⟩
    have hprof : RankTuple.rankProfileOf
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt
        = RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          (heuristicMlpsiF nba s x dec σs i hstd p hne) :=
      RankTuple.rankProfileOf_eq_of_mem
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        q hqt (heuristicMlpsiF nba s x dec σs i hstd p hne) hqset
    rw [hprof]
    exact heuristicMlpsiF_profileLEk_ge nba s x dec σs i hstd hk kdom hdense dlt p hne hrc hge

/-- **Family one-step successor profile monotonicity (`rank ≥ k`).** -/
lemma heuristicStepProfileMonoSuccGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hge : k ≤ (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ))
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hq_mem : u (N + m + 1) ∈
      ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt := by
    have h := htrack (N + m + 1) (by omega)
    have hstate : heuristicRun nba dec σs w (N + m + 1)
        = (heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
            nba (w (N + m)) dec σs := by
      rw [heuristicRun_succ]
    dsimp only [s, x]
    rwa [hstate] at h
  have huW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
    intro hW
    exact hW.2 (hprt (N + m + 1) (by omega))
  by_cases hacc : u (N + m + 1) ∈ nba.accept
  · have hleft : u (N + m + 1) ∈ MComponent.leftChild nba (s.comps i) p x := ⟨hu, hacc⟩
    obtain ⟨h, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
    rw [heq]
    exact heuristicLeftChildProfileLEkGe nba s x dec σs i hstd hk kdom hdense
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hge
      (u (N + m + 1)) hq_mem hleft huW
  · have hright : u (N + m + 1) ∈ MComponent.rightChild nba (s.comps i) p x := ⟨hu, hacc⟩
    have hne : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨_, hright, huW⟩
    have heq := heuristicProfileFromSuccEqRightChild nba dec σs w i N htrack m hstd
      p hne hright huW
    rw [heq]
    exact heuristicMhpsiF_profileLEk_ge nba s x dec σs i hstd hk kdom hdense
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hne hge

/-- **Family one-step successor profile monotonicity (all claimers).** -/
lemma heuristicStepProfileMono [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  by_cases hp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k
  · exact heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
      hk kdom p hp hu
  · exact heuristicStepProfileMonoSuccGe nba dec σs w i N m htrack hrun hprt hstd
      hk kdom hdense p (Nat.le_of_not_lt hp) hu

/-- **Family global `hmono`:** iterating `heuristicHmonoStep`, the run's profile
    at any later relative time is `profileLEk k`-dominated by its profile at the
    base time. -/
lemma heuristicHmono [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (k : ℕ)
    (hstep_mono : ∀ m p,
      u (N + m + 1) ∈ MComponent.reducedSucc nba
        ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)) →
      Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)) :
    ∀ m, Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack 0) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact Soundness.profileLEk_trans k
      (heuristicHmonoStep nba dec σs w i N htrack hrun k m (hstep_mono m)) ih

set_option maxHeartbeats 2000000 in
-- The dependent profile/stabilization statements elaborate large terms, so
-- elaboration needs more heartbeats.
/-- **Family profile stabilization:** a `profileLEk k`-monotone family profile
    with bounded `k`-cuts eventually has constant `k`-cut. -/
lemma heuristicProfileStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (k M : ℕ)
    (hstep : ∀ m, M ≤ m →
      Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (heuristicProfileFrom nba dec σs w i N htrack m)) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  obtain ⟨bound, hbounded⟩ :=
    heuristicProfileFrom_hbounded nba dec σs w i N htrack k
  obtain ⟨i₀', hstab⟩ := profile_stabilizes
    (fun m => heuristicProfileFrom nba dec σs w i N htrack (M + m)) k bound
    (fun m => hstep (M + m) (by omega)) (fun m => hbounded (M + m))
  refine ⟨M + i₀', fun m hm => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = M + t := ⟨m - M, by omega⟩
  exact hstab t (by omega)

set_option maxHeartbeats 2000000 in
-- The dense-data stabilization term requires extra elaboration budget.
/-- **Family Step 2 (profile stabilization from dense data).** -/
lemma heuristicProfileStabilizesOfDense [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k M : ℕ)
    (hk : ∀ m, M ≤ m → k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m, M ≤ m → k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ m, M ≤ m → ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  apply heuristicProfileStabilizes nba dec σs w i N htrack k M
  intro m hm
  have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
      nba dec σs w (N + m)
  exact heuristicHmonoStep nba dec σs w i N htrack hrun k m
    (fun p hp => heuristicStepProfileMono nba dec σs w i N m htrack hrun hprt hstd hsp
      (hk m hm) (kdom m hm) (hdense m hm) p hp)

/-- **Red ranks are relocated ranks (family).** -/
lemma heuristicPrunedRedSubset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) :
    (s.pruneCompFam (heuristicFamily nba) nba x dec i).red ⊆
      { r : ℕ | r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) } := by
  intro r hr
  have hri : r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).red := hr
  rw [prune_red, Set.mem_ofPred_eq, List.mem_filter] at hri
  have hsub := pruneWalk_imgAlphaHat_subset
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice none [] ⟨[], [], []⟩
    (dec := dec) r hri.1
  rcases hsub with h | h
  · simp at h
  · exact h

/-- **Merged ranks survive in the pruned slice (family).** -/
lemma heuristicMergedFamRankMemPruned [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (r : ℕ)
    (hr : r ∈ (s.mergedFam (heuristicFamily nba) nba x dec σs i).map (·.r)) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    by_contra h0
    have hnil : (s.mergedFam (heuristicFamily nba) nba x dec σs i) = [] := by
      unfold RawState.mergedFam
      rw [dite_eq_right h0]
    rw [hnil] at he
    exact absurd he List.not_mem_nil
  have hpos : (s.mergedFam (heuristicFamily nba) nba x dec σs i)
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm) := by
    unfold RawState.mergedFam
    rw [dite_eq_left hm]
  rw [hpos, mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨g, rfl⟩ := he
  obtain ⟨m, _, hmr⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm) g
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, hmr.symm.trans her⟩

/-- **A relocated rank of one tuple is never red in another (family).** -/
lemma heuristicPrunedRedNotMemOfRelocMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {i j : Fin (extSetup nba).m} (hij : i ≠ j) {r : ℕ}
    (hr : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r)) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec j).red := by
  intro hrj
  have hj := heuristicPrunedRedSubset nba s x dec j hrj
  simp only [MComponent.toPreSlice, List.map_ofFn, List.mem_ofFn] at hr hj
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hj
  have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank p
      = (s.relocCompFam (heuristicFamily nba) nba x j).rank q :=
    Fin.ext (hp.trans hq.symm)
  have hdisj := RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
    (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (fun i j hij => s.rank_disjoint i j hij))
  exact Set.disjoint_left.mp (hdisj i j hij)
    (Set.mem_range.mpr ⟨p, rfl⟩)
    (by rw [heq]; exact Set.mem_range.mpr ⟨q, rfl⟩)

/-- **A red rank disappears from the global rank pool (family).** -/
lemma heuristicPrunedRedNotMemAllRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {i : Fin (extSetup nba).m} {r : ℕ}
    (hr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  intro hmem
  rw [RawState.allRanksFam, List.mem_flatten] at hmem
  obtain ⟨l, hl, hrl⟩ := hmem
  rw [List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  have hrpr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.map (·.r) :=
    heuristicMergedFamRankMemPruned nba s x dec σs j r hrl
  by_cases hji : j = i
  · subst j
    exact (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec) r).mp hr |>.2 hrpr
  · have hrreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice.map (·.r) :=
      prune_slice_ranks_subset _ (dec := dec) r hrpr
    exact heuristicPrunedRedNotMemOfRelocMem nba s x dec hji hrreloc hr

/-- **A red rank lowers every larger surviving rank (family).** -/
lemma heuristicFinalCompRankLePredOfRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {j : Fin (extSetup nba).m} {r : ℕ}
    (hr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec j).red)
    (i : Fin (extSetup nba).m)
    (p : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hlt : r < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get p).r) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val
      ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get p).r - 1 := by
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get p).r from rfl]
  exact rankShift_le_pred_of_missing
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hlt
    (heuristicPrunedRedNotMemAllRanks nba s x dec σs hr)

/-- **Density forces the next pool bound (family).** -/
lemma heuristicPoolSizeSuccGeOfDense [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n k : ℕ)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w n).allRanksFam (heuristicFamily nba) nba (w n) dec σs) :
    k ≤ (heuristicRun nba dec σs w (n + 1)).poolSize := by
  let ranks := (heuristicRun nba dec σs w n).allRanksFam
    (heuristicFamily nba) nba (w n) dec σs
  have hsub : (Finset.Iio k) ⊆ ranks.toFinset := by
    intro v hv
    rw [Finset.mem_Iio] at hv
    exact List.mem_toFinset.mpr (hdense v hv)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Iio, List.toFinset_card_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba (heuristicRun nba dec σs w n)
      (w n) dec σs)] at hc
  rw [heuristicRun_succ]
  simpa [ranks, RawState.finalStepFam] using hc

/-- **Step pre-slice rank at a right-child index `1 + 2j`, for a rule whose
    step is `MComponent.step`.** -/
lemma heuristicStepPreSliceRightRankOfEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i))
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [hstepEq0]; rfl]
          have := j.isLt; omega)).r
      = ((s.comps i).rank j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    dsimp only [stepC]
    exact hstepEq0
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [hstepEq]; rfl
  have hlenStep : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hlenC : 1 + 2 * (j : ℕ) < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 1 + 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt; omega
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j : ℕ)]'hlenStep
      = stepC.toPreSlice[1 + 2 * (j : ℕ)]'hlenC := by
    have hsome1 := List.getElem?_eq_getElem hlenStep
    have hsome2 := List.getElem?_eq_getElem hlenC
    have hpreS : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]?
        = stepC.toPreSlice[1 + 2 * (j : ℕ)]? := by rw [hstepEq]
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
          1 + 2 * (j : ℕ)]'hlenStep)
        = some (stepC.toPreSlice[1 + 2 * (j : ℕ)]'hlenC) := by
      rw [← hsome1, hpreS, hsome2]
    exact Option.some.inj this
  rw [hvalStep, toPreSlice_getElem]
  dsimp only [stepC]
  change ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
    ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).val = ((s.comps i).rank j : ℕ)
  have hsplit : (s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨1, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) j j.isLt ⟨1, by omega⟩
  have hvalR : ¬ ((s.comps i).stepSplit
      ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]; simp
  have hp1 : ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
    rw [hsplit]
  unfold MComponent.stepRank
  rw [ite_eq_right hvalR]
  change ((s.comps i).rank
    ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).1).val
    = ((s.comps i).rank j : ℕ)
  rw [hp1]




/-- **Every current component rank survives into the step pre-slice (family,
    all rules).** -/
lemma heuristicStepOldRankMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨_, hbrk⟩
  · have hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      rw [RawState.stepCompFam, hstd]
      rfl
    have hrank := heuristicStepPreSliceRightRankOfEq nba s x i hstepEq0 j
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hrank⟩
  · have hstep : s.stepCompFam (heuristicFamily nba) nba x i
        = (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
            (s.comps i) x (s.offset i) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      simp only [RawState.stepCompFam, hdet]
    let detC := (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    have hpre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
        = detC.toPreSlice := congrArg MComponent.toPreSlice hstep
    have hlen : j.val < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [hpre]
      simp only [detC, deterministicComponentRule, MComponent.toPreSlice_length]
      exact j.isLt
    have hlen0 : j.val < detC.toPreSlice.length := by
      rw [← hpre]; exact hlen
    have hentry : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[j]'hlen).r
        = ((s.comps i).rank j : ℕ) := by
      have hentry_eq : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[j]'hlen)
          = detC.toPreSlice[j]'hlen0 := List.getElem_of_eq hpre hlen
      rw [hentry_eq]
      exact congrArg PreEntry.r (detStep_entry nba (s.comps i) x (s.offset i) s.stepPool
        (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) j)
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hentry⟩
  · have hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      rw [RawState.stepCompFam, hbrk]
      rfl
    have hrank := heuristicStepPreSliceRightRankOfEq nba s x i hstepEq0 j
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hrank⟩


/-- Removing wrong states from a pre-slice keeps its rank list. -/
lemma mem_map_rank_removeWrong {Q : Type*} (ps : PreSlice Q) (W : Set Q) {r : ℕ}
    (h : r ∈ ps.map (·.r)) :
    r ∈ (ps.map (fun e => (⟨e.s \ W, e.r⟩ : PreEntry Q))).map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨(⟨e.s \ W, e.r⟩ : PreEntry Q),
    List.mem_map.mpr ⟨e, he, rfl⟩, her⟩

/-- **Every current component rank survives into the relocated pre-slice
    (family, all rules).** -/
lemma heuristicCompRankMemReloc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
  have hstep := heuristicStepOldRankMem nba s x i j
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨_, hbrk⟩
  · rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd, List.map_append]
    exact List.mem_append_left _
      (mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep)
  · rw [detRelocPreSliceOfRule (heuristicFamily nba) nba s x i hdet, List.map_append]
    exact List.mem_append_left _
      (mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep)
  · rw [RawState.relocCompFam, RawState.relocCompStoreFam, hbrk]
    simp only [acceptingBreakpointComponentRule]
    unfold acceptingBreakpointRelocateStore
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [dite_eq_left hQt, toPreSlice_standardRelocate, List.map_append]
      exact List.mem_append_left _
        (mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep)
    · rw [dite_eq_right hQt, toPreSlice_removeWrong]
      exact mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep

/-- **Density below the pool size from a red-free zone (family).** If the
    current rank pool is dense (`poolSize = totalArity`), `k ≤ poolSize`,
    `k ≤ mKFam`, and no rank below `k` is an event, then every `v < k` occurs
    in the raw merged rank pool. -/
lemma heuristicAllRanksDenseBelowOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {k : ℕ}
    (hpool : s.poolSize = s.totalArity) (hk : k ≤ s.poolSize)
    (hK : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hnotEv : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec) :
    ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  intro v hv
  have hvcur := currentRanks_dense s hpool v (lt_of_lt_of_le hv hk)
  rw [RawState.currentRanks, List.mem_flatten] at hvcur
  obtain ⟨l, hl, hvl⟩ := hvcur
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨e, he, her⟩ := List.mem_map.mp hvl
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  let jf : Fin (s.comps i).arity := ⟨j, by rwa [MComponent.toPreSlice_length] at hj⟩
  have hvj : ((s.comps i).rank jf).val = v := by
    rw [← her]
    rw [show ((s.comps i).rank jf).val = ((s.comps i).toPreSlice[j]'hj).r from by
      rw [toPreSlice_getElem]]
    rw [hje]
  have hreloc : v ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    rw [← hvj]
    exact heuristicCompRankMemReloc nba s x i jf
  obtain ⟨e_reloc, he_reloc, her_reloc⟩ := List.mem_map.mp hreloc
  have hnotRed : v ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
    intro hred
    refine hnotEv v hv ?_
    rw [RawState.eventsFam]
    exact Or.inr ((heuristicRedFam nba s x dec).mpr ⟨i, hred⟩)
  have hpr : v ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
    by_contra hnot
    have himg : v ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        none [] ⟨[], [], []⟩).imgAlphaHat := by
      rw [← her_reloc]
      exact imgAlphaHat_mem_of_mem _ e_reloc he_reloc
    exact hnotRed ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice v).mpr
      ⟨himg, hnot⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hpr
  obtain ⟨sl, hsl, hse⟩ := List.mem_iff_getElem.mp he
  have hslr : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl).r = v := by
    rw [hse]; exact her
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have hvK : v < s.mKFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hv hK
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨σg.grp ⟨sl, hsl⟩, Nat.lt_succ_of_le (σg.grp_le_grpMax ⟨sl, hsl⟩)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := ⟨sl, hsl⟩) σg hslr hvK
  have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg := by
    unfold RawState.mergedFam
    rw [dite_eq_left hpos]
  rw [RawState.allRanksFam]
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  rw [hms]
  refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
  rw [mergeSlice_eq]
  exact List.mem_ofFn.mpr ⟨⟨σg.grp ⟨sl, hsl⟩,
    Nat.lt_succ_of_le (σg.grp_le_grpMax ⟨sl, hsl⟩)⟩, rfl⟩

/-- **Family one-step profile monotonicity from the minimal-event bound.** The
    density input of the `rank ≥ k` seam is derived on demand: that seam is only
    entered when `k ≤ rank p < poolSize`, where old ranks are dense. -/
lemma heuristicStepProfileMonoOfMinEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ}
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  by_cases hp : ((s.comps i).rank p : ℕ) < k
  · exact heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
      hkmin kdom p hp hu
  · have hklt : k < s.poolSize :=
      lt_of_le_of_lt (Nat.le_of_not_lt hp) ((s.comps i).rank p).isLt
    have hpoolEq : s.poolSize = s.totalArity := by
      dsimp only [s]
      exact runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (N + m)
    have hnotEv : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
      intro v hv hmem
      have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem
      dsimp only [s, x] at hle hkmin
      omega
    have hdense : ∀ v : ℕ, v < k →
        v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs :=
      heuristicAllRanksDenseBelowOfPool nba s x dec σs hpoolEq (le_of_lt hklt) hkmin hnotEv
    exact heuristicStepProfileMonoSuccGe nba dec σs w i N m htrack hrun hprt hstd
      hkmin kdom hdense p (Nat.le_of_not_lt hp) hu

set_option maxHeartbeats 2000000 in
-- The dependent stabilization term elaborates large terms.
/-- **Family Step 2 from the minimal-event bound:** no raw-density hypothesis is
    needed; the per-step seam derives it on demand. -/
lemma heuristicProfileStabilizesOfMinEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k M : ℕ)
    (hk : ∀ m, M ≤ m → k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m, M ≤ m → k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  apply heuristicProfileStabilizes nba dec σs w i N htrack k M
  intro m hm
  have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
      nba dec σs w (N + m)
  exact heuristicHmonoStep nba dec σs w i N htrack hrun k m
    (fun p hp => heuristicStepProfileMonoOfMinEvent nba dec σs w i N m htrack hrun hprt
      hstd hsp (hk m hm) (kdom m hm) p hp)

/-- **Left-child rank floor from the pool bound (family).** -/
lemma heuristicMlpsiF_rank_ge_of_pool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hpool : k ≤ s.poolSize) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen2p)
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      have hkdom : k ≤ (prune ps).domRank := by
        simpa [hps, RawState.pruneCompFam] using kdom
      omega
  -- merge spec + get bridge
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i)).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hu_val : (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = σm.grp ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hne).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hne)
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (heuristicMlpsiF nba s x dec σs i hstd p hne).val →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.mKFam (heuristicFamily nba) nba x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
            haL_lt⟩ : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
        Fin.ext hsingle.symm
      rw [show ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
          = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val,
        hgtop (heuristicMlpsiF nba s x dec σs i hstd p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, hgtop _⟩ k hmem
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl,
    hget_me (heuristicMlpsiF nba s x dec σs i hstd p hne)]
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1



/-- **Normalized left-visit bound (family).** If `K ≤ mKFam`, `K` is below the
    tuple's dominating rank, `K ≤ poolSize`, and `allRanks` is dense below `K`,
    then a left (accepting) visit forces the `K`-cut's last rank to be `≥ K`. -/
lemma heuristicLeftVisitKcutLastGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {K : ℕ}
    (hkmin : K ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : K ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ v : ℕ, v < K →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hpool : K ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    {p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity}
    (hl : u (N + m + 1) ∈ MComponent.leftChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉ (heuristicRun nba dec σs w (N + m)).WiFam
      (heuristicFamily nba) nba (w (N + m)) i) :
    K ≤ kcutLast K (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨u (N + m + 1), hl, huW⟩
  obtain ⟨h, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hqset : u (N + m + 1) ∈
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
        (heuristicMlpsiF nba s x dec σs i hstd p hne)) :=
    heuristicMlpsiF_subset nba s x dec σs i hstd p hne ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (u (N + m + 1)) h
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hne) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
      (u (N + m + 1)) h (heuristicMlpsiF nba s x dec σs i hstd p hne) hqset
  have hge : K ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val := by
    exact heuristicMlpsiF_rank_ge_of_pool nba s x dec σs i hstd hkmin kdom hdense
      p hne hpool
  rw [heq, hprof]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val, ?_, hge⟩
  have hl2 := RankTuple.rankProfile_last
    ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
    (heuristicMlpsiF nba s x dec σs i hstd p hne)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Accepting visits are left-child visits (family).** -/
lemma heuristicRunVisitsLeftChildInf [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ n in Filter.atTop, N ≤ n ∧
      ∃ j : Fin ((heuristicRun nba dec σs w n).comps i).arity,
        u (n + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w n).comps i) j (w n) := by
  have hfreq : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept ∧ N ≤ n :=
    hinf.and_eventually (Filter.eventually_ge_atTop N)
  refine hfreq.mono ?_
  rintro n ⟨hnacc, hnN⟩
  have hq : u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt := htrack n hnN
  have himg : u (n + 1) ∈ nba.setImage
      (((heuristicRun nba dec σs w n).comps i).Qt) (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, hq, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((heuristicRun nba dec σs w n).comps i) (w n)] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨hnN, j, ⟨hj, hnacc⟩⟩

/-- **Relative accepting visits are left-child visits (family).** -/
lemma heuristicProfileVisitsLeftChildInf [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ m in Filter.atTop, M ≤ m ∧
      ∃ j : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
        u (N + m + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) j (w (N + m)) := by
  have hfreq : ∃ᶠ m in Filter.atTop, M ≤ m ∧ u (N + m + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro K
    obtain ⟨n, hnK, hacc⟩ := (Filter.frequently_atTop.mp hinf) (max K M + N)
    have hNn : N ≤ n := by omega
    refine ⟨n - N, by omega, by omega, ?_⟩
    have hNm : N + (n - N) = n := Nat.add_sub_cancel' hNn
    simpa [hNm] using hacc
  refine hfreq.mono ?_
  rintro m ⟨hmM, hmacc⟩
  have hq : u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).Qt :=
    htrack (N + m) (by omega)
  have himg : u (N + m + 1) ∈ nba.setImage
      (((heuristicRun nba dec σs w (N + m)).comps i).Qt) (w (N + m)) := by
    rw [LTS.mem_setImage]
    exact ⟨u (N + m), hq, hrun (N + m)⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((heuristicRun nba dec σs w (N + m)).comps i) (w (N + m))] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨hmM, j, ⟨hj, hmacc⟩⟩

/-- **Family Step 3/4:** after the profile's `k`-cut stabilizes, the last rank
    of the cut is `≥ k` at all late times, given the event/domain/density/pool
    data and infinitely many accepting (left) visits. -/
lemma heuristicStep34 [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k i₀ : ℕ)
    (hstable : ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hk : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m ≥ i₀, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hpool : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ m ≥ i₀, k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) := by
  intro m hm
  by_contra hcontra
  have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
    omega
  have hconst : ∀ j ≥ m,
      heuristicProfileFrom nba dec σs w i N htrack j
        = heuristicProfileFrom nba dec σs w i N htrack m := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'i₀ : i₀ ≤ j' := Nat.le_trans hm hj'
      have hstab := hstable j' hj'i₀
      have hlt_j' : kcutLast k
          (heuristicProfileFrom nba dec σs w i N htrack j') < k := by
        rw [ih]; exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt hstab hlt_j'
      rw [← hthis, ih]
  have hvis := heuristicProfileVisitsLeftChildInf nba dec σs w i N m htrack hrun hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨m', hm'_ge, _, p, hp_lc⟩ := hvis m
  have hm'i₀ : i₀ ≤ m' := Nat.le_trans hm hm'_ge
  have huW : u (N + m' + 1) ∉ (heuristicRun nba dec σs w (N + m')).WiFam
      (heuristicFamily nba) nba (w (N + m')) i := by
    intro hW
    exact hW.2 (hprt (N + m' + 1) (by omega))
  have hge_j1 : k ≤ kcutLast k
      (heuristicProfileFrom nba dec σs w i N htrack (m' + 1)) :=
    heuristicLeftVisitKcutLastGe nba dec σs w i N m' htrack hstd
      (hk m' hm'i₀) (kdom m' hm'i₀) (hdense m' hm'i₀) (hpool m' hm'i₀)
      (p := p) hp_lc huW
  rw [hconst (m' + 1) (by omega)] at hge_j1
  omega

/-- **Adjacent singleton groups below the merge threshold:** if `ps[a]` has
    rank `< K`, then the next position starts a new group, whose label is
    `grp a + 1`. -/
lemma mergeSpec_grp_succ {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {a : Fin ps.length} (ha1 : (a : ℕ) + 1 < ps.length)
    (hLa : (ps[a]'a.isLt).r < K) :
    σ.grp ⟨(a : ℕ) + 1, ha1⟩ = σ.grp a + 1 := by
  let a' : Fin ps.length := ⟨(a : ℕ) + 1, ha1⟩
  have hle : (a : ℕ) ≤ (a' : ℕ) := by simp [a']
  have hmono := σ.mono a a' hle
  have hskip : σ.grp a' ≤ σ.grp a + 1 := by
    simpa only [a'] using σ.noSkip a ha1
  have hne : a' ≠ a := by
    intro h
    have := congrArg Fin.val h
    simp only [a'] at this
    omega
  have hgrp_ne : σ.grp a' ≠ σ.grp a := by
    intro h
    have hv := σ.lt_k_single a hLa a' h
    simp only [a'] at hv
    omega
  have hlt : σ.grp a < σ.grp a' := lt_of_le_of_ne hmono (Ne.symm hgrp_ne)
  change σ.grp a' = σ.grp a + 1
  omega

/-- **Exact rank of the left survivor below `k`:** if the left survivor's
    pruned rank is `< k ≤ domRank`, it is the fresh left rank
    `poolSize + offset + p` (not a lowered green floor). -/
lemma heuristicMlpsiFSurvivorRankOfLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r < k) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      = s.poolSize + s.offset i + (p : ℕ) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) →
      e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  by_contra hcons
  have hdomc := consolidated_green_floor ps
    ⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
    he_mem_L hne huniq_L
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt)
    (List.getElem_mem haL_lt) hset_L hcons
  have hlt' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r < k := by
    simpa [haL] using hlt
  have hdomc' : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r := by
    simpa [RawState.pruneCompFam] using hdomc
  omega

/-- **Exact rank of the right survivor below `k`.** -/
lemma heuristicMhpsiFSurvivorRankEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      = ((s.comps i).rank p : ℕ) := by
  classical
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    heuristicMhpsiFRcSurvivorRank nba s x dec i hstd k kdom p hp hne
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  set aR := (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose with haRdef
  have haR : aR < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haR_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = (MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i) :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  obtain ⟨b, hb_len, hb_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hleft : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = e'.s := haR_s.trans he's.symm
  have hright : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb_len).s
      = e'.s := congrArg PreEntry.s hb_eq
  have hinj := prune_slice_set_injective ps hdisj aR b haR hb_len
    (by simpa [hps, RawState.pruneCompFam] using hleft.trans hright.symm)
  subst hinj
  rw [hb_eq]
  exact he'r

/-- **Parent of the left-child ψ group.** When the right sibling survives and
    the left survivor's rank is a fresh rank below the event threshold, the
    left group's parent in the final component is the right ψ position. -/
lemma heuristicMlpsiFParent [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hkm : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hneR : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hLfresh : s.poolSize + s.offset i + (p : ℕ) < k) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMlpsiF nba s x dec σs i hstd p hneL)
      = some (heuristicMhpsiF nba s x dec σs i hstd p hneR) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have hlen2p1 : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen2p)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hlen2p1)
  have hneL' : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hneL
  have hneR' : (ps[2 * (p : ℕ) + 1]'hlen2p1).s.Nonempty := by rw [hsetR]; exact hneR
  -- survivor slots and their filter counts
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose with haLdef
  have haL : aL < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose
  have haL_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).s
      = (ps[2 * (p : ℕ)]'hlen2p).s :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose_spec.1.trans
      hsetL.symm
  have hcntL : aL = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj (2 * (p : ℕ)) hlen2p hneL' aL haL haL_s
  set aR := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneR).choose with haRdef
  have haR : aR < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hneR).choose_spec.choose
  have haR_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = (ps[2 * (p : ℕ) + 1]'hlen2p1).s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hneR).choose_spec.choose_spec.1.trans
      hsetR.symm
  have hcntR : aR = ((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj (2 * (p : ℕ) + 1) hlen2p1 hneR' aR haR haR_s
  have hAR : aR = aL + 1 := by
    rw [hcntR, hcntL]
    have htake : ps.take (2 * (p : ℕ) + 1)
        = ps.take (2 * (p : ℕ)) ++ [ps[2 * (p : ℕ)]'hlen2p] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlen2p, Option.toList_some]
    rw [htake, List.filter_append, List.length_append,
      show ([ps[2 * (p : ℕ)]'hlen2p].filter (·.s.Nonempty)).length = 1 from by
        simp [hneL']]
  -- exact survivor ranks
  have hLle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      ≤ s.poolSize + s.offset i + (p : ℕ) :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose_spec.2
  have hLlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
    lt_of_le_of_lt hLle hLfresh
  have hrankL : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      = s.poolSize + s.offset i + (p : ℕ) :=
    heuristicMlpsiFSurvivorRankOfLt nba s x dec i hstd kdom p hneL (by simpa [haLdef] using hLlt)
  have hrankR : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      = ((s.comps i).rank p : ℕ) :=
    heuristicMhpsiFSurvivorRankEq nba s x dec i hstd kdom p hp hneR
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r := by
    rw [hrankR, hrankL]
    have := ((s.comps i).rank p).isLt
    omega
  have hLK : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      < s.mKFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hLlt hkm
  have hRK : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      < s.mKFam (heuristicFamily nba) nba x dec := by
    rw [hrankR]; exact lt_of_lt_of_le hp hkm
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hgetL : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
            hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
      (hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL))
  have hgetR : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneR).val,
            hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)
      (hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR))
  have hvalL : (heuristicMlpsiF nba s x dec σs i hstd p hneL).val
      = σm.grp ⟨aL, haL⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hneL).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneL)
  have hvalR : (heuristicMhpsiF nba s x dec σs i hstd p hneR).val
      = σm.grp ⟨aR, haR⟩ :=
    (heuristicMhpsiF_val nba s x dec σs i hstd p hneR).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd p hneR)
  have hgrp : σm.grp ⟨aR, haR⟩ = σm.grp ⟨aL, haL⟩ + 1 := by
    have ha1 : (aL : ℕ) + 1 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
      rw [← hAR]; exact haR
    have h := mergeSpec_grp_succ σm (a := ⟨aL, haL⟩) ha1 hLK
    have hidx : (⟨(aL : ℕ) + 1, ha1⟩
        : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) = ⟨aR, haR⟩ :=
      Fin.ext hAR.symm
    rwa [hidx] at h
  -- rank values at the two groups
  have hmeL : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r
      = s.poolSize + s.offset i + (p : ℕ) :=
    (mergedEntry_rank_of_lt_k (sl := ⟨aL, haL⟩) σm hrankL (by rw [← hrankL]; exact hLK))
  have hmeR : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩).r
      = ((s.comps i).rank p : ℕ) :=
    (mergedEntry_rank_of_lt_k (sl := ⟨aR, haR⟩) σm hrankR (by rw [← hrankR]; exact hRK))
  have hrankValL : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (s.poolSize + s.offset i + (p : ℕ)) := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r from rfl]
    rw [hgetL]
    rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl)]
    rw [hmeL]
  have hrankValR : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.comps i).rank p : ℕ) := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMhpsiF nba s x dec σs i hstd p hneR)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMhpsiF nba s x dec σs i hstd p hneR)).r from rfl]
    rw [hgetR]
    rw [show (⟨(heuristicMhpsiF nba s x dec σs i hstd p hneR).val,
          hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩ from
      Fin.ext (hvalR.trans rfl)]
    rw [hmeR]
  -- membership of the two raw ranks in the global pool
  have hmemL : (s.poolSize + s.offset i + (p : ℕ))
      ∈ (s.allRanksFam (heuristicFamily nba) nba x dec σs) := by
    have h := RawState.memAllRanksGetFam (s := s) (p := heuristicFamily nba) nba x dec σs i
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
    rwa [hgetL, show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl), hmeL] at h
  have hmemR : ((s.comps i).rank p : ℕ)
      ∈ (s.allRanksFam (heuristicFamily nba) nba x dec σs) := by
    have h := RawState.memAllRanksGetFam (s := s) (p := heuristicFamily nba) nba x dec σs i
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)
    rwa [hgetR, show (⟨(heuristicMhpsiF nba s x dec σs i hstd p hneR).val,
          hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩ from
      Fin.ext (hvalR.trans rfl), hmeR] at h
  have hltShift : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        ((s.comps i).rank p : ℕ)
      < rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (s.poolSize + s.offset i + (p : ℕ)) := by
    apply (rankShift_lt_iff_of_mem hmemR hmemL).mpr
    have := ((s.comps i).rank p).isLt
    omega
  -- assemble the parent
  change (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.parent
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
    = some (heuristicMhpsiF nba s x dec σs i hstd p hneR)
  apply RankTuple.parent_eq_some
  · rw [hvalL, hvalR, hgrp]; omega
  · rw [Fin.lt_def, hrankValL, hrankValR]
    exact hltShift
  · intro k' h1 h2
    rw [hvalL] at h1
    rw [hvalR, hgrp] at h2
    exfalso
    omega

/-- **Path-length correspondence along a parent-preserving map.** If `f` maps
    the parent chain of every source position of rank `< k` into the parent
    chain of the target tuple, the rank profiles have the same length. -/
lemma rankProfile_length_of_parentMap {poolO poolN : ℕ} {Q : Type*}
    (c : RankTuple Q poolO) (c' : RankTuple Q poolN)
    (f : Fin c.arity → Fin c'.arity) {k : ℕ}
    (hroot : ∀ j : Fin c.arity, (c.rank j : ℕ) < k → c.parent j = none →
      c'.parent (f j) = none)
    (hpar : ∀ (j p : Fin c.arity), (c.rank j : ℕ) < k → c.parent j = some p →
      c'.parent (f j) = some (f p)) :
    ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      (c'.rankProfile (f j)).length = (c.rankProfile j).length := by
  intro j
  induction hn : (c.arity - (j : ℕ)) using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    intro hjk
    by_cases hrootj : c.parent j = none
    · rw [RankTuple.rankProfile_root c hrootj,
        RankTuple.rankProfile_root c' (hroot j hjk hrootj)]
      simp
    · obtain ⟨p, hp0⟩ := Option.ne_none_iff_exists.mp hrootj
      have hp : c.parent j = some p := hp0.symm
      have hjp : (j : ℕ) < (p : ℕ) := RankTuple.parent_right_of c hp
      have hpk : (c.rank p : ℕ) < k := by
        have := RankTuple.parent_rank_lt c hp
        omega
      rw [RankTuple.rankProfile_cons_parent c hp,
        RankTuple.rankProfile_cons_parent c' (hpar j p hjk hp), List.length_append,
        List.length_singleton, List.length_append, List.length_singleton]
      have hlt : c.arity - (p : ℕ) < n := by omega
      rw [ih (c.arity - (p : ℕ)) hlt p rfl hpk]

/-- **ψ-path length:** for a source position of rank `< k`, the `ψ` position's
    rank profile has the same length as the source rank profile. -/
lemma heuristicMhpsiFOr_rankProfile_length [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hj : ((s.comps i).rank j : ℕ) < k) :
    (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiFOr nba s x dec σs i hstd dlt j)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple j).length := by
  apply rankProfile_length_of_parentMap
    (c := (s.comps i).toRankTuple)
    (c' := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
    (f := fun j => heuristicMhpsiFOr nba s x dec σs i hstd dlt j)
  · intro j' hj' hrootj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hrootj]
    rfl
  · intro j' p hj' hparj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hparj]
    rfl
  · exact hj

/-- **Element bound along a parent-preserving map.** All ranks in the `f`-path
    of a source position of rank `< k` are `< k`, provided `f` is parent-
    preserving and rank-non-increasing on the source path. -/
lemma rankProfile_elems_lt_of_parentMap {poolO poolN : ℕ} {Q : Type*}
    (c : RankTuple Q poolO) (c' : RankTuple Q poolN)
    (f : Fin c.arity → Fin c'.arity) {k : ℕ}
    (hroot : ∀ j : Fin c.arity, (c.rank j : ℕ) < k → c.parent j = none →
      c'.parent (f j) = none)
    (hpar : ∀ (j p : Fin c.arity), (c.rank j : ℕ) < k → c.parent j = some p →
      c'.parent (f j) = some (f p))
    (hrank : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      (c'.rank (f j) : ℕ) ≤ (c.rank j : ℕ)) :
    ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ x ∈ c'.rankProfile (f j), x < k := by
  intro j
  induction hn : (c.arity - (j : ℕ)) using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    intro hjk x hx
    by_cases hrootj : c.parent j = none
    · rw [RankTuple.rankProfile_root c' (hroot j hjk hrootj), List.mem_singleton] at hx
      rw [hx]
      exact lt_of_le_of_lt (hrank j hjk) hjk
    · obtain ⟨p, hp0⟩ := Option.ne_none_iff_exists.mp hrootj
      have hp : c.parent j = some p := hp0.symm
      have hjp : (j : ℕ) < (p : ℕ) := RankTuple.parent_right_of c hp
      have hpk : (c.rank p : ℕ) < k := by
        have := RankTuple.parent_rank_lt c hp
        omega
      rw [RankTuple.rankProfile_cons_parent c' (hpar j p hjk hp)] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (c.arity - (p : ℕ)) (by omega) p rfl hpk x hx
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact lt_of_le_of_lt (hrank j hjk) hjk

/-- **ψ-path element bound:** for `rank j < k`, every rank in the `ψ` path is
    `< k`. -/
lemma heuristicMhpsiFOr_rankProfile_elems_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hj : ((s.comps i).rank j : ℕ) < k) :
    ∀ y ∈ RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
      (heuristicMhpsiFOr nba s x dec σs i hstd dlt j), y < k := by
  apply rankProfile_elems_lt_of_parentMap
    (c := (s.comps i).toRankTuple)
    (c' := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
    (f := fun j => heuristicMhpsiFOr nba s x dec σs i hstd dlt j)
  · intro j' hj' hrootj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hrootj]
    rfl
  · intro j' p hj' hparj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hparj]
    rfl
  · intro j' hj'
    have hne := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j' hj'
    rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt j' hne]
    exact heuristicMhpsiF_rank_le' nba s x dec σs i hstd j' hne
  · exact hj

/-- **Cut-length contradiction:** a stable `k`-cut cannot be strictly shorter
    than a profile that is `profileLEk`-related to it on both sides and whose
    full profile has length one more than the related profile. -/
lemma kcut_length_contra {k : ℕ} {next mid base : List ℕ}
    (hstab : profileEqk k next base)
    (hnext_mid : profileLEk k next mid)
    (hmid_base : profileLEk k mid base)
    (hcutlt : kcutLast k base < k)
    (hlen : next.length = mid.length + 1)
    (hnext_full : kcut k next = next)
    (hmid_full : kcut k mid = mid) :
    False := by
  have hbase_full : kcut k base = base := kcut_eq_self_of_kcutLast_lt hcutlt
  have heq : kcut k next = kcut k mid := by
    rw [profileEqk] at hstab
    rcases hnext_mid with hlt | heq
    · rw [hstab] at hlt
      rcases hmid_base with hlt2 | heq2
      · exact absurd hlt2 (profileLT_asymm hlt)
      · rw [← heq2] at hlt
        exact absurd hlt (profileLT_irrefl _)
    · exact heq
  rw [hnext_full, hmid_full] at heq
  have hlen' := congrArg List.length heq
  rw [hlen] at hlen'
  omega

/-- **Nonempty-right left visit contradicts a stable short cut.** When the left
    survivor is a fresh rank `< k` and the right sibling survives, the accepting
    successor's profile is one rank longer than the claimer's; stability and the
    surrounding `profileLEk` chain force equality, contradiction. -/
lemma heuristicLeftVisitLengthContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ}
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hstab : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hrankp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k)
    (hneR : (MComponent.rightChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
      \ (heuristicRun nba dec σs w (N + m)).WiFam
          (heuristicFamily nba) nba (w (N + m)) i).Nonempty)
    (hLfresh : (heuristicRun nba dec σs w (N + m)).poolSize
      + (heuristicRun nba dec σs w (N + m)).offset i + (p : ℕ) < k)
    (hle_next_p : Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p))
    (hle_p_m : Soundness.profileLEk k
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (dlt : Fin ((heuristicRun nba dec σs w (N + m)).finalCompCFam
      (heuristicFamily nba) nba (w (N + m)) dec σs i).arity)
    (hl : u (N + m + 1) ∈ MComponent.leftChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉ (heuristicRun nba dec σs w (N + m)).WiFam
      (heuristicFamily nba) nba (w (N + m)) i) :
    False := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨u (N + m + 1), hl, huW⟩
  -- successor profile = mlpsiF profile
  obtain ⟨hq, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hqset : u (N + m + 1) ∈
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
        (heuristicMlpsiF nba s x dec σs i hstd p hneL)) :=
    heuristicMlpsiF_subset nba s x dec σs i hstd p hneL ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (u (N + m + 1)) hq
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneL) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
      (u (N + m + 1)) hq (heuristicMlpsiF nba s x dec σs i hstd p hneL) hqset
  have hnext_eq : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneL) := by
    rw [heq, hprof]
  -- parent and length
  have hparent := heuristicMlpsiFParent nba s x dec σs i hstd kdom hk p hrankp hneL hneR
    (by simpa only [s] using hLfresh)
  have hcons := RankTuple.rankProfile_cons_parent
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple hparent
  have hmh_eq : heuristicMhpsiF nba s x dec σs i hstd p hneR
      = heuristicMhpsiFOr nba s x dec σs i hstd dlt p :=
    (heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt p hneR).symm
  have hlenψ : (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneR)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple p).length := by
    have h := heuristicMhpsiFOr_rankProfile_length nba s x dec σs i hstd hsp hk kdom dlt
      (j := p) (by simpa only [s] using hrankp)
    rwa [← hmh_eq] at h
  -- use the generic contradiction
  apply kcut_length_contra (mid := RankTuple.rankProfile (s.comps i).toRankTuple p) hstab
  · exact hle_next_p
  · exact hle_p_m
  · exact hcutlt
  · rw [hnext_eq]
    change (RankTuple.rankProfile
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        (heuristicMlpsiF nba s x dec σs i hstd p hneL)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple p).length + 1
    rw [hcons, List.length_append, List.length_singleton, hlenψ]
  · rw [kcut_of_all_lt]
    intro y hy
    rw [hnext_eq] at hy
    change y ∈ RankTuple.rankProfile
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      (heuristicMlpsiF nba s x dec σs i hstd p hneL) at hy
    rw [hcons] at hy
    rcases List.mem_append.mp hy with hy | hy
    · have hy' : y ∈ RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt p) := by
        rwa [hmh_eq] at hy
      exact heuristicMhpsiFOr_rankProfile_elems_lt nba s x dec σs i hstd hsp hk kdom dlt
        (j := p) (by simpa only [s] using hrankp) y hy' 
    · rw [List.mem_singleton] at hy
      rw [hy]
      exact lt_of_le_of_lt (heuristicMlpsiF_rank_le' nba s x dec σs i hstd p hneL)
        (by simpa only [s] using hLfresh)
  · rw [kcut_of_all_lt]
    intro y hy
    exact lt_of_le_of_lt (RankTuple.rankProfile_elems_le (s.comps i).toRankTuple p y hy)
      (by simpa only [s] using hrankp)

/-- **Cut-floor contradiction:** if the claimer's cut-last is `≥ k` and the
    `profileLEk` chain collapses to a stable cut, the tracked cut-last is
    also `≥ k`, contradicting it being `< k`. -/
lemma kcut_floor_contra {k : ℕ} {next mid base : List ℕ}
    (hstab : profileEqk k next base)
    (hnext_mid : profileLEk k next mid)
    (hmid_base : profileLEk k mid base)
    (hcutlt : kcutLast k base < k)
    (hmid_ge : k ≤ kcutLast k mid) : False := by
  have heq : kcut k next = kcut k mid := by
    rw [profileEqk] at hstab
    rcases hnext_mid with hlt | heq
    · rw [hstab] at hlt
      rcases hmid_base with hlt2 | heq2
      · exact absurd hlt2 (profileLT_asymm hlt)
      · rw [← heq2] at hlt
        exact absurd hlt (profileLT_irrefl _)
    · exact heq
  have heqm : profileEqk k mid base := by
    rw [profileEqk]
    rw [← heq]
    exact hstab
  have hlast := kcutLast_eq_of_profileEqk heqm
  omega

/-- **Claimer cut floor:** if `rank p ≥ k`, the claimer's `k`-cut-last is
    `≥ k`. -/
lemma heuristicClaimerCutLastGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba))
    (i : Fin (extSetup nba).m) {k : ℕ}
    (p : Fin (s.comps i).arity) (hrankp : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ kcutLast k (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hl2 := RankTuple.rankProfile_last (s.comps i).toRankTuple p
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  exact kcutLast_ge_of_exists_ge ⟨((s.comps i).rank p : ℕ),
    by rw [hys]; exact List.mem_append_right _ (List.mem_singleton_self _), hrankp⟩

/-- **`rank p ≥ k` left-visit contradiction (family).** -/
lemma heuristicLeftVisitGeContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba))
    (i : Fin (extSetup nba).m) {k : ℕ}
    (p : Fin (s.comps i).arity) (hrankp : k ≤ ((s.comps i).rank p : ℕ))
    {next base : List ℕ}
    (hstab : Soundness.profileEqk k next base)
    (hnext_p : Soundness.profileLEk k next
      (RankTuple.rankProfile (s.comps i).toRankTuple p))
    (hp_base : Soundness.profileLEk k
      (RankTuple.rankProfile (s.comps i).toRankTuple p) base)
    (hcutlt : kcutLast k base < k) : False :=
  kcut_floor_contra hstab hnext_p hp_base hcutlt
    (heuristicClaimerCutLastGe nba s i p hrankp)

/-- **The empty-right branch is impossible** under `rank p < k ≤ domRank`: the
    left survivor's rank would be `≤ rank p < k`, hence (by the fresh-floor
    dichotomy) the fresh rank, contradicting `≤ rank p`. -/
lemma heuristicEmptyRightContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    False := by
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose with haLdef
  have haL : aL < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose
  have hle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      ≤ ((s.comps i).rank p : ℕ) := by
    simpa [haLdef] using
      heuristicMlpsiFSurvivorPrunedRankLeEmpty nba s x dec i hstd p hneL hrc_empty
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
    lt_of_le_of_lt hle hp
  have hfresh := heuristicMlpsiFSurvivorRankOfLt nba s x dec i hstd kdom p hneL hlt
  have hfresh' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      = s.poolSize + s.offset i + (p : ℕ) := by
    simpa [haLdef] using hfresh
  have hplt : ((s.comps i).rank p : ℕ)
      < s.poolSize + s.offset i + (p : ℕ) := by
    have := ((s.comps i).rank p).isLt
    omega
  omega

/-- **Stable-cut floor contradiction (generic).** -/
lemma kcutLast_ge_stable_contra {k : ℕ} {next base : List ℕ}
    (hstab : profileEqk k next base) (hcutlt : kcutLast k base < k)
    (hge : k ≤ kcutLast k next) : False := by
  have := kcutLast_eq_of_profileEqk hstab
  omega

/-- **Left-visit successor final rank `≥ k` contradicts stability.** -/
lemma heuristicLeftVisitFinalRankGeContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    {m : ℕ}
    (hnext_eq : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneL))
    (hstab : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k)
    (hfinal : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val) : False := by
  apply kcutLast_ge_stable_contra hstab hcutlt
  rw [hnext_eq]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val, ?_, hfinal⟩
  have hl2 := RankTuple.rankProfile_last
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    (heuristicMlpsiF nba s x dec σs i hstd p hneL)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **If the left fresh rank is `≥ k`, the `mlpsiF` final rank is `≥ k`**
    (given `k ≤ poolSize` and density there). -/
lemma heuristicMlpsiFFinalRankGeOfFreshGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (hpoolEq : s.poolSize = s.totalArity)
    (hpool : k ≤ s.poolSize)
    (hkm : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hfresh_ge : k ≤ s.poolSize + s.offset i + (p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val := by
  classical
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose with haLdef
  have haL : aL < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose
  have hle_fresh : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      ≤ s.poolSize + s.offset i + (p : ℕ) :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose_spec.2
  have hrL_ge : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r := by
    by_contra hlt
    have hlt' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
      Nat.lt_of_not_le hlt
    have hlt'' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose]'
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose).r < k := by
      simpa [haLdef] using hlt'
    have heq := heuristicMlpsiFSurvivorRankOfLt nba s x dec i hstd kdom p hneL hlt''
    have heq' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
        = s.poolSize + s.offset i + (p : ℕ) := by
      simpa [haLdef] using heq
    omega
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = σm.grp ⟨aL, haL⟩ →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.mKFam (heuristicFamily nba) nba x dec
    · have hsingle := σm.lt_k_single i' hlt ⟨aL, haL⟩ hi'.symm
      have hidx : i' = ⟨aL, haL⟩ := Fin.ext hsingle.symm
      rw [hidx]; exact hrL_ge
    · exact le_trans hkm (Nat.le_of_not_lt hlt)
  have hmerged : k ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨σm.grp ⟨aL, haL⟩,
      Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ k hmem
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
            hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
      (hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL))
  have hvalL : (heuristicMlpsiF nba s x dec σs i hstd p hneL).val = σm.grp ⟨aL, haL⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hneL).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneL)
  have hfinal_eq : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r from rfl]
    rw [hget_me]
    rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl)]
  rw [hfinal_eq]
  have hnoev : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem
    omega
  have hdense := heuristicAllRanksDenseBelowOfPool nba s x dec σs hpoolEq hpool hkm hnoev
  have hshift : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) k = k :=
    rankShift_eq_of_dense
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hdense
  have hmono := rankShift_mono (ranks := s.allRanksFam (heuristicFamily nba) nba x dec σs)
    hmerged
  omega

/-- **Claimer profile domination:** a reduced-successor claimer's rank profile is
    `profileLEk k`-dominated by the tracked state's profile. -/
lemma heuristicClaimerProfileLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    {k : ℕ}
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)
      (heuristicProfileFrom nba dec σs w i N htrack m) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  have h_rc_i : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_tr := hrun (N + m)
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
  have h_pos_i : u (N + m) ∈ c.sets pos_n := by
    rw [MComponent.mem_Qt] at h_rc_i
    obtain ⟨j, hj⟩ := h_rc_i
    have h1 := RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hj
    have h2 : j = pos_n := Option.some.inj (h1.symm.trans hidx_n)
    rwa [h2] at hj
  have h_img_pos : u (N + m + 1) ∈ nba.setImage (c.sets pos_n) (w (N + m)) := by
    rw [LTS.mem_setImage]
    exact ⟨u (N + m), h_pos_i, h_tr⟩
  have hp_le : (p : ℕ) ≤ (pos_n : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_n : ℕ) < p := by omega
    have h_subset : c.sets pos_n ⊆ c.leftUnion p := by
      intro q hq
      simp only [MComponent.leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_n, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c.sets pos_n) (w (N + m))
        ⊆ nba.setImage (c.leftUnion p) (w (N + m)) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    rw [MComponent.reducedSucc] at hu
    exact absurd (h_img_subset h_img_pos) hu.2
  have hq_p_mem : (c.sets p).Nonempty := by
    rw [MComponent.reducedSucc] at hu
    obtain ⟨h1, _⟩ := hu
    rw [LTS.mem_setImage] at h1
    obtain ⟨s, hs, _⟩ := h1
    exact ⟨s, hs⟩
  obtain ⟨q_p, hq_p_mem⟩ := hq_p_mem
  have hq_p_qt : q_p ∈ c.Qt := by
    rw [MComponent.mem_Qt]; exact ⟨p, hq_p_mem⟩
  have h_rc_i' : u (N + m) ∈ c.toRankTuple.Qt := h_rc_i
  have hq_p_qt' : q_p ∈ c.toRankTuple.Qt := hq_p_qt
  have h_at_q_p : RankTuple.rankProfileOf c.toRankTuple q_p hq_p_qt'
      = RankTuple.rankProfile c.toRankTuple p :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) q_p hq_p_qt' p hq_p_mem
  have h_at_rho : RankTuple.rankProfileOf c.toRankTuple (u (N + m)) h_rc_i'
      = RankTuple.rankProfile c.toRankTuple pos_n :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u (N + m)) h_rc_i' pos_n h_pos_i
  have h_pos_mono : Soundness.profileLEk k (RankTuple.rankProfile c.toRankTuple p)
      (RankTuple.rankProfile c.toRankTuple pos_n) := by
    have h_mono := RankTuple.profile_monotone c.toRankTuple k h_rc_i' hq_p_qt'
      pos_n h_pos_i p hq_p_mem hp_le
    rwa [h_at_rho, h_at_q_p] at h_mono
  rw [← h_at_n] at h_pos_mono
  exact h_pos_mono

/-- **Left-visit contradiction under `k ≤ poolSize`.** -/
lemma heuristicLeftVisitContraOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ}
    (hpoolEq : (heuristicRun nba dec σs w (N + m)).poolSize
      = (heuristicRun nba dec σs w (N + m)).totalArity)
    (hpool : k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hstab : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hl : u (N + m + 1) ∈ MComponent.leftChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉ (heuristicRun nba dec σs w (N + m)).WiFam
      (heuristicFamily nba) nba (w (N + m)) i) :
    False := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hu : u (N + m + 1) ∈ MComponent.reducedSucc nba (s.comps i) p x := hl.1
  have hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨u (N + m + 1), hl, huW⟩
  have hp_base : Soundness.profileLEk k
      (RankTuple.rankProfile (s.comps i).toRankTuple p)
      (heuristicProfileFrom nba dec σs w i N htrack m) :=
    heuristicClaimerProfileLe nba dec σs w i N m htrack hrun p hu
  by_cases hp : ((s.comps i).rank p : ℕ) < k
  · have hle_next_p : Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
      heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
        hkmin kdom p hp hu
    by_cases hneR : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
    · -- successor profile = mlpsiF profile
      obtain ⟨hq, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
      have hqset : u (N + m + 1) ∈
          (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
            (heuristicMlpsiF nba s x dec σs i hstd p hneL)) :=
        heuristicMlpsiF_subset nba s x dec σs i hstd p hneL ⟨hl, huW⟩
      have hprof : RankTuple.rankProfileOf
            ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
            (u (N + m + 1)) hq
          = RankTuple.rankProfile
            ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
            (heuristicMlpsiF nba s x dec σs i hstd p hneL) :=
        RankTuple.rankProfileOf_eq_of_mem
          (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
          (u (N + m + 1)) hq (heuristicMlpsiF nba s x dec σs i hstd p hneL) hqset
      have hnext_eq : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
          = RankTuple.rankProfile
            (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
            (heuristicMlpsiF nba s x dec σs i hstd p hneL) := by
        rw [heq, hprof]
        rfl
      by_cases hfinal : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val < k
      · -- fresh rank must be < k
        have hLfresh : s.poolSize + s.offset i + (p : ℕ) < k := by
          by_contra hge
          have hge' : k ≤ s.poolSize + s.offset i + (p : ℕ) := Nat.le_of_not_lt hge
          have hfinalge := heuristicMlpsiFFinalRankGeOfFreshGe nba s x dec σs i hstd
            hpoolEq (by simpa only [s] using hpool) hkmin kdom p hneL hge'
          omega
        exact heuristicLeftVisitLengthContra nba dec σs w i N m htrack hstd hsp
          hkmin kdom hstab hcutlt p (by simpa only [s] using hp) hneR
          (by simpa only [s] using hLfresh) hle_next_p hp_base
          (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) hl huW
      · have hfinalge : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val := Nat.le_of_not_lt hfinal
        exact heuristicLeftVisitFinalRankGeContra nba s x dec σs w i N htrack hstd
          p hneL hnext_eq hstab hcutlt hfinalge
    · exact heuristicEmptyRightContra nba s x dec i hstd kdom p
        (by simpa only [s] using hp) hneL hneR
  · have hrankp : k ≤ ((s.comps i).rank p : ℕ) := Nat.le_of_not_lt hp
    have hle_next_p : Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
      heuristicStepProfileMonoOfMinEvent nba dec σs w i N m htrack hrun hprt hstd hsp
        hkmin kdom p hu
    exact heuristicLeftVisitGeContra nba s i p hrankp hstab hle_next_p hp_base hcutlt

/-- **Family Step 3/4 under the pool bound.** Same as `heuristicStep34` but the
    left-visit step uses the density-free contradiction
    `heuristicLeftVisitContraOfPool`; only `k ≤ poolSize` is needed. -/
lemma heuristicStep34OfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : ∀ m, (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    (hpoolEq : ∀ m, (heuristicRun nba dec σs w (N + m)).poolSize
      = (heuristicRun nba dec σs w (N + m)).totalArity)
    (k i₀ : ℕ)
    (hstable : ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hk : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m ≥ i₀, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hpool : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ m ≥ i₀, k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) := by
  intro m hm
  by_contra hcontra
  have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
    omega
  have hconst : ∀ j ≥ m,
      heuristicProfileFrom nba dec σs w i N htrack j
        = heuristicProfileFrom nba dec σs w i N htrack m := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'i₀ : i₀ ≤ j' := Nat.le_trans hm hj'
      have hstab := hstable j' hj'i₀
      have hlt_j' : kcutLast k
          (heuristicProfileFrom nba dec σs w i N htrack j') < k := by
        rw [ih]; exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt hstab hlt_j'
      rw [← hthis, ih]
  have hvis := heuristicProfileVisitsLeftChildInf nba dec σs w i N m htrack hrun hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨m', hm'_ge, _, p, hp_lc⟩ := hvis m
  have hm'i₀ : i₀ ≤ m' := Nat.le_trans hm hm'_ge
  have huW : u (N + m' + 1) ∉ (heuristicRun nba dec σs w (N + m')).WiFam
      (heuristicFamily nba) nba (w (N + m')) i := by
    intro hW
    exact hW.2 (hprt (N + m' + 1) (by omega))
  have hcutlt' : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m') < k := by
    rw [hconst m' (by omega)]
    exact hlt
  exact heuristicLeftVisitContraOfPool nba dec σs w i N m' htrack hrun hprt hstd
    (hsp m') (hpoolEq m') (hpool m' hm'i₀) (hk m' hm'i₀) (kdom m' hm'i₀)
    (hstable m' hm'i₀).symm hcutlt' p hp_lc huW


/-- **A current component rank below the event threshold is in the raw merged
    pool** (no pool-size hypothesis needed). -/
lemma heuristicCompRankMemAllRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hK : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hnotEv : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec)
    (j : Fin (s.comps i).arity) (hj : ((s.comps i).rank j).val < k) :
    ((s.comps i).rank j).val ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  classical
  set v : ℕ := ((s.comps i).rank j).val with hvdef
  have hv : v < k := by simpa only [hvdef] using hj
  have hreloc : v ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    rw [hvdef]
    exact heuristicCompRankMemReloc nba s x i j
  obtain ⟨e_reloc, he_reloc, her_reloc⟩ := List.mem_map.mp hreloc
  have hnotRed : v ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
    intro hred
    refine hnotEv v hv ?_
    rw [RawState.eventsFam]
    exact Or.inr ((heuristicRedFam nba s x dec).mpr ⟨i, hred⟩)
  have hpr : v ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
    by_contra hnot
    have himg : v ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        none [] ⟨[], [], []⟩).imgAlphaHat := by
      rw [← her_reloc]
      exact imgAlphaHat_mem_of_mem _ e_reloc he_reloc
    exact hnotRed ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice v).mpr
      ⟨himg, hnot⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hpr
  obtain ⟨sl, hsl, hse⟩ := List.mem_iff_getElem.mp he
  have hslr : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl).r = v := by
    rw [hse]; exact her
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have hvK : v < s.mKFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hv hK
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨σg.grp ⟨sl, hsl⟩, Nat.lt_succ_of_le (σg.grp_le_grpMax ⟨sl, hsl⟩)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := ⟨sl, hsl⟩) σg hslr hvK
  have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg := by
    unfold RawState.mergedFam
    rw [dite_eq_left hpos]
  rw [RawState.allRanksFam]
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  rw [hms]
  refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
  rw [mergeSlice_eq]
  exact List.mem_ofFn.mpr ⟨⟨σg.grp ⟨sl, hsl⟩,
    Nat.lt_succ_of_le (σg.grp_le_grpMax ⟨sl, hsl⟩)⟩, rfl⟩

/-- **Every global merged rank is a rankShift value at a final-component
    position.** -/
lemma heuristicAllRanksMemFinalRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {v : ℕ} (hv : v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs) :
    ∃ (i : Fin (extSetup nba).m)
      (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) v := by
  rw [RawState.allRanksFam, List.mem_flatten] at hv
  obtain ⟨l, hl, hvl⟩ := hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  rw [List.mem_map] at hvl
  obtain ⟨e, he, her⟩ := hvl
  obtain ⟨g, hgg, hge⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, ⟨g, hgg⟩, ?_⟩
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get ⟨g, hgg⟩).r
    = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) v
  rw [List.get_eq_getElem, hge, her]

/-- **Frozen-count monotonicity:** if the successor state has no events below
    `k`, the number of merged ranks below `k` does not decrease across a step. -/
lemma heuristicFrozenCountMono [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (xstep xnext : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {k : ℕ}
    (hK' : k ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).mKFam
      (heuristicFamily nba) nba xnext dec)
    (hnotEv' : ∀ v : ℕ, v < k →
      v ∉ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).eventsFam
        (heuristicFamily nba) nba xnext dec) :
    rankShift (s.allRanksFam (heuristicFamily nba) nba xstep dec σs) k
      ≤ rankShift ((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
          (heuristicFamily nba) nba xnext dec σs) k := by
  classical
  let L := s.allRanksFam (heuristicFamily nba) nba xstep dec σs
  let L' := (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
    (heuristicFamily nba) nba xnext dec σs
  let A := L.filter (· < k)
  have hLnod : L.Nodup := RawState.allRanksFam_nodup (heuristicFamily nba) nba s xstep dec σs
  have hL'nod : L'.Nodup :=
    RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs
  have hsub : A.toFinset.image (rankShift L) ⊆ (L'.filter (· < k)).toFinset := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨v, hvA, rfl⟩ := hm
    have hvL : v ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hvA)).1
    have hvk : v < k := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hvA)).2
    obtain ⟨i, g, hrank⟩ := heuristicAllRanksMemFinalRank nba s xstep dec σs hvL
    have hmlt : rankShift L v < k :=
      lt_of_le_of_lt (rankShift_le_self_of_nodup hLnod v) hvk
    have hmem' : (((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).comps i).rank g).val
        ∈ L' := by
      exact heuristicCompRankMemAllRanks nba
        (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs i hK' hnotEv' g
        (by simpa only [RawState.finalStepFam, hrank, L] using hmlt)
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨by simpa only [RawState.finalStepFam, hrank, L, L'] using hmem',
      decide_eq_true hmlt⟩
  have hinj : Set.InjOn (rankShift L) ↑A.toFinset := by
    intro a ha b hb hab
    have haL : a ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hbL : b ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    exact rankShift_inj_of_mem haL hbL hab
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  rw [List.toFinset_card_of_nodup (hLnod.filter _),
    List.toFinset_card_of_nodup (hL'nod.filter _)] at hcard
  simpa only [rankShift, L, L', A] using hcard

set_option maxHeartbeats 10000000 in
-- The explicit run terms are large; elaboration needs more heartbeats.
/-- **Frozen count eventually stabilizes.** If from `N` on no rank below `k` is
    an event, then the number of merged ranks below `k` is eventually constant
    across steps. -/
lemma heuristicFrozenCountStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (N : ℕ) {k : ℕ}
    (hK' : ∀ n ≥ N, k ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec)
    (hnotEv : ∀ n ≥ N, ∀ v : ℕ, v < k →
      v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec) :
    ∃ M, ∀ n ≥ M,
      rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k
        = rankShift ((heuristicRun nba dec σs w (n + 1)).allRanksFam
            (heuristicFamily nba) nba (w (n + 1)) dec σs) k := by
  classical
  let K : ℕ → ℕ := fun n =>
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
  have hmono : ∀ n ≥ N, K n ≤ K (n + 1) := by
    intro n hn
    let s := heuristicRun nba dec σs w n
    let xstep := w n
    let xnext := w (n + 1)
    have hs : s.finalStepFam (heuristicFamily nba) nba xstep dec σs
        = heuristicRun nba dec σs w (n + 1) := by
      dsimp only [s, xstep]
      exact (heuristicRun_succ nba dec σs w n).symm
    have hK'' : k ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).mKFam
        (heuristicFamily nba) nba xnext dec := by
      simpa only [hs, xnext] using hK' (n + 1) (by omega)
    have hnotEv'' : ∀ v : ℕ, v < k →
        v ∉ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).eventsFam
          (heuristicFamily nba) nba xnext dec := by
      intro v hv
      simpa only [hs, xnext] using hnotEv (n + 1) (by omega) v hv
    exact heuristicFrozenCountMono nba s xstep xnext dec σs hK'' hnotEv''
  have hbound : ∀ n, K n ≤ k := by
    intro n
    exact rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec σs) k
  obtain ⟨m₀, hm₀⟩ := aux_anti_bounded_stabilizes
    (fun m => k - K (N + m)) 0 k
    (fun m => by
      have h := hmono (N + m) (by omega)
      have hEq : N + (m + 1) = N + m + 1 := by omega
      rw [hEq]
      omega)
    (fun m => Nat.zero_le _)
    (fun m => Nat.sub_le _ _)
  refine ⟨N + m₀, fun n hn => ?_⟩
  have hm : N + (n - N) = n := Nat.add_sub_cancel' (by omega)
  have hthis := hm₀ (n - N) (by omega)
  have hthis' : k - K (n + 1) = k - K n := by
    conv_lhs => rw [show n + 1 = N + (n - N + 1) from by omega]
    conv_rhs => rw [show n = N + (n - N) from by omega]
    exact hthis
  have h := hbound n
  have h' := hbound (n + 1)
  have hEq : K (n + 1) = K n := by omega
  simpa only [K] using hEq.symm

/-- **One-step profile monotonicity at a frozen cut `K ≤ k`.** The density
    input is derived from `K ≤ poolSize`, `K ≤ mKFam`, and no events below `K`. -/
lemma heuristicStepProfileMonoAtCut [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {K k : ℕ} (hKk : K ≤ k)
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hKdom : K ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hKpool : K ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hpoolEq : (heuristicRun nba dec σs w (N + m)).poolSize
      = (heuristicRun nba dec σs w (N + m)).totalArity)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk K
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  have hKmin : K ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec := le_trans hKk hkmin
  have hnotEv : ∀ v : ℕ, v < K →
      v ∉ (heuristicRun nba dec σs w (N + m)).eventsFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
      (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec hmem
    omega
  have hdense : ∀ v : ℕ, v < K →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs :=
    heuristicAllRanksDenseBelowOfPool nba (heuristicRun nba dec σs w (N + m))
      (w (N + m)) dec σs hpoolEq hKpool hKmin hnotEv
  exact heuristicStepProfileMono nba dec σs w i N m htrack hrun hprt hstd hsp
    hKmin hKdom hdense p hu

/-- `rankShift` of a list is at most its length. -/
lemma rankShift_le_length (ranks : List ℕ) (r : ℕ) : rankShift ranks r ≤ ranks.length :=
  List.length_filter_le _ _

/-- **The frozen cut of a family state is bounded by the successor pool.** -/
lemma heuristicFrozenCutLeSuccPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n k : ℕ) :
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
      ≤ (heuristicRun nba dec σs w (n + 1)).poolSize := by
  rw [heuristicRun_succ]
  exact le_trans (rankShift_le_length _ _) (le_of_eq rfl)

set_option maxHeartbeats 4000000 in
-- The dependent profile terms are large; elaboration needs extra budget.
/-- **Profile stabilization at a frozen cut.** If the minimal event rank `k`
    is bounded below from `N₀`, the frozen cut `K_n = rankShift (allRanks at
    s_n) k` is eventually constant from `M`, then the tracked profile at base
    `M+1` has constant `K_M`-cut. -/
lemma heuristicProfileStabilizesAtFrozenCut [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N₀ M : ℕ)
    {k : ℕ}
    (htrack : ∀ n ≥ N₀, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N₀, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hkmin : ∀ n ≥ N₀, k ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec)
    (hKdom : ∀ n ≥ N₀,
      rankShift ((heuristicRun nba dec σs w M).allRanksFam
          (heuristicFamily nba) nba (w M) dec σs) k
        ≤ ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i).domRank)
    (hstabCut : ∀ n ≥ M,
      rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k
        = rankShift ((heuristicRun nba dec σs w (n + 1)).allRanksFam
            (heuristicFamily nba) nba (w (n + 1)) dec σs) k)
    (hMN : N₀ ≤ M + 1) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk
        (rankShift ((heuristicRun nba dec σs w M).allRanksFam
          (heuristicFamily nba) nba (w M) dec σs) k)
        (heuristicProfileFrom nba dec σs w i (M + 1)
          (fun n hn => htrack n (le_trans hMN hn)) m)
        (heuristicProfileFrom nba dec σs w i (M + 1)
          (fun n hn => htrack n (le_trans hMN hn)) (m + 1)) := by
  classical
  let K : ℕ → ℕ := fun n =>
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
  have hKconst : ∀ t, K (M + t) = K M := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : K (M + t + 1) = K (M + t) := (hstabCut (M + t) (by omega)).symm
      change K (M + t + 1) = K M
      rw [h2, ih]
  let htrack' : ∀ n ≥ M + 1, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt :=
    fun n hn => htrack n (le_trans hMN hn)
  have hKk : K M ≤ k :=
    rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba
        (heuristicRun nba dec σs w M) (w M) dec σs) k
  have hstep : ∀ m, Soundness.profileLEk (K M)
      (heuristicProfileFrom nba dec σs w i (M + 1) htrack' (m + 1))
      (heuristicProfileFrom nba dec σs w i (M + 1) htrack' m) := by
    intro m
    have hstep_mono : ∀ p : Fin ((heuristicRun nba dec σs w ((M + 1) + m)).comps i).arity,
        u ((M + 1) + m + 1) ∈ MComponent.reducedSucc nba
          ((heuristicRun nba dec σs w ((M + 1) + m)).comps i) p (w ((M + 1) + m)) →
        Soundness.profileLEk (K M)
          (heuristicProfileFrom nba dec σs w i (M + 1) htrack' (m + 1))
          (RankTuple.rankProfile
            ((heuristicRun nba dec σs w ((M + 1) + m)).comps i).toRankTuple p) := by
      intro p hp
      have hKpool : K M ≤ (heuristicRun nba dec σs w ((M + 1) + m)).poolSize := by
        have hcut := heuristicFrozenCutLeSuccPool nba dec σs w (M + m) k
        change K (M + m) ≤ (heuristicRun nba dec σs w (M + m + 1)).poolSize at hcut
        rw [hKconst m] at hcut
        simpa only [show (M + 1) + m = M + m + 1 from by omega] using hcut
      have hN₀ : N₀ ≤ (M + 1) + m := by omega
      exact heuristicStepProfileMonoAtCut nba dec σs w i (M + 1) m htrack' hrun
        (fun n hn => hprt n (le_trans hMN hn)) hstd
        (runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w ((M + 1) + m))
        hKk (hkmin ((M + 1) + m) hN₀) (hKdom ((M + 1) + m) hN₀) hKpool
        (runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w ((M + 1) + m))
        p hp
    exact heuristicHmonoStep nba dec σs w i (M + 1) htrack' hrun (K M) m hstep_mono
  exact heuristicProfileStabilizes nba dec σs w i (M + 1) htrack' (K M) 0
    (fun m _ => hstep m)

/-- **Death lemma (family):** if a pruned survivor has rank `< k` (with
    `k ≤ mKFam`) and ranks are dense below `k`, then the final-component
    profile at its merged group has `k`-cut last `< k`. -/
lemma heuristicDeathSurvivor [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n : ℕ) (hn : n < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hrk : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r < k) :
    kcutLast k (RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
      (⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩)) < k := by
  classical
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hmlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = σm.grpMax + 1 := by
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm, mergeSlice_length]
  set g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨σm.grp ⟨n, hn⟩, by
      rw [hmlen]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)⟩ with hg
  have hgtop : (g : ℕ) < σm.grpMax + 1 := by
    rw [hg]
    exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)
  have hmerged : (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(g : ℕ), hgtop⟩).r
      = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r := by
    have h := mergedEntry_rank_of_lt_k σm (sl := ⟨n, hn⟩)
      (v := ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r)
      rfl (hrk.trans_le hk)
    simpa only [hg, Fin.val_mk] using h
  have hrankval : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
      = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r = _
    rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g hgtop,
      hmerged]
    exact rankShift_eq_of_dense
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
      (fun v hv => hdense v (lt_trans hv hrk))
  have hri :
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank g : ℕ) < k := by
    rw [hrankval]
    exact hrk
  exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
    (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) g hri

/-- **`k`-never-red survivor floor (family):** for a step entry `e_star` that
    contains the tracked successor, every pruned survivor of `e_star`'s set has
    rank `> k`, given Step 3/4 at `m+1`, `k ≤ mKFam`, density below `k`, and
    `k` absent from the tuple's pruned slice. -/
lemma heuristicKNeverRedSurvivorGt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    {k : ℕ}
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hnotMem : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r))
    (e_star : PreEntry Q) (hstar : u (N + m + 1) ∈ e_star.s) :
    ∀ e' ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice,
      e'.s = e_star.s → k < e'.r := by
  classical
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  intro e' he' hs'
  have hne : e'.r ≠ k := fun hr => hnotMem (List.mem_map.mpr ⟨e', he', hr⟩)
  rcases Nat.lt_or_ge e'.r k with hlt | hge
  · exfalso
    obtain ⟨n₀, hn₀, hn₀_eq⟩ := List.mem_iff_getElem.mp he'
    have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e', he'⟩
    have h_rho_n : u (N + m + 1)
        ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n₀]'hn₀).s := by
      rw [hn₀_eq, hs']; exact hstar
    have hrk : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n₀]'hn₀).r)
        < k := by rw [hn₀_eq]; exact hlt
    have hdeath := heuristicDeathSurvivor nba s x dec σs i hk hdense hm n₀ hn₀ hrk
    set gfin : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n₀, hn₀⟩,
        by
          have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n₀, hn₀⟩
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]; omega⟩ with hgfin
    have hdeath' : kcutLast k
        (RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          gfin) < k := hdeath
    set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec) :=
      σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
    have hgtop : (σm.grp ⟨n₀, hn₀⟩) < σm.grpMax + 1 :=
      Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n₀, hn₀⟩)
    have hq_me : u (N + m + 1) ∈ (mergedEntry
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩).s := by
      rw [mem_mergedEntry_s]; exact ⟨⟨n₀, hn₀⟩, rfl, h_rho_n⟩
    have hq_fin : u (N + m + 1) ∈
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
        ⟨σm.grp ⟨n₀, hn₀⟩, by
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]; exact hgtop⟩ :=
      heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩ hq_me
    obtain ⟨h', heq'⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
    have hprof : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          gfin := by
      rw [heq']
      exact RankTuple.rankProfileOf_eq_of_mem
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        (u (N + m + 1)) h' gfin (by rw [hgfin]; exact hq_fin)
    rw [hprof] at h34
    omega
  · omega

/-- **RC-case rank constraints (family):** if the tracked successor's entry is
    the weakened right child of `p`, then `k < rank p` (given the survivor floor
    and the empty rank-`k` entry at `j₀`). -/
lemma heuristicKNeverRedRcRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (e_k : PreEntry Q) (_h_empty : ¬ e_k.s.Nonempty)
    (j₀ : Fin (s.comps i).arity)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ s.WiFam (heuristicFamily nba) nba x i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (hr_k : e_k.r = k) (p : Fin (s.comps i).arity) :
    e_star.s = (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) → k < ((s.comps i).rank p : ℕ) := by
  intro hq
  have hne_RC : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := by rw [← hq]; exact hne_star
  by_contra hge
  rcases Nat.lt_or_ge ((s.comps i).rank p : ℕ) k with hlt | hge2
  · obtain ⟨e', he'mem, he's, he'r⟩ :=
      heuristicPruneOfRcSurvivorRank nba s x i dec hstd k kdom p hlt hne_RC
    have hgt := h_gt e' he'mem (he's.trans hq.symm)
    rw [he'r] at hgt
    omega
  · have hrp : ((s.comps i).rank p : ℕ) = k :=
      le_antisymm (Nat.le_of_not_lt hge) hge2
    have hp_j0 : p = j₀ := (s.comps i).rank_injective
      (Fin.ext (by rw [hrp]; exact (hj₀r.symm.trans hr_k).symm))
    rw [hp_j0] at hq
    rw [hq, ← hj₀s] at hne_star
    exact _h_empty hne_star

/-- **Absorber contradiction (family):** if `e_star` (slot `nE`, nonempty)
    precedes the empty entry `e_k` (slot `nK`, rank `k`) and all entries
    strictly between are empty, then a `prune` survivor of `e_star`'s set has
    rank `≤ k`, contradicting the floor `h_gt`. -/
lemma heuristicPruneAbsorbBetween [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (ps : PreSlice Q) (k : ℕ) (e_star e_k : PreEntry Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (h_gt : ∀ e' ∈ (prune ps).slice, e'.s = e_star.s → k < e'.r)
    (nE nK : ℕ) (hnE : nE < ps.length) (hnK : nK < ps.length) (hlt : nE < nK)
    (hgetE : ps[nE]'hnE = e_star) (hgetK : ps[nK]'hnK = e_k)
    (hbetween : ∀ m, nE < m → m < nK → ∀ hm : m < ps.length,
      ¬ (ps[m]'hm).s.Nonempty) :
    False := by
  obtain ⟨s', hs_mem, hs_set, hs_r⟩ :=
    prune_survivor_le_of_empty_between ps nE nK hnE hnK hlt
      (by rw [hgetE]; exact hne_star) (by rw [hgetK]; exact h_empty) hbetween
  have h_slice : (prune ps).slice
      = (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s' ∈ (prune ps).slice := by
    rw [h_slice]; exact List.mem_reverse.mpr hs_mem
  have hgt := h_gt s' hs_prune (by rw [hs_set, hgetE])
  have hrk : s'.r ≤ k := by rw [hgetK, hr_k] at hs_r; exact hs_r
  omega

/-- **Positional split (family):** either the rank-`k` position `j₀` is left of
    `p`, or a nonempty entry sits strictly between `p`'s RC slot and `e_k`'s
    slot (else the absorber contradicts the survivor floor). -/
lemma heuristicKNeverRedPosSplit [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (e_star e_k : PreEntry Q) (j₀ p : Fin (s.comps i).arity) (rho : Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ s.WiFam (heuristicFamily nba) nba x i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (h_rho_star : rho ∈ e_star.s)
    (h_or : rho ∈ (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i)
      ∨ rho ∈ (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i))
    (hp2 : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp21 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h_slot : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'hp2 = e_star
      ∨ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (p : ℕ)]'hp21 = e_star) :
    (j₀ : ℕ) < (p : ℕ) ∨ ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (j₀ : ℕ) ∧
      ∃ (hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty := by
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hlen : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length, harity]
  have hposj0 : 1 + 2 * (j₀ : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j₀.isLt; omega
  have hj0lt : 1 + 2 * (j₀ : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [hlen]; have := j₀.isLt; omega
  have hslotK : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j₀ : ℕ)]'hj0lt = e_k := by
    cases e_k with
    | mk sk rk =>
      rw [heuristicRelocEntryRight nba s x i hstd j₀ hposj0]
      rw [← hj₀s, ← hj₀r]
  have hlcrc : ∀ q ∈ (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i),
      q ∉ (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
    intro q hq hr
    simp only [MComponent.leftChild, MComponent.rightChild, Set.mem_sdiff,
      Set.mem_inter_iff] at hq hr
    exact hr.1.2 hq.1.2
  rcases h_or with hLc | hRc
  · have hslotE : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (p : ℕ)]'(by rw [hlen]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exact h
      · exfalso
        have hsetRC : (MComponent.rightChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) = e_star.s := by
          rw [← congrArg PreEntry.s h, heuristicRelocEntryRight nba s x i hstd p
            (by rw [harity]; have := p.isLt; omega)]
        exact hlcrc _ hLc (by rw [hsetRC]; exact h_rho_star)
    by_cases hj0p : (j₀ : ℕ) < (p : ℕ)
    · exact Or.inl hj0p
    · right
      by_contra hcon
      push Not at hcon
      exact (heuristicPruneAbsorbBetween (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k
        e_star e_k hne_star h_empty hr_k h_gt (2 * (p : ℕ)) (1 + 2 * (j₀ : ℕ))
        (by rw [hlen]; have := p.isLt; omega) hj0lt (by omega) hslotE hslotK
        (fun m h1 h2 hm => Set.not_nonempty_iff_eq_empty.mpr (hcon m h1 h2 hm))).elim
  · have hslotE : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'(by rw [hlen]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exfalso
        have hsetLC : (MComponent.leftChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) = e_star.s := by
          rw [← congrArg PreEntry.s h, heuristicRelocEntryLeft nba s x i hstd p
            (by rw [harity]; have := p.isLt; omega)]
        exact hlcrc _ (by rw [hsetLC]; exact h_rho_star) hRc
      · exact h
    rcases Nat.lt_trichotomy (j₀ : ℕ) (p : ℕ) with hj0p | hj0p | hj0p
    · exact Or.inl hj0p
    · exfalso
      have hfin : j₀ = p := Fin.ext hj0p
      subst hfin
      exact h_empty (by rw [hslotK.symm.trans hslotE]; exact hne_star)
    · right
      by_contra hcon
      push Not at hcon
      exact (heuristicPruneAbsorbBetween (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k
        e_star e_k hne_star h_empty hr_k h_gt (1 + 2 * (p : ℕ)) (1 + 2 * (j₀ : ℕ))
        (by rw [hlen]; have := p.isLt; omega) hj0lt (by omega) hslotE hslotK
        (fun m h1 h2 hm => Set.not_nonempty_iff_eq_empty.mpr (hcon m (by omega) h2 hm))).elim

/-- **Every member of `e_star`'s group has rank `> k` (family):** a `≤ k`
    member would be `= k` (contra `k ∉` slice) or `< k` (a `<k` singleton,
    hence `n_s`, whose rank is `> k`). -/
lemma heuristicKNeverRedGrpGt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (h_not_mem : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hs_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s
      = e_star.s) :
    ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp i'
        = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
  intro i' hig
  by_contra hle
  have hmem' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
      ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt),
      List.getElem_mem i'.isLt, rfl⟩
  have hne_k : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
      ≠ k := by
    intro h; rw [h] at hmem'; exact h_not_mem hmem'
  rcases Nat.lt_or_ge ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r k
    with hlt' | hge'
  · have hsingle :=
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single i'
        (Nat.lt_of_lt_of_le hlt' hk) ⟨n_s, hn_s⟩ hig.symm
    have hfin : (⟨n_s, hn_s⟩ : Fin
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) = i' := Fin.ext hsingle
    subst hfin
    exact hle (h_gt _ (List.getElem_mem hn_s) hs_set)
  · omega

/-- **The merged image misses `k` (family).** -/
lemma heuristicKNeverRedMergedMissing [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (h_not_mem : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)) :
    k ∉ (s.mergedFam (heuristicFamily nba) nba x dec σs i).map (·.r) := by
  intro hmem
  rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm] at hmem
  obtain ⟨idx, hidx, hidx_r⟩ := List.mem_iff_getElem.mp hmem
  have hidx_len : (idx : ℕ) <
      (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
    rw [List.length_map] at hidx; exact hidx
  have hidx_grp : (idx : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    rw [← mergeSlice_length]
    exact hidx_len
  have hMent := mergeSlice_getElem (σs.choose
    (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm)
    ⟨(idx : ℕ), hidx_grp⟩ hidx_len
  have hmap_idx :
      ((mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)).map (·.r))[idx]'hidx
      = ((mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm))[idx]'hidx_len).r := by
    simp only [List.getElem_map]
  obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    ⟨(idx : ℕ), hidx_grp⟩
  have hk_mem : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i'']'i''.isLt).r
      ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr
      ⟨((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i'']'i''.isLt),
        List.getElem_mem i''.isLt, rfl⟩
  have hkey : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i'']'i''.isLt).r = k := by
    rw [← hi''r, ← congrArg PreEntry.r hMent, ← hmap_idx]; exact hidx_r
  rw [hkey] at hk_mem
  exact h_not_mem hk_mem

/-- **Pruned-slot → final-component membership (family):** a state in pruned
    slot `n`'s set lies in the final component's set at the merged position of
    `n`. -/
lemma heuristicPrunedSlotMemFinalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n : ℕ) (hn : n < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (q : Q) (hq : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).s) :
    q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩ := by
  have hgtop : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 :=
    Nat.lt_succ_of_le ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n, hn⟩)
  have hq_me : q ∈ (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩, hgtop⟩).s := by
    rw [mem_mergedEntry_s]
    exact ⟨⟨n, hn⟩, rfl, hq⟩
  exact heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm _ hq_me

/-- **Dense-rerank drop (family):** the final-component rank at the merged
    position of `n_s` is `≤ pr[n_s].r - 1`. -/
lemma heuristicKNeverRedDropSigma [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk_all : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hk_lt_merged : k < (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩).r)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hpos_val : (pos_i1 : ℕ) = (mergeSlotOf (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ)) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  let g0 : Fin (σm.grpMax + 1) :=
    ⟨(mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ), mergeSlotOf_lt_grpMax σm ⟨n_s, hn_s⟩⟩
  have hg0v : (g0 : ℕ) = (mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ) := rfl
  let gj : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(g0 : ℕ), by
      have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
      rw [hms, mergeSlice_length]; exact g0.isLt⟩
  have hfin : (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) = gj := by
    apply Fin.ext
    change (pos_i1 : ℕ) = (g0 : ℕ)
    rw [hpos_val, hg0v]
  have hkey : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
      = (s.mergedFam (heuristicFamily nba) nba x dec σs i).get gj :=
    congrArg (fun f => (s.mergedFam (heuristicFamily nba) nba x dec σs i).get f) hfin
  have hrankval : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)).r = _
    rw [hkey, heuristicMergedFam_rank_eq_mergedEntry nba s x dec σs i hm g0]
  have hdrop : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r - 1 :=
    rankShift_le_pred_of_missing
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hk_lt_merged hk_all
  have hle : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r :=
    mergedEntry_rank_le_of_grp' σm ⟨n_s, hn_s⟩ g0
      (by rw [hg0v]; exact (mergeSlotOf_val σm ⟨n_s, hn_s⟩).symm)
  rw [hrankval]
  exact hdrop.trans (Nat.pred_le_pred hle)

/-- **Landing engine (family):** any node `v'` strictly right of `pos_i1` with
    rank below the old boundary forces a chain node `z` on the new σ-path (rank
    `< k`), using `walkUp_landing` + the boundary engine. -/
lemma heuristicKNeverRedLanding [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p0 p1 : List ℕ)
    (h_at_i1 : p1 = RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
    (h_fact3 : kcutLast k p1
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k p0 = kcutLast k p1) :
    ∀ v' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      (pos_i1 : ℕ) < (v' : ℕ) →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank v').val
        < kcutLast k p0 →
      ∃ z : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val
          ∈ RankTuple.rankProfile
            (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 ∧
        ((z : ℕ) ≤ (v' : ℕ)) ∧
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val < k := by
  intro v' hv'_lt hv'_le
  have harity_pos :
      1 ≤ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity := by
    have := pos_i1.isLt; omega
  have hfuel : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity
    - 1 + 1 = (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity
    := by omega
  obtain ⟨z, hz_mem, hz_le, hz_rank⟩ :=
    RankTuple.walkUp_landing
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple v'
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity - 1) pos_i1
      hv'_lt (by have h3 := h_fact3; have hme := h_meq; omega)
      (by have := v'.isLt; omega)
  rw [hfuel] at hz_mem
  have hmem_prof : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank z).val
      ∈ RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 := by
    rw [RankTuple.rankProfile, List.mem_reverse]; exact hz_mem
  have hlt_cut : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank z).val
      < kcutLast k p1 := by
    rw [← h_meq]; omega
  refine ⟨z, hmem_prof, hz_le, ?_⟩
  by_contra hge
  push Not at hge
  have hlt_k := RankTuple.rankProfile_lt_kcutLast_lt_k
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    pos_i1 k ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank z).val
    hmem_prof (by rw [← h_at_i1]; exact hlt_cut)
  omega

/-- **The maximal nonempty slot below a bound** (generic slice fact): if some
    nonempty position lies in `(lo, k₀]` of `L`, there is a MAXIMAL such position.
    Descending induction on `k₀`. -/
lemma heuristicExistsMaxNonemptyLe (L : PreSlice Q) (lo k₀ : ℕ)
    (h : ∃ m, lo < m ∧ m ≤ k₀ ∧
      ∃ hm : m < L.length, (L[m]'hm).s.Nonempty) :
    ∃ m, lo < m ∧ m ≤ k₀ ∧
      (∃ hm : m < L.length, (L[m]'hm).s.Nonempty) ∧
      (∀ m', m < m' → m' ≤ k₀ →
        ∀ hm' : m' < L.length, ¬((L[m']'hm').s.Nonempty)) := by
  classical
  revert h
  induction k₀ with
  | zero =>
    intro hex
    obtain ⟨m, hm1, hm2, _, _⟩ := hex
    omega
  | succ k₁ ih =>
    intro hex
    by_cases htop : ∃ hm : k₁ + 1 < L.length, (L[k₁+1]'hm).s.Nonempty
    · refine ⟨k₁+1, ?_, by omega, htop, ?_⟩
      · obtain ⟨mm, hmm1, hmm2, _, _⟩ := hex; omega
      · intro m' hm'1 hm'2 hm'len hcon
        omega
    · obtain ⟨mm, hmm1, hmm2, hmm3⟩ := hex
      have hmm2' : mm ≤ k₁ := by
        rcases Nat.lt_or_ge mm (k₁ + 1) with hlt' | hge'
        · omega
        · have heq'' : mm = k₁ + 1 := by omega
          subst heq''
          exact absurd hmm3 htop
      obtain ⟨m'', hm1'', hm2'', hm3'', hm4''⟩ := ih ⟨mm, hmm1, hmm2', hmm3⟩
      refine ⟨m'', hm1'', by omega, hm3'', ?_⟩
      intro m' hm'1 hm'2 hm'len hcon
      rcases Nat.lt_or_ge m' (k₁ + 1) with hlt' | hge'
      · exact hm4'' m' hm'1 (by omega) hm'len hcon
      · have heq' : m' = k₁ + 1 := by omega
        subst heq'
        exact htop ⟨hm'len, hcon⟩

/-- **Case-3 residual (family):** if the rank-`b` entry at slot `1+2B` is empty
    and every entry strictly between an `e_star`-slot `lo < 1+2B` and `1+2B`
    includes a nonempty one, the maximal such nonempty entry's survivor is a
    witness for the recursive residual `h_res`. -/
lemma heuristicKNeverRedRes3 [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (b : ℕ) (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (n_s : ℕ)
    (h_res : ∀ (t : ℕ)
      (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s),
      False)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b) :
    ∀ lo : ℕ, lo < 1 + 2 * (B : ℕ) →
      (∃ hlo' : lo < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[lo]'hlo') = e_star) →
      ¬((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty →
      (∃ m, lo < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty) → False
    := by
  intro lo hlo hlo_star hj_empty hbet
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hprune : s.pruneCompFam (heuristicFamily nba) nba x dec i = prune ps (dec := dec) := by
    rw [RawState.pruneCompFam, hps]
  have hdesc : ∀ k₀ : ℕ, k₀ ≤ 1 + 2 * (B : ℕ) →
      (∃ m, lo < m ∧ m ≤ k₀ ∧
        ∃ hm : m < ps.length, (ps[m]'hm).s.Nonempty) →
      ∃ m, lo < m ∧ m ≤ k₀ ∧ (∃ hm : m < ps.length, (ps[m]'hm).s.Nonempty) ∧
        (∀ m', m < m' → m' ≤ k₀ → ∀ hm' : m' < ps.length, ¬((ps[m']'hm').s.Nonempty)) :=
    fun k₀ _ hk => heuristicExistsMaxNonemptyLe ps lo k₀ hk
  obtain ⟨m, hm1, hm2, ⟨hm, hmne⟩, hmaxi⟩ := hdesc (2 * (B : ℕ))
    (by have h := hB_slot_lt; omega)
    (by obtain ⟨m₀, hm01, hm02, hm03⟩ := hbet
        exact ⟨m₀, hm01, by omega, by simpa [hps] using hm03⟩)
  obtain ⟨s', hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between ps m (1 + 2 * (B : ℕ)) (by simpa [hps] using hm)
      (by simpa [hps] using hB_slot_lt)
      (by omega) (by simpa [hps] using hmne)
      (by simpa [hps] using hj_empty)
      (by intro m'' hm''1 hm''2 hm''len hcon
          exact hmaxi m'' hm''1 (by omega) (by simpa [hps] using hm''len) hcon)
  have hs_prune : s' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := by
    change s' ∈ (prune ps (dec := dec)).slice
    rw [prune_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hv''_ord : n_s < v'' := by
    have hstep_disj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
    have hn_s' : n_s < (prune ps (dec := dec)).slice.length := by
      simpa only [RawState.pruneCompFam, hps] using hn_s
    have hn_s_eq' : (prune ps (dec := dec)).slice[n_s]'hn_s' = e_s := by
      simpa only [RawState.pruneCompFam, hps] using hn_s_eq
    have hps_star : ((prune ps (dec := dec)).slice[n_s]'hn_s').s = e_star.s :=
      (congrArg PreEntry.s hn_s_eq').trans he_s_s
    obtain ⟨hlo'', hlo_get⟩ := hlo_star
    have hv''_lt' : v'' < (prune ps (dec := dec)).slice.length := by
      simpa only [RawState.pruneCompFam, hps] using hv''_lt
    have hv''_eq' : (prune ps (dec := dec)).slice[v'']'hv''_lt' = s' := by
      simpa only [RawState.pruneCompFam, hps] using hv''_eq
    have hv''_set : ((prune ps (dec := dec)).slice[v'']'hv''_lt').s = (ps[m]'hm).s := by
      rw [hv''_eq']; exact hs_set
    exact prune_survivor_index_lt ps hstep_disj (by simpa [hps] using hlo'')
      (by simpa [hps] using hm) (by omega) (by rw [hlo_get]; exact hne_star) hmne
      hn_s' hv''_lt' (by rw [hps_star, hlo_get]) hv''_set
  have hrle'' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r ≤ b := by
    have h1 : s'.r ≤ (ps[1 + 2 * (B : ℕ)]'hB_slot_lt).r := hs_rle
    have h2 : (ps[1 + 2 * (B : ℕ)]'hB_slot_lt).r = b := by
      simpa only [hps] using hB_r
    have h3 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r = s'.r := by
      rw [hv''_eq]
    omega
  exact (h_res m (by simpa [hps] using hm) (by omega) (by simpa [hps] using hmne)
    v'' hv''_lt hv''_ord hrle'' (by rw [hv''_eq]; exact hs_set)).elim

/-- **Case 2 of the k-never-red endgame (family):** if the `e_star` slot
    `nE < 2B+1`, all entries strictly between `nE` and `2B+1` are empty, and the
    rank-`b` entry `2B+1` is empty, then False (the `α̃` chain
    `slice[n_s].r ≤ b ≤ rho1 ≤ slice[n_s].r - 1` contradicts itself). -/
lemma heuristicKNeverRedCase2 [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b bnew rho1 : ℕ)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hgrp_gt : ∀ (i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp i' =
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1) :
    ∀ (nE : ℕ)
      (hnE : nE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_hnEj : nE < 1 + 2 * (B : ℕ))
      (_hgetE : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[nE]'hnE) = e_star)
      (_hbetween : ∀ m, nE < m → m < 1 + 2 * (B : ℕ) →
        ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty)
      (_hemptyB : ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty), False := by
  intro nE hnE hnEj hgetE hbetween hemptyB
  obtain ⟨s', hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice nE
      (1 + 2 * (B : ℕ)) hnE hB_slot_lt hnEj
      (by rw [hgetE]; exact hne_star) hemptyB hbetween
  rw [hgetE] at hs_set
  have hs_prune : s' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := by
    change s' ∈ (prune ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)).slice
    rw [prune_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hsame2 : nE2 = n_s := by
    by_contra hne
    have hdisj := prune_slice_pairwise_disjoint
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
      (toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i))
    have hm1 : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
      rw [hnE2_eq, hs_set]; exact h_rho_star
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hd : Disjoint ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s :=
        List.pairwise_iff_get.mp hdisj _ _ hlt
      exact Set.disjoint_left.mp hd hm1 h_rho_pruned_ns
    · have hd : Disjoint ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s :=
        List.pairwise_iff_get.mp hdisj _ _ hgt
      exact Set.disjoint_left.mp hd h_rho_pruned_ns hm1
  have halpha_le : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r ≤ b := by
    have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r
        = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).r := by
      subst hsame2; rfl
    rw [h1, hnE2_eq]
    exact hs_rle.trans hB_r.le
  have h_alpha_gt : k < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r :=
    hgrp_gt ⟨n_s, hn_s⟩ rfl
  omega

/-- **The `n_s < v''` order fact of the residual kill (family):** the
    run-successor slot `n_s` lies strictly left of the RC(`B`)-survivor slot
    `v''` (the `p = B` case is excluded by the skeleton-chain contradiction). -/
lemma heuristicKNeverRedTailOrd [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b bnew rho1 : ℕ)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (_hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (e_v : PreEntry Q)
    (he_v_set : e_v.s = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s)
    (v'' : ℕ) (hv''_lt : v'' < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hv''_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt) = e_v)
    (hRCB : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty) :
    n_s < v'' := by
  have hstep_disj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hps_star : ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice[n_s]'hn_s).s = e_star.s := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s
    exact (congrArg PreEntry.s hn_s_eq).trans he_s_s
  have hv''_set : ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice[v'']'hv''_lt).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).s = _
    rw [hv''_eq]; exact he_v_set
  rcases h_slot with hE | hE
  · exact prune_survivor_index_lt (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      hstep_disj h2p hB_slot_lt (by have h1 := hp_le; have h2 := hB_ge; omega)
      (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt (by rw [hps_star, hE]) hv''_set
  · rcases Nat.lt_or_ge (p : ℕ) (B : ℕ) with hpb | hpB
    · exact prune_survivor_index_lt (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        hstep_disj h2p1 hB_slot_lt (by omega)
        (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt (by rw [hps_star, hE]) hv''_set
    · have hpB_eq : (B : ℕ) = (p : ℕ) := by omega
      have hBp : B = p := Fin.ext hpB_eq
      subst hBp
      have he_r : e_star.r = b := by rw [← hE]; exact hB_r
      obtain ⟨e_s2, he_s2_mem, he_s2_set, he_s2_rle⟩ :=
        nonempty_entry_survives_prune_rank_le
          (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e_star he_star hne_star
      have hps2 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r
        = e_s2.r := by
        have hstep_pair := prune_slice_pairwise_disjoint
          (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice hstep_disj
        obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp he_s2_mem
        have hsame2 : nE2 = n_s := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hd : Disjoint
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s := by
              change Disjoint ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[nE2]'hnE2).s
                ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                  (dec := dec)).slice[n_s]'hn_s).s
              exact List.pairwise_iff_get.mp hstep_pair _ _ hlt
            have hm1 : rho
                ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
              change rho ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[nE2].s
              rw [hnE2_eq, he_s2_set]; exact h_rho_star
            exact Set.disjoint_left.mp hd hm1 h_rho_pruned_ns
          · have hd : Disjoint
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
              change Disjoint ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[n_s]'hn_s).s
                ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                  (dec := dec)).slice[nE2]'hnE2).s
              exact List.pairwise_iff_get.mp hstep_pair _ _ hgt
            have hm1 : rho
                ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
              change rho ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[nE2].s
              rw [hnE2_eq, he_s2_set]; exact h_rho_star
            exact Set.disjoint_left.mp hd h_rho_pruned_ns hm1
        obtain rfl : nE2 = n_s := hsame2
        exact congrArg PreEntry.r hnE2_eq
      have hchain1 : b ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i)[(pos_i1 : ℕ)]'hn_n).r := by
        rw [← hrank_c, h_meq]
        exact h_fact3
      have h_dropσ' : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i)[(pos_i1 : ℕ)]'hn_n).r
          ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 := by
        rw [← hrank_c]; exact h_dropσ
      have hchain2 :
          b ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 :=
        hchain1.trans h_dropσ'
      have hRpos : 0 < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (h_gt _ (List.getElem_mem hn_s)
          ((congrArg PreEntry.s hn_s_eq).trans he_s_s))
      have h8 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r ≤ b := by
        rw [hps2]
        exact le_trans he_s2_rle he_r.le
      have hcon : b < b :=
        lt_of_le_of_lt hchain2 (lt_of_lt_of_le (Nat.sub_lt hRpos (by omega)) h8)
      exact absurd hcon (Nat.lt_irrefl _)

/-- **The `< k` landing index `j_z` lies strictly right of the cut witness `B`**
    (family): a pure rank-profile argument. -/
lemma heuristicKNeverRedResJzGtB {poolSize : ℕ} (c : RankTuple Q poolSize)
    (k b : ℕ) (h_step3_4 : k ≤ b) (pos_i B j_z : Fin c.arity)
    (hB_rank : (c.rank B : ℕ) = b)
    (h_mi_prof : b ∈ RankTuple.rankProfile c pos_i)
    (hjz_prof : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c pos_i)
    (hjz_lt_k : (c.rank j_z : ℕ) < k) :
    (B : ℕ) < (j_z : ℕ) := by
  obtain ⟨restB, hrestB⟩ := RankTuple.rankProfile_prefix_of_mem c (i := pos_i) (u := B)
    (by rw [hB_rank]; exact h_mi_prof)
  obtain ⟨restz, hrestz⟩ := RankTuple.rankProfile_prefix_of_mem c (i := pos_i) (u := j_z)
    hjz_prof
  have hlastB := RankTuple.rankProfile_last c B
  have hlastz := RankTuple.rankProfile_last c j_z
  rcases Nat.le_total (RankTuple.rankProfile c B).length
    (RankTuple.rankProfile c j_z).length with hlen | hlen
  · exfalso
    have h1 : (RankTuple.rankProfile c j_z ++ restz).take (RankTuple.rankProfile c B).length
        = RankTuple.rankProfile c B := by
      rw [← hrestz, hrestB, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hpfx : RankTuple.rankProfile c B <+: RankTuple.rankProfile c j_z := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemB : (c.rank B : ℕ) ∈ RankTuple.rankProfile c B :=
      List.mem_of_getLast? hlastB
    have hmemB' : (c.rank B : ℕ) ∈ RankTuple.rankProfile c j_z := by
      rw [← ht']; exact List.mem_append_left _ hmemB
    have hmemB'' : (c.rank B : ℕ) ∈ RankTuple.walkUp c c.arity j_z := by
      simp only [RankTuple.rankProfile, List.mem_reverse] at hmemB'
      exact hmemB'
    have hle := RankTuple.walkUp_rank_le_head c c.arity j_z _ hmemB''
    omega
  · have h1 : (RankTuple.rankProfile c B ++ restB).take (RankTuple.rankProfile c j_z).length
        = RankTuple.rankProfile c j_z := by
      rw [← hrestB, hrestz, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hpfx : RankTuple.rankProfile c j_z <+: RankTuple.rankProfile c B := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemz : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c j_z :=
      List.mem_of_getLast? hlastz
    have hmemz' : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c B := by
      rw [← ht']; exact List.mem_append_left _ hmemz
    have hmemz'' : (c.rank j_z : ℕ) ∈ RankTuple.walkUp c c.arity B := by
      simp only [RankTuple.rankProfile, List.mem_reverse] at hmemz'
      exact hmemz'
    obtain ⟨u', hu_rk, _hu_ge⟩ := RankTuple.walkUp_mem_rank_pos c c.arity B _ hmemz''
    have hueq : u' = j_z := c.rank_injective (Fin.ext (by rw [hu_rk]))
    have hne : (j_z : ℕ) ≠ (B : ℕ) := by
      intro hcon
      have hcon' : j_z = B := Fin.ext hcon
      subst hcon'
      omega
    omega

/-- **Final rank floor from a merged-rank floor (family):** with density below
    `k`, a merged group rank `≥ k` normalizes to a final rank `≥ k`. -/
lemma heuristicFinalCompRankGeOfMergedGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : k ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val := by
  change k ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hg

/-- **A `< k` final rank has a `< k` merged raw rank (family)** (contrapositive
    of `heuristicFinalCompRankGeOfMergedGe`). -/
lemma heuristicMergedRankLtOfFinalRankLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val < k) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r < k := by
  by_contra hcon
  push Not at hcon
  have := heuristicFinalCompRankGeOfMergedGe nba s x dec σs i hdense g hcon
  omega

/-- **The `hrle'` rank bound of the family k-never-red residual:** the merged
    group of the residual slot `n_v` lands at a final rank `< b`.  Strictness
    comes from the missing-`k` drop (`k ∉ allRanks`) or, when `b = k`, from
    `h_hat_not`. -/
lemma heuristicKNeverRedResGrpRankLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_step3_4 : k ≤ b)
    (hbnd : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val < b := by
  have hpos_bnd' : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    have h1 : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
        < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
      rw [← RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm]; exact hbnd
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    omega
  have hbndM : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
    rw [← RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm]; exact hbnd
  have hkey : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩
        : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)).r =
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r := by
    have h1 : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩
          : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity) =
        (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm))[
              (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩]'hbndM :=
      List.getElem_of_eq (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm) _
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩ hbndM)
  have hMv : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r :=
    mergedEntry_rank_le_of_grp'
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_v, hnv⟩
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩ rfl
  have hrank : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val =
      rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).r = _
    exact congrArg (rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)) hkey
  have hE1 := rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
  rcases Nat.lt_or_ge (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r)
    b with hlt | hge
  · omega
  · rcases Nat.lt_or_ge k b with hmik | hmike
    · by_cases hklt : k < (mergedEntry
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
      · have hdrop : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm)
              ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩,
                  hpos_bnd'⟩).r ≤
            (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm)
              ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩,
                  hpos_bnd'⟩).r - 1 := by
          apply rankShift_le_pred_of_missing
            (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _ hk_not_allRanks
          omega
        omega
      · omega
    · have hb_eq : b = k := by omega
      have hslice_eq :
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r = k := by
        omega
      have hmemk : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
        List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
      exact absurd hmemk h_hat_not

/-- **The `huv_gt` drop-chain of the family k-never-red residual:** the
    residual slot `n_v > n_s` merges strictly right of `pos_i1`. -/
lemma heuristicKNeverRedResGrpGtPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (n_s n_v : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hnslt : n_s < n_v)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_fact3 : bnew ≤ rho1)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_meq : b = bnew) (h_step3_4 : k ≤ b) :
    (pos_i1 : ℕ) < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ := by
  by_contra hle
  push Not at hle
  have hmono := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).mono ⟨n_s, hn_s⟩ ⟨n_v, hnv⟩
    (Nat.le_of_lt hnslt)
  have heq : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ = (pos_i1 : ℕ) := by
    omega
  have hbndM : (pos_i1 : ℕ) < (mergeSlice
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
    have h1 : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      pos_i1.isLt
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm] at h1
    exact h1
  have hpos_bnd : (pos_i1 : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    omega
  have hinf : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r :=
    mergedEntry_rank_le_of_grp'
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_v, hnv⟩
      ⟨(pos_i1 : ℕ), hpos_bnd⟩ heq
  have hkey : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r =
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    have h1 : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1 =
        (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm))[(pos_i1 : ℕ)]'hbndM :=
      List.getElem_of_eq (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
        pos_i1.isLt
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(pos_i1 : ℕ), hpos_bnd⟩ hbndM)
  have hE1 := rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
  have hrankE : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    rw [hrank_c, hkey]
  have hfactb : b ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    rw [h_meq, ← hrankE]
    exact h_fact3
  rcases Nat.lt_or_ge k b with hmik | hmike
  · have hdrop : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
        ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          ⟨(pos_i1 : ℕ), hpos_bnd⟩).r - 1 := by
      apply rankShift_le_pred_of_missing
        (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _ hk_not_allRanks
      have : k < rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.mKFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hm)
            ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
        omega
      exact lt_of_lt_of_le this hE1
    omega
  · have hb_eq : b = k := by omega
    have hslice_eq :
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r = k := by
      omega
    have hmemk : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
      List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
    exact h_hat_not hmemk
/-- **The group member of `z` (family):** the merged group of `z` contains a
    slice slot `n'` whose pruned rank is `z`'s raw rank. -/
lemma heuristicKNeverRedResGroupMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_raw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r < k) :
    ∃ n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r =
        ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) := by
  have hmlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm, mergeSlice_length]
  have hbndz : (z : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    rw [← hmlen]; exact z.isLt
  have hkey : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r =
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(z : ℕ), hbndz⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm z hbndz
  obtain ⟨n', hn'grp, hn'r⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨(z : ℕ), hbndz⟩
  exact ⟨n', hn'grp, by rw [← hn'r, ← hkey], by rw [← hn'r, ← hkey]; exact hz_raw⟩

/-- **Pruned-slice rank injectivity (family):** distinct slots of the pruned
    family slice carry distinct ranks. -/
lemma heuristicPrunedSliceRankInj [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    {n m : ℕ}
    (hn : n < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hm : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (h : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r
      = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm).r) :
    n = m := by
  by_contra hne
  have hnod : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)).Nodup := by
    change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice.map (·.r)).Nodup
    exact prune_ranks_nodup _ (toPreSlice_ranks_nodup _) (dec := dec)
  exact ranks_injective_of_map_nodup hnod n m hn hm hne h

/-- **Provenance to a non-empty pre-slice entry (family):** a pruned rank `< k`
    comes from a non-empty relocated-pre-slice entry (not from an emptied rank,
    which would be green `< k`, contradicting `k ≤ domRank`). -/
lemma heuristicKNeverRedResProvenanceEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) (k : ℕ)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) :
    ∃ e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice, e.s.Nonempty ∧
      e.r = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r := by
  have hz_r_mem : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r ∈
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have htrack := consolidated_rank_tracking
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice _ hz_r_mem
  rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
  · exfalso
    have h_green : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r ∈
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice _).mpr ⟨hz_r_mem, h_rae⟩
    have hmemEv : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r
        ∈ s.eventsFam (heuristicFamily nba) nba x dec := by
      rw [RawState.eventsFam]
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      rw [hstd]
      exact h_green
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmemEv
    omega
  · exact ⟨e, he_mem, he_ne, he_r⟩

/-- **Relocated-pre-slice entries with the same set have the same rank
    (family).** -/
lemma heuristicRelocRankEqOfSetEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (e₀ e' : PreEntry Q)
    (he₀ : e₀ ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (he' : e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')

/-- **The survivor's set (family residual):** the group member `n'` of `z` is
    the survivor of the provenance entry `e`, so its set is `e.s`. -/
lemma heuristicKNeverRedResSurvivorSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) (k : ℕ)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k)
    (e : PreEntry Q) (he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (he_ne : e.s.Nonempty)
    (he_r : e.r = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s = e.s := by
  have hunique : ∀ e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e'.s = e.s → e'.r = e.r :=
    fun e' he' hs' => heuristicRelocRankEqOfSetEq nba s x i e e' he_mem he' hs' he_ne
  obtain ⟨ez, hez_mem, hez_s, hez_rle⟩ :=
    nonempty_entry_survives_prune_rank_le
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he_mem he_ne
  have hez_r : ez.r = e.r := by
    by_contra hne
    have hlt : ez.r < e.r := lt_of_le_of_ne hez_rle hne
    have h_rae : ez.r
        ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
            none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he_mem he_ne hunique ez.r
        ⟨ez, hez_mem, hez_s, rfl⟩ hne
    have hz_slice : ez.r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
      List.mem_map.mpr ⟨ez, by simpa [RawState.pruneCompFam] using hez_mem, rfl⟩
    have h_green : ez.r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice ez.r).mpr ⟨hz_slice, h_rae⟩
    have hmemEv : ez.r ∈ s.eventsFam (heuristicFamily nba) nba x dec := by
      rw [RawState.eventsFam]
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      rw [hstd]
      exact h_green
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmemEv
    have : ez.r < k := by rw [he_r] at hlt; exact lt_trans hlt hn'lt
    omega
  obtain ⟨n_z, hn_z, hn_z_eq⟩ := List.mem_iff_getElem.mp
    (show ez ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from hez_mem)
  have hnz_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_z]'hn_z).r = e.r := by
    rw [hn_z_eq]; exact hez_r
  have hsame : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r =
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_z]'hn_z).r :=
    (hnz_r.trans he_r).symm
  have hn_eq : n' = ⟨n_z, hn_z⟩ :=
    Fin.ext (heuristicPrunedSliceRankInj nba s x dec i n'.isLt hn_z hsame)
  have hz_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt) = ez := by
    rw [hn_eq]; exact hn_z_eq
  exact (congrArg PreEntry.s hz_eq).trans hez_s

/-- **Step pre-slice entry shape (family):** every entry is a left child with a
    fresh rank or a right child with its inherited rank. -/
lemma heuristicStepEntryShape [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice) :
    (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.leftChild nba (s.comps i) p x,
          s.poolSize + s.offset i + (p : ℕ)⟩)
    ∨ (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.rightChild nba (s.comps i) p x, ((s.comps i).rank p : ℕ)⟩) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have hpf : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
      = List.ofFn (fun (j : Fin ((s.comps i).arity * 2)) =>
          (⟨(s.comps i).stepSet nba x j,
            ((s.comps i).stepRank (s.offset i) s.stepPool hstepb j).val⟩ : PreEntry Q)) := by
    rw [RawState.stepCompFam, hstd]
    rfl
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj]
  by_cases hb : ((s.comps i).stepSplit j).2.val = 0
  · left
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_left nba (s.comps i) x hb,
      MComponent.stepRank_left (s.comps i) (s.offset i) s.stepPool hstepb hb]
  · right
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_right nba (s.comps i) x hb,
      MComponent.stepRank_right (s.comps i) (s.offset i) s.stepPool hstepb hb]

/-- **A rank-`< poolSize` step pre-slice entry is a right child (family).** -/
lemma heuristicStepEntryRightOfLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = MComponent.rightChild nba (s.comps i) p x ∧
      e.r = ((s.comps i).rank p : ℕ) := by
  rcases heuristicStepEntryShape nba s x i hstd e he with ⟨p, hpe⟩ | ⟨p, hpe⟩
  · exfalso
    rw [hpe] at hr
    change s.poolSize + s.offset i + (p : ℕ) < s.poolSize at hr
    omega
  · refine ⟨p, ?_, ?_⟩
    · rw [hpe]
    · rw [hpe]

/-- **Relocated-pre-slice rank `< poolSize` entries are right-child entries
    (family).** -/
lemma heuristicRelocRankLtPoolIsRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) ∧
      e.r = ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he
  rcases List.mem_append.mp he with he' | he'
  · obtain ⟨e0, he0, heeq⟩ := List.mem_map.mp he'
    rw [← heeq] at hr ⊢
    have hr0 : e0.r < s.poolSize := hr
    obtain ⟨p, hsp, hrp⟩ :=
      heuristicStepEntryRightOfLt nba s x i hstd e0 he0 hr0
    refine ⟨p, ?_, ?_⟩
    · simpa only [PreEntry.s] using
        congrArg (fun st => st \ s.WiFam (heuristicFamily nba) nba x i) hsp
    · simpa only [PreEntry.r] using hrp
  · rw [List.mem_singleton] at he'
    subst he'
    exfalso
    change s.stepPool + (i : ℕ) < s.poolSize at hr
    omega

/-- **Provenance assembly (family residual):** from the landing `z` with `< k`
    merged raw rank, produce the group member `n'` and the right-child index
    `j_z` — the ψ-image of a `< k` old-chain member. -/
lemma heuristicKNeverRedResProvenanceJz [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hpool : k ≤ s.poolSize)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_raw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r < k) :
    ∃ (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (j_z : Fin (s.comps i).arity),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ) ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s =
        (MComponent.rightChild nba (s.comps i) j_z x
          \ s.WiFam (heuristicFamily nba) nba x i) ∧
      (((s.comps i).rank j_z : ℕ)
        = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) := by
  obtain ⟨n', hn'grp, hn'r, hn'lt⟩ :=
    heuristicKNeverRedResGroupMem nba s x dec σs i k hm z hz_raw
  obtain ⟨e, he_mem, he_ne, he_r⟩ :=
    heuristicKNeverRedResProvenanceEntry nba s x dec i hstd k hkmin n' hn'lt
  have he_pool : e.r < s.poolSize := by
    rw [he_r]; exact lt_of_lt_of_le hn'lt hpool
  obtain ⟨j_z, he_s, hjz_r⟩ :=
    heuristicRelocRankLtPoolIsRightChild nba s x i hstd e he_mem he_pool
  have hz_set := heuristicKNeverRedResSurvivorSet nba s x dec i hstd k hkmin n' hn'lt e
    he_mem he_ne he_r
  exact ⟨n', j_z, hn'grp, by rw [hz_set]; exact he_s,
    by rw [← hjz_r, he_r, hn'r], hn'lt⟩

/-- **The slot-order endgame of the family k-never-red residual:** the residual
    slot `n_v` (set `= toPreSlice[t].s`, `t ≤ 2B+1`) sits strictly left of `n'`
    (set `= toPreSlice[2 j_z+1].s`, `2B+1 < 2 j_z+1` since `B < j_z`), so
    `grp n_v < z`, contradicting the landing `z ≤ grp n_v`. -/
lemma heuristicKNeverRedResSlotOrder [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hdom : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (B : Fin (s.comps i).arity) (t : ℕ)
    (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (htle : t ≤ 2 * (B : ℕ) + 1)
    (htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
    (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_le : (z : ℕ) ≤ (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'grp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ))
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k)
    (j_z : Fin (s.comps i).arity)
    (hjz_gt_B : (B : ℕ) < (j_z : ℕ))
    (hz_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s
      = MComponent.rightChild nba (s.comps i) j_z x
        \ s.WiFam (heuristicFamily nba) nba x i) :
    False := by
  have hdisj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 1 + 2 * (j_z : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j_z.isLt; omega
  have h21 : 1 + 2 * (j_z : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hset21 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s
      = MComponent.rightChild nba (s.comps i) j_z x
        \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [heuristicRelocEntryRight nba s x i hstd j_z hpos]
  have hne21 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s.Nonempty := by
    rw [hset21, ← hz_set]
    exact prune_keeps_nonempty _ _ (List.getElem_mem _)
  have hm_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[(n' : ℕ)]'n'.isLt).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s := by
    rw [hset21]; exact hz_set
  let cnt : ℕ → ℕ := fun n =>
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take n).filter
      (·.s.Nonempty)).length
  have hz_slot : (n' : ℕ) = cnt (1 + 2 * (j_z : ℕ)) :=
    prune_slice_slot_eq_filter_count _ hdisj _ h21 hne21 _ n'.isLt hm_s
  have hv_slot : (n_v : ℕ) = cnt t :=
    prune_slice_slot_eq_filter_count _ hdisj t ht htne _ hnv hset
  have hσ : cnt t < cnt (1 + 2 * (j_z : ℕ)) :=
    filter_nonempty_position_lt _ t _ ht h21 (by omega) htne
  rw [← hz_slot, ← hv_slot] at hσ
  have hnslt2 : n_v < (n' : ℕ) := by omega
  have hmono2 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).mono ⟨n_v, hnv⟩ n' (Nat.le_of_lt hnslt2)
  have hstrict : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ < (z : ℕ) := by
    rcases Nat.lt_or_ge ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩) (z : ℕ) with h | h
    · exact h
    · have hn'veq : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' := by omega
      have hsing := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single n'
        (lt_of_lt_of_le hn'lt hdom) ⟨n_v, hnv⟩ hn'veq
      exact absurd hsing (Nat.ne_of_lt hnslt2)
  exact (Nat.not_le.mpr hstrict) hz_le

/-- **Final rank equals merged rank below `k` (family),** given density. -/
lemma heuristicFinalCompRankEqMergedOfLtK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r < k) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r := by
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r = _
  exact rankShift_eq_of_dense
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (fun v hv => hdense v (lt_trans hv hg))

/-- **The family k-never-red residual kill:** a residual slot `n_v > n_s` with
    rank `≤ b` and set `= toPreSlice[t].s` (`t ≤ 2B+1`) is impossible. -/
lemma heuristicKNeverRedRes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hdom : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hpool : k ≤ s.poolSize)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_step3_4 : k ≤ b)
    (p_old p_new : List ℕ)
    (h_at' : p_old = RankTuple.rankProfile (s.comps i).toRankTuple
      ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩)
    (p_old_mi : b ∈ p_old)
    (h_prof_new : kcutLast k p_new = bnew)
    (h_at_i1 : p_new = RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
    (hcut_eq : kcut k p_new = kcut k p_old)
 :
    ∀ (t : ℕ) (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 2 * (B : ℕ) + 1)
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s), False := by
  intro t ht _htle _htne n_v hnv _hnslt _hrle _hset
  have huv := heuristicKNeverRedResGrpGtPos nba s x dec σs i k b bnew rho1 hm pos_i1
    n_s n_v hn_s hnv _hnslt hgrp_s _hrle h_hat_not hk_not_allRanks h_fact3 hrank_c h_meq h_step3_4
  have hbnd : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n_v, hnv⟩
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    have h3 := congrArg List.length
      (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
    omega
  have hrk := heuristicKNeverRedResGrpRankLt nba s x dec σs i k b hm n_v hnv _hrle
    h_hat_not hk_not_allRanks h_step3_4 hbnd
  have hprof_new_eq : kcutLast k p_new
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val := by
    change kcutLast k p_new ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r
    rw [h_prof_new, ← hrank_c]
    exact h_fact3
  obtain ⟨z, hz_mem, hz_le, hz_rk⟩ := heuristicKNeverRedLanding nba s x dec σs i k
    pos_i1 p_new p_new h_at_i1 hprof_new_eq rfl
    ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩ huv
    (by rw [h_prof_new, ← h_meq]; exact hrk)
  have hz_raw := heuristicMergedRankLtOfFinalRankLt nba s x dec σs i hdense z hz_rk
  obtain ⟨n', j_z, hn'grp, hz_set, hjz_rank_m, hn'lt⟩ :=
    heuristicKNeverRedResProvenanceJz nba s x dec σs i hstd k hm hdom hpool z hz_raw
  have hz_dense := heuristicFinalCompRankEqMergedOfLtK nba s x dec σs i hdense z hz_raw
  have hjz_rank : ((s.comps i).rank j_z : ℕ)
      = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val := by
    rw [hjz_rank_m, ← hz_dense]
  have hjz_prof : ((s.comps i).rank j_z : ℕ) ∈
      RankTuple.rankProfile (s.comps i).toRankTuple
        ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩ := by
    have hinc : (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1).Pairwise
          (· < ·) :=
      RankTuple.rankProfile_strictly_increasing
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) pos_i1
    have hz_in_cut : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val ∈
        kcut k (RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1) :=
      kcut_mem_lt (p := RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
        hinc hz_mem hz_rk
    rw [← h_at_i1] at hz_in_cut
    rw [hcut_eq, h_at'] at hz_in_cut
    have h1 := kcut_subset_self k _ _ hz_in_cut
    exact hjz_rank.symm ▸ h1
  have hjz_lt_k : ((s.comps i).rank j_z : ℕ) < k := by rw [hjz_rank]; exact hz_rk
  have hB_rank : ((s.comps i).rank B : ℕ) = b := by
    have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
        = (s.comps i).arity * 2 + 1 := by
      rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, hstd]
      simp [MComponent.step]
    have hpos : 1 + 2 * (B : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; have := B.isLt; omega
    have hentry := heuristicRelocEntryRight nba s x i hstd B hpos
    rw [← hB_r]
    exact (congrArg PreEntry.r hentry).symm
  have hjz_gt_B := heuristicKNeverRedResJzGtB (s.comps i).toRankTuple k b h_step3_4
    ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩ B j_z hB_rank (h_at' ▸ p_old_mi)
    hjz_prof hjz_lt_k
  exact heuristicKNeverRedResSlotOrder nba s x dec σs i hstd k hm hdom B t ht
    (by omega) _htne n_v hnv _hset z hz_le n' hn'grp hn'lt j_z hjz_gt_B hz_set

/-- **The family k-never-red tail:** given the residual proposition `h_res`,
    the case-2 proposition `h_case2`, and the run's successor entry `e*` with
    its slot, the mᵢ-entry at `1 + 2B` cannot exist. -/
lemma heuristicKNeverRedTail [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (h_case2 : ∀ (nE : ℕ)
      (hnE : nE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_hnEj : nE < 1 + 2 * (B : ℕ))
      (_hgetE : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[nE]'hnE) = e_star)
      (_hbetween : ∀ m, nE < m → m < 1 + 2 * (B : ℕ) →
        ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty)
      (_hemptyB : ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty), False)
    (h_res : ∀ (t : ℕ)
      (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s), False) :
    False := by
  have h_res3 := heuristicKNeverRedRes3 nba s x dec i b B hB_slot_lt n_s h_res e_star
    hne_star e_s he_s_s hn_s hn_s_eq hB_r
  by_cases hRCB : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty
  · obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
      nonempty_entry_survives_prune_rank_le
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
          1 + 2 * (B : ℕ)]'hB_slot_lt) (List.getElem_mem hB_slot_lt) hRCB
    obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp
      (show e_v ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from he_v_mem)
    have hv''_ord := heuristicKNeverRedTailOrd nba s x dec σs i k b bnew rho1
      pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hm h_rho_pruned_ns
      h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
      h_slot e_v he_v_set v'' hv''_lt hv''_eq hRCB
    have hrle'' :
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r ≤ b := by
      have h1 := he_v_rle
      have h2 := hB_r
      have h3 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r
          = e_v.r := by
        rw [hv''_eq]
      omega
    exact (h_res (1 + 2 * (B : ℕ)) hB_slot_lt (Nat.le_refl _) hRCB v'' hv''_lt hv''_ord hrle''
      (by rw [hv''_eq]; exact he_v_set)).elim
  · rcases h_slot with hE | hE
    · by_cases hbet : ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) →
          ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
            ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (2 * (p : ℕ)) h2p (by omega) hE hbet2 hRCB).elim
    · have hpb : (p : ℕ) < (B : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hpeq : (B : ℕ) = (p : ℕ) := by have h1 := hp_le; have h2 := hB_ge; omega
        have hE4 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            1 + 2 * (B : ℕ)]'hB_slot_lt) = e_star := by
          have hBp : B = p := Fin.ext hpeq
          subst hBp
          exact hE
        exact hRCB (by rw [hE4]; exact hne_star)
      by_cases hbet : ∃ m, 1 + 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (1 + 2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p1, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 1 + 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) →
          ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
            ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (1 + 2 * (p : ℕ)) h2p1 (by omega) hE hbet2 hRCB).elim

/-- **Profile facts (family `σ_lt_pool` stage 1):** the run's positions at times
    `m` and `m+1`, the global-profile equations, the boundary bound, and the cut
    stability. -/
lemma heuristicKNeverRedSigmaProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstable : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))) :
    ∃ (pos_i : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
      (pos_i1 : Fin ((heuristicRun nba dec σs w (N + (m + 1))).comps i).arity),
      heuristicProfileFrom nba dec σs w i N htrack m
        = RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos_i ∧
      heuristicProfileFrom nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + (m + 1))).comps i).toRankTuple pos_i1 ∧
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        ≤ (((heuristicRun nba dec σs w (N + (m + 1))).comps i).rank pos_i1).val) ∧
      kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)
        = kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  have hstate : N + (m + 1) = N + m + 1 := by omega
  obtain ⟨pos_i, _hidx, h_at⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
  obtain ⟨pos_i1, _hidx1, h_at1⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack (m + 1)
  refine ⟨pos_i, pos_i1, h_at, h_at1, ?_, ?_⟩
  · rw [h_at1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  · rw [kcutLast, kcutLast, hstable]

/-- **Rank-`k` relocated entries are empty when `domRank = k` and `k` is red
    (family).** -/
lemma heuristicRelocRankKEntryEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) (k : ℕ)
    (hdom_eq : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank = k)
    (hk_red : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    ∀ e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  have hdisj : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  change (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).domRank = k at hdom_eq
  change k ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).red at hk_red
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he hne
  have hle : e'.r ≤ k := by rw [hrk] at he'r_le; exact he'r_le
  have h_r_map : e'.r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).slice.map
      (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ :=
      (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k).mp hk_red
    exact h2 h_r_map
  · have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
        e''.s = e.s → e''.r = e.r := by
      intro e'' he'' hs''
      have heq := pairwise_set_entry_eq _ hdisj e e'' he he'' hne (hs''.symm)
      exact congrArg PreEntry.r heq.symm
    have h_rae : e'.r ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he hne h_uniq e'.r
        ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega

/-- **The rank-`k` entry (`e_k` construction, family σ_lt_pool part 1):** from
    `domRank = k` and `k ∈ red`, produce a rank-`k` relocated entry `e_k` — the
    right child of some `j₀`, with `e_k.r = rank j₀ = k`, which is empty. -/
lemma heuristicKNeverRedSigmaEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (k n : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hklt : k < (heuristicRun nba dec σs w n).poolSize)
    (hdom_eq : ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).domRank = k)
    (hk_red : k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).red) :
    ∃ (e_k : PreEntry Q) (j₀ : Fin ((heuristicRun nba dec σs w n).comps i).arity),
      e_k ∈ ((heuristicRun nba dec σs w n).relocCompFam
        (heuristicFamily nba) nba (w n) i).toPreSlice ∧
      (e_k.s = (MComponent.rightChild nba ((heuristicRun nba dec σs w n).comps i) j₀ (w n)
          \ (heuristicRun nba dec σs w n).WiFam (heuristicFamily nba) nba (w n) i)) ∧
      (e_k.r = (((heuristicRun nba dec σs w n).comps i).rank j₀ : ℕ)) ∧
      (e_k.r = k) ∧ ¬ e_k.s.Nonempty := by
  obtain ⟨h_hat, _⟩ := (red_iff ((heuristicRun nba dec σs w n).relocCompFam
    (heuristicFamily nba) nba (w n) i).toPreSlice k).mp hk_red
  obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ((heuristicRun nba dec σs w n).relocCompFam
    (heuristicFamily nba) nba (w n) i).toPreSlice k h_hat
  have he_k_pool : e_k.r < (heuristicRun nba dec σs w n).poolSize := by
    rw [hr_k]; exact hklt
  obtain ⟨j₀, hj₀s, hj₀r⟩ := heuristicRelocRankLtPoolIsRightChild nba
    (heuristicRun nba dec σs w n) (w n) i hstd e_k he_k he_k_pool
  have h_empty := heuristicRelocRankKEntryEmpty nba (heuristicRun nba dec σs w n) (w n)
    dec i k hdom_eq hk_red e_k he_k hr_k
  exact ⟨e_k, j₀, he_k, hj₀s, hj₀r, hr_k, h_empty⟩

/-- **Run successor lies in a step entry (family):** the run's position `pos` has
    index `idxOf (u (N+m))`, and the successor `u (N+m+1)` lies in `leftChild` or
    `rightChild` of a claimer `p ≤ pos`. -/
lemma heuristicSuccInStepEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (_hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∃ pos p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
      ((heuristicRun nba dec σs w (N + m)).comps i).idxOf (u (N + m)) = some pos ∧
      u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).sets pos ∧
      (p : ℕ) ≤ (pos : ℕ) ∧
      (u (N + m + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
        ∨ u (N + m + 1) ∈ MComponent.rightChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  let x := w (N + m)
  have h_rc_qt : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_rc_i := h_rc_qt
  rw [MComponent.mem_Qt] at h_rc_i
  obtain ⟨pos, hpos⟩ := h_rc_i
  have hidx : c.idxOf (u (N + m)) = some pos :=
    RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  have h_img_pos : u (N + m + 1) ∈ nba.setImage (c.sets pos) x := by
    rw [LTS.mem_setImage]; exact ⟨u (N + m), hpos, hrun (N + m)⟩
  have h_img_qt : u (N + m + 1) ∈ nba.setImage c.Qt x := by
    rw [LTS.mem_setImage]; exact ⟨u (N + m), h_rc_qt, hrun (N + m)⟩
  rw [← MComponent.reducedSucc_union_eq_image nba c x] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos : ℕ) := by
    by_contra hnot
    have hp_gt : (pos : ℕ) < (p : ℕ) := by omega
    have h_subset : c.sets pos ⊆ c.leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage (c.sets pos) x ⊆ nba.setImage (c.leftUnion p) x := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hpd := hp_reduced
    rw [MComponent.reducedSucc] at hpd
    exact absurd (h_img_sub h_img_pos) hpd.2
  refine ⟨pos, p, hidx, hpos, hp_le, ?_⟩
  by_cases hacc : u (N + m + 1) ∈ nba.accept
  · exact Or.inl ⟨hp_reduced, hacc⟩
  · exact Or.inr ⟨hp_reduced, hacc⟩

/-- **The run's successor entry (`e*` construction, family σ_lt_pool part 2):**
    the run's successor lies in a left/right child of some `p ≤ pos`; that
    child's relocated pre-slice entry `e*` is nonempty and contains the
    successor, and every pruned survivor of `e*`'s set has rank `> k`. -/
lemma heuristicKNeverRedSigmaEstar [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hnotMem : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r)) :
    ∃ (e_star : PreEntry Q) (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
      (pos : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity),
      e_star ∈ ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice ∧
      e_star.s.Nonempty ∧ (u (N + m + 1) ∈ e_star.s) ∧ ((p : ℕ) ≤ (pos : ℕ)) ∧
      (u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).sets pos) ∧
      ((∃ h : 2 * (p : ℕ) < ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice.length,
          ((heuristicRun nba dec σs w (N + m)).relocCompFam
            (heuristicFamily nba) nba (w (N + m)) i).toPreSlice[2 * (p : ℕ)]'h = e_star) ∨
       (∃ h : 1 + 2 * (p : ℕ) < ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice.length,
          ((heuristicRun nba dec σs w (N + m)).relocCompFam
            (heuristicFamily nba) nba (w (N + m)) i).toPreSlice[
              1 + 2 * (p : ℕ)]'h = e_star)) ∧
      (∀ e' ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice,
        e'.s = e_star.s → k < e'.r) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  obtain ⟨pos, p, _hidx, hpos_mem, hp_le, hp_lr⟩ :=
    heuristicSuccInStepEntry nba dec σs w i N m htrack hrun hprt
  have hprt' := hprt (N + m + 1) (by omega)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  rcases hp_lr with hL | hR
  · have hposL : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; dsimp only [s]; have := p.isLt; omega
    have hlenL : 2 * (p : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [MComponent.toPreSlice_length]; exact hposL
    let e_star : PreEntry Q :=
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'hlenL
    have he_s : e_star.s = (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
      rw [show e_star = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
          : PreEntry Q) from by
        simpa only [e_star] using heuristicRelocEntryLeft nba s x i hstd p hposL]
    have hnotW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hprt'
    have hmem : u (N + m + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hL, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (N + m + 1), hmem⟩
    have h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      heuristicKNeverRedSurvivorGt nba dec σs w i N m htrack hk hdense h34 hnotMem e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem hlenL, hs_ne, hmem, hp_le, hpos_mem,
      Or.inl ⟨hlenL, rfl⟩, h_gt⟩
  · have hposR : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; dsimp only [s]; have := p.isLt; omega
    have hlenR : 1 + 2 * (p : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [MComponent.toPreSlice_length]; exact hposR
    let e_star : PreEntry Q :=
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (p : ℕ)]'hlenR
    have he_s : e_star.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
      rw [show e_star = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
          : PreEntry Q) from by
        simpa only [e_star] using heuristicRelocEntryRight nba s x i hstd p hposR]
    have hnotW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hprt'
    have hmem : u (N + m + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hR, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (N + m + 1), hmem⟩
    have h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      heuristicKNeverRedSurvivorGt nba dec σs w i N m htrack hk hdense h34 hnotMem e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem hlenR, hs_ne, hmem, hp_le, hpos_mem,
      Or.inr ⟨hlenR, rfl⟩, h_gt⟩

/-- **Residual config (family σ_lt_pool stage 2a):** the run successor's
    survivor `e_s` at slot `n_s`, with `grp n_s = pos_i1`, the pruned-slice
    membership, and the `mᵢ` holder `B` on the old profile. -/
lemma heuristicKNeverRedSigmaResconfig [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (b : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (p_old : List ℕ)
    (h_at' : p_old = RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_mi_prof : b ∈ p_old)
    {rho : Q} (h_rho_i1 : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      pos_i1)
    (e_star : PreEntry Q)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hne_star : e_star.s.Nonempty) (h_rho_star : rho ∈ e_star.s) :
    ∃ (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (e_s : PreEntry Q),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s ∧
      e_s.s = e_star.s ∧
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ)) ∧
      (rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s) ∧
      ∃ (B : Fin (s.comps i).arity),
        ((s.comps i).rank B : ℕ) = b ∧ (pos_i : ℕ) ≤ (B : ℕ) := by
  obtain ⟨e_s, he_s_mem, he_s_s⟩ := nonempty_entry_survives_prune
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e_star he_star hne_star
  obtain ⟨n_s, hn_s, hn_s_eq⟩ := List.mem_iff_getElem.mp
    (show e_s ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from he_s_mem)
  have h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      n_s]'hn_s).s := by
    rw [hn_s_eq]; rw [he_s_s]; exact h_rho_star
  let g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩, by
      have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n_s, hn_s⟩
      have hmlen := congrArg List.length
        (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
      have h2 := mergeSlice_length (σs.choose
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      omega⟩
  have h_rho_merged : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g :=
    heuristicPrunedSlotMemFinalComp nba s x dec σs i hm n_s hn_s rho h_rho_pruned_ns
  have hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ) := by
    have hfin_eq : g = pos_i1 := by
      by_contra hne
      have hd := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint g pos_i1 hne
      rw [Set.disjoint_iff_inter_eq_empty] at hd
      have hmem : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g ∩
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets pos_i1 :=
        ⟨h_rho_merged, h_rho_i1⟩
      rw [hd] at hmem
      exact hmem
    exact congrArg Fin.val hfin_eq
  obtain ⟨B, hB_rank, hB_ge⟩ := RankTuple.rankProfile_mem_pos (s.comps i).toRankTuple pos_i b
    (by rw [← h_at']; exact h_mi_prof)
  exact ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, B, hB_rank, hB_ge⟩

/-- **Tail config (family σ_lt_pool stage 2b):** `hB_slot_lt`/`hB_r` (rank `b` at
    `1+2B`), the `finalComp` bound `hn_n`/`hrank_c`, and the drop `h_dropσ`. -/
lemma heuristicKNeverRedSigmaTailconfig [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k b rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (hs_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s)
    (B : Fin (s.comps i).arity)
    (hB_rank : ((s.comps i).rank B : ℕ) = b)
    (hrho1 : rho1 = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val) :
    (1 + 2 * (B : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) ∧
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (B : ℕ)]'(by
        rw [MComponent.toPreSlice_length, show
          (s.relocCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 + 1 from by
            rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
            simp only [standardComponentRule]
            change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
              = (s.comps i).arity * 2 + 1
            rw [RawState.stepCompFam, hstd]
            simp [MComponent.step]]; have := B.isLt; omega)).r = b) ∧
    ((pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) ∧
    (rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r) ∧
    (rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1) := by
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := B.isLt; omega
  have hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b := by
    have hpos : 1 + 2 * (B : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; have := B.isLt; omega
    have hentry := heuristicRelocEntryRight nba s x i hstd B hpos
    rw [← hB_rank]
    exact congrArg PreEntry.r hentry
  have hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    pos_i1.isLt
  have hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r := by
    rw [hrho1]
    rfl
  have hgrp_gt := heuristicKNeverRedGrpGt nba s x dec σs i k hm hk h_hat_not
    e_star h_gt n_s hn_s hs_set
  have hk_lt_merged : k < (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩).r := by
    obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩
    rw [hi''r]
    exact hgrp_gt i'' (hi''grp.trans (mergeSlotOf_val
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩))
  have hpos_val : (pos_i1 : ℕ) = (mergeSlotOf
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ) :=
    hgrp_s.symm.trans (mergeSlotOf_val _ _).symm
  have h_dropσ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 :=
    heuristicKNeverRedDropSigma nba s x dec σs i k hm n_s hn_s hk_not_allRanks
      hk_lt_merged pos_i1 hpos_val
  exact ⟨hB_slot_lt, hB_r, hn_n, hrank_c, by rw [hrho1]; exact h_dropσ⟩

/-- **`σ_lt_pool` assembly (family):** with `k < poolSize`, the config layer
    (`estar`/`ek`/`resconfig`/`tailconfig`) feeds the residual/tail killers,
    contradicting `k ∈ red`. -/
lemma heuristicKNeverRedSigmaLtPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hdom : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hstable : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hdense : ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h_hat_not : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs) :
    False := by
  classical
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have h_meq : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)
      = kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
    rw [kcutLast, kcutLast, hstable]
  have h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
    rw [← h_meq]; exact h_step3_4
  obtain ⟨e_star, p, pos_i, he_star, hne_star, h_rho_star, hp_le, hpos_mem, h_slot, h_gt⟩ :=
    heuristicKNeverRedSigmaEstar nba dec σs w i N m k htrack hrun hprt hstd hdom hdense h34
      h_hat_not
  obtain ⟨hq_succ, heq_succ⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hq_qt : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    have hqt : u (N + m + 1)
        ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt := by
      simpa only [s, x, heuristicRun_succ] using htrack (N + m + 1) (by omega)
    simpa only [RawState.finalStepFam] using hqt
  have hq_qt' : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := hq_qt
  rw [MComponent.mem_Qt] at hq_qt
  obtain ⟨pos_i1, hpos_i1⟩ := hq_qt
  have hidx_i1 : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).idxOf
      (u (N + m + 1)) = some pos_i1 :=
    RankTuple.idxOf_eq_some_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hpos_i1
  have heq_succ' : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (u (N + m + 1)) hq_qt' := by
    simpa only [RawState.finalStepFam] using heq_succ
  have h_at_i1 : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 := by
    rw [heq_succ']
    exact RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      (u (N + m + 1)) hq_qt' pos_i1 hpos_i1
  have h_rho_i1 : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets pos_i1 := hpos_i1
  have h_at' : heuristicProfileFrom nba dec σs w i N htrack m
      = RankTuple.rankProfile (s.comps i).toRankTuple pos_i := by
    unfold heuristicProfileFrom
    exact RankTuple.rankProfileOf_eq_of_mem (c := (s.comps i).toRankTuple)
      (u (N + m)) _ pos_i hpos_mem
  have h_fact3 : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val := by
    rw [h_at_i1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  have h_mi_prof : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) ∈
      heuristicProfileFrom nba dec σs w i N htrack m := by
    have hne : kcut k (heuristicProfileFrom nba dec σs w i N htrack m) ≠ [] := by
      obtain ⟨q, _hidxq, hq⟩ := heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
      rw [hq]
      have hne_prof : ((s.comps i).rankProfile q) ≠ [] := by
        intro hnil
        have h := RankTuple.rankProfile_nonempty (s.comps i).toRankTuple q
        rw [hnil] at h
        exact Nat.not_succ_le_zero 0 h
      exact kcut_ne_nil_of_ne_nil hne_prof
    have hmem : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) ∈
        kcut k (heuristicProfileFrom nba dec σs w i N htrack m) := by
      rw [kcutLast]
      cases hgl : (kcut k (heuristicProfileFrom nba dec σs w i N htrack m)).getLast? with
      | none => exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
      | some y => exact List.mem_of_getLast? hgl
    exact kcut_subset_self k _ _ hmem
  obtain ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, B, hB_rank, hB_ge⟩ :=
    heuristicKNeverRedSigmaResconfig nba s x dec σs i
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)) hm pos_i pos_i1
      (heuristicProfileFrom nba dec σs w i N htrack m) h_at' h_mi_prof
      h_rho_i1 e_star he_star hne_star h_rho_star
  have hs_set :
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s := by
    rw [hn_s_eq]; exact he_s_s
  obtain ⟨hB_slot_lt, hB_r, hn_n, hrank_c, h_dropσ⟩ :=
    heuristicKNeverRedSigmaTailconfig nba s x dec σs i hstd k
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      hm hdom h_hat_not n_s hn_s pos_i1 hgrp_s hk_not_allRanks e_star h_gt hs_set B hB_rank rfl
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have h2p1 : 1 + 2 * (p : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have h_slot' :
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star := by
    rcases h_slot with ⟨h, hEq⟩ | ⟨h, hEq⟩
    · exact Or.inl hEq
    · exact Or.inr hEq
  have hgrp_gt := heuristicKNeverRedGrpGt nba s x dec σs i k hm hdom h_hat_not
    e_star h_gt n_s hn_s hs_set
  have h_case2 := heuristicKNeverRedCase2 nba s x dec σs i k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    n_s hn_s e_star hne_star h_rho_star h_rho_pruned_ns hm hgrp_gt B hB_slot_lt hB_r
    h_fact3 h_meq h_dropσ
  have h_res := heuristicKNeverRedRes nba s x dec σs i hstd k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    hm hdom hpool hdense pos_i1 n_s hn_s B hB_slot_lt hB_r pos_i hB_ge hrank_c
    h_fact3 h_meq hgrp_s h_hat_not hk_not_allRanks h_step3_4
    (heuristicProfileFrom nba dec σs w i N htrack m)
    (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) h_at' h_mi_prof rfl h_at_i1
    hstable.symm
  exact heuristicKNeverRedTail nba s x dec σs i k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    hm pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star h_rho_pruned_ns
    h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
    h_slot' h_case2 (fun t ht htle htne n_v hnv hnslt hrle hset =>
      h_res t ht (by omega) htne n_v hnv hnslt hrle hset)

/-- **`k_never_redσ` (family wrapper):** for every `m ≥ i₀`, `k` cannot be a red
    rank of the pruned step. Case `k = poolSize` dies via `kcutLast < k`; case
    `k < poolSize` is `heuristicKNeverRedSigmaLtPool`. -/
lemma heuristicKNeverRedSigma [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N i₀ k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm_ev : ∀ m ≥ i₀,
      0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hstable_ev : ∀ m ≥ i₀, Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hpool_ev : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4_ev : ∀ m ≥ i₀,
      k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hdense_ev : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hdom_mK_ev : ∀ m ≥ i₀,
      k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec) :
    ∀ m ≥ i₀,
      ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).domRank = k →
      k ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).red → False := by
  intro m hm hdom_eq hk_red
  by_cases hkpool : k = (heuristicRun nba dec σs w (N + m)).poolSize
  · exfalso
    obtain ⟨pos_i, _hidx, h_at'⟩ :=
      heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
    have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
      rw [h_at']
      have hri :
          (((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple.rank pos_i : ℕ) < k := by
        rw [hkpool]; exact Fin.isLt _
      exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
        (c := ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple) pos_i hri
    have h34 := h_step3_4_ev m hm
    omega
  · have hklt : k < (heuristicRun nba dec σs w (N + m)).poolSize := by
      have := hpool_ev m hm; omega
    have h_hat_not : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r) :=
      ((red_iff (dec := dec) ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice k).mp hk_red).2
    have hk_not_allRanks : k ∉ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs :=
      heuristicPrunedRedNotMemAllRanks nba (heuristicRun nba dec σs w (N + m))
        (w (N + m)) dec σs hk_red
    exact heuristicKNeverRedSigmaLtPool nba dec σs w i N m k htrack hrun hprt hstd
      (hm_ev m hm) (hdom_mK_ev m hm) (hpool_ev m hm) (h_step3_4_ev m hm)
      (hstable_ev m hm) (hdense_ev m hm) h_hat_not hk_not_allRanks

/-- **Global `k`-never-red engine (family):** a red event in any tuple disappears
    from `allRanks`; rank disjointness excludes it from the run tuple's pruned
    slice, so the σ engine applies to the run profile. -/
lemma heuristicKNeverRedGlobal [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N i₀ k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm_ev : ∀ m ≥ i₀,
      0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hstable_ev : ∀ m ≥ i₀, Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hpool_ev : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4_ev : ∀ m ≥ i₀,
      k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hdense_ev : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hdom_mK_ev : ∀ m ≥ i₀,
      k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec) :
    ∀ m ≥ i₀,
      k ∉ (heuristicRun nba dec σs w (N + m)).redFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
  intro m hm hred
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  rw [heuristicRedFam] at hred
  obtain ⟨j, hredj⟩ := hred
  have h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
    intro hmem
    have hreloc :=
      prune_slice_ranks_subset (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) k hmem
    by_cases hji : j = i
    · subst j
      exact (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) k).mp hredj |>.2 hmem
    · exact heuristicPrunedRedNotMemOfRelocMem nba s x dec (Ne.symm hji) hreloc hredj
  exact heuristicKNeverRedSigmaLtPool nba dec σs w i N m k htrack hrun hprt hstd
    (hm_ev m hm) (hdom_mK_ev m hm) (hpool_ev m hm) (h_step3_4_ev m hm)
    (hstable_ev m hm) (hdense_ev m hm) h_hat_not
    (heuristicPrunedRedNotMemAllRanks nba s x dec σs hredj)

/-- **Global never-red pack from the pool bound (family):** the pool bound
    supplies density, profile stabilization, Step 3/4, and the global
    never-red engine. -/
lemma rawOffsetNatOf_eq_sum {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) :
    ∀ (n : ℕ) (hn : n ≤ σ.m),
      rawOffsetNatOf comps n hn
        = ∑ i : Fin n, (comps ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).arity
  | 0, _ => by simp [rawOffsetNatOf]
  | n + 1, h => by
    rw [rawOffsetNatOf, rawOffsetNatOf_eq_sum comps n (Nat.le_of_succ_le h)]
    rw [Fin.sum_univ_castSucc]
    simp

/-- **Total arity bound from disjointness and the responsibility partition.**
    If every set of every component is nonempty and each component's tracked
    set lies in its responsibility set, the total arity is at most `|Q|`. -/
lemma totalArityLeCardOfSets [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba))
    (hne : ∀ i j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ i, (s.comps i).Qt ⊆ (extSetup nba).prt i) :
    s.totalArity ≤ Fintype.card Q := by
  classical
  let q : (Σ i : Fin (extSetup nba).m, Fin ((s.comps i).arity)) → Q :=
    fun p => Classical.choose (hne p.1 p.2)
  have hq : ∀ p, q p ∈ (s.comps p.1).sets p.2 :=
    fun p => Classical.choose_spec (hne p.1 p.2)
  have hinj : Function.Injective q := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hEq
    have hii : i = i' := by
      by_contra hne
      have h1 : q ⟨i, j⟩ ∈ (extSetup nba).prt i :=
        hsub i (Set.mem_iUnion.mpr ⟨j, hq ⟨i, j⟩⟩)
      have h2 : q ⟨i, j⟩ ∈ (extSetup nba).prt i' :=
        hEq ▸ hsub i' (Set.mem_iUnion.mpr ⟨j', hq ⟨i', j'⟩⟩)
      exact Set.disjoint_left.mp ((extSetup nba).prt_disjoint i i' hne) h1 h2
    refine Sigma.ext hii ?_
    cases hii
    have hq1 : q ⟨i, j⟩ ∈ (s.comps i).sets j := hq ⟨i, j⟩
    have hq2 : q ⟨i, j⟩ ∈ (s.comps i).sets j' := hEq ▸ hq ⟨i, j'⟩
    have hjj : j = j' := by
      by_contra hne
      exact Set.disjoint_left.mp ((s.comps i).disjoint j j' hne) hq1 hq2
    exact heq_of_eq hjj
  have hcard : (Finset.univ.image q).card
      = Fintype.card (Σ i : Fin (extSetup nba).m, Fin ((s.comps i).arity)) :=
    Finset.card_image_of_injective _ hinj
  have hle : (Finset.univ.image q).card ≤ Fintype.card Q := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have htot : Fintype.card (Σ i : Fin (extSetup nba).m, Fin ((s.comps i).arity))
      = s.totalArity := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [RawState.totalArity, RawState.rawOffsetNat,
      rawOffsetNatOf_eq_sum s.comps (extSetup nba).m le_rfl]
  omega

/-- **Along the heuristic run (from step 1 on), the total arity is at most
    `|Q|`,** because all sets are nonempty and lie in the disjoint responsibility
    sets. -/
lemma mergedEntrySetNonempty {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hne : ∀ e ∈ ps, e.s.Nonempty) (j : Fin (σ.grpMax + 1)) :
    (mergedEntry ps σ j).s.Nonempty := by
  obtain ⟨i, hi⟩ := σ.grp_surj (j : ℕ) (Nat.lt_succ_iff.mp j.isLt)
  refine Set.Nonempty.mono ?_ (hne _ (List.getElem_mem i.isLt))
  intro q hq
  exact (mem_mergedEntry_s σ j q).mpr ⟨i, hi, hq⟩

/-- **Family final-component sets are nonempty.** -/
lemma finalCompCFamSetsNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (j : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j).Nonempty := by
  classical
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    by_contra h0
    have hnil : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam
      rw [dite_eq_right h0]
    have hjlen : (j : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := j.isLt
    rw [hnil] at hjlen
    simp at hjlen
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgrp : (j : ℕ) < σm.grpMax + 1 := by
    rw [← mergeSlice_length σm, ← hms]
    exact j.isLt
  set j' : Fin (σm.grpMax + 1) := ⟨(j : ℕ), hgrp⟩ with hj'
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get j
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm)[
          (j : ℕ)]'(by rw [mergeSlice_length]; exact hgrp) :=
    List.getElem_of_eq hms j.isLt
  have hsets : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).s := rfl
  rw [hsets, hget]
  rw [mergeSlice_getElem σm j' (by rw [mergeSlice_length]; exact hgrp)]
  exact mergedEntrySetNonempty σm (fun e he => prune_keeps_nonempty _ e he) j'

lemma heuristicRun_totalArity_le_card [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, 1 ≤ n → (heuristicRun nba dec σs w n).totalArity ≤ Fintype.card Q := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let s := heuristicRun nba dec σs w (k + 1)
  have hs : s = (heuristicRun nba dec σs w k).finalStepFam (heuristicFamily nba)
      nba (w k) dec σs := heuristicRun_succ nba dec σs w k
  have hne : ∀ i j, ((s.comps i).sets j).Nonempty := by
    intro i j
    exact finalCompCFamSetsNonempty nba (heuristicRun nba dec σs w k) (w k) dec σs i j
  have hsub : ∀ i, (s.comps i).Qt ⊆ (extSetup nba).prt i := by
    intro i
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (k + 1)
  have := totalArityLeCardOfSets nba s hne hsub
  simpa only [s] using this

/-- **Along the heuristic run, `stepPool = 2 * totalArity`.** -/
lemma heuristicRun_stepPool_eq_two_totalArity [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, (heuristicRun nba dec σs w n).stepPool
      = 2 * (heuristicRun nba dec σs w n).totalArity := by
  intro n
  induction n with
  | zero =>
    have htot : (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)).totalArity
        = (extSetup nba).m := by
      rw [RawState.totalArity, RawState.rawOffsetNat, rawOffsetNatOf_eq_sum]
      simp [RawState.initFam]
    rw [heuristicRun_zero]
    change (extSetup nba).m + (extSetup nba).m
      = 2 * (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)).totalArity
    rw [htot]
    ring
  | succ n ih =>
    rw [heuristicRun_succ]
    rw [show ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
        nba (w n) dec σs).stepPool
        = ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
            nba (w n) dec σs).poolSize
          + ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
              nba (w n) dec σs).totalArity from rfl]
    rw [finalStepFam_poolSize_eq_totalArity]
    ring

/-- **Merged entries are nonempty** when all pre-slice entries are. -/
lemma heuristicKNeverRedGlobalPackOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hM : 1 ≤ M)
    (hk : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ m in Filter.atTop,
      k ∉ (heuristicRun nba dec σs w (N + m)).redFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
  have hkbound : k < 2 * Fintype.card Q + 1 := by
    have hkM := hpool M le_rfl
    have harity := heuristicRun_totalArity_le_card nba dec σs w (N + M) (by omega)
    have hpoolEq : (heuristicRun nba dec σs w (N + M)).poolSize
        = (heuristicRun nba dec σs w (N + M)).totalArity := by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w (N + M)
    omega
  have hkdom : ∀ m ≥ M, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank := by
    intro m hm
    have hne : 0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length :=
      heuristicStepRegimeHlenFrom nba dec σs w i N (N + m) (by omega) htrack hprt hrun
    by_cases hA : pruneA ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice = []
    · have hdr : ((heuristicRun nba dec σs w (N + m)).pruneCompFam
          (heuristicFamily nba) nba (w (N + m)) dec i).domRank = 2 * Fintype.card Q + 1 := by
        change (prune ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice).domRank = _
        rw [prune_domRank', hA]
        rfl
      rw [hdr]; omega
    · exact le_trans (hk m hm)
        (mKFam_le_pruneDomRankOfStandard nba _ (w (N + m)) dec i hstd hA)
  have hdense : ∀ m ≥ M, ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs := by
    intro m hm v hv
    have hnotEv : ∀ w' : ℕ, w' < k → w' ∉ (heuristicRun nba dec σs w (N + m)).eventsFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
      intro w' hw' hmem
      have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec hmem
      have := hk m hm
      omega
    have hpoolEq : (heuristicRun nba dec σs w (N + m)).poolSize
        = (heuristicRun nba dec σs w (N + m)).totalArity := by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w (N + m)
    exact heuristicAllRanksDenseBelowOfPool nba _ (w (N + m)) dec σs hpoolEq
      (hpool m hm) (hk m hm) hnotEv v hv
  obtain ⟨i₁, hstab⟩ := heuristicProfileStabilizesOfMinEvent nba dec σs w i N
    htrack hrun hprt hstd k M hk hkdom
  have h34 : ∀ m ≥ max i₁ M, k ≤ kcutLast k
      (heuristicProfileFrom nba dec σs w i N htrack m) :=
    heuristicStep34OfPool nba dec σs w i N htrack hrun hprt hstd
      (fun m => by
        simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
          nba dec σs w (N + m))
      (fun m => by
        simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
          nba dec σs w (N + m))
      k (max i₁ M) (fun m hm => hstab m (by omega)) (fun m hm => hk m (by omega))
      (fun m hm => hkdom m (by omega)) (fun m hm => hpool m (by omega)) hinf
  set i₀ := max i₁ M
  have kill := heuristicKNeverRedGlobal nba dec σs w i N i₀ k htrack hrun hprt hstd
    (fun m _ => heuristicStepRegimeHlenFrom nba dec σs w i N (N + m) (by omega) htrack hprt hrun)
    (fun m hm => hstab m (by omega))
    (fun m hm => hpool m (by omega)) (fun m hm => h34 m (by omega))
    (fun m hm => hdense m (by omega)) (fun m hm => hk m (by omega))
  exact Filter.eventually_atTop.mpr ⟨i₀, kill⟩

/-- **Weak `hnred` from the global pack (family):** global red elimination is
    stronger than the required implication at `mKFam = k`. -/
lemma heuristicHnredOfPack [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hM : 1 ≤ M)
    (hk : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ m in Filter.atTop,
      (heuristicRun nba dec σs w (N + m)).mKFam
          (heuristicFamily nba) nba (w (N + m)) dec = k →
        (heuristicRun nba dec σs w (N + m)).mKFam
            (heuristicFamily nba) nba (w (N + m)) dec
          ∉ (heuristicRun nba dec σs w (N + m)).redFam
            (heuristicFamily nba) nba (w (N + m)) dec := by
  filter_upwards [heuristicKNeverRedGlobalPackOfPool nba dec σs w i N M k htrack hrun hprt
    hstd hM hk hpool hinf] with m hm
  intro hmk
  rw [hmk]
  exact hm

/-- **Eventual pool bound (family):** the minimal event rank is eventually below
    the run pool size, obtained from the frozen-cut stabilization and Step 3/4. -/
lemma heuristicEventuallyPoolSizeGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hM : 1 ≤ M)
    (hkmin : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ M', ∀ m ≥ M', k ≤ (heuristicRun nba dec σs w (N + m)).poolSize := by
  classical
  let N₀ := N + M
  have hM0 : 1 ≤ N₀ := by omega
  have hkmin_abs : ∀ n ≥ N₀, k ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec := by
    intro n hn
    have h := hkmin (n - N) (by omega)
    rwa [show N + (n - N) = n from by omega] at h
  have hnotEv_abs : ∀ n ≥ N₀, ∀ v : ℕ, v < k →
      v ∉ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
    intro n hn v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec hmem
    have := hkmin_abs n hn
    omega
  obtain ⟨M₀, hstab₀⟩ := heuristicFrozenCountStabilizes nba dec σs w N₀ hkmin_abs hnotEv_abs
  let Mabs := max M₀ N₀
  have hstab : ∀ n ≥ Mabs,
      rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k
        = rankShift ((heuristicRun nba dec σs w (n + 1)).allRanksFam
            (heuristicFamily nba) nba (w (n + 1)) dec σs) k :=
    fun n hn => hstab₀ n (le_trans (le_max_left _ _) hn)
  let Kloc : ℕ → ℕ := fun n =>
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
  let K := Kloc Mabs
  have hKconst : ∀ t, Kloc (Mabs + t) = K := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : Kloc (Mabs + t + 1) = Kloc (Mabs + t) := (hstab (Mabs + t) (by omega)).symm
      change Kloc (Mabs + t + 1) = K
      rw [h2, ih]
  have hK_le_pool : K ≤ (heuristicRun nba dec σs w (Mabs + 1)).poolSize :=
    heuristicFrozenCutLeSuccPool nba dec σs w Mabs k
  have hK_le_card : K ≤ Fintype.card Q := by
    have h1 : (heuristicRun nba dec σs w (Mabs + 1)).poolSize
        = (heuristicRun nba dec σs w (Mabs + 1)).totalArity := by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w (Mabs + 1)
    have h2 := heuristicRun_totalArity_le_card nba dec σs w (Mabs + 1) (by omega)
    omega
  have hK_le_k : K ≤ k := by
    have h := rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba
        (heuristicRun nba dec σs w Mabs) (w Mabs) dec σs) k
    simpa only [K, Kloc] using h
  have hKdom_abs : ∀ n ≥ N₀,
      rankShift ((heuristicRun nba dec σs w Mabs).allRanksFam
          (heuristicFamily nba) nba (w Mabs) dec σs) k
        ≤ ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i).domRank := by
    intro n hn
    by_cases hA : pruneA ((heuristicRun nba dec σs w n).relocCompFam
        (heuristicFamily nba) nba (w n) i).toPreSlice = []
    · have hdr : ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i).domRank = 2 * Fintype.card Q + 1 := by
        change (prune ((heuristicRun nba dec σs w n).relocCompFam
          (heuristicFamily nba) nba (w n) i).toPreSlice).domRank = _
        rw [prune_domRank', hA]
        rfl
      rw [hdr]
      change K ≤ 2 * Fintype.card Q + 1
      omega
    · have hle : (heuristicRun nba dec σs w n).mKFam
          (heuristicFamily nba) nba (w n) dec
          ≤ ((heuristicRun nba dec σs w n).pruneCompFam
              (heuristicFamily nba) nba (w n) dec i).domRank :=
        mKFam_le_pruneDomRankOfStandard nba _ (w n) dec i hstd hA
      change K ≤ _
      exact le_trans hK_le_k (le_trans (hkmin_abs n hn) hle)
  have htrack' : ∀ n ≥ Mabs + 1,
      u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt :=
    fun n hn => htrack n (by omega)
  have hprt' : ∀ n ≥ Mabs + 1, u n ∈ (extSetup nba).prt i :=
    fun n hn => hprt n (by omega)
  have hMN : N₀ ≤ Mabs + 1 := by omega
  obtain ⟨i₀, hstableK⟩ := heuristicProfileStabilizesAtFrozenCut nba dec σs w i N₀ Mabs
    (fun n hn => htrack n (by omega)) hrun (fun n hn => hprt n (by omega)) hstd
    hkmin_abs hKdom_abs hstab hMN
  have hkK : ∀ m ≥ i₀, K ≤ (heuristicRun nba dec σs w ((Mabs + 1) + m)).mKFam
      (heuristicFamily nba) nba (w ((Mabs + 1) + m)) dec := by
    intro m _
    exact le_trans hK_le_k (hkmin_abs ((Mabs + 1) + m) (by omega))
  have hdomK : ∀ m ≥ i₀, K ≤ ((heuristicRun nba dec σs w ((Mabs + 1) + m)).pruneCompFam
      (heuristicFamily nba) nba (w ((Mabs + 1) + m)) dec i).domRank := by
    intro m _
    exact hKdom_abs ((Mabs + 1) + m) (by omega)
  have hpoolK : ∀ m ≥ i₀, K ≤ (heuristicRun nba dec σs w ((Mabs + 1) + m)).poolSize := by
    intro m _
    have hcut := heuristicFrozenCutLeSuccPool nba dec σs w (Mabs + m) k
    change Kloc (Mabs + m) ≤ (heuristicRun nba dec σs w (Mabs + m + 1)).poolSize at hcut
    rw [hKconst m] at hcut
    simpa only [show Mabs + m + 1 = (Mabs + 1) + m from by omega] using hcut
  have h34 := heuristicStep34OfPool nba dec σs w i (Mabs + 1) htrack' hrun hprt' hstd
    (fun m => by
      simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
        nba dec σs w ((Mabs + 1) + m))
    (fun m => by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w ((Mabs + 1) + m))
    K i₀ hstableK hkK hdomK hpoolK hinf
  refine ⟨max (N + max M (Mabs + 1 + i₀)) (Mabs + 1), fun m' hm' => ?_⟩
  let n := N + m'
  have hnMabs : Mabs ≤ n := by omega
  by_contra hnot
  have hlt : (heuristicRun nba dec σs w n).poolSize < k := Nat.lt_of_not_le hnot
  have hnN₀ : N₀ ≤ n := by omega
  have hKn : Kloc n = K := by
    conv_lhs => rw [show n = Mabs + (n - Mabs) from by omega]
    exact hKconst (n - Mabs)
  have hcount : (heuristicRun nba dec σs w n).poolSize ≤ Kloc n := by
    let s := heuristicRun nba dec σs w n
    let L := s.allRanksFam (heuristicFamily nba) nba (w n) dec σs
    have hnod : L.Nodup := RawState.allRanksFam_nodup (heuristicFamily nba) nba s (w n) dec σs
    have hsub : Finset.range s.poolSize ⊆ (L.filter (· < k)).toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      have hklt' : s.poolSize < k := by simpa only [s] using hlt
      have hvk : v < k := by omega
      have hpoolEq : s.poolSize = s.totalArity := by
        dsimp only [s]
        exact runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
      have hcur := currentRanks_dense s hpoolEq v hv
      rw [RawState.currentRanks, List.mem_flatten] at hcur
      obtain ⟨l, hl, hvl⟩ := hcur
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      rw [List.mem_map] at hvl
      obtain ⟨e, he, her⟩ := hvl
      obtain ⟨jj, hjj, hje⟩ := List.mem_iff_getElem.mp he
      let jf : Fin (s.comps j).arity := ⟨jj, by rwa [MComponent.toPreSlice_length] at hjj⟩
      have hjrank : ((s.comps j).rank jf).val = v := by
        rw [← her, ← hje, toPreSlice_getElem]
      have hjlt : ((s.comps j).rank jf).val < k := by rw [hjrank]; exact hvk
      have hmemL := heuristicCompRankMemAllRanks nba s (w n) dec σs j
        (hkmin_abs n hnN₀) (hnotEv_abs n hnN₀) jf hjlt
      have hmemL' : v ∈ s.allRanksFam (heuristicFamily nba) nba (w n) dec σs := by
        rw [← hjrank]
        exact hmemL
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨by simpa only [L] using hmemL', decide_eq_true hvk⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup (hnod.filter _)] at hcard
    simpa only [rankShift, L, Kloc] using hcard
  have hKge : (heuristicRun nba dec σs w n).poolSize ≤ K := by
    rw [← hKn]; exact hcount
  let p := n - (Mabs + 1)
  have hp_ge : i₀ ≤ p := by omega
  have hstate : (Mabs + 1) + p = n := by omega
  have h34n : K ≤ kcutLast K (heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p) := by
    have h := h34 p hp_ge
    simpa only [hstate] using h
  have hbound : kcutLast K (heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p) < K := by
    obtain ⟨pos, _hidx, heq⟩ :=
      heuristicProfileFrom_eq_rankProfile nba dec σs w i (Mabs + 1) htrack' p
    have hpne : heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p ≠ [] := by
      rw [heq]
      intro hnil
      have h := RankTuple.rankProfile_nonempty
        ((heuristicRun nba dec σs w ((Mabs + 1) + p)).comps i).toRankTuple pos
      rw [hnil] at h
      exact Nat.not_succ_le_zero 0 h
    have hforall : ∀ x ∈ heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p, x < K := by
      intro x hx
      rw [heq] at hx
      have hxlt : x < (heuristicRun nba dec σs w ((Mabs + 1) + p)).poolSize :=
        RankTuple.rankProfile_elements_lt_poolSize
          ((heuristicRun nba dec σs w ((Mabs + 1) + p)).comps i).toRankTuple pos x hx
      rw [hstate] at hxlt
      omega
    have hKpos : 0 < K := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hpne
      have := hforall x hx
      omega
    have hle := kcutLast_le_of_forall_le (k := K) (K - 1) (fun x hx => by
      have := hforall x hx
      omega)
    omega
  omega

/-- **Standard-tuple sound analysis (family):** an accepting run tracked in a
    standard-rule tuple from `N` yields `TailSoundFam`. -/
lemma heuristicSoundAnalysisOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt) :
    TailSoundFam (heuristicFamily nba) nba dec σs w i N := by
  obtain ⟨k, _hkbound, hdom_all, hhits⟩ := heuristicExistsMKFamEvent nba dec σs w
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hdom_all
  let M := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  have hkmin : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec := by
    intro m hm
    exact hM₀ (N + m) (by have := le_max_right 1 M₀; omega)
  have hinf' : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N'
    obtain ⟨n, hn, hacc⟩ := hinf (N' + 1)
    refine ⟨n - 1, by omega, ?_⟩
    have hidx : n - 1 + 1 = n := by omega
    rwa [hidx]
  obtain ⟨Mpool, hpool⟩ := heuristicEventuallyPoolSizeGe nba dec σs w i N M k
    htrack hrun hprt hstd hM hkmin hinf'
  let Mbig := max M Mpool
  have hMbig : 1 ≤ Mbig := le_trans hM (le_max_left _ _)
  have hkminBig : ∀ m ≥ Mbig, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec :=
    fun m hm => hkmin m (by have := le_max_left M Mpool; omega)
  have hpoolBig : ∀ m ≥ Mbig, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize :=
    fun m hm => hpool m (by have := le_max_right M Mpool; omega)
  have hnred := heuristicHnredOfPack nba dec σs w i N Mbig k htrack hrun hprt hstd hMbig
    hkminBig hpoolBig hinf'
  have hpoolEv : ∀ᶠ m in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w (N + m)).poolSize :=
    Filter.eventually_atTop.2 ⟨Mpool, hpool⟩
  have hev : ∀ᶠ m in Filter.atTop,
      (heuristicRun nba dec σs w (N + m)).mKFam (heuristicFamily nba) nba (w (N + m)) dec = k →
      k ∈ (heuristicRun nba dec σs w (N + m)).eventsFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
    filter_upwards [hpoolEv] with m hp hmk
    have hle : (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec ≤ k := le_of_eq hmk
    have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
        ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
      simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
        nba dec σs w (N + m)
    have hR : k < (heuristicRun nba dec σs w (N + m)).stepPool
        + (extSetup nba).m + 1 := by omega
    have hmem := mKFam_mem_events_of_le (heuristicFamily nba) nba
      (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec hle hR
    rwa [hmk] at hmem
  have hgreen : ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.eventually_atTop] at hnred hev ⊢
    obtain ⟨M₁, hM₁⟩ := hnred
    obtain ⟨M₂, hM₂⟩ := hev
    refine ⟨N + max M₁ M₂, fun n hn hmk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
    have hm1 : M₁ ≤ m := by omega
    have hm2 : M₂ ≤ m := by omega
    have hmem := hM₂ m hm2 hmk
    rw [RawState.eventsFam, Set.mem_union] at hmem
    rcases hmem with hg | hr
    · exact hg
    · have hnr := hM₁ m hm1 hmk
      rw [hmk] at hnr
      exact absurd hr hnr
  exact heuristicTailSoundFamOfEventGreen nba dec σs w i N hstart hrun hinf htrack k
    hdom_all hhits hgreen

/-- **Full sound analysis (family):** every accepting NBA run yields a
    `TailSoundFam` in the tuple containing its terminal SCC, dispatched by the
    SCC heuristic. -/
lemma heuristicSoundAnalysisAll [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept) :
    ∃ (i : Fin (extSetup nba).m) (N : ℕ),
      TailSoundFam (heuristicFamily nba) nba dec σs w i N := by
  obtain ⟨N, i, hprt⟩ :=
    family_eventually_mem_prt nba (extSetup nba) (extSetup_sccPreserving nba) hrun
  by_cases hi : i = extBufferIndex nba
  · exfalso
    have hrej : ∀ q ∈ rejectingStates nba, q ∉ nba.accept := fun q hq => hq q rfl
    have hprtR : ∀ n ≥ N, u n ∈ rejectingStates nba := fun n hn => by
      have := hprt n hn
      rwa [hi, extSetup_buffer_prt] at this
    have htrail : ∀ᶠ n in Filter.atTop, u n ∈ rejectingStates nba :=
      Filter.eventually_atTop.2 ⟨N, hprtR⟩
    obtain ⟨n, hacc, hrejq⟩ := (hinf.and_eventually htrail).exists
    exact hrej (u n) hrejq hacc
  · by_cases hdet : DeterministicOnIn nba ((extSetup nba).prt i)
    · have hrule : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule :=
        heuristicFamily_ruleOf_active_of_det nba i hi hdet
      exact ⟨i, N + 1,
        heuristicDetTailSoundFamOfSettles nba dec σs w i N hrule hstart hrun hinf hprt⟩
    · by_cases hacc : (extSetup nba).prt i ⊆ nba.accept
      · have hbrk : (heuristicFamily nba).component.ruleOf i
            = acceptingBreakpointComponentRule ((extSetup nba).prt i) :=
          heuristicFamily_ruleOf_active_of_not_det nba i hi hdet hacc
        obtain ⟨M, hM⟩ := heuristicBreakpointTailSoundFamOfSettlesAcc nba dec σs w i N hbrk
          hacc hstart hrun hinf hprt
        exact ⟨i, M, hM⟩
      · have hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule :=
          heuristicFamily_ruleOf_active_of_not_det_of_not_acc nba i hi hdet hacc
        have htrack := heuristicRunTrackedFromOfMemPrt nba dec σs w i N (Or.inr hstd)
          hstart hrun hprt
        exact ⟨i, N + 1,
          heuristicSoundAnalysisOfStandard nba dec σs w i (N + 1) hstart hrun hinf
            (fun n hn => hprt n (by omega)) hstd htrack⟩

/-- **NBA-to-DPA inclusion (family, all mixed SCCs included):** the heuristic
    DPA accepts every word accepted by the NBA. -/
lemma heuristicDPAFam_accepts_of_nba [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts nba w →
      ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w := by
  rintro ⟨u, ⟨hstart, hrun⟩, hinf⟩
  obtain ⟨i, N, hS⟩ := heuristicSoundAnalysisAll nba dec σs w hstart hrun hinf
  exact pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N hS

/-- **Family language theorem reduced to completeness:** soundness is fully
    discharged; the remaining inputs are the complete analysis and its
    transfer. -/
theorem heuristicDPAFam_language_of_complete [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hCompleteAnalysis : ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w →
      ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
        TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_analyses nba dec σs w
    (fun hacc => by
      obtain ⟨u, ⟨hstart, hrun⟩, hinf⟩ := hacc
      exact heuristicSoundAnalysisAll nba dec σs w hstart hrun hinf)
    hCompleteAnalysis hCompleteTransfer

/-- **Priority floor gives the event-rank bound (family).** -/
lemma le_mKFam_of_prioFamFaithful_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : 2 * (k + 1) ≤ s.prioFamFaithful (heuristicFamily nba) nba x dec) :
    k ≤ s.mKFam (heuristicFamily nba) nba x dec := by
  unfold RawState.prioFamFaithful at h
  dsimp only at h
  by_cases hg : s.mKFam (heuristicFamily nba) nba x dec
      ∈ s.greenFam (heuristicFamily nba) nba x dec
  · rw [ite_eq_left hg] at h
    omega
  · rw [ite_eq_right hg] at h
    by_contra hcon
    push Not at hcon
    have hmk : max 1 (s.mKFam (heuristicFamily nba) nba x dec) ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · omega
      · exact max_le hkpos (le_of_lt hcon)
    omega

/-- **A green rank is a nonempty pruned-slice entry (family).** -/
lemma heuristicExistsSliceEntryOfGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e.r = r ∧ e.s.Nonempty := by
  have hslice := (green_iff_in_slice_and_ranksAtEmpty
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice (dec := dec) r).mp h |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  refine ⟨e, ?_, her, prune_keeps_nonempty _ (dec := dec) e he⟩
  simpa only [RawState.pruneCompFam] using he

/-- **A slice entry of rank `r` survives to a final-component position of rank
    `r` (family),** given `r ≤ mKFam` and the frozen-rerank identity. -/
lemma heuristicFinalCompExistsRankOfSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    {r : ℕ}
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r)
    (sl : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hsl : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl).r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  let sp : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hsl' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl.val]'sl.isLt).r = r := by
    have h := hsl; rw [List.get_eq_getElem] at h; exact h
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp
      ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩).r = r :=
    mergedEntry_rank_eq_of_member sp hk_le sl hsl'
  have hgrpMax : sp.grp sl ≤ sp.grpMax := sp.grp_le_grpMax sl
  have hmlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = sp.grpMax + 1 := by
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm, mergeSlice_length]
  have hgK_lt : (sp.grp sl : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hmlen]; omega
  have hget := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    ⟨sp.grp sl, hgK_lt⟩ (by
      change (sp.grp sl : ℕ) < sp.grpMax + 1
      omega)
  have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      ⟨sp.grp sl, hgK_lt⟩).r = r := by
    rw [hget]; exact hmerged
  refine ⟨⟨sp.grp sl, hgK_lt⟩, ?_⟩
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r
  rw [hraw, hfrozen]

/-- **Frozen rerank identity (family):** with no events below `r`, `r ≤ mKFam`
    and `r ≤ poolSize`, the raw rank `r` is unchanged by `rankShift`. -/
lemma heuristicRankShiftAllRanksEqOfNoEvents [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {r : ℕ}
    (hpoolEq : s.poolSize = s.totalArity)
    (hpool : r ≤ s.poolSize)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hno : ∀ v < r, v ∉ s.eventsFam (heuristicFamily nba) nba x dec) :
    rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r :=
  rankShift_eq_of_dense
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (heuristicAllRanksDenseBelowOfPool nba s x dec σs hpoolEq hpool hk hno)

/-- **A rank present in the relocated pre-slice and not red survives prune
    (family).** -/
lemma heuristicNotRedMemSliceOfRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (hr : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r))
    (h : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  by_contra hc
  refine h ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice r).mpr ⟨?_, hc⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hmem := imgAlphaHat_mem_of_mem (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he
  rwa [her] at hmem

/-- **Rank persistence across a standard step (family):** a current rank `r`
    that is not red survives into a final-component position of the successor. -/
lemma heuristicExistsCompRankSuccOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam, RawState.relocCompStoreFam, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, hstd]
    simp [MComponent.step]
  have hpos : 1 + 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j.isLt; omega
  have hlen : 1 + 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hentry := heuristicRelocEntryRight nba s x i hstd j hpos
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) :=
    List.mem_map.mpr ⟨(s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hlen, List.getElem_mem hlen, by rw [hentry]; exact hj⟩
  have hsl_mem := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk hfrozen slF hsl_r

/-- **Deterministic relocated pre-slice decomposition (family):** the stepped
    entries with the wrong states removed, followed by the fresh incoming entry. -/
lemma heuristicDetRelocPreSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x j,
            s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam, RawState.relocCompStoreFam, hdet]
  simp only [deterministicComponentRule]
  rw [toPreSlice_standardRelocate]

set_option maxHeartbeats 4000000 in
-- Large relocation/merge terms.
/-- **Rank persistence across a deterministic step (family).** -/
lemma heuristicExistsCompRankSuccOfDet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have hstepArity : (s.stepCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity := by
    rw [RawState.stepCompFam, hdet]
    rfl
  have hjlt : (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, hstepArity]
    exact j.isLt
  have hcomp : s.stepCompFam (heuristicFamily nba) nba x i
      = deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, hdet]
  have hentry : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hjlt).r
      = r := by
    have hlist : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using
              s.stepPool_bound i)).toPreSlice := by
      rw [hcomp]
    rw [List.getElem_of_eq hlist (i := (j : ℕ)) hjlt]
    rw [toPreSlice_getElem (deterministicComponentRule.step nba (s.comps i) x (s.offset i)
      s.stepPool (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i))
      (j : ℕ)]
    change ((Fin.castLE (show s.poolSize ≤ s.stepPool from by
      have := s.stepPool_bound i; omega) ((s.comps i).rank j)) : Fin s.stepPool).val = r
    exact hj
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    rw [heuristicDetRelocPreSlice nba s x i hdet, List.map_append]
    let e0 : PreEntry Q :=
      (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hjlt
    let F : PreEntry Q → PreEntry Q :=
      fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
    refine List.mem_append_left _ (List.mem_map.mpr ⟨F e0, ?_, ?_⟩)
    · exact List.mem_map.mpr ⟨e0, List.getElem_mem hjlt, rfl⟩
    · exact hentry
  have hsl_mem := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk hfrozen slF hsl_r

/-- **Rank persistence across a breakpoint step (family).** -/
lemma heuristicExistsCompRankSuccOfBreakpoint [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, hbrk]
    rfl
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 := by
    rw [hstepEq0]; rfl
  have hlen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hstepRank : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hlen).r = r := by
    have h := heuristicStepPreSliceRightRankOfEq nba s x i hstepEq0 j
    rw [h, hj]
  let e0 : PreEntry Q :=
    (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'hlen
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have hmap_step : r
      ∈ ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F).map (·.r) := by
    refine List.mem_map.mpr ⟨F e0, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨e0, List.getElem_mem hlen, rfl⟩
    · exact hstepRank
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    by_cases hemp : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [heuristicToPreSliceOfEmpty nba s x i hbrk hemp, List.map_append]
      exact List.mem_append_left _ hmap_step
    · rw [heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hemp]
      exact hmap_step
  have hsl_mem := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk hfrozen slF hsl_r

/-- The family per-step good-regime condition at time `n`. -/
def heuristicRegimeStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k n : ℕ) (i : Fin (extSetup nba).m) : Prop :=
  k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
  ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
  ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec)
  ∧ k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).red
  ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k = k
  ∧ (∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = k)
  ∧ k < (heuristicRun nba dec σs w n).stepPool + i

/-- The family good-regime on a tail: per-step facts plus `k` green infinitely
    often. -/
def heuristicRegime [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (k t0 : ℕ) (i : Fin (extSetup nba).m) : Prop :=
  (∀ n ≥ t0, heuristicRegimeStep nba dec σs w k n i)
  ∧ (∃ᶠ n in Filter.atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green)

/-- Dec-generic `exists_source_of_filter_getElem`. -/
lemma existsSourceOfFilterGetElemDec
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q) :
    ∀ (q : ℕ) (hq : q < (ps.filter (·.s.Nonempty)).length),
      ∃ (i : ℕ) (hi : i < ps.length),
        ((ps.take i).filter (·.s.Nonempty)).length = q
        ∧ (ps.get ⟨i, hi⟩).s.Nonempty
        ∧ ps.get ⟨i, hi⟩ = (ps.filter (·.s.Nonempty)).get ⟨q, hq⟩ := by
  induction ps with
  | nil => intro q hq; simp at hq
  | cons e rest ih =>
    intro q hq
    by_cases he : e.s.Nonempty
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = e :: (rest.filter (·.s.Nonempty)) := by
        simp only [List.filter_cons, decide_eq_true_iff.mpr he, ite_eq_left]
      cases q with
      | zero =>
        refine ⟨0, by simp, by simp, he, ?_⟩
        exact (List.get_of_eq hfil ⟨0, hq⟩).symm
      | succ q' =>
        have hq0 : q' + 1 < ((e :: rest).filter (·.s.Nonempty)).length := hq
        rw [hfil, List.length_cons] at hq
        have hq' : q' < (rest.filter (·.s.Nonempty)).length := by omega
        obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q' hq'
        refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
        · rw [List.take_succ_cons, List.filter_cons_of_pos
            (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
            (decide_eq_true_iff.mpr he), List.length_cons]
          omega
        · change (e :: rest).get ⟨i + 1, _⟩
            = ((e :: rest).filter (·.s.Nonempty)).get ⟨q' + 1, hq0⟩
          rw [List.get_of_eq hfil ⟨q' + 1, hq0⟩]
          simp only [List.get_cons_succ]
          exact hentry
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr he,
          Bool.false_eq_true, ite_false]
      have hq0 : q < ((e :: rest).filter (·.s.Nonempty)).length := hq
      rw [hfil] at hq
      obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q hq
      refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
      · rw [List.take_succ_cons, List.filter_cons_of_neg
          (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
          (by
            intro hc
            rw [decide_eq_false_iff_not.mpr he] at hc
            exact Bool.false_ne_true hc)]
        omega
      · change (e :: rest).get ⟨i + 1, _⟩
          = ((e :: rest).filter (·.s.Nonempty)).get ⟨q, hq0⟩
        rw [List.get_of_eq hfil ⟨q, hq0⟩]
        simp only [List.get_cons_succ]
        exact hentry

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Dec-generic `slice_source_count`. -/
lemma sliceSourceCountDec [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (q : ℕ) (hq : q < (prune ps).slice.length) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ (ps.get ⟨i, hi⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s
      ∧ ((ps.take i).filter (·.s.Nonempty)).length = q := by
  have hsets : (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
    have h := pruneWalk_sets_spec (Q := Q) ps none [] ⟨[], [], []⟩
    simpa only [prune, List.reverse_nil, List.nil_append, Option.toList_none,
      List.map_nil] using h
  have hlen : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hsets
    simpa only [List.length_map] using this
  have hq' : q < (ps.filter (·.s.Nonempty)).length := hlen ▸ hq
  have hget : ((prune ps).slice.get ⟨q, hq⟩).s
      = ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s := by
    have h1 : ((prune ps).slice.get ⟨q, hq⟩).s
        = ((prune ps).slice.map (·.s)).get ⟨q, by simpa only [List.length_map] using hq⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have h2 : ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s
        = ((ps.filter (·.s.Nonempty)).map (·.s)).get
            ⟨q, by simpa only [List.length_map] using hq'⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have hmid := List.get_of_eq hsets
      ⟨q, by simpa only [List.length_map] using hq⟩
    exact h1.trans (hmid.trans h2.symm)
  obtain ⟨i, hi, hcount, hnes, hentry⟩ :=
    existsSourceOfFilterGetElemDec ps q hq'
  refine ⟨i, hi, hnes, ?_, hcount⟩
  rw [hentry]
  exact hget.symm

/-- Dec-generic `slice_rank_source_span`. -/
lemma sliceRankSourceSpanDec [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (i : ℕ) (hi : i < ps.length)
    (hne : (ps.get ⟨i, hi⟩).s.Nonempty)
    (q : ℕ) (hq : q < (prune ps).slice.length)
    (hcount : ((ps.take i).filter (·.s.Nonempty)).length = q)
    (hsets : ((prune ps).slice.get ⟨q, hq⟩).s = (ps.get ⟨i, hi⟩).s) :
    ((prune ps).slice.get ⟨q, hq⟩).r = (ps.get ⟨i, hi⟩).r
    ∨ ∃ (j : ℕ) (hj : j < ps.length),
        i < j ∧ ¬ (ps.get ⟨j, hj⟩).s.Nonempty
        ∧ (ps.get ⟨j, hj⟩).r = ((prune ps).slice.get ⟨q, hq⟩).r
        ∧ ∀ (m : ℕ) (hm : m < ps.length), i < m → m < j →
            ¬ (ps.get ⟨m, hm⟩).s.Nonempty := by
  have hdec : ps = ps.take i ++ (ps.get ⟨i, hi⟩ :: ps.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) ps]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    simp only [List.cons_append, List.append_assoc]
    rfl
  obtain ⟨acc', hacc⟩ := Completeness.pruneWalk_append_cons_nonempty (ps.take i)
    (ps.get ⟨i, hi⟩) (ps.drop (i + 1)) none [] ⟨[], [], []⟩ hne
  set p : PreEntry Q → Bool := fun e => decide (¬ e.s.Nonempty) with hpdef
  have htak : (ps.drop (i + 1)).takeWhile p ++ (ps.drop (i + 1)).dropWhile p
      = ps.drop (i + 1) := List.takeWhile_append_dropWhile
  have hblock : ∀ e ∈ (ps.drop (i + 1)).takeWhile p, ¬ e.s.Nonempty := by
    intro e he
    have h1 : p e = true := Completeness.mem_takeWhile_eq_true he
    rw [hpdef] at h1
    exact decide_eq_true_iff.mp (by simpa using h1)
  have hrest : (ps.drop (i + 1)).dropWhile p = []
      ∨ ∃ (e : PreEntry Q) (rest' : PreSlice Q),
          (ps.drop (i + 1)).dropWhile p = e :: rest' ∧ e.s.Nonempty := by
    rcases hhead : (ps.drop (i + 1)).dropWhile p with _ | ⟨e, rest'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e, rest', rfl, ?_⟩
      have h1 := List.head?_dropWhile_not p (ps.drop (i + 1))
      rw [hhead] at h1
      simp only [List.head?_cons] at h1
      rw [hpdef] at h1
      change decide (¬ e.s.Nonempty) = false at h1
      exact not_not.mp (decide_eq_false_iff_not.mp h1)
  have hem := Completeness.pruneWalk_held_emission ((ps.drop (i + 1)).takeWhile p)
    ((ps.drop (i + 1)).dropWhile p) (ps.get ⟨i, hi⟩) acc' hblock hrest
  obtain ⟨e_out, hmem, hset, hrank⟩ := hem
  have hmem' : e_out ∈ (prune ps).slice := by
    change e_out ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse
    rw [hdec, hacc, ← htak]
    exact hmem
  obtain ⟨p₀, hp₀, hpe₀⟩ := List.mem_iff_getElem.mp hmem'
  have hseteq : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s := by
    have h1 : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = e_out.s := congrArg (fun e => e.s) hpe₀
    rw [h1, hset, hsets]
  have hp₀q : p₀ = q := Completeness.prune_slice_pos_eq_of_set_eq ps hpw hp₀ hq hseteq
  have hqe : (prune ps).slice.get ⟨q, hq⟩ = e_out := by
    subst hp₀q
    exact hpe₀
  have hrankq : ((prune ps).slice.get ⟨q, hq⟩).r
      = List.minD (ps.get ⟨i, hi⟩).r
          ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse) := by
    rw [hqe]
    exact hrank
  have hmem_min : List.minD (ps.get ⟨i, hi⟩).r
      ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse)
      ∈ (ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse :=
    List.minD_mem ..
  rcases List.mem_cons.mp hmem_min with heq | hmemr
  · exact Or.inl (by rw [hrankq, heq])
  · rw [List.mem_reverse] at hmemr
    obtain ⟨eb, heb, hebr⟩ := List.mem_map.mp hmemr
    obtain ⟨n, hn, hnget⟩ := List.mem_iff_getElem.mp heb
    have hblen : ((ps.drop (i + 1)).takeWhile p).length ≤ (ps.drop (i + 1)).length :=
      (List.takeWhile_sublist p).length_le
    have hnlen : n < (ps.drop (i + 1)).length := lt_of_lt_of_le hn hblen
    have hdropn : (ps.drop (i + 1))[n]'hnlen = eb :=
      (Completeness.takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hn).symm.trans hnget
    have hjlen : i + 1 + n < ps.length := by
      rw [List.length_drop] at hnlen
      omega
    have hpsn : ps.get ⟨i + 1 + n, hjlen⟩ = eb := by
      rw [List.get_eq_getElem]
      change ps[(i + 1) + n] = eb
      rw [List.getElem_drop']
      exact hdropn
    refine Or.inr ⟨i + 1 + n, hjlen, by omega, ?_, ?_, ?_⟩
    · rw [hpsn]
      exact hblock eb heb
    · rw [hpsn]
      exact hebr.trans hrankq.symm
    · intro m hm hmlt hmltj
      obtain ⟨m', rfl⟩ : ∃ m', m = i + 1 + m' := ⟨m - (i + 1), by omega⟩
      have hm'lt : m' < n := by omega
      have hm'block : m' < ((ps.drop (i + 1)).takeWhile p).length := lt_trans hm'lt hn
      have hdropm' : (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen)
          = ((ps.drop (i + 1)).takeWhile p)[m']'hm'block :=
        (Completeness.takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hm'block).symm
      have hpsm : ps[i + 1 + m']'hm
          = (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen) := by
        rw [List.getElem_drop']
      rw [List.get_eq_getElem]
      change ¬ (ps[(i + 1) + m']'hm).s.Nonempty
      rw [hpsm, hdropm']
      exact hblock _ (List.getElem_mem hm'block)


/-- **Fresh ranks in the standard relocated pre-slice exceed all earlier ranks.** -/
lemma heuristicStandardRelocRankLtOfFresh [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {a b : ℕ}
    (ha : a < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hb : b < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hab : a < b)
    (hfresh : s.poolSize ≤ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[b]'hb).r) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[a]'ha).r
      < ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[b]'hb).r := by
  classical
  set ps := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  set st := (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice with hst
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, hstd]; rfl
  have hstLen : st.length = (s.comps i).arity * 2 := by
    rw [hst, MComponent.toPreSlice_length, harity]
  have hpsLen : ps.length = (s.comps i).arity * 2 + 1 := by
    have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
    rw [hps, hpre, List.length_append, List.length_map, MComponent.toPreSlice_length, harity]
    simp
  have hrelocRank : ∀ (m : ℕ) (hm2 : m < (s.comps i).arity * 2)
      (hpsm : m < ps.length) (hstm : m < st.length),
      (ps[m]'hpsm).r = (st[m]'hstm).r := by
    intro m hm2 hpsm hstm
    exact heuristicStandardRelocPreSliceRank nba s x i hstd m
      (by rw [harity]; exact hm2) hpsm
  have hEven : ∀ (q : Fin (s.comps i).arity) (hstq : 2 * (q : ℕ) < st.length),
      (st[2 * (q : ℕ)]'hstq).r = s.poolSize + s.offset i + (q : ℕ) := by
    intro q hstq
    exact heuristicStepPreSliceLeftRank nba s x i hstd q
  have hOdd : ∀ (q : Fin (s.comps i).arity) (hstq : 2 * (q : ℕ) + 1 < st.length),
      (st[2 * (q : ℕ) + 1]'hstq).r = ((s.comps i).rank q : ℕ) := by
    intro q hstq
    rw [getElem_congr_idx (by omega : 2 * (q : ℕ) + 1 = 1 + 2 * (q : ℕ)) hstq
      (by omega : 1 + 2 * (q : ℕ) < st.length)]
    exact heuristicStepPreSliceRightRank nba s x i hstd q
  have hbL : b < (s.comps i).arity * 2 ∨ b = (s.comps i).arity * 2 := by
    omega
  rcases hbL with hblt | hbeq
  · have hstb : b < st.length := by rw [hstLen]; exact hblt
    rcases Nat.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hb2 : b = 2 * q := by omega
      have hq_lt : q < (s.comps i).arity := by omega
      have hrb : (ps[b]'hb).r = s.poolSize + s.offset i + q := by
        rw [hrelocRank b (by omega) hb hstb]
        rw [getElem_congr_idx hb2 hstb (by rw [hstLen]; omega)]
        exact hEven ⟨q, hq_lt⟩ _
      rw [hrb]
      have haL : a < (s.comps i).arity * 2 := by omega
      have hsta : a < st.length := by rw [hstLen]; exact haL
      rcases Nat.even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩
      · have ha2 : a = 2 * p := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        have hra : (ps[a]'ha).r = s.poolSize + s.offset i + p := by
          rw [hrelocRank a (by omega) ha hsta]
          rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
          exact hEven ⟨p, hp_lt⟩ _
        rw [hra]
        omega
      · have ha2 : a = 2 * p + 1 := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        have hra : (ps[a]'ha).r = ((s.comps i).rank ⟨p, hp_lt⟩ : ℕ) := by
          rw [hrelocRank a (by omega) ha hsta]
          rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
          exact hOdd ⟨p, hp_lt⟩ _
        rw [hra]
        have hrank := (s.comps i).rank ⟨p, hp_lt⟩ |>.isLt
        omega
    · have hb2 : b = 2 * q + 1 := by omega
      have hq_lt : q < (s.comps i).arity := by omega
      have hrb : (ps[b]'hb).r = ((s.comps i).rank ⟨q, hq_lt⟩ : ℕ) := by
        rw [hrelocRank b (by omega) hb hstb]
        rw [getElem_congr_idx hb2 hstb (by rw [hstLen]; omega)]
        exact hOdd ⟨q, hq_lt⟩ _
      rw [hrb] at hfresh
      have hrank := (s.comps i).rank ⟨q, hq_lt⟩ |>.isLt
      omega
  · -- b is the Snew entry
    have hrb : (ps[b]'hb).r = s.stepPool + (i : ℕ) := by
      let snew : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + i.val⟩
      have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
      have hb' : b = st.length := by rw [hstLen]; exact hbeq
      have hsomeL : ps[b]? = some (ps[b]'hb) := List.getElem?_eq_getElem hb
      have hget? : ps[b]? = (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
          e.r⟩ : PreEntry Q)) ++ [snew])[b]? := congrArg (fun L => L[b]?) hpre
      have hindex : (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
          e.r⟩ : PreEntry Q)) ++ [snew])[b]?
          = (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
              e.r⟩ : PreEntry Q)) ++ [snew])[st.length]? := by rw [hb']
      rw [hget?, hindex] at hsomeL
      have hlast : (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
          e.r⟩ : PreEntry Q)) ++ [snew])[st.length]? = some snew := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hlast] at hsomeL
      have heq := Option.some.inj hsomeL
      rw [← heq]
    rw [hrb]
    change (ps[a]'ha).r < s.stepPool + (i : ℕ)
    have haL : a < (s.comps i).arity * 2 := by omega
    have hsta : a < st.length := by rw [hstLen]; exact haL
    have hra_lt : (ps[a]'ha).r < s.stepPool := by
      rw [hrelocRank a haL ha hsta]
      rcases Nat.even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩
      · have ha2 : a = 2 * p := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
        rw [hEven ⟨p, hp_lt⟩ _]
        omega
      · have ha2 : a = 2 * p + 1 := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
        rw [hOdd ⟨p, hp_lt⟩ _]
        have hrank := (s.comps i).rank ⟨p, hp_lt⟩ |>.isLt
        omega
    omega

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata

variable {Q Symbol : Type*}

/-- **Standard-rule green ranks are old (`< poolSize`).**  A fresh rank is
    either a left-child step rank or the `S_new` rank, and in the relocated
    pre-slice every earlier entry has a strictly smaller rank, so a fresh rank
    can never be the consolidated minimum of a group — hence never survives
    into the slice while also being at-empty (green). -/
lemma heuristicGreenRankLtPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {r : ℕ} (hgreen : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green) :
    r < s.poolSize := by
  classical
  by_contra hcon
  push Not at hcon
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hgreen' : r ∈ (prune ps).green := by
    simpa only [hps, RawState.pruneCompFam] using hgreen
  have hdisj : ps.Pairwise (fun x y => Disjoint x.s y.s) := by
    rw [hps]
    exact toPreSlice_pairwise_disjoint _
  have hnod : (ps.map (·.r)).Nodup := by
    rw [hps]
    exact toPreSlice_ranks_nodup _
  have hinj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r :=
    ranks_injective_of_map_nodup hnod
  have hg := (green_iff_in_slice_and_ranksAtEmpty ps (dec := dec) r).mp hgreen'
  have hr_slice : r ∈ (prune ps).slice.map (·.r) := hg.1
  have hr_empty : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := hg.2
  obtain ⟨e₀, he₀, her₀, hne₀⟩ := exists_empty_of_mem_ranksAtEmpty ps hr_empty
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he₀
  have hrj : (ps[j]'hj).r = r := by rw [hje]; exact her₀
  have hne_j : ¬ (ps[j]'hj).s.Nonempty := by rw [hje]; exact hne₀
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr_slice
  obtain ⟨u, hu, hue⟩ := List.mem_iff_getElem.mp he
  have hu_r : ((prune ps).slice[u]'hu).r = r := by rw [hue]; exact her
  have hu_rg : ((prune ps).slice.get ⟨u, hu⟩).r = r := by
    rw [List.get_eq_getElem]; exact hu_r
  obtain ⟨i₀, hi₀, hne_i₀, hsets, hcount⟩ := sliceSourceCountDec ps u hu
  have hem_le : ((prune ps).slice.get ⟨u, hu⟩).r ≤ (ps.get ⟨i₀, hi₀⟩).r := by
    obtain ⟨e', he', he's, he'r⟩ := nonempty_entry_survives_prune_rank_le ps
      (ps.get ⟨i₀, hi₀⟩) (List.get_mem _ _) hne_i₀
    obtain ⟨u', hu', hue'⟩ := List.mem_iff_getElem.mp he'
    have hseteq : ((prune ps).slice[u']'hu').s = ((prune ps).slice[u]'hu).s := by
      rw [hue', he's]
      simpa only [List.get_eq_getElem] using hsets
    have huu' : u' = u :=
      prune_slice_set_injective ps hdisj u' u hu' hu hseteq
    have hfin : (⟨u', hu'⟩ : Fin (prune ps).slice.length) = ⟨u, hu⟩ := Fin.ext huu'
    have h1 : ((prune ps).slice.get ⟨u, hu⟩).r = e'.r := by
      rw [← hfin]
      exact congrArg PreEntry.r hue'
    exact h1.symm ▸ he'r
  have hspan := sliceRankSourceSpanDec ps hdisj i₀ hi₀ hne_i₀ u hu hcount hsets.symm
  rcases hspan with heq | ⟨j', hj', hij', hj'emp, hj'r, hbetween⟩
  · have hsrc : (ps.get ⟨i₀, hi₀⟩).r = r := by
      rw [← heq]
      exact hu_rg
    have hsrc' : (ps[i₀]'hi₀).r = r := by
      simpa only [List.get_eq_getElem] using hsrc
    have hpos : i₀ = j := by
      by_contra hne
      exact hinj i₀ j hi₀ hj hne (hsrc'.trans hrj.symm)
    subst hpos
    exact hne_j hne_i₀
  · have hsrc_eq : (ps[j']'hj').r = r := by
      rw [show (ps[j']'hj').r = (ps.get ⟨j', hj'⟩).r from by rw [List.get_eq_getElem]]
      rw [hj'r, hu_rg]
    have hj'j : j' = j := by
      by_contra hne
      exact hinj j' j hj' hj hne (hsrc_eq.trans hrj.symm)
    subst hj'j
    have hfresh : s.poolSize ≤ (ps[j']'hj').r := by rw [hsrc_eq]; exact hcon
    have hlt := heuristicStandardRelocRankLtOfFresh nba s x i hstd hi₀ hj'
      hij' hfresh
    have hle := hem_le
    rw [hu_rg] at hle
    have hle' : r ≤ (ps[i₀]'hi₀).r := by
      simpa only [List.get_eq_getElem] using hle
    have hlt' : (ps[i₀]'hi₀).r < (ps[j']'hj').r := by
      simpa only [hps] using hlt
    omega

open Filter MacroState

/-- **The family good-pieces regime from `TailCompleteFam` (standard tuple).** -/
theorem heuristicRegimeOfTailCompleteFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (j r : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ t0, heuristicRegime nba dec σs w r t0 i := by
  classical
  have hprio_ge : ∀ᶠ n in atTop,
      2 * (r + 1) ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    eventually_two_mul_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hprio_ge.and hT.2.1)
  obtain ⟨n0, hn0_green, hn0_ge⟩ :=
    (hT.2.2.1.and_eventually (Filter.eventually_atTop.2 ⟨max N 1, fun n hn => hn⟩)).exists
  have hn0N : N ≤ n0 := le_trans (le_max_left N 1) hn0_ge
  have hn0_1 : 1 ≤ n0 := le_trans (le_max_right N 1) hn0_ge
  have hex_base : ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1)).comps i).rank p).val = r := by
    let s := heuristicRun nba dec σs w n0
    let x := w n0
    have hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec :=
      le_mKFam_of_prioFamFaithful_ge nba s x dec (hN n0 hn0N).1
    have hno : ∀ v < r, v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
      intro v hv hmem
      exact absurd
        (RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem) (by omega)
    have hgreen : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green := by
      simpa only [s, x, heuristicRun, hstd, standardComponentRule] using hn0_green
    have hgreen_old : r < s.poolSize :=
      heuristicGreenRankLtPool nba s x dec i hstd hgreen
    have hpoolEq : s.poolSize = s.totalArity := by
      simpa only [s, heuristicRun] using
        runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n0
    have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba s x dec σs hpoolEq
      (le_of_lt hgreen_old) hk_le hno
    obtain ⟨e, he_mem, he_r, -⟩ :=
      heuristicExistsSliceEntryOfGreen nba s x dec i hgreen
    obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he_mem
    let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
      ⟨sl, hsl_idx⟩
    have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e, he_mem⟩
    have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
      change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
      rw [hsl_eq]; exact he_r
    have hres := heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk_le hfrozen slF hsl_r
    rw [heuristicRun_succ]
    exact hres
  have hex : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w ((n0 + 1) + d)).comps i).arity,
      (((heuristicRun nba dec σs w ((n0 + 1) + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex_base
    | succ d ih =>
      have hN' : N ≤ (n0 + 1) + d := le_trans hn0N (by omega)
      have hNd := hN ((n0 + 1) + d) hN'
      have hk_le : r ≤ (heuristicRun nba dec σs w ((n0 + 1) + d)).mKFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hNd.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w ((n0 + 1) + d)).eventsFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec := by
        intro v hv hmem
        exact absurd
          (RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem) (by omega)
      obtain ⟨p, hp⟩ := ih
      have hpool : r < (heuristicRun nba dec σs w ((n0 + 1) + d)).poolSize := by
        rw [← hp]
        exact (((heuristicRun nba dec σs w ((n0 + 1) + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w ((n0 + 1) + d)).poolSize
          = (heuristicRun nba dec σs w ((n0 + 1) + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w ((n0 + 1) + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ _ dec σs hpoolEq
        (le_of_lt hpool) hk_le hno
      have hred : r ∉ ((heuristicRun nba dec σs w ((n0 + 1) + d)).pruneCompFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec i).red := by
        simpa only [heuristicRun, hstd, standardComponentRule] using hNd.2
      have hstep := heuristicExistsCompRankSuccOfStandard nba _ (w ((n0 + 1) + d)) dec σs i
        hstd ⟨p, hp⟩ hred hk_le hfrozen
      rw [show (n0 + 1) + (d + 1) = (n0 + 1) + d + 1 from by omega]
      rw [heuristicRun_succ]
      exact hstep
  have hper : ∀ n, n0 + 1 ≤ n → heuristicRegimeStep nba dec σs w r n i := by
    intro n hn
    have hidx : (n0 + 1) + (n - (n0 + 1)) = n := by omega
    have hNd := hN n (le_trans hn0N (by omega))
    have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec :=
      le_mKFam_of_prioFamFaithful_ge nba _ _ _ hNd.1
    have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      intro v hv hmem
      exact absurd
        (RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem) (by omega)
    obtain ⟨p, hp⟩ := hidx ▸ hex (n - (n0 + 1))
    have hpool : r < (heuristicRun nba dec σs w n).poolSize := by
      rw [← hp]
      exact (((heuristicRun nba dec σs w n).comps i).rank p).isLt
    have hrB : r < (heuristicRun nba dec σs w n).poolSize := hpool
    have hpoolEq : (heuristicRun nba dec σs w n).poolSize
        = (heuristicRun nba dec σs w n).totalArity := by
      simpa only [heuristicRun] using
        runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
    have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ _ dec σs hpoolEq
      (le_of_lt hpool) hk_le hno
    have hred : r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
      simpa only [heuristicRun, hstd, standardComponentRule] using hNd.2
    refine ⟨hk_le, le_of_lt hpool, hno, hred, hfrozen, ⟨p, hp⟩, ?_⟩
    have hsp : (heuristicRun nba dec σs w n).poolSize
        ≤ (heuristicRun nba dec σs w n).stepPool := by
      simpa only [heuristicRun] using
        runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
    omega
  have hgreeninf : ∃ᶠ n in atTop,
      r ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green := by
    simpa only [hstd, standardComponentRule, heuristicRun] using hT.2.2.1
  exact ⟨n0 + 1, hper, hgreeninf⟩


/-- Family cross-tuple DAG piece (nat positions). -/
def heuristicDagPieceXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity) :
    Set Q :=
  (s.comps i1).reducedSucc nba ⟨j, hj⟩ x
    ∩ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).sets ⟨j', hj'⟩

/-- Family cross-tuple run-DAG edge. -/
def heuristicDagEdgeXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity) :
    Prop :=
  (heuristicDagPieceXN nba dec σs s x i1 j hj i2 j' hj').Nonempty

/-- Marked family cross-tuple run-DAG edge: all edge states accepting. -/
def heuristicDagMarkedXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity) :
    Prop :=
  heuristicDagPieceXN nba dec σs s x i1 j hj i2 j' hj' ⊆ nba.accept

/-- A bad path in tuple `i0`'s family run-DAG. -/
def heuristicBadFromSameN [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin (extSetup nba).m) (j0 : ℕ) : Prop :=
  ∃ (v : ℕ → RawState Q (extSetup nba)) (x : ℕ → Symbol)
    (hv : ∀ n, v (n + 1)
      = (v n).finalStepFam (heuristicFamily nba) nba (x n) dec σs)
    (h0 : ∀ s, v s = heuristicRun nba dec σs w (t0 + s))
    (hx : ∀ s, x s = w (t0 + s))
    (j : ℕ → ℕ) (hj : ∀ s, j s < ((v s).comps i0).arity) (hj0 : j 0 = j0),
    (∀ s, heuristicDagEdgeXN nba dec σs (v s) (x s) i0 (j s) (hj s) i0 (j (s + 1))
        (by
          have h := hj (s + 1)
          rw [hv s] at h
          exact h))
    ∧ (∀ s, ¬ heuristicDagMarkedXN nba dec σs (v s) (x s) i0 (j s) (hj s) i0 (j (s + 1))
        (by
          have h := hj (s + 1)
          rw [hv s] at h
          exact h))

/-- Definitional one-step tail of a family bad path. -/
lemma heuristicBadFromSameN_tail [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin (extSetup nba).m) (j0 : ℕ)
    (h : heuristicBadFromSameN nba dec σs w t0 i0 j0) :
    ∃ j1, heuristicBadFromSameN nba dec σs w (t0 + 1) i0 j1 := by
  obtain ⟨v, x, hv, h0, hx, j, hj, hj0, hedge, hnm⟩ := h
  refine ⟨j 1, fun s => v (s + 1), fun s => x (s + 1), (fun n => hv (n + 1)),
    ?_, ?_, fun s => j (s + 1), fun s => hj (s + 1), rfl, ?_, ?_⟩
  · intro s
    exact (h0 (s + 1)).trans
      (congrArg (fun n => heuristicRun nba dec σs w n) (by omega))
  · intro s
    exact (hx (s + 1)).trans (congrArg w (by omega))
  · intro s
    exact hedge (s + 1)
  · intro s
    exact hnm (s + 1)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

/-- Position of the rank-`k` set in the family run's tuple `i` at time `t`. -/
noncomputable def heuristicRankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    Fin ((heuristicRun nba dec σs w t).comps i).arity :=
  Classical.choose hk

lemma heuristicRankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    (((heuristicRun nba dec σs w t).comps i).rank
      (heuristicRankIdx nba dec σs w t i k hk)).val = k :=
  Classical.choose_spec hk

/-- `heuristicRankIdx` is independent of the existence witness. -/
lemma heuristicRankIdx_eq_of_heq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicRankIdx nba dec σs w t i k hk1
      = heuristicRankIdx nba dec σs w t i k hk2 := by
  apply ((heuristicRun nba dec σs w t).comps i).rank_injective
  apply Fin.ext
  exact (heuristicRankIdx_spec nba dec σs w t i k hk1).trans
    (heuristicRankIdx_spec nba dec σs w t i k hk2).symm

/-- Candidate bad-left neighbours below the rank-`k` set. -/
noncomputable def heuristicGoodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Finset ℕ := by
  classical
  exact (Finset.range ((heuristicRun nba dec σs w t).comps i).arity).filter
    (fun j => if j < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ) then
        heuristicBadFromSameN nba dec σs w t i j
      else false)

/-- The maximal bad-path starting position below the rank-`k` set. -/
noncomputable def heuristicGoodLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Option ℕ :=
  if h : (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty then
    some ((heuristicGoodLeftCand nba dec σs w t i k hk).max' h)
  else none

lemma heuristicGoodLeft_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l) :
    (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty
    ∧ l ∈ heuristicGoodLeftCand nba dec σs w t i k hk
    ∧ ∀ j ∈ heuristicGoodLeftCand nba dec σs w t i k hk, j ≤ l := by
  unfold heuristicGoodLeft at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma heuristicGoodLeft_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l) :
    l < (heuristicRankIdx nba dec σs w t i k hk : Fin _) := by
  have hmem := (heuristicGoodLeft_spec nba dec σs w t i k hk hl).2.1
  rw [heuristicGoodLeftCand, Finset.mem_filter] at hmem
  by_cases hl' : l < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · exact hl'
  · simp only [hl', Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

/-- The family good set on the `k`-cut. -/
def heuristicGoodSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Set Q :=
  {q | ∃ j : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (∀ l, heuristicGoodLeft nba dec σs w t i k hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (heuristicRankIdx nba dec σs w t i k hk : Fin _)
      ∧ q ∈ ((heuristicRun nba dec σs w t).comps i).sets j}

/-- `heuristicGoodSet` is independent of the rank-`k` existence witness. -/
lemma heuristicGoodSet_congr_hk [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicGoodSet nba dec σs w t i k hk1
      = heuristicGoodSet nba dec σs w t i k hk2 := by
  unfold heuristicGoodSet
  rw [heuristicRankIdx_eq_of_heq nba dec σs w t i k hk1 hk2]

/-- The good set is non-empty: it contains the rank-`k` set. -/
lemma heuristicGoodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hne : ∀ j, (((heuristicRun nba dec σs w t).comps i).sets j).Nonempty) :
    (heuristicGoodSet nba dec σs w t i k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (heuristicRankIdx nba dec σs w t i k hk)
  exact ⟨q, heuristicRankIdx nba dec σs w t i k hk,
    fun l hl => heuristicGoodLeft_lt nba dec σs w t i k hk hl, le_rfl, hq⟩




/-- Shape of an entry of a split `MComponent.step` pre-slice. -/
lemma mcomponentStepEntryShape (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (e : PreEntry Q)
    (he : e ∈ (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).toPreSlice) :
    (∃ p : Fin c.arity, e.s = MComponent.leftChild nba c p x)
    ∨ (∃ p : Fin c.arity, e.s = MComponent.rightChild nba c p x) := by
  have hpf : (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).toPreSlice
      = List.ofFn (fun (j : Fin (c.arity * 2)) =>
          (⟨c.stepSet nba x j, (c.stepRank off poolSize' h j).val⟩ : PreEntry Q)) := rfl
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj]
  by_cases hb : (c.stepSplit j).2.val = 0
  · left
    refine ⟨(c.stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_left nba c x hb]
  · right
    refine ⟨(c.stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_right nba c x hb]

/-- A split-step pre-slice entry carries a reduced successor of some position. -/
lemma mcomponentStepEntryMemReducedSucc (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (e : PreEntry Q)
    (he : e ∈ (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).toPreSlice)
    {q : Q} (hq : q ∈ e.s) :
    ∃ p : Fin c.arity, q ∈ c.reducedSucc nba p x := by
  rcases mcomponentStepEntryShape nba c x off poolSize' h e he with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨p, by rw [hp] at hq; exact hq.1⟩
  · exact ⟨p, by rw [hp] at hq; exact hq.1⟩

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- Shape of a deterministic-step entry: its set is a reduced successor. -/
lemma deterministicStepEntryShape (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (e : PreEntry Q)
    (he : e ∈ (deterministicComponentRule.step nba c x off poolSize' h).toPreSlice) :
    ∃ p : Fin c.arity, e.s = c.reducedSucc nba p x := by
  have hpf : (deterministicComponentRule.step nba c x off poolSize' h).toPreSlice
      = List.ofFn (fun (j : Fin c.arity) =>
          (⟨c.reducedSucc nba j x, (c.rank j).val⟩ : PreEntry Q)) := by
    simp only [deterministicComponentRule, MComponent.toPreSlice]
    rfl
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  exact ⟨j, by rw [← hj]⟩

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- A family stepped pre-slice entry carries a reduced successor of some tuple
    position (all three rules). -/
lemma heuristicStepEntryMemReducedSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice)
    {q : Q} (hq : q ∈ e.s) :
    ∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x := by
  classical
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool hstepb := by
      rw [RawState.stepCompFam, hstd]
      simp only [standardComponentRule]
    have he' : e ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
        (s.offset i) s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he
    obtain ⟨p, hp⟩ := mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i)
      s.stepPool hstepb e he' hq
    exact ⟨i, p, hp⟩
  · have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool
            hstepb := by
      rw [RawState.stepCompFam, hdet]
    have he' : e ∈ (deterministicComponentRule.step nba (s.comps i) x (s.offset i)
        s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he
    obtain ⟨p, hp⟩ := deterministicStepEntryShape nba (s.comps i) x (s.offset i)
      s.stepPool hstepb e he'
    exact ⟨i, p, by rw [hp] at hq; exact hq⟩
  · have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool hstepb := by
      rw [RawState.stepCompFam, hbrk]
      simp only [acceptingBreakpointComponentRule]
    have he' : e ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
        (s.offset i) s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he
    obtain ⟨p, hp⟩ := mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i)
      s.stepPool hstepb e he' hq
    exact ⟨i, p, hp⟩

/-- A family stepped-tuple set carries a reduced successor. -/
lemma heuristicStepSetsMemReducedSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (j : Fin (s.stepCompFam (heuristicFamily nba) nba x i).arity) {q : Q}
    (hq : q ∈ (s.stepCompFam (heuristicFamily nba) nba x i).sets j) :
    ∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x := by
  have hentry : (⟨(s.stepCompFam (heuristicFamily nba) nba x i).sets j,
      ((s.stepCompFam (heuristicFamily nba) nba x i).rank j).val⟩ : PreEntry Q)
      ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact heuristicStepEntryMemReducedSucc nba s x i _ hentry hq

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- A relocated family pre-slice entry either carries a reduced successor of
    some tuple position, or comes from the background store. -/
lemma heuristicRelocEntryMemReducedSuccOrStore [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (e : PreEntry Q) (he : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    {q : Q} (hq : q ∈ e.s) :
    (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x)
    ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
  classical
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have mapper : ∀ (e0 : PreEntry Q) (he0 : e0 ∈
      (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice), e = F e0 →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro e0 he0 heq
    have hq0 : q ∈ e0.s := by
      have hqF : q ∈ (F e0).s := by rw [← heq]; exact hq
      exact hqF.1
    exact Or.inl (heuristicStepEntryMemReducedSucc nba s x i e0 he0 hq0)
  have storeCase : ∀ {q : Q}, q ∈ s.stepStoreFam (heuristicFamily nba) nba x →
      ∃ q0 ∈ s.store, nba.Tr q0 x q := by
    intro q hq
    rw [RawState.stepStoreFam, heuristicFamily_store, backgroundStoreRule_step] at hq
    obtain ⟨q0, hq0, htr⟩ := LTS.mem_setImage.mp hq.1
    exact ⟨q0, hq0, htr⟩
  have wallCase : ∀ {q : Q}, q ∈ s.WallFam (heuristicFamily nba) nba x →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro q hq
    rw [RawState.WallFam] at hq
    rcases hq with hstore | hWi
    · exact Or.inr (storeCase hstore.1)
    · obtain ⟨i1, hi1⟩ := Set.mem_iUnion.mp hWi
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hi1.1
      exact Or.inl (heuristicStepSetsMemReducedSucc nba s x i1 p hp)
  have snewCase : ∀ {q : Q}, q ∈ s.SnewFam (heuristicFamily nba) nba x i →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro q hq
    exact wallCase hq.1.1
  have snewStoreCase : ∀ {q : Q},
      q ∈ s.SnewFam (heuristicFamily nba) nba x i
        ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro q hq
    rcases hq with hq | hq
    · exact snewCase hq
    · exact Or.inr (storeCase hq.1)
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he
    rcases List.mem_append.mp he with hm | hs
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hm
      exact mapper e0 he0 heq.symm
    · simp only [List.mem_singleton] at hs
      have hq2 : q ∈ s.SnewFam (heuristicFamily nba) nba x i := by
        rw [hs] at hq; exact hq
      exact snewCase hq2
  · rw [heuristicDetRelocPreSlice nba s x i hdet] at he
    rcases List.mem_append.mp he with hm | hs
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hm
      exact mapper e0 he0 heq.symm
    · simp only [List.mem_singleton] at hs
      have hq2 : q ∈ s.SnewFam (heuristicFamily nba) nba x i := by
        rw [hs] at hq; exact hq
      exact snewCase hq2
  · by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [heuristicToPreSliceOfEmpty nba s x i hbrk hQt] at he
      rcases List.mem_append.mp he with hm | hs
      · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hm
        exact mapper e0 he0 heq.symm
      · simp only [List.mem_singleton] at hs
        have hq2 : q ∈ s.SnewFam (heuristicFamily nba) nba x i
            ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) := by
          rw [hs] at hq; exact hq
        exact snewStoreCase hq2
    · rw [heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt] at he
      obtain ⟨e0, he0, heq⟩ := List.mem_map.mp he
      exact mapper e0 he0 heq.symm

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- A final-component set either carries a reduced successor of some tuple
    position, or comes from the background store. -/
lemma heuristicFinalSetMemReducedSuccOrStore [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j') :
    (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x)
    ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  by_cases hm : 0 < sl.length
  · set σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
    have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
    have hmslen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice sl σm).length := by rw [hms]
    let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      ⟨(j' : ℕ), j'.isLt⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hmslen jg
    have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
        = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hq' : q ∈ ((mergeSlice sl σm).get jm).s := by
      have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j'
          = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
      rw [hset] at hq
      rw [hget] at hq
      exact hq
    obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σm jm hq')
    have hqa' : q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get a).s := by
      simpa only [sl, RawState.pruneCompFam] using hqa
    obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp
      (prune_slice_entry_s_subset (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice a hqa')
    exact heuristicRelocEntryMemReducedSuccOrStore nba s x i
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.get b)
      (List.get_mem _ _) hqb
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]
      rfl
    exact absurd j'.isLt (by omega)




attribute [local instance] Classical.propDecidable

/-- **Family `pred_split`:** a final-set state either has a same-tuple reduced
    predecessor, a cross-tuple one, or comes from the background store. -/
lemma heuristicPredSplit [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i2 : Fin (extSetup nba).m)
    (j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i2).arity) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i2).sets j') :
    (∃ p : Fin (s.comps i2).arity, q ∈ (s.comps i2).reducedSucc nba p x)
    ∨ (∃ (i1 : Fin (extSetup nba).m), i1 ≠ i2 ∧
        ∃ p : Fin (s.comps i1).arity, q ∈ (s.comps i1).reducedSucc nba p x)
    ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
  rcases heuristicFinalSetMemReducedSuccOrStore nba s x dec σs i2 j' hq with
    ⟨i1, p, hp⟩ | hs
  · by_cases h : i1 = i2
    · subst h
      exact Or.inl ⟨p, hp⟩
    · exact Or.inr (Or.inl ⟨i1, h, p, hp⟩)
  · exact Or.inr (Or.inr hs)

/-- `heuristicGoodLeft` is a bad-path start. -/
lemma heuristicGoodLeft_bad [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l) :
    heuristicBadFromSameN nba dec σs w t i l := by
  have hmem := (heuristicGoodLeft_spec nba dec σs w t i k hk hl).2.1
  rw [heuristicGoodLeftCand, Finset.mem_filter] at hmem
  by_cases hlt : l < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · have := hmem.2
    simp only [hlt] at this
    exact this
  · simp only [hlt, Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

lemma heuristicGoodLeft_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l j : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l)
    (hj : j ∈ heuristicGoodLeftCand nba dec σs w t i k hk) : j ≤ l :=
  (heuristicGoodLeft_spec nba dec σs w t i k hk hl).2.2 j hj

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- A merged-entry state appears in some final-component set. -/
lemma heuristicMemFinalCompOfMemMergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g).s) :
    ∃ j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j' := by
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).length := by
    rw [hms]
  have hg : (g : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hlen, mergeSlice_length]
    exact g.isLt
  let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := ⟨(g : ℕ), hg⟩
  let jm : Fin (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).length :=
    Fin.cast hlen jg
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).get jm := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_of_eq hms jg.isLt
  let j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    ⟨(g : ℕ), by
      change (g : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact hg⟩
  refine ⟨j', ?_⟩
  have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j'
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
  rw [hset, hget]
  have hjm : jm = ⟨(g : ℕ), by rw [mergeSlice_length]; exact g.isLt⟩ := Fin.ext rfl
  rw [hjm]
  have hget2 : (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).get
      ⟨(g : ℕ), by rw [mergeSlice_length]; exact g.isLt⟩
      = mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g := by
    rw [List.get_eq_getElem, mergeSlice_getElem]
  rw [hget2]
  exact hq




/-- The slot carrying rank `r` in tuple `i'` at time `t`. -/
noncomputable def heuristicSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin (extSetup nba).m) (r : ℕ)
    (hr : r ∈ (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.map (·.r))) :
    Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.length) :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hr),
    by simpa [List.length_map] using (Classical.choose_spec (List.mem_iff_getElem.mp hr)).1⟩

/-- The slot's rank is `r`. -/
lemma heuristicSlot_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin (extSetup nba).m) (r : ℕ)
    (hr : r ∈ (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.map (·.r))) :
    (((heuristicRun nba dec σs w t).pruneCompFam (heuristicFamily nba) nba (w t) dec i').slice.get
      (heuristicSlot nba dec σs w t i' r hr)).r = r := by
  have h := (Classical.choose_spec (List.mem_iff_getElem.mp hr)).2
  rw [List.getElem_map] at h
  rw [List.get_eq_getElem]
  exact h

/-- The rank-`r` carrier of tuple `i'` at time `t`. -/
noncomputable def heuristicRankSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin (extSetup nba).m) (r : ℕ) : Set Q :=
  ⋃ e : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.length),
    if (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.get e).r = r
      then (((heuristicRun nba dec σs w t).pruneCompFam
        (heuristicFamily nba) nba (w t) dec i').slice.get e).s
      else ∅

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- A non-red old rank of a family tuple survives in the pruned slice. -/
lemma heuristicExistsSliceEntryOfNred [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {k : ℕ}
    (hk_t : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = k)
    (hnred : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice, e.r = k := by
  classical
  obtain ⟨p, hp⟩ := hk_t
  have hmem := heuristicCompRankMemReloc nba s x i p
  rw [hp] at hmem
  have himg : k ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      none [] ⟨[], [], []⟩).imgAlphaHat := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
    rw [← her]
    exact imgAlphaHat_mem_of_mem _ e he
  by_contra hcon
  apply hnred
  change k ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
    (dec := dec)).red
  rw [prune_red, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_iff]
  refine ⟨himg, ?_⟩
  intro hsl
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  exact hcon ⟨e, he, her⟩




/-- **The successor rank-`k` index is the merge group of the rank-`k` slot
(family).** -/
lemma heuristicRankIdxEqGrpKSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k) :
    ∃ (hg : (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec) hm).grp kSlot
        < ((heuristicRun nba dec σs w t).finalCompCFam
            (heuristicFamily nba) nba (w t) dec σs i).arity),
      heuristicRankIdx nba dec σs w (t + 1) i k hk'
        = ⟨(σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
              (heuristicFamily nba) nba (w t) dec i).slice
              ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
              ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec) hm).grp
            kSlot, hg⟩ := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hslot' : (sl.get kSlot).r = k := hslot
  have hgk_rank : (mergedEntry sl σm
      ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩).r = k :=
    mergedEntry_rank_eq_of_member σm hk_le kSlot (by
      rw [List.get_eq_getElem] at hslot'
      exact hslot')
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice sl σm).length := by rw [hms]
  have hgrpMax : (σm.grp kSlot : ℕ) < (mergeSlice sl σm).length := by
    rw [mergeSlice_length]
    exact Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)
  have hgK_merged : (σm.grp kSlot : ℕ)
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hlen]; exact hgrpMax
  have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      ⟨(σm.grp kSlot : ℕ), hgK_merged⟩).r = k := by
    let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      ⟨(σm.grp kSlot : ℕ), hgK_merged⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
    have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
        = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hjm : jm = ⟨(σm.grp kSlot : ℕ), hgrpMax⟩ := Fin.ext rfl
    rw [hget, hjm, List.get_eq_getElem]
    rw [mergeSlice_getElem σm ⟨(σm.grp kSlot : ℕ),
      mergeSlotOf_lt_grpMax σm kSlot⟩ hgrpMax]
    exact hgk_rank
  have hgK_lt : (σm.grp kSlot : ℕ)
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
    change (σm.grp kSlot : ℕ)
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
    exact hgK_merged
  have hrank_g : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(σm.grp kSlot : ℕ), hgK_lt⟩).val = k := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(σm.grp kSlot : ℕ), hgK_merged⟩).r = k
    rw [hraw, hfrozen]
  refine ⟨hgK_lt, ?_⟩
  apply (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank_injective
  apply Fin.ext
  exact (show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicRankIdx nba dec σs w (t + 1) i k hk')).val = k from by
    simpa only [s, x, heuristicRun_succ, RawState.finalStepFam] using
      heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm




/-- **Group order of the rank-`k` slot (family):** if the rank-`k` slot is
before the last slot, the successor rank-`k` index is below `grpMax`. -/
lemma heuristicRankIdxLtGrpMaxOfSlotLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hlt : kSlot < ⟨((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length - 1, by have := hm; omega⟩) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  obtain ⟨hgK, hmr⟩ := heuristicRankIdxEqGrpKSlot nba dec σs w i hm hk_le hfrozen
    kSlot hslot hk'
  have hslotE : (sl[kSlot.val]'kSlot.isLt).r = k := by
    have h := hslot
    rw [List.get_eq_getElem] at h
    exact h
  have hlast_lt : (kSlot : ℕ) < sl.length - 1 := Fin.lt_def.mp hlt
  have hlast_bound : sl.length - 1 < sl.length := by have := hm; omega
  have hgrp := Completeness.MergeSpec.grp_lt_of_right σm hk_le hslotE
    ⟨sl.length - 1, hlast_bound⟩ hlast_lt
  rw [hmr]
  change (σm.grp kSlot : ℕ) < σm.grpMax
  simpa only [MergeSpec.grpMax] using hgrp

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 4000000 in
-- Large relocation/prune terms.
/-- **The rank-`k` slot is before the last slot when `S_new` is nonempty
(family standard rule).** -/
lemma heuristicKSlotLtLastOfSnewHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) {k : ℕ}
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k))
    (hklt : k < s.stepPool + (i : ℕ))
    (hne : (s.SnewFam (heuristicFamily nba) nba x i).Nonempty) :
    kSlot < ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1, by
      have := kSlot.isLt; omega⟩ := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hhne : e.s.Nonempty := hne
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by have := kSlot.isLt; omega⟩
  have hlastval : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin).r
      = s.stepPool + (i : ℕ)) := by
    have h1 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := hlast?
    have h2 := List.getLast?_eq_getElem?
      (l := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice)
    have h3 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]? = some e := by
      rw [← h2]; exact h1
    have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
        = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h3; exact Option.some.inj h3
    rw [List.get_eq_getElem, h4]
  have hne_last : kSlot ≠ lastFin := by
    intro heq
    have h1 : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r
        = s.stepPool + (i : ℕ)) := by rw [heq]; exact hlastval
    rw [hslot] at h1; omega
  exact Fin.lt_def.mpr (by
    have hval : (kSlot : ℕ)
        ≠ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1 := by
      intro hv; exact hne_last (Fin.ext hv)
    exact lt_of_le_of_ne (Nat.le_pred_of_lt kSlot.isLt) hval)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- A merged-entry state lies in the final-component set of the group slot. -/
lemma heuristicFinalCompSetsMergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g).s) :
    ∃ (hg : (g : ℕ) < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets ⟨(g : ℕ), hg⟩ := by
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice sl σm).length := by rw [hms]
  have hgrpMax : (g : ℕ) < (mergeSlice sl σm).length := by
    rw [mergeSlice_length]; exact g.isLt
  have hg : (g : ℕ) < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
    change (g : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
    rw [hlen]; exact hgrpMax
  refine ⟨hg, ?_⟩
  let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(g : ℕ), by rw [hlen]; exact hgrpMax⟩
  let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
      = (mergeSlice sl σm).get jm := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_of_eq hms jg.isLt
  have hjm : jm = ⟨(g : ℕ), hgrpMax⟩ := Fin.ext rfl
  have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets ⟨(g : ℕ), hg⟩
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
  rw [hset, hget, hjm, List.get_eq_getElem]
  rw [mergeSlice_getElem σm g hgrpMax]
  exact hq

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 4000000 in
-- Large relocation/prune/merge terms.
/-- **An `S_new` state lies in the last merge group (family standard rule).** -/
lemma heuristicSnewMemImpliesGrpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hne : (s.SnewFam (heuristicFamily nba) nba x i).Nonempty) {q : Q}
    (hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i)
    (j : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hqj : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j) :
    (j : ℕ) = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hhne : e.s.Nonempty := by simpa only [e] using hne
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by have := hm; omega⟩
  have hlast_entry : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin)
      = e := by
    have h2 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]? = some e := by
      rw [← List.getLast?_eq_getElem?]; exact hlast?
    have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
        = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h2; exact Option.some.inj h2
    rw [List.get_eq_getElem, h4]
  have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'
      lastFin.isLt).s := by
    rw [List.get_eq_getElem] at hlast_entry
    exact hlast_entry ▸ hqSnew
  have hqmerged := Completeness.mem_mergedEntry_of_mem (l := lastFin) σm hqmem
  obtain ⟨hg, hq_comp⟩ := heuristicFinalCompSetsMergedEntry nba s x dec σs i hm
    ⟨σm.grp lastFin, mergeSlotOf_lt_grpMax σm lastFin⟩ hqmerged
  have hj_eq : j = ⟨(σm.grp lastFin : ℕ), hg⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j _ hne') hqj) hq_comp
  rw [hj_eq]
  change (σm.grp lastFin : ℕ) = σm.grpMax
  rfl

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 4000000 in
-- Large merge/rank terms.
/-- **The successor rank-`k` index is below `grpMax` when `S_new` is nonempty
(family).** -/
lemma heuristicRankIdxLtGrpMaxOfSnewHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (hne : ((heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i).Nonempty) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  have hlt := heuristicKSlotLtLastOfSnewHne nba (heuristicRun nba dec σs w t) (w t) dec i
    hstd kSlot hslot hklt hne
  exact heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen kSlot hslot hk' hlt

/-- **No good-set state is an `S_new` state (family standard rule).** -/
lemma heuristicGoodSetNotSnew [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (j : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hj : (j : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ))
    {q : Q}
    (hqj : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j) :
    q ∉ (heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i := by
  intro hqSnew
  have hne : ((heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i).Nonempty :=
    ⟨q, hqSnew⟩
  have hgrp := heuristicSnewMemImpliesGrpMax nba (heuristicRun nba dec σs w t) (w t) dec σs i
    hstd hm hne hqSnew j hqj
  have hlt := heuristicRankIdxLtGrpMaxOfSnewHne nba dec σs w i hstd hm hk_le hfrozen
    kSlot hslot hk' hklt hne
  omega




/-- **The rank-`k` right-child successor lands at rank `k` (family,
standard rule).** -/
lemma heuristicFinalCompRankEqKOfRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hk_pool : k ≤ (heuristicRun nba dec σs w n).poolSize)
    (hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity)
    (hj : (((heuristicRun nba dec σs w n).comps i).rank j).val = k)
    (q : Q) (hqr : q ∈ MComponent.rightChild nba
      ((heuristicRun nba dec σs w n).comps i) j (w n))
    (j' : Fin ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).sets j') :
    (((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).rank j').val = k := by
  classical
  let s := heuristicRun nba dec σs w n
  let x := w n
  have hjlt : (j : ℕ) < (s.comps i).arity := j.isLt
  have hk_le' : k ≤ s.mKFam (heuristicFamily nba) nba x dec := hk_le
  have hno' : ∀ v < k, v ∉ s.eventsFam (heuristicFamily nba) nba x dec := hno
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      change q ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (n + 1) (by simpa [heuristicRun] using hqQt)
  have hk_dom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank := by
    refine Completeness.le_domRank_of_not_active_below (dec := dec)
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) ?_ ?_
    · intro r hr hmem
      apply hno' r hr
      rw [RawState.eventsFam, Set.mem_union]
      rcases hmem with hg | hrr
      · refine Or.inl ?_
        rw [RawState.greenFam]
        exact Set.mem_iUnion.mpr ⟨i, by rw [hstd]; exact hg⟩
      · refine Or.inr ?_
        rw [RawState.redFam]
        exact Set.mem_iUnion.mpr ⟨i, by rw [hstd]; exact hrr⟩
    · have hpoolEq : s.poolSize = s.totalArity := by
        simpa only [s, heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
      have hcardQ : s.totalArity ≤ Fintype.card Q := by
        simpa only [s, heuristicRun] using heuristicRun_totalArity_le_card nba dec σs w n hn
      have hk_pool' : k ≤ s.poolSize := hk_pool
      have hk_card : k ≤ Fintype.card Q := by
        rw [hpoolEq] at hk_pool'
        exact le_trans hk_pool' hcardQ
      omega
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, hstd]; rfl
  have hstepLen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    omega
  have hrank : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hstepLen).r = k := by
    rw [heuristicStepPreSliceRightRank nba s x i hstd j]
    exact hj
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, hstd, standardComponentRule, MComponent.step]
    omega
  have hset := heuristicRelocSetRight nba s x i hstd j hpE
  let e : PreEntry Q := ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
    2 * (j : ℕ) + 1]'hpE)
  have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
    List.getElem_mem hpE
  have he_r : e.r = k := by
    have hstepArity : 2 * (j : ℕ) + 1
        < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]
      omega
    have hrelocRank := heuristicStandardRelocPreSliceRank nba s x i hstd
      (2 * (j : ℕ) + 1) hstepArity hpE
    change ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).r = k
    rw [hrelocRank]
    rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ))
      (by rw [MComponent.toPreSlice_length]; exact hstepArity) hstepLen]
    exact hrank
  have hq_e : q ∈ e.s := by
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hw; exact hw.2 hqprt
    change q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).s
    rw [hset]
    exact ⟨hqr, hqW⟩
  obtain ⟨e', he'_mem, he'_s, he'_le⟩ :=
    nonempty_entry_survives_prune_rank_le (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      e he_mem ⟨q, hq_e⟩ (dec := dec)
  have he'_mem' : e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := he'_mem
  have he'_r : e'.r = k := by
    by_cases h : e'.r = k
    · exact h
    · exfalso
      have hdisj : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
          (fun a b => Disjoint a.s b.s) :=
        toPreSlice_pairwise_disjoint _
      have huni : ∀ e'' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
          e''.s = e.s → e''.r = e.r :=
        fun e'' he'' hse => pairwise_disjoint_set_rank hdisj he'' he_mem hse (hse ▸ ⟨q, hq_e⟩)
      have hfloor := consolidated_green_floor
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) e he_mem ⟨q, hq_e⟩ huni e' he'_mem he'_s (by rw [he_r]; exact h)
      have hk_e : k ≤ e'.r := le_trans hk_dom hfloor
      rw [he_r] at he'_le
      omega
  have hk_slice : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'_mem', he'_r⟩
  let sl := heuristicSlot nba dec σs w n i k hk_slice
  have hsl_r : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl)).r = k :=
    heuristicSlot_spec nba dec σs w n i k hk_slice
  have hsl_r' : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[(sl : ℕ)]'sl.isLt)).r
      = k := by
    have h := hsl_r; rw [List.get_eq_getElem] at h; exact h
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e', he'_mem'⟩
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp he'_mem'
  have hidx' : (⟨idx, hidx⟩ : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
      = sl := by
    apply Fin.ext
    apply heuristicPrunedSliceRankInj nba s x dec i (n := idx) (m := (sl : ℕ)) hidx sl.isLt
    rw [hsl_r', show (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      idx]'hidx)).r = k from by rw [hidx_eq, he'_r]]
  have hq_sl : q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl)).s := by
    have hge : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl = e' := by
      rw [← hidx']
      rw [List.get_eq_getElem, hidx_eq]
    rw [hge]; exact he'_s.symm ▸ hq_e
  let σg := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
  have hjltM : (σg.grp sl : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hms, mergeSlice_length]; exact Nat.lt_succ_of_le (σg.grp_le_grpMax sl)
  let jj : Fin ((s.mergedFam (heuristicFamily nba) nba x dec σs i).length) :=
    ⟨(σg.grp sl : ℕ), hjltM⟩
  have hgs : (σg.grp sl : ℕ) < σg.grpMax + 1 := Nat.lt_succ_of_le (σg.grp_le_grpMax sl)
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨(σg.grp sl : ℕ), hgs⟩).r = k :=
    mergedEntry_rank_eq_of_member σg hk_le' sl
      (by have h := hsl_r; rw [List.get_eq_getElem] at h; exact h)
  have hq_merged : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨(σg.grp sl : ℕ), hgs⟩).s :=
    (mem_mergedEntry_s σg ⟨(σg.grp sl : ℕ), hgs⟩ q).mpr ⟨sl, rfl, hq_sl⟩
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).length := by
    rw [hms]
  let jm : Fin (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).length :=
    Fin.cast hlen jj
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jj
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).get jm := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_of_eq hms jj.isLt
  have hgrpMax : (σg.grp sl : ℕ)
      < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).length := by
    rw [mergeSlice_length]; exact hgs
  have hjm : jm = ⟨(σg.grp sl : ℕ), hgrpMax⟩ := by
    apply Fin.ext; rfl
  have hq_fc : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(jj : ℕ), by
        change (jj : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        exact jj.isLt⟩ := by
    change q ∈ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jj).s
    rw [hget, hjm, List.get_eq_getElem]
    rw [mergeSlice_getElem σg (j := ⟨(σg.grp sl : ℕ), hgs⟩) (hj := hgrpMax)]
    exact hq_merged
  have hrank_fc : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(jj : ℕ), by
        change (jj : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        exact jj.isLt⟩).val = k := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jj).r = k
    rw [hget, hjm, List.get_eq_getElem]
    rw [mergeSlice_getElem σg (j := ⟨(σg.grp sl : ℕ), hgs⟩) (hj := hgrpMax)]
    rw [hmerged, hfrozen]
  have hj'_eq : j' = ⟨(jj : ℕ), by
      change (jj : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact jj.isLt⟩ := by
    by_contra hne
    exact (Set.disjoint_left.mp
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j' _ hne) hqj') hq_fc
  rw [hj'_eq]
  exact hrank_fc




/-- A non-empty right child is not green (family standard rule). -/
lemma heuristicPruneNotGreenOfRightChildNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) {q : Q}
    (hq : q ∈ MComponent.rightChild nba (s.comps i) j x) (hqprt : q ∈ (extSetup nba).prt i) :
    ((s.comps i).rank j : ℕ) ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green := by
  classical
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, hstd]; rfl
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, hstd, standardComponentRule, MComponent.step]
    have := j.isLt; omega
  let e : PreEntry Q := ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
    2 * (j : ℕ) + 1]'hpE)
  have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
    List.getElem_mem hpE
  have hset := heuristicRelocSetRight nba s x i hstd j hpE
  have hstepLen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hright : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hstepLen).r = ((s.comps i).rank j : ℕ) :=
    heuristicStepPreSliceRightRank nba s x i hstd j
  have he_r : e.r = ((s.comps i).rank j : ℕ) := by
    have hstepArity : 2 * (j : ℕ) + 1
        < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]
      have := j.isLt; omega
    have hrelocRank := heuristicStandardRelocPreSliceRank nba s x i hstd
      (2 * (j : ℕ) + 1) hstepArity hpE
    change ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).r = ((s.comps i).rank j : ℕ)
    rw [hrelocRank]
    rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ))
      (by rw [MComponent.toPreSlice_length]; exact hstepArity) hstepLen]
    exact hright
  have hne : e.s.Nonempty := by
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hw; exact hw.2 hqprt
    change ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).s.Nonempty
    rw [hset]
    exact ⟨q, hq, hqW⟩
  have hnod : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r)).Nodup :=
    toPreSlice_ranks_nodup _
  have h := not_green_of_nonempty_entry (dec := dec)
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he_mem hne hnod he_r
  simpa only [RawState.pruneCompFam] using h

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- An unmarked family DAG edge carries a non-accepting reduced successor. -/
lemma heuristicExistsNaccSpecN [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity)
    (hedge : heuristicDagEdgeXN nba dec σs s x i1 j hj i2 j' hj')
    (hnm : ¬ heuristicDagMarkedXN nba dec σs s x i1 j hj i2 j' hj') :
    ∃ q, q ∈ (s.comps i1).reducedSucc nba ⟨j, hj⟩ x
      ∧ q ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).sets ⟨j', hj'⟩
      ∧ q ∉ nba.accept := by
  classical
  obtain ⟨q, hq⟩ := hedge
  by_cases hacc : q ∈ nba.accept
  · by_contra hcon
    push Not at hcon
    exact hnm fun q' hq' => hcon q' hq'.1 hq'.2
  · exact ⟨q, hq.1, hq.2, hacc⟩

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 8000000 in
-- Large run/merge terms.
/-- **The family rank-`k` lineage step** (standard rule): an unmarked edge out
of the rank-`k` set lands on the rank-`k` set at the next level and keeps `k`
from being green. -/
lemma heuristicKLineageStepOfRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hk_pool : k ≤ (heuristicRun nba dec σs w n).poolSize)
    (hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity)
    (hj : (((heuristicRun nba dec σs w n).comps i).rank j).val = k)
    (q : Q)
    (hqr : q ∈ MComponent.rightChild nba ((heuristicRun nba dec σs w n).comps i) j (w n))
    (j' : Fin ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).sets j') :
    (((heuristicRun nba dec σs w n).finalCompCFam
        (heuristicFamily nba) nba (w n) dec σs i).rank j').val = k
    ∧ k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green := by
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (n + 1) (by simpa [heuristicRun] using hqQt)
  refine ⟨heuristicFinalCompRankEqKOfRightChild nba dec σs w n hn hk_le hfrozen hk_pool
    hno i hstd j hj q hqr j' hqj', ?_⟩
  rw [← hj]
  exact heuristicPruneNotGreenOfRightChildNonempty nba (heuristicRun nba dec σs w n) (w n)
    dec i hstd j hqr hqprt

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 8000000 in
-- Large run/merge terms.
/-- **A rank-`k` node starts no bad path (family standard rule).** -/
lemma heuristicNotBadFromSameNOfRankEqK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (ht0 : 0 < t0) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : ∀ n ≥ t0,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green)
    (j0 : ℕ) (hj0 : j0 < ((heuristicRun nba dec σs w t0).comps i).arity)
    (hj0rank : (((heuristicRun nba dec σs w t0).comps i).rank ⟨j0, hj0⟩).val = k) :
    ¬ heuristicBadFromSameN nba dec σs w t0 i j0 := by
  classical
  rintro ⟨v, x, hv, h0, hx, j, hj, hj0eq, hedge, hnm⟩
  have hv_eq : v = fun s => heuristicRun nba dec σs w (t0 + s) :=
    funext (fun s => by simpa [heuristicRun] using h0 s)
  have hx_eq : x = fun s => w (t0 + s) := funext hx
  subst hv_eq
  subst hx_eq
  subst hj0eq
  have hstep : ∀ s, (((heuristicRun nba dec σs w (t0 + s)).comps i).rank
      ⟨j s, hj s⟩).val = k →
      (((heuristicRun nba dec σs w (t0 + s + 1)).comps i).rank
        ⟨j (s + 1), hj (s + 1)⟩).val = k
      ∧ k ∉ ((heuristicRun nba dec σs w (t0 + s)).pruneCompFam
          (heuristicFamily nba) nba (w (t0 + s)) dec i).green := by
    intro s ih
    obtain ⟨q, hqred, hqfc, hqna⟩ :=
      heuristicExistsNaccSpecN nba dec σs (heuristicRun nba dec σs w (t0 + s))
        (w (t0 + s)) i (j s) (hj s) i (j (s + 1)) (hj (s + 1))
        (by simpa using hedge s) (by simpa using hnm s)
    have hqr : q ∈ MComponent.rightChild nba
        ((heuristicRun nba dec σs w (t0 + s)).comps i) ⟨j s, hj s⟩ (w (t0 + s)) :=
      ⟨hqred, hqna⟩
    obtain ⟨hreg1, hreg2, hreg3, hfrozen⟩ := hreg (t0 + s) (by omega)
    let j1 : Fin (((heuristicRun nba dec σs w (t0 + s)).finalCompCFam
        (heuristicFamily nba) nba (w (t0 + s)) dec σs i).arity) :=
      ⟨j (s + 1), by
        have h := hj (s + 1)
        simp only at h
        rw [show t0 + (s + 1) = (t0 + s) + 1 from by omega] at h
        rw [heuristicRun_succ] at h
        exact h⟩
    have hres := heuristicKLineageStepOfRightChild nba dec σs w (t0 + s) (by omega)
      hreg1 hfrozen hreg2 hreg3 i hstd ⟨j s, hj s⟩ ih q hqr j1 hqfc
    refine ⟨?_, hres.2⟩
    have hnext := hres.1
    change (((heuristicRun nba dec σs w (t0 + s)).finalCompCFam
      (heuristicFamily nba) nba (w (t0 + s)) dec σs i).rank j1).val = k
    exact hnext
  have hrank : ∀ s, (((heuristicRun nba dec σs w (t0 + s)).comps i).rank
      ⟨j s, hj s⟩).val = k := by
    intro s
    induction s with
    | zero => simpa using hj0rank
    | succ s ih =>
      exact (hstep s ih).1
  have hng : ∀ s, k ∉ ((heuristicRun nba dec σs w (t0 + s)).pruneCompFam
      (heuristicFamily nba) nba (w (t0 + s)) dec i).green := fun s => (hstep s (hrank s)).2
  obtain ⟨n, hgn, hnge⟩ :=
    (hgreen.and_eventually (Filter.eventually_atTop.mpr ⟨t0, fun n hn => hn⟩)).exists
  exact hng (n - t0) (by
    rw [show t0 + (n - t0) = n from by omega]
    exact hgn)




/-- **A successor set index is a merge-group index (family).** -/
lemma heuristicFinalCompSetsEqGrp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (u : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)) {q : Q}
    (hqmem : q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s))
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity))
    (hqj' : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j') :
    ∃ (hg : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp u
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      j' = ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp u, hg⟩ := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hq' := Completeness.mem_mergedEntry_of_mem σm hqmem
  obtain ⟨hg0, hq_comp0⟩ := heuristicFinalCompSetsMergedEntry nba s x dec σs i hm
    ⟨σm.grp u, mergeSlotOf_lt_grpMax σm u⟩ hq'
  refine ⟨hg0, ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j'
      ⟨σm.grp u, hg0⟩ hne) hqj') hq_comp0

/-- **A reduced successor has a child pre-position and a pruned slot
(standard rule).** -/
lemma heuristicChildSlotOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) {q : Q} (hqprt : q ∈ (extSetup nba).prt i)
    (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    ∃ (pE : ℕ) (hpE : pE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (u : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)),
      (pE = 2 * (j : ℕ) ∨ pE = 2 * (j : ℕ) + 1)
      ∧ q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s)
      ∧ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s
          = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[pE]'hpE).s) := by
  classical
  have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
    intro hW
    exact hW.2 hqprt
  by_cases hacc : q ∈ nba.accept
  · have hleft : q ∈ MComponent.leftChild nba (s.comps i) j x := ⟨hq, hacc⟩
    have hlen : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
      simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
        RawState.stepCompFam, hstd, standardComponentRule, MComponent.step]
      have := j.isLt
      omega
    have hset := heuristicRelocSetLeft nba s x i hstd j hlen
    have hqE : q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ)]'hlen).s := by
      rw [hset]
      exact ⟨hleft, hqW⟩
    obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
      (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (2 * (j : ℕ)) hlen ⟨q, hqE⟩
    refine ⟨2 * (j : ℕ), hlen, ⟨u, hu⟩, Or.inl rfl, ?_, ?_⟩
    · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s
      rw [List.get_eq_getElem, huset]
      exact hqE
    · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s = _
      rw [List.get_eq_getElem]
      exact huset
  · have hright : q ∈ MComponent.rightChild nba (s.comps i) j x := ⟨hq, hacc⟩
    have hlen : 2 * (j : ℕ) + 1
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
      simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
        RawState.stepCompFam, hstd, standardComponentRule, MComponent.step]
      have := j.isLt
      omega
    have hset := heuristicRelocSetRight nba s x i hstd j hlen
    have hqE : q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen).s := by
      rw [hset]
      exact ⟨hright, hqW⟩
    obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
      (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (2 * (j : ℕ) + 1) hlen ⟨q, hqE⟩
    refine ⟨2 * (j : ℕ) + 1, hlen, ⟨u, hu⟩, Or.inr rfl, ?_, ?_⟩
    · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s
      rw [List.get_eq_getElem, huset]
      exact hqE
    · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s = _
      rw [List.get_eq_getElem]
      exact huset

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- The left-child entry of the relocated pre-slice is accepting (family). -/
lemma heuristicRelocLeftChildSubsetAccept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpE : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hpE).s
      ⊆ nba.accept) := by
  rw [heuristicRelocSetLeft nba s x i hstd j hpE]
  intro y hy
  exact hy.1.2

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 4000000 in
-- Large relocation/rank terms.
/-- The relocated pre-slice position of the rank-`k` right child (family). -/
lemma heuristicRelocRightChildRankK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ∃ (p_k : ℕ) (hp_k : p_k < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      p_k = 2 * (j : ℕ) + 1
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).r
          = ((s.comps i).rank j).val) := by
  classical
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, hstd]; rfl
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, hstd, standardComponentRule, MComponent.step]
    have := j.isLt; omega
  refine ⟨2 * (j : ℕ) + 1, hpE, rfl, ?_⟩
  have hstepArity : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]
    have := j.isLt; omega
  have hrelocRank := heuristicStandardRelocPreSliceRank nba s x i hstd
    (2 * (j : ℕ) + 1) hstepArity hpE
  rw [hrelocRank]
  have hstepLen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ))
    (by rw [MComponent.toPreSlice_length]; exact hstepArity) hstepLen]
  exact heuristicStepPreSliceRightRank nba s x i hstd j




/-- **The k-slot's source sits at or before the rank-`k` pre-position.** -/
lemma heuristicKSlotSourceLe [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ i ≤ p_k
      ∧ kSlot = ((ps.take i).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := sliceSourceCountDec ps kSlot hq
  have hsrc := sliceRankSourceSpanDec ps hpw i hi hne_i kSlot hq hcount hsets.symm
  rcases hsrc with hrr | ⟨j, hj, hij, _, hrj, -⟩
  · have hri : (ps.get ⟨i, hi⟩).r = k := hrr.symm.trans hslot
    have hik : i = p_k := huniq i p_k hi hp_k (by rw [hri, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩
  · have hjk : j = p_k := huniq j p_k hj hp_k (by rw [hrj, hslot, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩

set_option maxHeartbeats 4000000 in
-- Large prune/filter terms.
/-- **The k-slot is at least the prune-position of any nonempty entry left of
the rank-`k` pre-position.** -/
lemma heuristicCountLeKSlotOfNonemptyLt [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {g : ℕ} (hg : g < ps.length) (hne_g : (ps.get ⟨g, hg⟩).s.Nonempty)
    (hgp : g < p_k) :
    ((ps.take g).filter (·.s.Nonempty)).length ≤ kSlot := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := sliceSourceCountDec ps kSlot hq
  have hspan := sliceRankSourceSpanDec ps hpw i hi hne_i kSlot hq hcount hsets.symm
  have hgi : g ≤ i := by
    by_contra hcon
    push Not at hcon
    rcases hspan with h | ⟨j, hj, hij, hemp, hrj, hbetween⟩
    · have hik : (ps.get ⟨i, hi⟩).r = k := by rw [← h, hslot]
      have : i = p_k := huniq i p_k hi hp_k (hik.trans hrank_k.symm)
      omega
    · have hjk : j = p_k := huniq j p_k hj hp_k (hrj.trans (hslot.trans hrank_k.symm))
      exact hbetween g hg hcon (by omega) hne_g
  rcases lt_or_eq_of_le hgi with hlt | heq
  · have hlt' := filter_nonempty_position_lt ps g i hg hi hlt hne_g
    rw [hcount] at hlt'
    exact le_of_lt hlt'
  · rw [heq, hcount]




/-- A bad-left candidate yields a `some` good-left neighbour at least as
large. -/
lemma heuristicGoodLeftSomeOfMemCand [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    {j : ℕ} (hj : j ∈ heuristicGoodLeftCand nba dec σs w t i k hk) :
    ∃ l', heuristicGoodLeft nba dec σs w t i k hk = some l' ∧ j ≤ l' := by
  have hne : (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty := ⟨j, hj⟩
  set l' := (heuristicGoodLeftCand nba dec σs w t i k hk).max' hne with hl'
  have hl : heuristicGoodLeft nba dec σs w t i k hk = some l' := by
    unfold heuristicGoodLeft
    rw [dite_eq_left hne]
  exact ⟨l', hl, heuristicGoodLeft_mem_bounds nba dec σs w t i k hk hl hj⟩

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 16000000 in
-- Large run/prune/merge terms.
set_option linter.style.haveILetI false in
-- reason: the local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Left-side no-entry (family standard rule):** a successor entering the
pruned slice from a position at or left of the bad-left boundary stays at or
left of the next bad-left boundary. -/
theorem heuristicLeftNoEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (_hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    {l : ℕ} (hl : heuristicGoodLeft nba dec σs w t i k hk_t = some l)
    (j : Fin ((heuristicRun nba dec σs w t).comps i).arity) (hjle : (j : ℕ) ≤ l)
    {q : Q} (hq : q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hreg1 : ∀ n ≥ t + 1,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green) :
    ∃ l', heuristicGoodLeft nba dec σs w (t + 1) i k hk_t1 = some l'
      ∧ (j' : ℕ) ≤ l' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i hk_t (by simpa only [s, x] using hnred)
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_of_mem he
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt : (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    kSlot.isLt
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
    change (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length
    exact hkSl_lt
  have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
    exact hslot
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using
      toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- q's slot
  obtain ⟨pE_q, hpE_q, u_q, hpE_q_eq, hq_slot_q, huset_q⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd j hqprt hq
  have hpE_q_lt : pE_q < ps.length := by simpa only [ps] using hpE_q
  have hne_q : (ps[pE_q]'hpE_q_lt).s.Nonempty := ⟨q, huset_q ▸ hq_slot_q⟩
  have hqmem_q : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u_q).s := by
    simpa only [ps] using hq_slot_q
  obtain ⟨hg_q, hj'_eq⟩ :=
    heuristicFinalCompSetsEqGrp nba s x dec σs i hm u_q hqmem_q j' hqj'
  have hj'_le_grp : (j' : ℕ) ≤ (sp.grp u_q : ℕ) := by
    rw [hj'_eq]
  -- destruct the bad path from l and canonicalise
  have hl_bad : heuristicBadFromSameN nba dec σs w t i l :=
    heuristicGoodLeft_bad nba dec σs w t i k hk_t hl
  obtain ⟨v, xx, hv, h0, hx, jj, hj, hj0, hedge, hnm⟩ := hl_bad
  have hv_eq : v = fun r => heuristicRun nba dec σs w (t + r) :=
    funext (fun r => by simpa [heuristicRun] using h0 r)
  have hx_eq : xx = fun r => w (t + r) := funext hx
  subst hv_eq
  subst hx_eq
  have hj0' : jj 0 = l := hj0
  have hjle' : (j : ℕ) ≤ jj 0 := hj0'.symm ▸ hjle
  have hl_lt : jj 0 < (s.comps i).arity := by
    have h3 := heuristicGoodLeft_lt nba dec σs w t i k hk_t hl
    have h4 : l < ((heuristicRun nba dec σs w t).comps i).arity :=
      lt_trans h3 (heuristicRankIdx nba dec σs w t i k hk_t).isLt
    have h5 : jj 0 < ((heuristicRun nba dec σs w t).comps i).arity := by rw [hj0']; exact h4
    simpa only [s] using h5
  obtain ⟨q_l, hq_l_red, hq_l_fc, hq_l_na⟩ :=
    heuristicExistsNaccSpecN nba dec σs (heuristicRun nba dec σs w t) (w t)
      i (jj 0) (hj 0) i (jj 1) (hj 1) (by simpa [Nat.add_zero] using hedge 0)
      (by simpa [Nat.add_zero] using hnm 0)
  have hq_l_red_l : q_l ∈ (s.comps i).reducedSucc nba ⟨jj 0, hl_lt⟩ (w t) :=
    (by simpa only [s, x] using hq_l_red)
  have hq_l_prt : q_l ∈ (extSetup nba).prt i := by
    have hqQt : q_l ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨⟨jj 1, hj 1⟩, hq_l_fc⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨pE_l, hpE_l, u_l, hpE_l_eq, hq_l_slot, huset_l⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd ⟨jj 0, hl_lt⟩ hq_l_prt hq_l_red_l
  have hpE_l_lt : pE_l < ps.length := by simpa only [ps] using hpE_l
  have hne_l : (ps[pE_l]'hpE_l_lt).s.Nonempty := ⟨q_l, huset_l ▸ hq_l_slot⟩
  have hpE_l_right : pE_l = 2 * (jj 0) + 1 := by
    rcases hpE_l_eq with h | h
    · exfalso
      have hpE_num : 2 * (jj 0) < ps.length := h ▸ hpE_l_lt
      have hentry : ps[pE_l]'hpE_l_lt = ps[2 * (jj 0)]'hpE_num :=
        getElem_congr_idx h hpE_l_lt hpE_num
      have hq : q_l ∈ (ps[2 * (jj 0)]'hpE_num).s := hentry ▸ (huset_l ▸ hq_l_slot)
      exact hq_l_na (heuristicRelocLeftChildSubsetAccept nba s x i hstd ⟨jj 0, hl_lt⟩ hpE_num hq)
    · exact h
  have hu_le : (u_q : ℕ) ≤ (u_l : ℕ) := by
    have hpE_q_le : pE_q ≤ pE_l := by
      rw [hpE_l_right]; rcases hpE_q_eq with h | h <;> omega
    exact prune_slot_le_of_le ps hdisj hpE_q_lt hpE_l_lt hpE_q_le hne_q hne_l
      u_q.isLt u_l.isLt huset_q huset_l
  have hgrp_le : sp.grp u_q ≤ sp.grp u_l := sp.mono u_q u_l hu_le
  have hq_l_fc' : q_l ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨jj 1, hj 1⟩ := hq_l_fc
  have hq_l_mem : q_l ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u_l).s := by
    simpa only [ps] using hq_l_slot
  obtain ⟨hg_l, hj1_eq⟩ :=
    heuristicFinalCompSetsEqGrp nba s x dec σs i hm u_l hq_l_mem ⟨jj 1, hj 1⟩ hq_l_fc'
  have hj'_le_j1 : (j' : ℕ) ≤ jj 1 := by
    have h1 : (j' : ℕ) = (sp.grp u_q : ℕ) := by rw [hj'_eq]
    have h2 : (jj 1 : ℕ) = (sp.grp u_l : ℕ) := by
      have := congrArg Fin.val hj1_eq
      simpa using this
    omega
  -- u_l ≤ kSlot
  have hu_l_le_k : (u_l : ℕ) ≤ (kSlot : ℕ) := by
    obtain ⟨p_k, hp_k, hp_k_eq, hrank_k⟩ :=
      heuristicRelocRightChildRankK nba s x i hstd
        (heuristicRankIdx nba dec σs w t i k hk_t)
    have hp_k_lt : p_k < ps.length := by simpa only [ps] using hp_k
    have hp_k_num : p_k = 2 * ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ) + 1 :=
      hp_k_eq
    have huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
        (ps[a]'ha).r = (ps[b]'hb).r → a = b := by
      intro a b ha hb hab
      have ha' : a < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
        simpa only [ps, MComponent.toPreSlice_length] using ha
      have hb' : b < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
        simpa only [ps, MComponent.toPreSlice_length] using hb
      have e1 : (ps[a]'ha).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨a, ha'⟩).val := by
        simp only [ps]; rw [toPreSlice_getElem]
      have e2 : (ps[b]'hb).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨b, hb'⟩).val := by
        simp only [ps]; rw [toPreSlice_getElem]
      rw [e1, e2] at hab
      exact congrArg Fin.val
        ((s.relocCompFam (heuristicFamily nba) nba x i).rank_injective (Fin.ext hab))
    have hlt : pE_l < p_k := by
      rw [hpE_l_right, hp_k_num]
      have hle : (jj 0) < (heuristicRankIdx nba dec σs w t i k hk_t : Fin _) :=
        hj0'.symm ▸ heuristicGoodLeft_lt nba dec σs w t i k hk_t hl
      omega
    have hrank_k' : ((ps.get ⟨p_k, hp_k_lt⟩)).r = k := by
      rw [show ((ps.get ⟨p_k, hp_k_lt⟩)).r
          = ((s.comps i).rank (heuristicRankIdx nba dec σs w t i k hk_t)).val from hrank_k]
      exact heuristicRankIdx_spec nba dec σs w t i k hk_t
    have hle_slot := heuristicCountLeKSlotOfNonemptyLt ps hdisj p_k hp_k_lt hrank_k' huniq
      (kSlot : ℕ) hkSl_lt' hslot' (g := pE_l) hpE_l_lt hne_l hlt
    have hu_l_count : (u_l : ℕ) = ((ps.take pE_l).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps hdisj pE_l hpE_l_lt hne_l u_l u_l.isLt huset_l
    rw [hu_l_count]
    exact hle_slot
  have hj1_le_mr : (jj 1 : ℕ) ≤
      (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ) := by
    have h1 : (jj 1 : ℕ) = (sp.grp u_l : ℕ) := by
      have := congrArg Fin.val hj1_eq
      simpa using this
    let hres := heuristicRankIdxEqGrpKSlot nba dec σs w i hm hk_le hfrozen kSlot hslot hk_t1
    have h2 : (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ) = (sp.grp kSlot : ℕ) := by
      have := congrArg Fin.val hres.choose_spec
      simpa using this
    rw [h1, h2]
    exact sp.mono u_l kSlot hu_l_le_k
  have htail : heuristicBadFromSameN nba dec σs w (t + 1) i (jj 1) := by
    refine ⟨fun r => heuristicRun nba dec σs w (t + (r + 1)), fun r => w (t + (r + 1)),
      fun r => rfl, fun r => ?_, fun r => ?_, fun r => jj (r + 1), fun r => hj (r + 1),
      rfl, ?_, ?_⟩
    · exact congrArg (fun n => heuristicRun nba dec σs w n) (by omega)
    · exact congrArg w (by omega)
    · intro r; exact hedge (r + 1)
    · intro r; exact hnm (r + 1)
  by_cases hj1lt : (jj 1 : ℕ) < (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ)
  · have hcand : jj 1 ∈ heuristicGoodLeftCand nba dec σs w (t + 1) i k hk_t1 := by
      rw [heuristicGoodLeftCand, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1).isLt; omega
      · rw [ite_eq_left hj1lt]; exact htail
    obtain ⟨l', hl', hle⟩ :=
      heuristicGoodLeftSomeOfMemCand nba dec σs w (t + 1) i k hk_t1 hcand
    exact ⟨l', hl', le_trans hj'_le_j1 hle⟩
  · exfalso
    have hj1eq : (jj 1 : ℕ)
        = (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ) := by omega
    have hj0rank : (((heuristicRun nba dec σs w (t + 1)).comps i).rank
        ⟨jj 1, hj 1⟩).val = k := by
      have hspec := heuristicRankIdx_spec nba dec σs w (t + 1) i k hk_t1
      have hfin : (⟨jj 1, hj 1⟩ : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity)
          = heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 := by
        apply Fin.ext; simpa using hj1eq
      rw [hfin]; exact hspec
    exact heuristicNotBadFromSameNOfRankEqK nba dec σs w (by omega) i hstd hreg1 hgreen1
      (jj 1) (hj 1) hj0rank htail




/-- **A nonempty entry strictly right of the rank-`k` pre-position survives the
prune strictly right of the k-slot (dec-generic).** -/
lemma heuristicKSlotLtCountOfRight [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {pE : ℕ} (hpE : pE < ps.length) (hgt : p_k < pE) :
    kSlot < ((ps.take pE).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hile, hcount⟩ :=
    heuristicKSlotSourceLe ps hpw p_k hp_k hrank_k huniq kSlot hq hslot
  have hlt := filter_nonempty_position_lt ps i pE hi hpE (by omega) hne_i
  omega

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 16000000 in
-- Large run/prune/merge terms.
set_option linter.style.haveILetI false in
-- reason: the local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Right-side no-entry (family standard rule):** a successor of a position
strictly right of the rank-`k` position lands strictly right of the rank-`k`
position at the next level. -/
theorem heuristicRightCore [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (_hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (rIdx : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hrIdx : (((heuristicRun nba dec σs w t).comps i).rank rIdx).val = k)
    (j : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hj : (rIdx : ℕ) < (j : ℕ))
    {q : Q} (hq : q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k) :
    heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨a, ha, haeq, harank⟩ :=
    heuristicRelocRightChildRankK nba s x i hstd rIdx
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using
      toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have huniq : ∀ (u v : ℕ) (hu : u < ps.length) (hv : v < ps.length),
      (ps[u]'hu).r = (ps[v]'hv).r → u = v := by
    intro u v hu hv huv
    have hu' : u < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hu
    have hv' : v < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hv
    have e1 : (ps[u]'hu).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
        ⟨u, hu'⟩).val := by
      simp only [ps]; rw [toPreSlice_getElem]
    have e2 : (ps[v]'hv).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
        ⟨v, hv'⟩).val := by
      simp only [ps]; rw [toPreSlice_getElem]
    rw [e1, e2] at huv
    exact congrArg Fin.val
      ((s.relocCompFam (heuristicFamily nba) nba x i).rank_injective (Fin.ext huv))
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i ⟨rIdx, hrIdx⟩ (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt : (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    kSlot.isLt
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hkSl_lt
  have hk_le' : k ≤ s.mKFam (heuristicFamily nba) nba x dec := by
    simpa only [s, x] using hk_le
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have core : ∀ (pE : ℕ) (hpE : pE < ps.length), a < pE →
      q ∈ (ps[pE]'hpE).s →
        heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
    intro pE hpE hgt hqE
    have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
      change (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length
      exact hkSl_lt
    have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
      change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
        ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
      exact hslot
    have harank' : (ps.get ⟨a, ha⟩).r = k := by
      rw [show (ps.get ⟨a, ha⟩).r = ((s.comps i).rank rIdx).val from harank, hrIdx]
    have hcount : (kSlot : ℕ) < ((ps.take pE).filter (·.s.Nonempty)).length :=
      heuristicKSlotLtCountOfRight ps hdisj a (by simpa only [ps] using ha)
        harank' huniq (kSlot : ℕ) hkSl_lt' hslot' hpE hgt
    obtain ⟨u, hu, huset, hucount⟩ := prune_slice_getElem_of_nonempty ps pE hpE ⟨q, hqE⟩
    have hklt_u : (kSlot : ℕ) < u := by omega
    have hq_ps : q ∈ ((prune ps).slice[u]'hu).s := by rw [huset]; exact hqE
    have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[u]'hu).s := by
      simpa only [ps, RawState.pruneCompFam] using hq_ps
    have hq' := Completeness.mem_mergedEntry_of_mem (l := ⟨u, hu⟩) sp hqmem
    have hgrp : sp.grp kSlot < sp.grp ⟨u, hu⟩ :=
      Completeness.MergeSpec.grp_lt_of_right sp hk_le' hslot ⟨u, hu⟩ hklt_u
    obtain ⟨hgU, hq_comp⟩ :=
      heuristicFinalCompSetsMergedEntry nba s x dec σs i hpos
        ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hq'
    have hj'_eq : j' = ⟨(sp.grp ⟨u, hu⟩ : ℕ), hgU⟩ := by
      by_contra hne
      exact (Set.disjoint_left.mp
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j' _ hne) hqj') hq_comp
    have hgrpMax : (sp.grp kSlot : ℕ)
        < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length := by
      rw [mergeSlice_length]
      exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot)
    have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length := by
      rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos]
    have hgK_merged : (sp.grp kSlot : ℕ)
        < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
      rw [hlen]; exact hgrpMax
    have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(sp.grp kSlot : ℕ), hgK_merged⟩).r = k := by
      let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
        ⟨(sp.grp kSlot : ℕ), hgK_merged⟩
      let jm : Fin (mergeSlice
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length :=
        Fin.cast hlen jg
      have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
          = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).get jm := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_of_eq
          (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos) jg.isLt
      have hjm : jm = ⟨(sp.grp kSlot : ℕ), hgrpMax⟩ := by
        apply Fin.ext; rfl
      rw [hget, hjm, List.get_eq_getElem]
      rw [mergeSlice_getElem sp (j := ⟨(sp.grp kSlot : ℕ),
        mergeSlotOf_lt_grpMax sp kSlot⟩) (hj := hgrpMax)]
      have hsl : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k := hslot
      rw [List.get_eq_getElem] at hsl
      exact mergedEntry_rank_eq_of_member sp hk_le' kSlot hsl
    have hgK_lt : (sp.grp kSlot : ℕ)
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
      change (sp.grp kSlot : ℕ)
        < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact hgK_merged
    have hrank_g : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        ⟨(sp.grp kSlot : ℕ), hgK_lt⟩).val = k := by
      change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
          ⟨(sp.grp kSlot : ℕ), hgK_merged⟩).r = k
      rw [hraw, hfrozen]
    have hmr_eq : heuristicRankIdx nba dec σs w (t + 1) i k hk'
        = ⟨(sp.grp kSlot : ℕ), hgK_lt⟩ := by
      apply (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank_injective
      apply Fin.ext
      exact (show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicRankIdx nba dec σs w (t + 1) i k hk')).val = k from by
        simpa only [s, x, heuristicRun_succ, RawState.finalStepFam] using
          heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm
    rw [hj'_eq, hmr_eq]
    exact Fin.lt_def.mpr hgrp
  obtain ⟨pE, hpE, u, hpEeq, hq_slot, huset⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd j hqprt hq
  have hpE_lt : pE < ps.length := by simpa only [ps] using hpE
  have hqE : q ∈ (ps[pE]'hpE_lt).s := huset ▸ hq_slot
  refine core pE hpE_lt ?_ hqE
  have ha2 : a = 2 * (rIdx : ℕ) + 1 := haeq
  rcases hpEeq with h | h
  · rw [h, ha2]; omega
  · rw [h, ha2]; omega




/-- A non-`S_new` state of a final-component set has a same-tuple reduced
successor (family standard rule). -/
lemma heuristicMemReducedSuccSameOfMemFinalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j')
    (hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i) :
    ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  by_cases hm : 0 < sl.length
  · set σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
    have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
    have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice sl σm).length := by rw [hms]
    let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      ⟨(j' : ℕ), j'.isLt⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
    have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
        = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hq' : q ∈ ((mergeSlice sl σm).get jm).s := by
      have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j'
          = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
      rw [hset] at hq
      rw [hget] at hq
      exact hq
    obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σm jm hq')
    obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp
      (prune_slice_entry_s_subset (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice a hqa)
    let e : PreEntry Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.get b
    have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
      List.get_mem _ _
    have hq_e : q ∈ e.s := hqb
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he_mem
    rcases List.mem_append.mp he_mem with hmapped | hsnew
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hmapped
      have hq0 : q ∈ e0.s := by
        rw [← heq] at hq_e
        exact hq_e.1
      have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
        simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
      have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
          = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
              s.stepPool hstepb := by
        rw [RawState.stepCompFam, hstd]
        simp only [standardComponentRule]
      have he0' : e0 ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
          (s.offset i) s.stepPool hstepb).toPreSlice := by
        rwa [hstepEq] at he0
      exact mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i) s.stepPool
        hstepb e0 he0' hq0
    · simp only [List.mem_singleton] at hsnew
      have hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i := by
        have h := hsnew ▸ hq_e
        simpa using h
      exact absurd hqSnew hnotSnew
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]; rfl
    exact absurd j'.isLt (by omega)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 16000000 in
-- Large run/prune/merge/good-set terms.
/-- **`mGoodPred` analogue (family standard rule):** a state of the good set at
`t+1` has a predecessor in the good set at `t` connected by a run edge. -/
theorem heuristicGoodPred [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hreg1 : ∀ n ≥ t + 1,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    {q : Q}
    (hq : q ∈ heuristicGoodSet nba dec σs w (t + 1) i k hk_t1) :
    ∃ (j : Fin ((heuristicRun nba dec σs w t).comps i).arity) (p : Q),
      p ∈ ((heuristicRun nba dec σs w t).comps i).sets j
      ∧ p ∈ heuristicGoodSet nba dec σs w t i k hk_t
      ∧ nba.Tr p (w t) q
      ∧ q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t) := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  obtain ⟨j', hcond', hj'r, hqj'⟩ := hq
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    by_contra h
    have hnil : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [show s.mergedFam (heuristicFamily nba) nba x dec σs i = []
        from by unfold RawState.mergedFam; exact dite_eq_right h]
      rfl
    exact Fin.elim0 (har ▸ j')
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i (by simpa only [s, x] using hk_t)
      (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i :=
    heuristicGoodSetNotSnew nba dec σs w i hstd (by simpa only [s, x] using hm)
      (by simpa only [s, x] using hk_le) (by simpa only [s, x] using hfrozen)
      (by simpa only [s, x] using kSlot) (by simpa only [s, x] using hslot)
      (by simpa only [s, x] using hk_t1) (by simpa only [s, x] using hklt)
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam] using j')
      (by simpa only [s, x] using hj'r)
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam] using hqj')
  obtain ⟨p, hqred⟩ :=
    heuristicMemReducedSuccSameOfMemFinalComp nba s x dec σs i hstd j'
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam] using hqj')
      (by simpa only [s, x] using hnotSnew)
  obtain ⟨r, hrj, htr⟩ := LTS.mem_setImage.mp hqred.1
  refine ⟨p, r, ?_, ⟨p, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hrj
  · intro l hl
    by_contra hle
    push Not at hle
    obtain ⟨l', hl', hle'⟩ :=
      heuristicLeftNoEntry nba dec σs w i hstd hk_le hk_pool hno hnred hfrozen hk_t
        hk_t1 hl p hle hqred j' hqj' hreg1 hgreen1
    exact absurd (hcond' l' hl') (not_lt.mpr hle')
  · by_contra hcon
    push Not at hcon
    exact absurd
      (heuristicRightCore nba dec σs w i hstd hk_le hk_pool hno hnred hfrozen
        (heuristicRankIdx nba dec σs w t i k hk_t)
        (heuristicRankIdx_spec nba dec σs w t i k hk_t) p hcon hqred j' hqj' hk_t1)
      (not_lt.mpr hj'r)
  · exact hrj
  · exact htr
  · exact hqred




/-- A family unmarked run of length `S` starting at level `t` in tuple `i`. -/
def heuristicUnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t S : ℕ) (i : Fin (extSetup nba).m) (p : ℕ → ℕ) : Prop :=
  ∃ (hp : ∀ r ≤ S, p r < ((heuristicRun nba dec σs w (t + r)).comps i).arity),
    (∀ r (hr : r < S), heuristicDagEdgeXN nba dec σs
        (heuristicRun nba dec σs w (t + r)) (w (t + r)) i (p r) (hp r (Nat.le_of_lt hr))
        i (p (r + 1)) (by
          have h := hp (r + 1) (by omega)
          rwa [show t + (r + 1) = (t + r) + 1 from rfl] at h))
    ∧ (∀ r (hr : r < S), ¬ heuristicDagMarkedXN nba dec σs
        (heuristicRun nba dec σs w (t + r)) (w (t + r)) i (p r) (hp r (Nat.le_of_lt hr))
        i (p (r + 1)) (by
          have h := hp (r + 1) (by omega)
          rwa [show t + (r + 1) = (t + r) + 1 from rfl] at h))

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 16000000 in
-- Large good-set/regime terms.
/-- **Good-pieces path half (family standard rule):** every state of the good
set at `t+S` is reached from a good-set state at `t` by an accepting segment. -/
theorem heuristicGoodReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRegime nba dec σs w k t0 i) {t S : ℕ} (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hS : ∀ (p : ℕ → ℕ),
      p 0 ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) →
      (∀ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l → l < p 0) →
      ¬ heuristicUnmarkedRun nba dec σs w t S i p)
    {q : Q}
    (hq : q ∈ heuristicGoodSet nba dec σs w (t + S) i k
      ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1)) :
    ∃ (p : Q), p ∈ heuristicGoodSet nba dec σs w t i k hk_t ∧
      ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
        (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
        ∃ r < S, qs (r + 1) ∈ nba.accept := by
  classical
  let hkAt : ∀ r, ∃ p : Fin ((heuristicRun nba dec σs w (t + r)).comps i).arity,
      (((heuristicRun nba dec σs w (t + r)).comps i).rank p).val = k :=
    fun r => (hreg.1 (t + r) (by omega)).2.2.2.2.2.1
  let G : ℕ → Set Q := fun r => heuristicGoodSet nba dec σs w (t + r) i k (hkAt r)
  let RR : ℕ → Q → Q → Prop := fun r p q' =>
    ∃ j : Fin ((heuristicRun nba dec σs w (t + r)).comps i).arity,
      p ∈ ((heuristicRun nba dec σs w (t + r)).comps i).sets j
      ∧ q' ∈ ((heuristicRun nba dec σs w (t + r)).comps i).reducedSucc nba j (w (t + r))
      ∧ nba.Tr p (w (t + r)) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨hk, hk_pool, hno, hnred, hfrozen, -, hklt⟩ := hreg.1 (t + r) (by omega)
    have hk_t1 := hkAt (r + 1)
    have hreg1 : ∀ n ≥ (t + r) + 1,
        k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
        ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
            (heuristicFamily nba) nba (w n) dec)
        ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
            (heuristicFamily nba) nba (w n) dec σs) k = k := by
      intro n hn
      obtain ⟨a, b, c, -, d, -, -⟩ := hreg.1 n (by omega)
      exact ⟨a, b, c, d⟩
    obtain ⟨j, p, hpS, hpG, htr, hred⟩ :=
      heuristicGoodPred nba dec σs w i hstd hk hk_pool hno hnred hfrozen (hkAt r) hk_t1
        hreg1 hreg.2 hklt (by exact hq')
    exact ⟨p, hpG, j, hpS, hred, htr⟩
  obtain ⟨pf, hpf0, hpfS, hpfIP⟩ :=
    ancestor G RR hR S q (by simpa only [G] using hq) 0 (by omega)
  have hspec : ∀ r, r ≤ S → ∃ j : Fin ((heuristicRun nba dec σs w (t + r)).comps i).arity,
      (∀ l, heuristicGoodLeft nba dec σs w (t + r) i k (hkAt r) = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + r) i k (hkAt r) : ℕ)
      ∧ pf r ∈ ((heuristicRun nba dec σs w (t + r)).comps i).sets j := by
    intro r hr
    exact hpfIP.inS r (by omega) hr
  choose pos hpos using hspec
  let Qpos : ℕ → ℕ := fun r => if hr : r ≤ S then (pos r hr : ℕ) else 0
  have hQpos : ∀ r (hr : r ≤ S), Qpos r = (pos r hr : ℕ) := by
    intro r hr
    simp only [Qpos]
    rw [dite_eq_left hr]
  refine ⟨pf 0, ?_, pf, rfl, hpfS, ?_, ?_⟩
  · rw [heuristicGoodSet_congr_hk nba dec σs w t i k hk_t (hkAt 0)]
    exact hpf0
  · intro r hr
    exact (hpfIP.step r (by omega) hr).choose_spec.2.2
  · by_contra hnoacc
    push Not at hnoacc
    have hbound : ∀ r ≤ S, Qpos r < ((heuristicRun nba dec σs w (t + r)).comps i).arity := by
      intro r hr
      rw [hQpos r hr]
      exact (pos r hr).isLt
    have hpath : heuristicUnmarkedRun nba dec σs w t S i Qpos := by
      refine ⟨hbound, ?_, ?_⟩
      · intro r hr
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((heuristicRun nba dec σs w (t + r)).comps i).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        refine ⟨pf (r + 1), ?_, ?_⟩
        · simpa only [hQpos r (by omega), huniq] using
            (hpfIP.step r (by omega) hr).choose_spec.2.1
        · change pf (r + 1) ∈ ((heuristicRun nba dec σs w (t + r + 1)).comps i).sets
            ⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩
          rw [show (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
                Fin ((heuristicRun nba dec σs w (t + r + 1)).comps i).arity)
              = pos (r + 1) (by omega) from Fin.ext (hQpos (r + 1) (by omega))]
          exact (hpos (r + 1) (by omega)).2.2
      · intro r hr hmarked
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((heuristicRun nba dec σs w (t + r)).comps i).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        refine hnoacc r hr (hmarked ?_)
        refine ⟨?_, ?_⟩
        · simpa only [hQpos r (by omega), huniq] using
            (hpfIP.step r (by omega) hr).choose_spec.2.1
        · change pf (r + 1) ∈ ((heuristicRun nba dec σs w (t + r + 1)).comps i).sets
            ⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩
          rw [show (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
                Fin ((heuristicRun nba dec σs w (t + r + 1)).comps i).arity)
              = pos (r + 1) (by omega) from Fin.ext (hQpos (r + 1) (by omega))]
          exact (hpos (r + 1) (by omega)).2.2
    refine hS Qpos ?_ ?_ hpath
    · rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).2.1
    · intro l hl
      rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).1 l hl




/-- Family run-DAG prefix reachability, indexed by the level offset `s`. -/
inductive heuristicMReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin (extSetup nba).m)
    (P : (s : ℕ) → Fin ((heuristicRun nba dec σs w (t0 + s)).comps i).arity → Prop) :
    ℕ → ℕ → Prop
  | zero (hb : j₀ < ((heuristicRun nba dec σs w t0).comps i).arity)
      (hr : P 0 ⟨j₀, hb⟩) :
      heuristicMReach nba dec σs w t0 j₀ i P 0 j₀
  | step {s j j'} (h : heuristicMReach nba dec σs w t0 j₀ i P s j)
      (hb : j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity)
      (hr : P s ⟨j, hb⟩)
      (hb' : j' < ((heuristicRun nba dec σs w (t0 + (s + 1))).comps i).arity)
      (hr' : P (s + 1) ⟨j', hb'⟩)
      (hedge : heuristicDagEdgeXN nba dec σs (heuristicRun nba dec σs w (t0 + s))
        (w (t0 + s)) i j hb i j' hb')
      (hnm : ¬ heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w (t0 + s))
        (w (t0 + s)) i j hb i j' hb') :
      heuristicMReach nba dec σs w t0 j₀ i P (s + 1) j'

/-- Family unmarked reachability (`P` trivial). -/
abbrev heuristicUReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin (extSetup nba).m) : ℕ → ℕ → Prop :=
  heuristicMReach nba dec σs w t0 j₀ i (fun _ _ => True)

lemma heuristicUReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin (extSetup nba).m}
    (h : heuristicUReach nba dec σs w t0 j₀ i s j) :
    j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity := by
  induction h with
  | zero hb _ => exact hb
  | step _ _ _ hb' _ _ _ => exact hb'

lemma heuristicUReach.start [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin (extSetup nba).m}
    (h : heuristicUReach nba dec σs w t0 j₀ i s j) (h0 : s = 0) : j = j₀ := by
  subst h0; cases h with | zero => rfl

/-- A family unmarked edge from level `L` to `L+1`. -/
def heuristicBadRel [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 s : ℕ) (i : Fin (extSetup nba).m) (j j' : ℕ) : Prop :=
  ∃ (hb : j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity)
    (hb' : j' < ((heuristicRun nba dec σs w (t0 + (s + 1))).comps i).arity),
    heuristicDagEdgeXN nba dec σs (heuristicRun nba dec σs w (t0 + s)) (w (t0 + s))
      i j hb i j' hb'
    ∧ ¬ heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w (t0 + s)) (w (t0 + s))
        i j hb i j' hb'

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- `heuristicGoodLeft = none` iff there is no bad-left candidate. -/
lemma heuristicGoodLeft_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicGoodLeft nba dec σs w t i k hk = none
      ↔ heuristicGoodLeftCand nba dec σs w t i k hk = ∅ := by
  unfold heuristicGoodLeft
  by_cases h : (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

set_option maxHeartbeats 16000000 in
-- Large good-set/regime/König terms.
set_option linter.style.haveILetI false in
-- reason: the local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **The uniform unmarked bound (family standard rule).** -/
theorem heuristicUnmarkedLengthBound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 t k : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRegime nba dec σs w k t0 i)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    ∃ S, ∀ (p : ℕ → ℕ),
      p 0 ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) →
      (∀ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l → l < p 0) →
      ¬ heuristicUnmarkedRun nba dec σs w t S i p := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  by_contra hcon
  push Not at hcon
  set S : ℕ → Set ℕ := fun s => {j | ∃ j₀ : ℕ,
    j₀ ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) ∧
    (∀ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l → l < j₀) ∧
    heuristicUReach nba dec σs w t j₀ i s j} with hSdef
  have hS : ∀ s, (S s).Nonempty := by
    intro s
    obtain ⟨p, hp0r, hp0l, hunm⟩ := hcon s
    obtain ⟨hp, heds, hnms⟩ := hunm
    have hbuild : ∀ s' ≤ s, heuristicUReach nba dec σs w t (p 0) i s' (p s') := by
      intro s'
      induction s' with
      | zero => intro _; exact heuristicMReach.zero (hp 0 (by omega)) trivial
      | succ s' ih =>
        intro hs'
        exact heuristicMReach.step (ih (by omega)) (hp s' (by omega)) trivial
          (hp (s' + 1) (by omega)) trivial (heds s' (by omega)) (hnms s' (by omega))
    exact ⟨p s, p 0, hp0r, hp0l, hbuild s le_rfl⟩
  have hSfin : ∀ s, (S s).Finite := by
    intro s
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.range (((heuristicRun nba dec σs w (t + s)).comps i).arity + 1))) ?_
    rintro j ⟨j₀, -, -, h⟩
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_lt (heuristicUReach.bound nba dec σs w h))
  have hR : ∀ s j', j' ∈ S (s + 1) → ∃ j ∈ S s,
      heuristicBadRel nba dec σs w t s i j j' := by
    rintro s j' ⟨j₀, hj₀r, hj₀l, hreach⟩
    cases hreach with
    | step h hb hr hb' hr' hedge hnm =>
      exact ⟨_, ⟨j₀, hj₀r, hj₀l, h⟩, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ :=
    konig_finite S (fun s j j' => heuristicBadRel nba dec σs w t s i j j')
      hS hSfin hR
  obtain ⟨j₀, hj₀r, hj₀l, h0reach⟩ := hfS 0
  have hf0 : f 0 = j₀ := heuristicUReach.start nba dec σs w h0reach rfl
  have hbad : heuristicBadFromSameN nba dec σs w t i (f 0) := by
    refine ⟨(fun r => heuristicRun nba dec σs w (t + r)),
          (fun r => w (t + r)), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
          f, ?_, rfl, ?_, ?_⟩
    · intro r
      obtain ⟨_, _, _, hreach⟩ := hfS r
      exact heuristicUReach.bound nba dec σs w hreach
    · intro r
      exact (hfR r).choose_spec.choose_spec.1
    · intro r
      exact (hfR r).choose_spec.choose_spec.2
  rcases lt_trichotomy (f 0) ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ) with
    hlt | heq | hgt
  · have hmem : f 0 ∈ heuristicGoodLeftCand nba dec σs w t i k hk_t := by
      rw [heuristicGoodLeftCand, Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_trans hlt (heuristicRankIdx nba dec σs w t i k hk_t).isLt, ?_⟩
      rw [ite_eq_left hlt]
      exact hbad
    obtain ⟨l, hl⟩ : ∃ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l := by
      cases hgl : heuristicGoodLeft nba dec σs w t i k hk_t with
      | none =>
        rw [heuristicGoodLeft_none_iff nba dec σs w t i k hk_t] at hgl
        exact absurd hmem (by rw [hgl]; simp)
      | some l => exact ⟨l, rfl⟩
    have hle := heuristicGoodLeft_mem_bounds nba dec σs w t i k hk_t hl hmem
    rw [hf0] at hle
    exact absurd hle (not_le.mpr (hj₀l l hl))
  · rw [heq] at hbad
    have hregNot : ∀ n ≥ t,
        k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
        ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
            (heuristicFamily nba) nba (w n) dec)
        ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
            (heuristicFamily nba) nba (w n) dec σs) k = k := by
      intro n hn
      obtain ⟨a, b, c, -, d, -, -⟩ := hreg.1 n (le_trans ht hn)
      exact ⟨a, b, c, d⟩
    exact heuristicNotBadFromSameNOfRankEqK nba dec σs w ht0 i hstd hregNot hreg.2
      ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ)
      (heuristicRankIdx nba dec σs w t i k hk_t).isLt
      (heuristicRankIdx_spec nba dec σs w t i k hk_t) hbad
  · rw [hf0] at hgt
    exact absurd hj₀r (not_le.mpr hgt)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 16000000 in
-- Large good-set/regime terms.
/-- **Good-pieces reachability (family standard rule):** there is a positive
length `S` such that every good-set state at `t+S` is reachable by an accepting
segment from a good-set state at `t`. -/
theorem heuristicGoodpieces [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRegime nba dec σs w k t0 i) {t : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    ∃ S, 0 < S ∧
      ∀ q ∈ heuristicGoodSet nba dec σs w (t + S) i k
          ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1),
        ∃ (p : Q), p ∈ heuristicGoodSet nba dec σs w t i k hk_t ∧
          ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
            (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
            ∃ r < S, qs (r + 1) ∈ nba.accept := by
  obtain ⟨S, hS⟩ := heuristicUnmarkedLengthBound nba dec σs w ht0 ht i hstd hreg hk_t
  have hSpos : 0 < S := by
    by_contra hcon
    push Not at hcon
    have hzero : S = 0 := by omega
    subst hzero
    refine hS (fun _ => ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ))
      le_rfl (fun l hl => heuristicGoodLeft_lt nba dec σs w t i k hk_t hl) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have : r = 0 := by omega
      subst this
      simpa only [Nat.add_zero] using (heuristicRankIdx nba dec σs w t i k hk_t).isLt
    · intro r hr; omega
    · intro r hr; omega
  exact ⟨S, hSpos, fun q hq => heuristicGoodReach nba dec σs w i hstd hreg ht hk_t hS hq⟩




/-- Every state of a family tuple's set at time `n` is reachable from the NBA
start by a length-`n` run prefix. -/
lemma heuristicReachFromStartOfQs [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q} {i : Fin (extSetup nba).m}
    {j : Fin ((heuristicRun nba dec σs w n).comps i).arity}
    (hq : q ∈ ((heuristicRun nba dec σs w n).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs n = q ∧
      ∀ r < n, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  have htracked : q ∈ (heuristicRun nba dec σs w n).Tracked := by
    rw [RawState.mem_tracked]
    exact Or.inr ⟨i, Set.mem_iUnion.mpr ⟨j, hq⟩⟩
  obtain ⟨u, hu0, hustep, hun⟩ := heuristicTrackedRunReach nba dec σs w n htracked
  exact ⟨u 0, hu0, u, rfl, hun, hustep⟩


/-- Every managed set of the family run is nonempty after the first step. -/
lemma heuristicRunCompsSetsNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) (i : Fin (extSetup nba).m)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity) :
    (((heuristicRun nba dec σs w n).comps i).sets j).Nonempty := by
  cases n with
  | zero => omega
  | succ m =>
    exact finalCompCFamSetsNonempty nba (heuristicRun nba dec σs w m) (w m) dec σs i j

theorem heuristicTailCompleteTransferFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j r : ℕ) (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  classical
  obtain ⟨t0, hreg⟩ := heuristicRegimeOfTailCompleteFam nba dec σs w i j r hstd hT
  let i0 : ℕ := t0 + 1
  have hi0pos : 0 < i0 := by omega
  have hi0ge : t0 ≤ i0 := by omega
  have hkAt : ∀ (t : ℕ), t0 ≤ t →
      ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
        (((heuristicRun nba dec σs w t).comps i).rank p).val = r :=
    fun t ht => (hreg.1 t ht).2.2.2.2.2.1
  let ckLen : (t : ℕ) → 0 < t → t0 ≤ t → ℕ :=
    fun t ht0 ht => (heuristicGoodpieces nba dec σs w i hstd hreg ht0 ht (hkAt t ht)).choose
  have ckLen_pos : ∀ (t : ℕ) (ht0 : 0 < t) (ht : t0 ≤ t), 0 < ckLen t ht0 ht :=
    fun t ht0 ht =>
      (Classical.choose_spec
        (heuristicGoodpieces nba dec σs w i hstd hreg ht0 ht (hkAt t ht))).1
  have ckLen_spec : ∀ (t : ℕ) (ht0 : 0 < t) (ht : t0 ≤ t) {q : Q},
      q ∈ heuristicGoodSet nba dec σs w (t + ckLen t ht0 ht) i r
          ((hreg.1 (t + ckLen t ht0 ht) (by omega)).2.2.2.2.2.1) →
      ∃ (p : Q), p ∈ heuristicGoodSet nba dec σs w t i r (hkAt t ht) ∧
        Completeness.RunSegAcc nba w t (ckLen t ht0 ht) p q :=
    fun t ht0 ht q hq =>
      (Classical.choose_spec
        (heuristicGoodpieces nba dec σs w i hstd hreg ht0 ht (hkAt t ht))).2 q hq
  let tsAux : ℕ → {t : ℕ // t0 ≤ t ∧ 0 < t} :=
    Nat.rec ⟨i0, ⟨hi0ge, hi0pos⟩⟩ (fun _ t =>
      ⟨t.1 + ckLen t.1 t.2.2 t.2.1, by
        refine ⟨le_trans t.2.1 (Nat.le_add_right _ _), ?_⟩
        exact lt_of_lt_of_le t.2.2 (Nat.le_add_right _ _)⟩)
  let ts : ℕ → ℕ := fun jj => (tsAux jj).1
  have ts_zero : ts 0 = i0 := rfl
  have ts_ge : ∀ jj, t0 ≤ ts jj := fun jj => (tsAux jj).2.1
  have ts_pos : ∀ jj, 0 < ts jj := fun jj => (tsAux jj).2.2
  have ts_succ : ∀ jj, ts (jj + 1) = ts jj + ckLen (ts jj) (ts_pos jj) (ts_ge jj) :=
    fun jj => rfl
  have ts_mono : ∀ jj, ts jj < ts (jj + 1) := by
    intro jj; rw [ts_succ]; have := ckLen_pos (ts jj) (ts_pos jj) (ts_ge jj); omega
  have ts_le : ∀ jj, jj ≤ ts jj := by
    intro jj; induction jj with
    | zero => exact Nat.zero_le _
    | succ jj ih => rw [ts_succ]; have := ckLen_pos (ts jj) (ts_pos jj) (ts_ge jj); omega
  have ts_mono_le : ∀ a b, a ≤ b → ts a ≤ ts b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (ts_mono _))
  let G : ℕ → Set Q := fun jj => if jj = 0 then nba.start
    else heuristicGoodSet nba dec σs w (ts (jj - 1)) i r (hkAt (ts (jj - 1)) (ts_ge (jj - 1)))
  let RR : ℕ → Q → Q → Prop := fun jj p q => if jj = 0
    then Completeness.RunSeg nba w 0 i0 p q ∧ p ∈ nba.start
    else Completeness.RunSegAcc nba w (ts (jj - 1))
      (ckLen (ts (jj - 1)) (ts_pos (jj - 1)) (ts_ge (jj - 1))) p q
  have hG0 : G 0 = nba.start := by dsimp only [G]; rw [ite_eq_left rfl]
  have hGsucc : ∀ jj, G (jj + 1) = heuristicGoodSet nba dec σs w (ts jj) i r
      (hkAt (ts jj) (ts_ge jj)) := by
    intro jj; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [G]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have hRR0 : ∀ p q, RR 0 p q ↔ Completeness.RunSeg nba w 0 i0 p q ∧ p ∈ nba.start := by
    intro p q; dsimp only [RR]; rw [ite_eq_left rfl]
  have hRRsucc : ∀ jj p q, RR (jj + 1) p q ↔ Completeness.RunSegAcc nba w (ts jj)
      (ckLen (ts jj) (ts_pos jj) (ts_ge jj)) p q := by
    intro jj p q; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [RR]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have hS : ∀ jj, (G jj).Nonempty := by
    intro jj
    rcases jj with _ | jj'
    · rw [hG0]; exact hne
    · rw [hGsucc jj']
      exact heuristicGoodSet_nonempty nba dec σs w (ts jj') i r _
        (fun jj2 => heuristicRunCompsSetsNonempty nba dec σs w (ts jj') (ts_pos jj') i jj2)
  have : Finite Q := Finite.of_fintype Q
  have hSfin : ∀ jj, (G jj).Finite := fun jj => (G jj).toFinite
  have hR : ∀ jj q', q' ∈ G (jj + 1) → ∃ p ∈ G jj, RR jj p q' := by
    intro jj q' hq'
    rw [hGsucc jj] at hq'
    rcases jj with _ | jj'
    · obtain ⟨j0, -, -, hset⟩ := hq'
      obtain ⟨p, hpstart, qs, hqs0, hqst, hqsrun⟩ :=
        heuristicReachFromStartOfQs nba dec σs w (ts 0) (i := i) hset
      refine ⟨p, by rw [hG0]; exact hpstart, (hRR0 p q').mpr ⟨?_, hpstart⟩⟩
      exact ⟨qs, hqs0, by simpa only [ts_zero] using hqst, fun m hm => by
        simpa only [Nat.zero_add, ts_zero] using hqsrun m (by simpa only [ts_zero] using hm)⟩
    · obtain ⟨p, hpG, hseg⟩ := ckLen_spec (ts jj') (ts_pos jj') (ts_ge jj') hq'
      exact ⟨p, by rw [hGsucc jj']; exact hpG, (hRRsucc jj' p q').mpr hseg⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite G RR hS hSfin hR
  obtain ⟨⟨segFun0, hseg0_0, hseg0_len, hseg0_exec⟩, hseg0_start⟩ :=
    (hRR0 (f 0) (f 1)).mp (hfR 0)
  have hfR' : ∀ jj, Completeness.RunSegAcc nba w (ts jj) (ckLen (ts jj) (ts_pos jj) (ts_ge jj))
      (f (jj + 1)) (f (jj + 2)) :=
    fun jj => (hRRsucc jj (f (jj + 1)) (f (jj + 2))).mp (hfR (jj + 1))
  choose segFun hsegFun_0 hsegFun_len hsegFun_exec hsegFun_acc using hfR'
  let sg : ℕ → ℕ → Q := fun jj m => if jj = 0 then segFun0 m else segFun (jj - 1) (m - ts (jj - 1))
  have sg_zero : ∀ m, sg 0 m = segFun0 m := by intro m; dsimp only [sg]; rw [ite_eq_left rfl]
  have sg_succ : ∀ jj m, sg (jj + 1) m = segFun jj (m - ts jj) := by
    intro jj m; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [sg]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have sg_exec0 : ∀ m < i0, nba.Tr (sg 0 m) (w m) (sg 0 (m + 1)) := by
    intro m hm; simpa only [sg_zero, Nat.zero_add] using hseg0_exec m hm
  have sg_exec : ∀ jj m, ts jj ≤ m → m < ts (jj + 1) →
      nba.Tr (sg (jj + 1) m) (w m) (sg (jj + 1) (m + 1)) := by
    intro jj m hbase htop
    have hlt : m - ts jj < ckLen (ts jj) (ts_pos jj) (ts_ge jj) := by have := ts_succ jj; omega
    have hex := hsegFun_exec jj (m - ts jj) hlt
    rw [sg_succ jj m, sg_succ jj (m + 1)]
    rw [show ts jj + (m - ts jj) = m from by omega] at hex
    rw [show m - ts jj + 1 = m + 1 - ts jj from by omega] at hex
    exact hex
  have sg_bdry0 : sg 0 (ts 0) = sg 1 (ts 0) := by
    rw [sg_zero, sg_succ 0 (ts 0), show ts 0 - ts 0 = 0 from by omega, hsegFun_0 0,
      ts_zero, hseg0_len]
  have ts_unbdd : ∀ n, ∃ jj, n ≤ ts jj := fun n => ⟨n, ts_le n⟩
  let segIdx : ℕ → ℕ := fun n => Nat.find (ts_unbdd n)
  have hidx_spec : ∀ n, n ≤ ts (segIdx n) := fun n => Nat.find_spec (ts_unbdd n)
  have hidx_le : ∀ n jj, n ≤ ts jj → segIdx n ≤ jj := fun n jj hj => Nat.find_min' (ts_unbdd n) hj
  have segIdx_eq : ∀ n jj, segIdx n = jj ↔ n ≤ ts jj ∧ (jj = 0 ∨ ts (jj - 1) < n) := by
    intro n jj
    constructor
    · intro h
      refine ⟨by rw [← h]; exact hidx_spec n, ?_⟩
      rcases jj with _ | jj'
      · exact Or.inl rfl
      · refine Or.inr ?_
        by_contra hcon; push Not at hcon
        have hle : segIdx n ≤ jj' := hidx_le n jj' hcon
        have hmono := ts_mono_le (segIdx n) jj' hle
        rw [h] at hmono; omega
    · rintro ⟨hj, rfl | hjlt⟩
      · apply Nat.le_zero.mp; exact hidx_le n 0 hj
      · apply le_antisymm
        · exact hidx_le n jj hj
        · by_contra hcon; push Not at hcon
          have hle : segIdx n ≤ jj - 1 := Nat.le_pred_of_lt hcon
          have hmono := ts_mono_le (segIdx n) (jj - 1) hle
          have hsp := hidx_spec n
          omega
  have sg_bdry_at : ∀ jj, 1 ≤ jj → sg jj (ts jj) = sg (jj + 1) (ts jj) := by
    intro jj hj
    rcases jj with _ | jj'
    · omega
    · rw [sg_succ jj' (ts (jj' + 1)), sg_succ (jj' + 1) (ts (jj' + 1))]
      rw [show ts (jj' + 1) - ts jj' = ckLen (ts jj') (ts_pos jj') (ts_ge jj')
        from by have := ts_succ jj'; omega]
      rw [hsegFun_len jj', show ts (jj' + 1) - ts (jj' + 1) = 0 from by omega, hsegFun_0 (jj' + 1)]
  let run : ℕ → Q := fun n => sg (segIdx n) n
  have hrun0 : run 0 = segFun0 0 := by
    have hidx0 : segIdx 0 = 0 := by
      apply Nat.le_zero.mp; exact hidx_le 0 0 (by rw [ts_zero]; exact Nat.zero_le _)
    rw [show run 0 = sg (segIdx 0) 0 from rfl, hidx0, sg_zero]
  have hrun_trans : ∀ n, nba.Tr (run n) (w n) (run (n + 1)) := by
    intro n
    set m := segIdx n with hm
    obtain ⟨hnj, hcase⟩ := (segIdx_eq n m).mp hm.symm
    by_cases hnext : n + 1 ≤ ts m
    · have hidx1 : segIdx (n + 1) = m := by
        refine (segIdx_eq (n + 1) m).mpr ⟨hnext, ?_⟩
        rcases hcase with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hnj hnext hidx1
        have hnlt : n < i0 := by rw [ts_zero] at hnj hnext; omega
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact sg_exec0 n hnlt
      · have hpos : 1 ≤ m := by
          by_contra hcon; push Not at hcon
          have hsp := hidx_spec n; rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt; omega
        have hbase : ts (m - 1) ≤ n := le_of_lt hlt
        have hjj : m - 1 + 1 = m := by omega
        have htop : n < ts (m - 1 + 1) := by
          rw [hjj]; exact lt_of_lt_of_le (Nat.lt_succ_self n) hnext
        have hs := sg_exec (m - 1) n hbase htop
        rw [hjj] at hs
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact hs
    · push Not at hnext
      have hjeq : n = ts m := by omega
      have hidx1 : segIdx (n + 1) = m + 1 := by
        refine (segIdx_eq (n + 1) (m + 1)).mpr ⟨by have := ts_mono m; omega, ?_⟩
        exact Or.inr (by rw [show m + 1 - 1 = m from by omega]; omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hjeq hidx1
        have hs := sg_exec 0 (ts 0) le_rfl (ts_mono 0)
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry0]
        exact hs
      · have hpos : 1 ≤ m := by
          by_contra hcon; push Not at hcon
          have hsp := hidx_spec n; rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt; omega
        have hs := sg_exec m (ts m) le_rfl (ts_mono m)
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry_at m hpos]
        exact hs
  have hfreq : ∀ jj, ∃ a, ts jj < a ∧ a ≤ ts (jj + 1) ∧ sg (jj + 1) a ∈ nba.accept := by
    intro jj
    obtain ⟨rr, hr, hacc⟩ := hsegFun_acc jj
    refine ⟨ts jj + (rr + 1), by omega, ?_, ?_⟩
    · have := ts_succ jj; omega
    · rw [sg_succ jj (ts jj + (rr + 1)), show ts jj + (rr + 1) - ts jj = rr + 1 from by omega]
      exact hacc
  refine ⟨run, ⟨?_, ?_⟩, ?_⟩
  · change (run 0 : Q) ∈ nba.start
    rw [hrun0, hseg0_0]; exact hseg0_start
  · intro n; exact hrun_trans n
  · rw [frequently_atTop]
    intro N
    obtain ⟨a, hgt, hle, hacc⟩ := hfreq N
    refine ⟨a, by have := ts_le N; omega, ?_⟩
    have hidx1 : segIdx a = N + 1 := by
      refine (segIdx_eq a (N + 1)).mpr ⟨hle, Or.inr ?_⟩
      rw [show N + 1 - 1 = N from by omega]; exact hgt
    change (run a : Q) ∈ nba.accept
    rw [show run a = sg (segIdx a) a from rfl, hidx1]
    exact hacc




/-- Every rule's red signal is the component prune's red set. -/
lemma heuristicSignalRedEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (extSetup nba).m) (pr : PruneResult Q) :
    (((heuristicFamily nba).component.ruleOf i).signals nba pr).2 = pr.red := by
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [hstd, standardComponentRule]
  · rw [hdet, deterministicComponentRule]
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule]

/-- Every rule's green signal rank lies in the pruned slice. -/
lemma heuristicSignalGreenMemSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [hstd, standardComponentRule] at h
    exact ((green_iff_in_slice_and_ranksAtEmpty _ r).mp h).1
  · rw [hdet, deterministicComponentRule] at h
    obtain ⟨e, he, her, -⟩ := h
    exact List.mem_map.mpr ⟨e, he, her⟩
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule] at h
    obtain ⟨e, he, her, -⟩ := h
    exact List.mem_map.mpr ⟨e, he, her⟩

/-- A pruned-slice rank is the rank of a relocated component position. -/
lemma heuristicSliceRankRelocRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)) :
    ∃ k : Fin (s.relocCompFam (heuristicFamily nba) nba x i).arity,
      ((s.relocCompFam (heuristicFamily nba) nba x i).rank k).val = r := by
  have hmem : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    exact prune_slice_ranks_subset _ r h
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A family event rank bounds the emitted priority. -/
lemma heuristicPrioFamLeOfMemEvents [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ s.eventsFam (heuristicFamily nba) nba x dec) :
    s.prioFamFaithful (heuristicFamily nba) nba x dec ≤ 2 * (r + 1) := by
  have hk := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec h
  unfold RawState.prioFamFaithful
  dsimp only
  by_cases hg : s.mKFam (heuristicFamily nba) nba x dec
      ∈ s.greenFam (heuristicFamily nba) nba x dec
  · rw [ite_eq_left hg]
    omega
  · rw [ite_eq_right hg]
    omega

/-- Same-tuple green/red disjointness (family). -/
lemma heuristicPruneNotMemGreenOfMemRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
  not_mem_green_of_mem_red (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice h

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A red rank of a component's prune is the rank of one of its positions. -/
lemma heuristicPruneRedRankOf [Fintype Q] (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).red) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ (pruneWalk c.toPreSlice none [] ⟨[], [], []⟩).imgAlphaHat := by
    rw [MComponent.mPrune, prune_red, Set.mem_ofPred_eq] at hr
    exact (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry c.toPreSlice r hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A green rank of a component's prune is the rank of one of its positions. -/
lemma heuristicPruneGreenRankOf [Fintype Q] (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).green) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ c.toPreSlice.map (·.r) := by
    rw [MComponent.mPrune, prune_green, Set.mem_ofPred_eq] at hr
    exact prune_slice_ranks_subset c.toPreSlice r (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- Cross-tuple green/red disjointness (family). -/
lemma heuristicPruneNotGreenOfRedOfNe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {i j : Fin (extSetup nba).m}
    (hij : i ≠ j) {r : ℕ}
    (hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec j).green := by
  intro hgreen
  obtain ⟨a, ha⟩ := heuristicPruneRedRankOf (s.relocCompFam (heuristicFamily nba) nba x i) hred
  obtain ⟨b, hb⟩ := heuristicPruneGreenRankOf (s.relocCompFam (heuristicFamily nba) nba x j) hgreen
  have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank a
      = (s.relocCompFam (heuristicFamily nba) nba x j).rank b := by
    apply Fin.ext
    omega
  exact (Set.disjoint_left.mp
    (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (fun i j hij => s.rank_disjoint i j hij)) i j hij))
    (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
open MacroState
variable {Q Symbol : Type*}

set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Eventual non-red from the minimal-priority condition (family):** if no
priority below `2*(k+1)` occurs infinitely often, then rank `k` is eventually
not red in tuple `i`. -/
lemma heuristicRedFinOfNoSmaller [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {i : Fin (extSetup nba).m} {k : ℕ} (hkpos : 0 < k)
    (hno : ∀ p < 2 * (k + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∀ᶠ n in atTop,
      k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
  classical
  have hno_small : ∀ s < k, ¬ ∃ᶠ n in atTop,
      s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
    intro s hsk hf
    have hshort : ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
          < 2 * (k + 1) := by
      refine hf.mono ?_
      intro n hn
      have hle := heuristicPrioFamLeOfMemEvents nba (heuristicRun nba dec σs w n) (w n) dec hn
      omega
    have hge := eventually_two_mul_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop,
      ∀ s, s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec
        → k ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec) →
        ∀ᶠ n in atTop, ∀ s < m,
          s ∉ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop,
            m ∉ (heuristicRun nba dec σs w n).eventsFam
              (heuristicFamily nba) nba (w n) dec :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key k hno_small).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * (k + 1) - 1 := by
    refine (hfreq.and_eventually hno_active).mono ?_
    intro n hn
    obtain ⟨hred, hna⟩ := hn
    have hmem : k ∈ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      rw [RawState.eventsFam, Set.mem_union]
      refine Or.inr ?_
      rw [RawState.redFam]
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rwa [heuristicSignalRedEq nba i]
    have hmkeq : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        = k := by
      unfold RawState.mKFam
      rw [dite_eq_left (show ((heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec).Nonempty from ⟨k, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k, hmem⟩ (fun b hb => hna b hb))
    have hnotg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∉ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      rw [hmkeq]
      intro hg
      rw [RawState.greenFam, Set.mem_iUnion] at hg
      obtain ⟨j, hj⟩ := hg
      have hslice_j := heuristicSignalGreenMemSlice nba
        (heuristicRun nba dec σs w n) (w n) dec j hj
      by_cases hji : j = i
      · rw [hji] at hslice_j
        have hred' : k ∈ (prune ((heuristicRun nba dec σs w n).relocCompFam
            (heuristicFamily nba) nba (w n) i).toPreSlice (dec := dec)).red := hred
        exact ((red_iff ((heuristicRun nba dec σs w n).relocCompFam
          (heuristicFamily nba) nba (w n) i).toPreSlice k).mp hred').2 hslice_j
      · obtain ⟨a, ha⟩ := heuristicSliceRankRelocRank nba
          (heuristicRun nba dec σs w n) (w n) dec j hslice_j
        obtain ⟨b, hb⟩ := heuristicPruneRedRankOf
          ((heuristicRun nba dec σs w n).relocCompFam (heuristicFamily nba) nba (w n) i) hred
        have heq : ((heuristicRun nba dec σs w n).relocCompFam
              (heuristicFamily nba) nba (w n) i).rank b
            = ((heuristicRun nba dec σs w n).relocCompFam
              (heuristicFamily nba) nba (w n) j).rank a := by
          apply Fin.ext
          omega
        exact (Set.disjoint_left.mp
          (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba
            (heuristicRun nba dec σs w n) (w n)
            (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba
              (heuristicRun nba dec σs w n) (w n)
              (fun i j hij => (heuristicRun nba dec σs w n).rank_disjoint i j hij))
            i j (Ne.symm hji)))
          (Set.mem_range.mpr ⟨b, heq⟩) (Set.mem_range.mpr ⟨a, rfl⟩)
    rw [RawState.prioFamFaithful, ite_eq_right hnotg, hmkeq]
  exact hno (2 * (k + 1) - 1) (by omega) hodd




/-- Totality and a nonempty start make the family run's tracked set nonempty at
every level. -/
lemma heuristicRunTrackedNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, (heuristicRun nba dec σs w n).Tracked.Nonempty := by
  intro n
  induction n with
  | zero =>
    obtain ⟨q, hq⟩ := hne
    refine ⟨q, ?_⟩
    rw [heuristicRun_zero, heuristicFamily_store,
      RawState.initFam_tracked nba (extSetup nba) (Set.univ : Set Q)]
    exact hq
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', htr⟩ := htotal q (w n)
    exact ⟨q', heuristicTrackedStep nba (heuristicRun nba dec σs w n) (w n) dec σs hq htr⟩




/-- Frequent existence over a finite index set yields a frequently-occurring
index (pigeonhole). -/
lemma heuristicExistsFrequentlyOfFinset {ι : Type*} (s : Finset ι)
    {p : ι → ℕ → Prop}
    (h : ∃ᶠ n in atTop, ∃ i ∈ s, p i n) :
    ∃ i ∈ s, ∃ᶠ n in atTop, p i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨n, hn⟩ := h.exists
    simp at hn
  | insert a t ha ih =>
    have h' : ∃ᶠ n in atTop, p a n ∨ (∃ i ∈ t, p i n) :=
      h.mono fun n hn => by
        obtain ⟨i, hi, hpi⟩ := hn
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact Or.inl hpi
        · exact Or.inr ⟨i, hit, hpi⟩
    rcases Filter.frequently_or_distrib.mp h' with ha' | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
    · obtain ⟨i, hi, hf⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hf⟩

set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Completeness analysis, positive green rank (family):** if the dominating
rank `k > 0` is green infinitely often and no smaller priority is infinitely
often emitted, then `TailCompleteFam` holds for some tuple at rank `k`. -/
theorem heuristicTailCompleteOfGreenPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {k : ℕ} (hkpos : 0 < k)
    (hgreen_io : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k ∧
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec)
    (hno : ∀ p < 2 * (k + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∃ (i : Fin (extSetup nba).m) (j : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j k := by
  classical
  have hfreq : ∃ᶠ n in atTop, ∃ i : Fin (extSetup nba).m,
      k ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1 := by
    refine hgreen_io.mono ?_
    rintro n ⟨-, hg⟩
    rw [RawState.greenFam, Set.mem_iUnion] at hg
    exact hg
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreq
  have hred := heuristicRedFinOfNoSmaller nba dec σs w hkpos hno (i := i)
  have hprio : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * (k + 1) := by
    refine hgreen_io.mono ?_
    rintro n ⟨hmk, hg⟩
    rw [RawState.prioFamFaithful, ite_eq_left (hmk ▸ hg), hmk]
  have hred' : ∀ᶠ n in atTop,
      k ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 := by
    refine hred.mono ?_
    intro n hn
    rwa [heuristicSignalRedEq nba i]
  have htracked := heuristicRunTrackedNonempty nba dec σs w hne htotal
  exact ⟨i, 0, fun n _ => htracked n, hred', hi, hprio, hno⟩

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Completeness analysis, green rank `0` (family):** if rank `0` is green
infinitely often in tuple `i`, red only finitely often there, and no priority
below `2` occurs infinitely often, then `TailCompleteFam` holds at rank `0`. -/
theorem heuristicTailCompleteOfGreenZeroOfSettled [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (i : Fin (extSetup nba).m)
    (hgreen_i : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1)
    (hred : ∀ᶠ n in atTop,
      0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2)
    (hno : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∃ j : ℕ, TailCompleteFam (heuristicFamily nba) nba dec σs w i j 0 := by
  classical
  have hgreen' : ∃ᶠ n in atTop,
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1 :=
    hgreen_i.mono (fun _ hn => hn.2)
  have hprio : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * (0 + 1) := by
    refine hgreen_i.mono ?_
    rintro n ⟨hmk, hg⟩
    have hmg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      rw [hmk]
      exact Set.mem_iUnion.mpr ⟨i, hg⟩
    rw [RawState.prioFamFaithful, ite_eq_left hmg, hmk]
  have htracked := heuristicRunTrackedNonempty nba dec σs w hne htotal
  exact ⟨0, fun n _ => htracked n, hred, hgreen', hprio, hno⟩

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 16000000 in
-- Large run/priority terms.
/-- **Completeness analysis (family):** DPA acceptance yields a
`TailCompleteFam` witness, given the rank-`0` red-finiteness obligation. -/
theorem heuristicTailCompleteOfAccepts [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts
      (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w)
    (hzero_red : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop,
        0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).2) :
    ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r := by
  classical
  obtain ⟨e, heven, hefreq, hemin⟩ := hacc
  obtain ⟨r, hr⟩ := heven
  subst hr
  have hfreq : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * r := by
    exact hefreq.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun, two_mul] using hn)
  have hrpos : 0 < r := by
    by_contra h
    push Not at h
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨n, hn⟩ := hfreq.exists
    have hge : 1 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec := by
      unfold RawState.prioFamFaithful
      dsimp only
      split <;> omega
    omega
  have hgreen_io : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = r - 1 ∧
      (r - 1) ∈ (heuristicRun nba dec σs w n).greenFam
        (heuristicFamily nba) nba (w n) dec := by
    refine hfreq.mono ?_
    intro n hn
    by_cases hg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec
    · rw [RawState.prioFamFaithful, ite_eq_left hg] at hn
      have hk : (heuristicRun nba dec σs w n).mKFam
          (heuristicFamily nba) nba (w n) dec = r - 1 := by omega
      exact ⟨hk, hk ▸ hg⟩
    · rw [RawState.prioFamFaithful, ite_eq_right hg] at hn
      omega
  have hno : ∀ p < 2 * ((r - 1) + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p := by
    intro p hp hf
    apply hemin p (by omega)
    exact hf.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun] using hn)
  by_cases hr1 : r = 1
  · subst hr1
    have hgreen_io0 : ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
        0 ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      simpa using hgreen_io
    have hfreqG : ∃ᶠ n in atTop, ∃ i : Fin (extSetup nba).m,
        (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1 := by
      refine hgreen_io0.mono ?_
      rintro n ⟨hmk, hg⟩
      rw [RawState.greenFam, Set.mem_iUnion] at hg
      obtain ⟨i, hi⟩ := hg
      exact ⟨i, hmk, hi⟩
    obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreqG
    have hred := hzero_red i (hi.mono (fun _ hn => hn.2))
    have hno2 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec = p := by
      simpa using hno
    obtain ⟨j, hT⟩ := heuristicTailCompleteOfGreenZeroOfSettled nba dec σs w hne htotal i
      hi hred hno2
    exact ⟨i, j, 0, hT⟩
  · have hkpos : 0 < r - 1 := by omega
    obtain ⟨i, j, hT⟩ :=
      heuristicTailCompleteOfGreenPos nba dec σs w hne htotal hkpos hgreen_io hno
    exact ⟨i, j, r - 1, hT⟩




end LeanNbadet.Determinize
