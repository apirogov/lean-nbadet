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
`extSetup`; rejecting SCCs are the only states in the ranked buffer.  The
component rule of an active tuple is chosen per SCC:

* deterministic SCC: `deterministicComponentRule`;
* accepting, non-deterministic SCC: `acceptingBreakpointComponentRule`;
* the rejecting buffer tuple: `standardComponentRule`.

The background store is the thesis all-state background store.  No correctness
claim is made in this file; it is the construction interface for the
thesis-faithful composition proof.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The per-SCC heuristic family over `extSetup`: deterministic rule on
deterministic SCCs, breakpoint rule on the other accepting SCCs, standard rule
on the rejecting buffer, and the thesis background store. -/
noncomputable def heuristicFamily [Fintype Q] (nba : NA.Buchi Q Symbol) :
    PluginFamily Q Symbol (extSetup nba) := by
  classical
  exact
    { component := ⟨fun j =>
        if j = extBufferIndex nba then standardComponentRule
        else if DeterministicOnIn nba ((extSetup nba).prt j) then
          deterministicComponentRule
        else acceptingBreakpointComponentRule (acceptingStates nba)⟩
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

/-- A non-deterministic active SCC uses the accepting breakpoint rule. -/
lemma heuristicFamily_ruleOf_active_of_not_det [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) (hi : j ≠ extBufferIndex nba)
    (hd : ¬ DeterministicOnIn nba ((extSetup nba).prt j)) :
    (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule (acceptingStates nba) := by
  classical
  unfold heuristicFamily
  dsimp only
  rw [ite_eq_right hi]
  exact ite_eq_right hd

/-- Every tuple rule of the heuristic family is standard, deterministic, or
the accepting breakpoint rule. -/
lemma heuristicFamily_ruleOf_cases [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) :
    (heuristicFamily nba).component.ruleOf j = standardComponentRule ∨
      (heuristicFamily nba).component.ruleOf j = deterministicComponentRule ∨
      (heuristicFamily nba).component.ruleOf j
        = acceptingBreakpointComponentRule (acceptingStates nba) := by
  classical
  by_cases hi : j = extBufferIndex nba
  · exact Or.inl (by simpa [hi] using heuristicFamily_ruleOf_buffer nba)
  · by_cases hd : DeterministicOnIn nba ((extSetup nba).prt j)
    · exact Or.inr (Or.inl (heuristicFamily_ruleOf_active_of_det nba j hi hd))
    · exact Or.inr (Or.inr (heuristicFamily_ruleOf_active_of_not_det nba j hi hd))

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
  rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | hbrk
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
end LeanNbadet.Determinize
