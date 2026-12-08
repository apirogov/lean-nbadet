/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition

/-!
# Generic breakpoint transfer

Relocation geometry, good-set analysis, right-side no-entry, and the
good-predecessor theorem for all-accepting SCC tuples of an arbitrary
admissible family, parameterized by `HeuristicData`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **Relocated left-child set (family breakpoint rule).** -/
lemma heuristicBreakpointRelocSetLeft (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (j : Fin (s.comps i).arity)
    (hlen : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
  classical
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    simp only [stepC,
      RawState.stepCompFam,
      RawState.stepCompOf,
      hbrk,
      acceptingBreakpointComponentRule]
  have hstepEq' : s.stepCompFam (heuristicFamily nba) nba x i = stepC := hstepEq
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have hlenStep : 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    have hc : stepC.arity = (s.comps i).arity * 2 := rfl
    rw [hstepEq]
    change 2 * (j : ℕ) < ((s.comps i).arity * 2)
    have := j.isLt; omega
  have hstepPre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice = stepC.toPreSlice :=
    congrArg MComponent.toPreSlice hstepEq
  have hlenC : 2 * (j : ℕ) < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt; omega
  have hstepEntryC : stepC.toPreSlice[2 * (j : ℕ)]'hlenC
      = (⟨MComponent.leftChild nba (s.comps i) j x,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) :=
    step_entry_even nba (s.comps i) x (s.offset i) s.stepPool hstepb j
  have hstepEntry : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep
      = (⟨MComponent.leftChild nba (s.comps i) j x,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) := by
    rw [List.getElem_of_eq hstepPre hlenStep]
    exact hstepEntryC
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · have hpre := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F
          ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i
                ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
              s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
      simpa only [F] using hpre
    have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen
        = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep) := by
      rw [List.getElem_of_eq hpre' hlen]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hlenStep)]
      rw [List.getElem_map]
    rw [hget]
    change ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep).s
        \ s.WiFam (heuristicFamily nba) nba x i = _
    rw [hstepEntry]
  · have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F := by
      simpa only [F] using hpre
    have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlen
        = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep) := by
      rw [List.getElem_of_eq hpre' hlen]
      rw [List.getElem_map]
    rw [hget]
    change ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hlenStep).s
        \ s.WiFam (heuristicFamily nba) nba x i = _
    rw [hstepEntry]

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 8000000 in
-- Large relocation terms.
/-- **Relocated right-child set (family breakpoint rule).** -/
lemma heuristicBreakpointRelocSetRight (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (j : Fin (s.comps i).arity)
    (hlen : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ) + 1]'hlen).s
      = MComponent.rightChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
  classical
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    simp only [stepC,
      RawState.stepCompFam,
      RawState.stepCompOf,
      hbrk,
      acceptingBreakpointComponentRule]
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have hlenStep : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    rw [hstepEq]
    change 2 * (j : ℕ) + 1 < (s.comps i).arity * 2
    have := j.isLt; omega
  have hstepPre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice = stepC.toPreSlice :=
    congrArg MComponent.toPreSlice hstepEq
  have hlenC : 2 * (j : ℕ) + 1 < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 * (j : ℕ) + 1 < (s.comps i).arity * 2
    have := j.isLt; omega
  have hstepEntryC : stepC.toPreSlice[2 * (j : ℕ) + 1]'hlenC
      = (⟨MComponent.rightChild nba (s.comps i) j x,
          ((s.comps i).rank j).val⟩ : PreEntry Q) :=
    step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool hstepb j
  have hstepEntry : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hlenStep
      = (⟨MComponent.rightChild nba (s.comps i) j x,
          ((s.comps i).rank j).val⟩ : PreEntry Q) := by
    rw [List.getElem_of_eq hstepPre hlenStep]
    exact hstepEntryC
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · have hpre := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F
          ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i
                ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
              s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
      simpa only [F] using hpre
    have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen
        = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (j : ℕ) + 1]'hlenStep) := by
      rw [List.getElem_of_eq hpre' hlen]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hlenStep)]
      rw [List.getElem_map]
    rw [hget]
    change ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlenStep).s \ s.WiFam (heuristicFamily nba) nba x i = _
    rw [hstepEntry]
  · have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F := by
      simpa only [F] using hpre
    have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen
        = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (j : ℕ) + 1]'hlenStep) := by
      rw [List.getElem_of_eq hpre' hlen]
      rw [List.getElem_map]
    rw [hget]
    change ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlenStep).s \ s.WiFam (heuristicFamily nba) nba x i = _
    rw [hstepEntry]




/-- Relocated breakpoint pre-slice length in the two relocation regimes. -/
lemma heuristicBreakpointRelocLen (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) :
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 ∨
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1 := by
  classical
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · right
    rw [heuristicToPreSliceOfEmpty nba s x i hbrk hQt]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam,
        RawState.stepCompOf,
        hbrk,
        acceptingBreakpointComponentRule,
        MComponent.step]
    rfl
  · left
    rw [heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt]
    simp only [List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam,
        RawState.stepCompOf,
        hbrk,
        acceptingBreakpointComponentRule,
        MComponent.step]

set_option maxHeartbeats 8000000 in
-- Large relocation/prune terms.
/-- **A reduced successor has a child pre-position and a pruned slot
(breakpoint rule).** -/
lemma heuristicBreakpointChildSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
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
    intro hW; exact hW.2 hqprt
  have hlen2 : 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rcases heuristicBreakpointRelocLen nba s x i hbrk with h | h <;> omega
  have hlen2' : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rcases heuristicBreakpointRelocLen nba s x i hbrk with h | h <;> omega
  by_cases hacc : q ∈ nba.accept
  · have hleft : q ∈ MComponent.leftChild nba (s.comps i) j x := ⟨hq, hacc⟩
    have hset := heuristicBreakpointRelocSetLeft nba s x i hbrk j hlen2
    have hqE : q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ)]'hlen2).s := by
      rw [hset]; exact ⟨hleft, hqW⟩
    obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
      (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (2 * (j : ℕ)) hlen2 ⟨q, hqE⟩
    refine ⟨2 * (j : ℕ), hlen2, ⟨u, hu⟩, Or.inl rfl, ?_, ?_⟩
    · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s
      rw [List.get_eq_getElem, huset]; exact hqE
    · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s = _
      rw [List.get_eq_getElem]; exact huset
  · have hright : q ∈ MComponent.rightChild nba (s.comps i) j x := ⟨hq, hacc⟩
    have hset := heuristicBreakpointRelocSetRight nba s x i hbrk j hlen2'
    have hqE : q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen2').s := by
      rw [hset]; exact ⟨hright, hqW⟩
    obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
      (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (2 * (j : ℕ) + 1) hlen2' ⟨q, hqE⟩
    refine ⟨2 * (j : ℕ) + 1, hlen2', ⟨u, hu⟩, Or.inr rfl, ?_, ?_⟩
    · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s
      rw [List.get_eq_getElem, huset]; exact hqE
    · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s = _
      rw [List.get_eq_getElem]; exact huset

/-- The left-child entry of the breakpoint relocated pre-slice is accepting. -/
lemma heuristicBreakpointRelocLeftChildSubsetAccept
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (j : Fin (s.comps i).arity)
    (hpE : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hpE).s
      ⊆ nba.accept) := by
  rw [heuristicBreakpointRelocSetLeft nba s x i hbrk j hpE]
  intro y hy
  exact hy.1.2




/-- **An `S_new` state lies in the last merge group (family breakpoint
rule).** -/
lemma heuristicBreakpointSnewMemImpliesGrpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    {q : Q}
    (hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i)
    (j : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity))
    (hqj : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j) :
    (j : ℕ) = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax := by
  classical
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · -- empty Qt: the pre-slice ends with Snew ∪ (store ∩ prt)
    let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
    let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
    let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i
        ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
      s.stepPool + (i : ℕ)⟩
    let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
    have hps : ps = front ++ [e] := by
      simpa only [ps, front, e] using heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hhne : e.s.Nonempty := ⟨q, Or.inl hqSnew⟩
    have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
    have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
      change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
      rw [List.getLast?_reverse, hps, hhead]
    set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
      ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
        by have := hm; omega⟩
    have hlast_entry : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin)
        = e := by
      have h2 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          lastFin.val]? = some e := by
        rw [← List.getLast?_eq_getElem?]; exact hlast?
      have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
          = e := by
        have := List.getElem?_eq_getElem lastFin.isLt
        rw [this] at h2; exact Option.some.inj h2
      rw [List.get_eq_getElem, h4]
    have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'
        lastFin.isLt).s := by
      rw [List.get_eq_getElem] at hlast_entry
      exact hlast_entry ▸ Or.inl hqSnew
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
  · -- nonempty Qt: Snew is deferred, so it cannot occur in a final set
    exfalso
    have hqQtF : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt :=
      Set.mem_iUnion.mpr ⟨j, hqj⟩
    have hqQt : q ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt :=
      RawState.finalCompCFam_Qt_subset_relocCompFam (heuristicFamily nba) nba s x dec σs i hqQtF
    have hQtEq := heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba s x i hbrk hQt
    rw [hQtEq] at hqQt
    have hqStep : q ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt := hqQt.1
    rw [RawState.SnewFam] at hqSnew
    exact hqSnew.2 hqStep




/-- **The rank-`k` slot is before the last slot when the breakpoint last entry
(`S_new ∪ store ∩ prt`) is nonempty.** -/
lemma heuristicBreakpointKSlotLtLastOfLastHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅) {k : ℕ}
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k))
    (hklt : k < s.stepPool + (i : ℕ))
    (hne : (s.SnewFam (heuristicFamily nba) nba x i
      ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i)).Nonempty) :
    kSlot < ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1, by
      have := kSlot.isLt; omega⟩ := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i
      ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
    s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using heuristicToPreSliceOfEmpty nba s x i hbrk hQt
  obtain ⟨q, hqS⟩ := hne
  have hhne' : e.s.Nonempty := ⟨q, hqS⟩
  have hhead := pruneWalk_append_singleton_head front e hhne' none [] ⟨[], [], []⟩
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large rank/merge terms.
/-- **No good-set state is an `S_new` state (family breakpoint rule).** -/
lemma heuristicBreakpointGoodSetNotSnew [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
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
  classical
  by_cases hQt : ((heuristicRun nba dec σs w t).stepCompFam
      (heuristicFamily nba) nba (w t) i).Qt = ∅
  · intro hqSnew
    have hne : ((heuristicRun nba dec σs w t).SnewFam
        (heuristicFamily nba) nba (w t) i).Nonempty := ⟨q, hqSnew⟩
    have hlast := heuristicBreakpointKSlotLtLastOfLastHne nba
      (heuristicRun nba dec σs w t) (w t) dec i hbrk hQt kSlot hslot hklt
      ⟨q, Or.inl hqSnew⟩
    have hgrp := heuristicBreakpointSnewMemImpliesGrpMax nba
      (heuristicRun nba dec σs w t) (w t) dec σs i hbrk hm hqSnew j hqj
    have hlt := heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen
      kSlot hslot hk' hlast
    omega
  · intro hqSnew
    have hqQtF : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
        (heuristicFamily nba) nba (w t) dec σs i).Qt := Set.mem_iUnion.mpr ⟨j, hqj⟩
    have hqQt : q ∈ ((heuristicRun nba dec σs w t).relocCompFam
        (heuristicFamily nba) nba (w t) i).Qt :=
      RawState.finalCompCFam_Qt_subset_relocCompFam (heuristicFamily nba) nba
        (heuristicRun nba dec σs w t) (w t) dec σs i hqQtF
    have hQtEq := heuristicRelocCompFam_Qt_breakpoint_of_nonempty nba
      (heuristicRun nba dec σs w t) (w t) i hbrk hQt
    rw [hQtEq] at hqQt
    have hqStep : q ∈ ((heuristicRun nba dec σs w t).stepCompFam
        (heuristicFamily nba) nba (w t) i).Qt := hqQt.1
    rw [RawState.SnewFam] at hqSnew
    exact hqSnew.2 hqStep




/-- **No bad path in an all-accepting breakpoint tuple.** -/
lemma heuristicBreakpointNoBadPath [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 : ℕ) (i : Fin (extSetup nba).m)
    (hacc : (extSetup nba).prt i ⊆ nba.accept) (j0 : ℕ) :
    ¬ heuristicBadFromSameN nba dec σs w t0 i j0 := by
  classical
  rintro ⟨v, x, hv, h0, hx, j, hj, hj0, hedge, hnm⟩
  have hv_eq : v = fun r => heuristicRun nba dec σs w (t0 + r) :=
    funext (fun r => by simpa [heuristicRun] using h0 r)
  have hx_eq : x = fun r => w (t0 + r) := funext hx
  subst hv_eq
  subst hx_eq
  have hnm0 := hnm 0
  apply hnm0
  intro q hq
  have hqTarget : q ∈ ((heuristicRun nba dec σs w (t0 + 1)).comps i).sets ⟨j 1, hj 1⟩ := by
    have h := hq.2
    simp only [heuristicRun, Nat.zero_add] at h ⊢
    exact h
  have hqQt : q ∈ ((heuristicRun nba dec σs w (t0 + 1)).comps i).Qt :=
    Set.mem_iUnion.mpr ⟨⟨j 1, hj 1⟩, hqTarget⟩
  have hqprt : q ∈ (extSetup nba).prt i :=
    heuristicRunCompsQtSubsetPrt nba dec σs w i (t0 + 1) hqQt
  exact hacc hqprt

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- The successor rank-`k` index is below `grpMax` when `S_new` is nonempty
(family breakpoint rule). -/
lemma heuristicBreakpointRankIdxLtGrpMaxOfLastHne [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ}
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : ((heuristicRun nba dec σs w t).stepCompFam
      (heuristicFamily nba) nba (w t) i).Qt = ∅)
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
    (hne : ((heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i
      ∪ ((heuristicRun nba dec σs w t).stepStoreFam (heuristicFamily nba) nba (w t)
          ∩ (extSetup nba).prt i)).Nonempty) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  have hlast := heuristicBreakpointKSlotLtLastOfLastHne nba
    (heuristicRun nba dec σs w t) (w t) dec i hbrk hQt kSlot hslot hklt hne
  exact heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen kSlot hslot hk' hlast

/-- No good-left candidate in an all-accepting breakpoint tuple. -/
lemma heuristicBreakpointGoodLeftEqNone [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m)
    (hacc : (extSetup nba).prt i ⊆ nba.accept) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicGoodLeft nba dec σs w t i k hk = none := by
  classical
  rw [heuristicGoodLeft_none_iff]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [heuristicGoodLeftCand, Finset.mem_filter] at hj
  by_cases hlt : j < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · have hbad : heuristicBadFromSameN nba dec σs w t i j := by
      have h := hj.2
      simp only [hlt, ite_true] at h
      exact h
    exact heuristicBreakpointNoBadPath nba dec σs w t i hacc j hbad
  · have h := hj.2
    simp only [hlt, ite_false, Bool.false_eq_true] at h

/-- Good-set membership in an all-accepting breakpoint tuple. -/
lemma heuristicBreakpointGoodSetMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hgl : heuristicGoodLeft nba dec σs w t i k hk = none) {q : Q} :
    q ∈ heuristicGoodSet nba dec σs w t i k hk
      ↔ ∃ j : Fin ((heuristicRun nba dec σs w t).comps i).arity,
          (j : ℕ) ≤ (heuristicRankIdx nba dec σs w t i k hk : ℕ)
          ∧ q ∈ ((heuristicRun nba dec σs w t).comps i).sets j := by
  rw [heuristicGoodSet]
  constructor
  · rintro ⟨j, -, hjle, hq⟩
    exact ⟨j, hjle, hq⟩
  · rintro ⟨j, hjle, hq⟩
    refine ⟨j, ?_, hjle, hq⟩
    intro l hl
    rw [hgl] at hl
    exact absurd hl (by simp)




/-- A non-last-entry state of a final-component set has a same-tuple reduced
successor (family breakpoint rule). -/
lemma heuristicBreakpointMemReducedSuccSameOfMemFinalComp [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j')
    (hnotLast : q ∉ s.SnewFam (heuristicFamily nba) nba x i
      ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i)) :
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
    have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
    have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool hstepb := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, hbrk, acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · have hpre := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
      have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
          = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
              (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
            ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i
                  ∪ (s.stepStoreFam (heuristicFamily nba) nba x
                      ∩ (extSetup nba).prt i),
                s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := hpre
      rw [hpre'] at he_mem
      rcases List.mem_append.mp he_mem with hmapped | hlast
      · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hmapped
        have hq0 : q ∈ e0.s := by
          rw [← heq] at hq_e
          exact hq_e.1
        have he0' : e0 ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
            (s.offset i) s.stepPool hstepb).toPreSlice := by
          rwa [hstepEq] at he0
        exact mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i) s.stepPool
          hstepb e0 he0' hq0
      · simp only [List.mem_singleton] at hlast
        have hqU : q ∈ s.SnewFam (heuristicFamily nba) nba x i
            ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) := by
          have h := hlast ▸ hq_e
          simpa using h
        exact absurd hqU hnotLast
    · have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt
      have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
          = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
              (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)) := hpre
      rw [hpre'] at he_mem
      obtain ⟨e0, he0, heq⟩ := List.mem_map.mp he_mem
      have hq0 : q ∈ e0.s := by
        rw [← heq] at hq_e
        exact hq_e.1
      have he0' : e0 ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
          (s.offset i) s.stepPool hstepb).toPreSlice := by
        rwa [hstepEq] at he0
      exact mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i) s.stepPool
        hstepb e0 he0' hq0
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]; rfl
    exact absurd j'.isLt (by omega)




/-- **A good-set state is not in the breakpoint last entry** (empty-`Qt`
relocation): its merge group would be `grpMax`, but the rank index is strictly
below `grpMax`. -/
lemma heuristicBreakpointGoodSetNotLast [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : ((heuristicRun nba dec σs w t).stepCompFam
      (heuristicFamily nba) nba (w t) i).Qt = ∅)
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
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hj' : (j' : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ))
    {q : Q}
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j') :
    q ∉ (heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i
      ∪ ((heuristicRun nba dec σs w t).stepStoreFam (heuristicFamily nba) nba (w t)
          ∩ (extSetup nba).prt i) := by
  classical
  intro hqU
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i
      ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
    s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e, s, x] using heuristicToPreSliceOfEmpty nba s x i hbrk hQt
  have hne : e.s.Nonempty := ⟨q, by simpa only [e] using hqU⟩
  have hhead := pruneWalk_append_singleton_head front e hne none [] ⟨[], [], []⟩
  have hlast? : sl.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  let lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by
        have hm' : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hm
        omega⟩
  have hlast_entry : sl.get lastFin = e := by
    have h2 : sl[lastFin.val]? = some e := by
      rw [← List.getLast?_eq_getElem?]; exact hlast?
    have h4 : sl[lastFin.val]'lastFin.isLt = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h2; exact Option.some.inj h2
    rw [List.get_eq_getElem, h4]
  have hq_last : q ∈ (sl.get lastFin).s := by
    rw [hlast_entry]
    exact hqU
  have hlast_r : (sl.get lastFin).r = s.stepPool + (i : ℕ) := by
    rw [hlast_entry]
  have hgrp := heuristicFinalCompSetsEqGrp nba s x dec σs i hm lastFin
    (by simpa only [sl] using hq_last) j' hqj'
  obtain ⟨hg, hj_eq⟩ := hgrp
  have hval : (j' : ℕ) = σm.grpMax := by
    have h := congrArg Fin.val hj_eq
    rw [show (j' : ℕ) = (⟨(σm.grp lastFin : ℕ), hg⟩ : Fin
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity).val from h]
    change (σm.grp lastFin : ℕ) = σm.grpMax
    rfl
  have hlt := heuristicBreakpointRankIdxLtGrpMaxOfLastHne nba dec σs w i hbrk hQt
    (by simpa only [s, x] using hm) (by simpa only [s, x] using hk_le)
    (by simpa only [s, x] using hfrozen) (by simpa only [s, x] using kSlot)
    (by simpa only [s, x] using hslot) (by simpa only [s, x] using hk')
    (by simpa only [s, x] using hklt) (by simpa only [e, s, x] using hne)
  have hlt' : (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ) < (j' : ℕ) := by
    rw [hval]
    exact hlt
  omega




/-- A final-component state has a same-tuple reduced successor when the
breakpoint step set is nonempty (`removeWrong` relocation). -/
lemma heuristicBreakpointMemReducedSuccSameOfMemFinalCompNonemptyQt [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt ≠ ∅)
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j') :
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
    have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
    have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool hstepb := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, hbrk, acceptingBreakpointComponentRule]
    have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
            (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)) := hpre
    rw [hpre'] at he_mem
    obtain ⟨e0, he0, heq⟩ := List.mem_map.mp he_mem
    have hq0 : q ∈ e0.s := by
      rw [← heq] at hq_e
      exact hq_e.1
    have he0' : e0 ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
        (s.offset i) s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he0
    exact mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i) s.stepPool
      hstepb e0 he0' hq0
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]; rfl
    exact absurd j'.isLt (by omega)




/-- The relocated pre-slice position of the rank-`k` right child (breakpoint
rule). -/
lemma heuristicBreakpointRelocRightChildRankK (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (j : Fin (s.comps i).arity) :
    ∃ (p_k : ℕ) (hp_k : p_k < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      p_k = 2 * (j : ℕ) + 1
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).r
          = ((s.comps i).rank j).val) := by
  classical
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    simp only [stepC,
      RawState.stepCompFam,
      RawState.stepCompOf,
      hbrk,
      acceptingBreakpointComponentRule]
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have hstepPre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice = stepC.toPreSlice :=
    congrArg MComponent.toPreSlice hstepEq
  have hlenC : 2 * (j : ℕ) + 1 < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 * (j : ℕ) + 1 < (s.comps i).arity * 2
    have := j.isLt; omega
  have hstepEntryC : stepC.toPreSlice[2 * (j : ℕ) + 1]'hlenC
      = (⟨MComponent.rightChild nba (s.comps i) j x,
          ((s.comps i).rank j).val⟩ : PreEntry Q) :=
    step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool hstepb j
  have hlenStep : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    rw [hstepEq]
    change 2 * (j : ℕ) + 1 < (s.comps i).arity * 2
    have := j.isLt; omega
  have hstepEntry : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hlenStep
      = (⟨MComponent.rightChild nba (s.comps i) j x,
          ((s.comps i).rank j).val⟩ : PreEntry Q) := by
    rw [List.getElem_of_eq hstepPre hlenStep]
    exact hstepEntryC
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · have hpre := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F
          ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i
                ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
              s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
      simpa only [F] using hpre
    have hlen : 2 * (j : ℕ) + 1
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [hpre']
      simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
        RawState.stepCompFam,
          RawState.stepCompOf,
          hbrk,
          acceptingBreakpointComponentRule,
          MComponent.step]
      have := j.isLt; omega
    refine ⟨2 * (j : ℕ) + 1, hlen, rfl, ?_⟩
    have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen
        = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (j : ℕ) + 1]'hlenStep) := by
      rw [List.getElem_of_eq hpre' hlen]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hlenStep)]
      rw [List.getElem_map]
    rw [hget]
    change ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hlenStep).r = ((s.comps i).rank j).val
    rw [hstepEntry]
  · have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt
    have hpre' : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F := by
      simpa only [F] using hpre
    have hlen : 2 * (j : ℕ) + 1
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [hpre']
      simp only [List.length_map, MComponent.toPreSlice_length,
        RawState.stepCompFam,
          RawState.stepCompOf,
          hbrk,
          acceptingBreakpointComponentRule,
          MComponent.step]
      have := j.isLt; omega
    refine ⟨2 * (j : ℕ) + 1, hlen, rfl, ?_⟩
    have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen
        = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (j : ℕ) + 1]'hlenStep) := by
      rw [List.getElem_of_eq hpre' hlen]
      rw [List.getElem_map]
    rw [hget]
    change ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hlenStep).r = ((s.comps i).rank j).val
    rw [hstepEntry]




set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `dec` to match `pruneCompFam`.
theorem heuristicBreakpointRightCore [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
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
    heuristicBreakpointRelocRightChildRankK nba s x i hbrk rIdx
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
        simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using
          heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm
    rw [hj'_eq, hmr_eq]
    exact Fin.lt_def.mpr hgrp
  obtain ⟨pE, hpE, u, hpEeq, hq_slot, huset⟩ :=
    heuristicBreakpointChildSlot nba s x dec i hbrk j hqprt hq
  have hpE_lt : pE < ps.length := by simpa only [ps] using hpE
  have hqE : q ∈ (ps[pE]'hpE_lt).s := huset ▸ hq_slot
  refine core pE hpE_lt ?_ hqE
  have ha2 : a = 2 * (rIdx : ℕ) + 1 := haeq
  rcases hpEeq with h | h
  · rw [h, ha2]; omega
  · rw [h, ha2]; omega




/-- **Breakpoint `GoodPred`:** a good-set state at `t+1` has a predecessor in
the good set at `t` (all-accepting tuple). -/
theorem heuristicBreakpointGoodPred [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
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
        from by unfold RawState.mergedFam RawState.mergedOf; exact dite_eq_right h]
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
  have hqred : ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x := by
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · have hnotLast : q ∉ s.SnewFam (heuristicFamily nba) nba x i
          ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) :=
        heuristicBreakpointGoodSetNotLast nba dec σs w i hbrk hQt
          (by simpa only [s, x] using hm) (by simpa only [s, x] using hk_le)
          (by simpa only [s, x] using hfrozen) (by simpa only [s, x] using kSlot)
          (by simpa only [s, x] using hslot)
          (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hk_t1)
          (by simpa only [s, x] using hklt)
          (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using j')
          (by simpa only [s, x] using hj'r)
          (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
      exact heuristicBreakpointMemReducedSuccSameOfMemFinalComp nba s x dec σs i hbrk
        j' (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
        (by simpa only [s, x] using hnotLast)
    · exact heuristicBreakpointMemReducedSuccSameOfMemFinalCompNonemptyQt nba s x dec σs i
        hbrk hQt j' (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
  obtain ⟨p, hqred⟩ := hqred
  obtain ⟨r, hrj, htr⟩ := LTS.mem_setImage.mp hqred.1
  have hple : (p : ℕ) ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) := by
    by_contra hcon
    push Not at hcon
    exact absurd hj'r (not_le.mpr
      (heuristicBreakpointRightCore nba dec σs w i hbrk hk_le hk_pool hno hnred hfrozen
        (heuristicRankIdx nba dec σs w t i k hk_t)
        (heuristicRankIdx_spec nba dec σs w t i k hk_t) p hcon hqred j' hqj'
        (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hk_t1)))
  have hgl : heuristicGoodLeft nba dec σs w t i k hk_t = none :=
    heuristicBreakpointGoodLeftEqNone nba dec σs w t i hacc k hk_t
  have hpGood : r ∈ heuristicGoodSet nba dec σs w t i k hk_t :=
    (heuristicBreakpointGoodSetMem nba dec σs w t i k hk_t hgl).mpr ⟨p, hple, hrj⟩
  exact ⟨p, r, hrj, hpGood, htr, hqred⟩




/-- **Every same-tuple run-DAG edge of an all-accepting breakpoint tuple is
marked:** its states are tracked by the tuple at the next time, hence lie in
the accepting responsibility set. -/
lemma heuristicBreakpointDagMarkedXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m)
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (j : ℕ) (hj : j < ((heuristicRun nba dec σs w t).comps i).arity)
    (j' : ℕ) (hj' : j' < ((heuristicRun nba dec σs w (t + 1)).comps i).arity) :
    heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w t) (w t)
      i j hj i j' (by
        have h := hj'
        rwa [heuristicRun_succ, RawState.finalStepFam, RawState.finalStepOf] at h) := by
  intro q hq
  have hq' : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).sets
      ⟨j', by
        have h := hj'
        rwa [heuristicRun_succ, RawState.finalStepFam, RawState.finalStepOf] at h⟩ := hq.2
  have hQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt :=
    Set.mem_iUnion.mpr ⟨_, hq'⟩
  exact hacc (heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) hQt)

set_option maxHeartbeats 8000000 in
-- Large run/DAG terms.
/-- **No positive-length unmarked run exists in an all-accepting breakpoint
tuple:** every edge is marked. -/
lemma heuristicBreakpointNotUnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t S : ℕ) (i : Fin (extSetup nba).m)
    (hacc : (extSetup nba).prt i ⊆ nba.accept) (p : ℕ → ℕ) (hS : 0 < S) :
    ¬ heuristicUnmarkedRun nba dec σs w t S i p := by
  rintro ⟨hp, -, hnm⟩
  exact hnm 0 hS
    (heuristicBreakpointDagMarkedXN nba dec σs w t i hacc (p 0) (hp 0 (by omega))
      (p 1) (hp 1 (by omega)))

set_option maxHeartbeats 8000000 in
-- Large run/final-step terms.
/-- **König extraction from eventual nonemptiness of a breakpoint track set:**
an eventually nonempty all-accepting breakpoint tuple contains an infinite
tracked accepting run. -/
theorem heuristicBreakpointTrackedRunOfEventuallyNonempty [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {N : ℕ} (hne : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps i).Qt.Nonempty) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
      (∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt) ∧
      (∀ n ≥ N, u n ∈ nba.accept) := by
  have hstep : ∀ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam
        (heuristicFamily nba) nba (w n) i).Qt.Nonempty := by
    intro n hn
    obtain ⟨q, hq⟩ := hne n hn
    obtain ⟨q', htr⟩ := htotal q (w n)
    refine ⟨q', ?_⟩
    rw [heuristicStepCompQt_eq_image]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  exact heuristicBreakpointTrackedRunOfNoBreakpoints nba dec σs w i N hbrk hne hstep hacc


set_option maxHeartbeats 8000000 in
-- Large run/acceptance terms.
/-- **Breakpoint transfer from eventual track-set nonemptiness:** an
all-accepting breakpoint tuple that tracks states from some time on yields an
accepting NBA run. -/
theorem heuristicBreakpointAcceptsOfEventuallyNonempty [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {N : ℕ} (hne : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps i).Qt.Nonempty) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨u, hstart, hrun, -, huacc⟩ :=
    heuristicBreakpointTrackedRunOfEventuallyNonempty nba dec σs w i hbrk hacc htotal hne
  exact ⟨u, ⟨hstart, hrun⟩, (Filter.eventually_atTop.2 ⟨N, huacc⟩).frequently⟩




/-- **Green slice entry for the breakpoint rule:** a green rank of a
breakpoint tuple has a nonempty pruned-slice entry of that rank. -/
lemma heuristicBreakpointExistsSliceEntryOfGreen [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) {r : ℕ}
    (h : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e.r = r ∧ e.s.Nonempty := by
  rw [hbrk, acceptingBreakpointComponentRule] at h
  simp only [deterministicComponentRule, Set.mem_ofPred_eq] at h
  obtain ⟨e, he, her, q, hq, -⟩ := h
  exact ⟨e, he, her, ⟨q, hq⟩⟩

set_option maxHeartbeats 8000000 in
-- Large relocation/merge terms.
/-- **Breakpoint rank persistence:** a component rank `r` that is present, not
red, below the dominating rank, and frozen survives to the next component. -/
lemma heuristicBreakpointExistsCompRankSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨pk, hpk, -, hrank⟩ :=
    heuristicBreakpointRelocRightChildRankK nba s x i hbrk j
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    refine List.mem_map.mpr ⟨_, List.getElem_mem hpk, ?_⟩
    rw [hrank, hj]
  have hslice := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  have hmem : e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := he
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp hmem
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, hmem⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk_le hfrozen slF hsl_r

set_option maxHeartbeats 16000000 in
-- Large regime/run terms.
/-- **Breakpoint transfer from a rank regime:** if the all-accepting breakpoint
tuple has a component rank `r` at every step of a tail (as captured by the
family regime), then the DPA accepts the word only if the NBA does. -/
theorem heuristicBreakpointAcceptsOfRegime [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) {r : ℕ}
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hreg : ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨t0, hreg⟩ := hreg
  refine heuristicBreakpointAcceptsOfEventuallyNonempty nba dec σs w i hbrk hacc htotal
    (N := t0 + 1) ?_
  intro n hn
  obtain ⟨-, -, -, -, -, hex, -⟩ := hreg n (by omega)
  obtain ⟨p, -⟩ := hex
  have hset : (((heuristicRun nba dec σs w n).comps i).sets p).Nonempty :=
    heuristicRunCompsSetsNonempty nba dec σs w n (by omega) i p
  obtain ⟨q, hq⟩ := hset
  exact ⟨q, Set.mem_iUnion.mpr ⟨p, hq⟩⟩




/-- **Old-rank breakpoint regime.** If the important rank `r` of a breakpoint
tuple is an old component rank at arbitrarily late green steps, then the
family regime holds from some time on.  Fresh restart ranks are excluded by
the hypothesis; the hypothesis is discharged separately (normalized-cut
analysis). -/
theorem heuristicBreakpointRegimeOfTailCompleteFamOld [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hgreen_old : ∀ T : ℕ, ∃ n ≥ T,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ r < (heuristicRun nba dec σs w n).poolSize) :
    ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  obtain ⟨n0, hn0T, hg0, hlt0⟩ := hgreen_old T
  have hk_le0 : r ≤ (heuristicRun nba dec σs w n0).mKFam
      (heuristicFamily nba) nba (w n0) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ (hT' n0 hn0T).1
  have hno0 : ∀ v < r, v ∉ (heuristicRun nba dec σs w n0).eventsFam
      (heuristicFamily nba) nba (w n0) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hpoolEq0 : (heuristicRun nba dec σs w n0).poolSize
      = (heuristicRun nba dec σs w n0).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n0
  have hfrozen0 := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n0) dec σs
    hpoolEq0 (le_of_lt hlt0) hk_le0 hno0
  obtain ⟨e, he, her, -⟩ :=
    heuristicBreakpointExistsSliceEntryOfGreen nba _ (w n0) dec i hbrk hg0
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin ((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.length := ⟨sl, hsl_idx⟩
  have hm : 0 < ((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : (((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.get slF).r = r := by
    change (((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq, her]
  have hex_succ := heuristicFinalCompExistsRankOfSlice nba _ (w n0) dec σs i
    hm hk_le0 hfrozen0 slF hsl_r
  have hex0 : ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1)).comps i).rank p).val = r := by
    rw [heuristicRun_succ]
    exact hex_succ
  have hexAll : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1 + d)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1 + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex0
    | succ d hd =>
      have hge : T ≤ n0 + 1 + d := by omega
      have hstep := hT' (n0 + 1 + d) hge
      have hk_le : r ≤ (heuristicRun nba dec σs w (n0 + 1 + d)).mKFam
          (heuristicFamily nba) nba (w (n0 + 1 + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w (n0 + 1 + d)).eventsFam
          (heuristicFamily nba) nba (w (n0 + 1 + d)) dec := by
        intro v hv hmem
        have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
        omega
      have hd' := hd
      obtain ⟨p, hp⟩ := hd'
      have hk_pool : r ≤ (heuristicRun nba dec σs w (n0 + 1 + d)).poolSize := by
        rw [← hp]
        exact le_of_lt (((heuristicRun nba dec σs w (n0 + 1 + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w (n0 + 1 + d)).poolSize
          = (heuristicRun nba dec σs w (n0 + 1 + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (n0 + 1 + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w (n0 + 1 + d)) dec σs
        hpoolEq hk_pool hk_le hno
      have hsucc := heuristicBreakpointExistsCompRankSucc nba _ (w (n0 + 1 + d)) dec σs i
        hbrk hd hstep.2 hk_le hfrozen
      rw [show n0 + 1 + (d + 1) = (n0 + 1 + d) + 1 from by omega, heuristicRun_succ]
      exact hsucc
  refine ⟨n0 + 1, ?_⟩
  intro n hn
  have hsum : n0 + 1 + (n - (n0 + 1)) = n := by omega
  have hexn : ∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = r := by
    rw [← hsum]
    exact hexAll (n - (n0 + 1))
  have hstep := hT' n (by omega)
  have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
  have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hexn' := hexn
  obtain ⟨p, hp⟩ := hexn'
  have hk_pool : r ≤ (heuristicRun nba dec σs w n).poolSize := by
    rw [← hp]
    exact le_of_lt (((heuristicRun nba dec σs w n).comps i).rank p).isLt
  have hpoolEq : (heuristicRun nba dec σs w n).poolSize
      = (heuristicRun nba dec σs w n).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
  have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n) dec σs
    hpoolEq hk_pool hk_le hno
  have hklt : r < (heuristicRun nba dec σs w n).stepPool + (i : ℕ) := by
    have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
    omega
  exact ⟨hk_le, hk_pool, hno, hstep.2, hfrozen, hexn, hklt⟩




set_option maxHeartbeats 8000000 in
-- Large prune/relocation terms.
/-- A state of a pruned-slice entry lies in the relocated component. -/
lemma heuristicPruneEntryMemRelocQt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    {e : PreEntry Q} (he : e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice)
    {q : Q} (hq : q ∈ e.s) :
    q ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  let c := s.relocCompFam (heuristicFamily nba) nba x i
  have he' : e ∈ (prune c.toPreSlice).slice := by
    simpa only [RawState.pruneCompFam, c] using he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he'
  have hsub := prune_slice_entry_s_subset c.toPreSlice (dec := dec) ⟨k, hk⟩
  have hqpre : q ∈ ⋃ j : Fin c.toPreSlice.length, (c.toPreSlice.get j).s := by
    refine hsub ?_
    rw [List.get_eq_getElem, hget]
    exact hq
  have hqQt : q ∈ c.Qt := by
    rw [← MacroState.toPreSlice_Qt]
    exact hqpre
  exact hqQt

set_option maxHeartbeats 8000000 in
-- Large relocation/prune terms.
/-- **Every old component rank of a breakpoint tuple is an event.**  The
right-child entry of rank `r` occurs in the relocated pre-slice, so `r` is
either red (removed) or green (a surviving nonempty set, all of whose states
lie in the accepting responsibility set). -/
lemma heuristicBreakpointEventOfCompRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r) :
    r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1
    ∨ r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).2 := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨pk, hpk, -, hrank⟩ := heuristicBreakpointRelocRightChildRankK nba s x i hbrk j
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    refine List.mem_map.mpr ⟨_, List.getElem_mem hpk, ?_⟩
    rw [hrank, hj]
  by_cases hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red
  · exact Or.inr (by rwa [heuristicSignalRedEq nba i])
  refine Or.inl ?_
  have hslice := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  have hne : e.s.Nonempty := prune_keeps_nonempty _ (dec := dec) e he
  obtain ⟨q, hq⟩ := hne
  have hqreloc := heuristicPruneEntryMemRelocQt nba s x dec i he hq
  have hqacc := hacc (heuristicRelocCompQtSubsetPrt nba s x i hqreloc)
  rw [hbrk, acceptingBreakpointComponentRule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨e, he, her, q, hq, hqacc⟩

set_option maxHeartbeats 8000000 in
-- Large prune/rank-origin terms.
/-- **A green rank below the pool size is an old component rank** of the
breakpoint tuple. -/
lemma heuristicBreakpointOldRankOfGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hsp : s.poolSize ≤ s.stepPool) {r : ℕ}
    (hg : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1)
    (hpool : r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r := by
  obtain ⟨e, he, her, -⟩ := heuristicBreakpointExistsSliceEntryOfGreen nba s x dec i hbrk hg
  have hr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  have hcomp := pruneCompFam_rank_origin (heuristicFamily nba) nba s x dec i hsp hr hpool
  obtain ⟨e', he', her'⟩ := List.mem_map.mp hcomp
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp he'
  exact ⟨j, by rw [← hj] at her'; exact her'⟩

set_option maxHeartbeats 16000000 in
-- Large relocation/merge terms.
/-- **Fresh green ranks descend to a bounded rank at the next step.**  If the
breakpoint tuple is empty and `r` is green, the next component is nonempty and
has a rank `K ≤ r`. -/
lemma heuristicBreakpointNextRankLeOfEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (h0 : (s.comps i).arity = 0) {r : ℕ}
    (hg : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    ∃ K ≤ r, ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val = K := by
  classical
  let p := heuristicFamily nba
  obtain ⟨e, he, her, -⟩ := heuristicBreakpointExistsSliceEntryOfGreen nba s x dec i hbrk hg
  have hcompQt : (s.comps i).Qt = ∅ := by
    by_contra hne
    have hpos := MComponent.arity_pos_of_Qt_nonempty (c := s.comps i)
      (Set.nonempty_iff_ne_empty.mpr hne)
    omega
  have hQt : (s.stepCompFam p nba x i).Qt = ∅ := by
    rw [heuristicStepCompQt_eq_image, hcompQt, LTS.setImage_empty]
  have hpre : (s.relocCompFam p nba x i).toPreSlice
      = [(⟨s.SnewFam p nba x i ∪ (s.stepStoreFam p nba x ∩ (extSetup nba).prt i),
          s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
    have h := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hmap : (s.stepCompFam p nba x i).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam p nba x i, e.r⟩ : PreEntry Q)) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_map,
        MComponent.toPreSlice_length,
        RawState.stepCompFam,
        RawState.stepCompOf, hbrk,
        acceptingBreakpointComponentRule]
      simp [MComponent.step, h0]
    rw [hmap] at h
    simpa using h
  have hlen_le : (s.pruneCompFam p nba x dec i).slice.length ≤ 1 := by
    rw [RawState.pruneCompFam, prune_slice_length_eq_filter, hpre]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hlen_pos : 0 < (s.pruneCompFam p nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hlen : (s.pruneCompFam p nba x dec i).slice.length = 1 := by omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have hea : e = a := by
    rw [ha] at he
    simpa using he
  subst hea
  have hms : s.mergedFam p nba x dec σs i = [e] := by
    rw [RawState.mergedPosFam s p nba x dec σs i hlen_pos]
    rw [mergeSlice_transport ha]
    exact mergeSliceSingleton e _
  have har : 0 < (s.mergedFam p nba x dec σs i).length := by rw [hms]; simp
  refine ⟨rankShift (s.allRanksFam p nba x dec σs) e.r, ?_, ⟨0, by
    change 0 < (s.mergedFam p nba x dec σs i).length
    exact har⟩, ?_⟩
  · simpa only [her] using
      (rankShift_le_self_of_nodup (RawState.allRanksFam_nodup p nba s x dec σs) e.r)
  · change rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get ⟨0, har⟩).r
      = rankShift (s.allRanksFam p nba x dec σs) e.r
    have hget : (s.mergedFam p nba x dec σs i).get ⟨0, har⟩ = e := by
      rw [List.get_eq_getElem]
      have h2 := List.getElem_of_eq hms har
      simpa using h2
    rw [hget]


set_option maxHeartbeats 16000000 in
-- Large regime/run terms.
/-- **Regime from one old-rank witness.**  If `r` is a component rank of the
breakpoint tuple at `n0`, and from `n0` on the priority is at least
`2 * (r + 1)` and `r` is never red, then the family regime holds from `n0`. -/
lemma heuristicBreakpointRegimeFromExists [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (r n0 : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hT' : ∀ n ≥ n0,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec
      ∧ r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red)
    (hex : ∃ p : Fin ((heuristicRun nba dec σs w n0).comps i).arity,
      (((heuristicRun nba dec σs w n0).comps i).rank p).val = r) :
    ∀ n ≥ n0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hexAll : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w (n0 + d)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex
    | succ d hd =>
      have hd' := hd
      obtain ⟨p, hp⟩ := hd'
      have hstep := hT' (n0 + d) (by omega)
      have hk_le : r ≤ (heuristicRun nba dec σs w (n0 + d)).mKFam
          (heuristicFamily nba) nba (w (n0 + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w (n0 + d)).eventsFam
          (heuristicFamily nba) nba (w (n0 + d)) dec := by
        intro v hv hmem
        have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
        omega
      have hk_pool : r ≤ (heuristicRun nba dec σs w (n0 + d)).poolSize := by
        rw [← hp]
        exact le_of_lt (((heuristicRun nba dec σs w (n0 + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w (n0 + d)).poolSize
          = (heuristicRun nba dec σs w (n0 + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (n0 + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w (n0 + d)) dec σs
        hpoolEq hk_pool hk_le hno
      have hsucc := heuristicBreakpointExistsCompRankSucc nba _ (w (n0 + d)) dec σs i
        hbrk hd hstep.2 hk_le hfrozen
      rw [show n0 + (d + 1) = (n0 + d) + 1 from by omega, heuristicRun_succ]
      exact hsucc
  intro n hn
  have hsum : n0 + (n - n0) = n := by omega
  have hexn : ∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = r := by
    rw [← hsum]
    exact hexAll (n - n0)
  have hexn' := hexn
  obtain ⟨p, hp⟩ := hexn'
  have hstep := hT' n hn
  have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
  have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hk_pool : r ≤ (heuristicRun nba dec σs w n).poolSize := by
    rw [← hp]
    exact le_of_lt (((heuristicRun nba dec σs w n).comps i).rank p).isLt
  have hpoolEq : (heuristicRun nba dec σs w n).poolSize
      = (heuristicRun nba dec σs w n).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
  have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n) dec σs
    hpoolEq hk_pool hk_le hno
  have hklt : r < (heuristicRun nba dec σs w n).stepPool + (i : ℕ) := by
    have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
    omega
  exact ⟨hk_le, hk_pool, hno, hstep.2, hfrozen, hexn, hklt⟩

set_option maxHeartbeats 8000000 in
-- Large priority terms.
/-- The faithful priority is strictly below `2 * (v + 1)` when the dominating
rank is below `v`. -/
lemma heuristicPrioLtOfMKLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {v : ℕ}
    (hv : s.mKFam (heuristicFamily nba) nba x dec < v) :
    s.prioFamFaithful (heuristicFamily nba) nba x dec < 2 * (v + 1) := by
  unfold RawState.prioFamFaithful
  dsimp only
  split <;> omega

set_option maxHeartbeats 8000000 in
-- Large event terms.
/-- A green or red rank of a tuple bounds the dominating rank from below. -/
lemma heuristicMKLeOfTupleEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {v : ℕ}
    (hv : v ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1
      ∨ v ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        (s.pruneCompFam (heuristicFamily nba) nba x dec i)).2) :
    s.mKFam (heuristicFamily nba) nba x dec ≤ v := by
  have hev : v ∈ s.eventsFam (heuristicFamily nba) nba x dec := by
    rw [RawState.eventsFam_eq, Set.mem_union]
    rcases hv with h | h
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)
  exact RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hev

set_option maxHeartbeats 16000000 in
-- Large run/priority terms.
/-- **The accepting-breakpoint completeness transfer.**  An all-accepting
breakpoint tuple with a `TailCompleteFam` witness yields an accepting NBA run,
with no old-rank side condition: at a minimal green witness either the old
rank is present, or the fresh next rank must be `r` itself (a smaller rank
would emit a smaller priority, contradicting the tail minimality). -/
theorem heuristicBreakpointTailCompleteTransferFam [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ωAcceptor.Accepts nba w := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  have hwit : ∃ᶠ n in atTop,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ 2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    hT.2.2.1.and_eventually hprio
  obtain ⟨n, ⟨hg, hge⟩, hnT⟩ := (hwit.and_eventually
    (Filter.eventually_atTop.2 ⟨T, fun m hm => hm⟩)).exists
  have hmk_le : (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec ≤ r :=
    heuristicMKLeOfTupleEvent nba _ (w n) dec i (Or.inl hg)
  have hmk : (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec = r := by
    by_contra hne
    have hlt : (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec < r := by omega
    have hlt' := heuristicPrioLtOfMKLt nba _ (w n) dec hlt
    omega
  by_cases har : 0 < ((heuristicRun nba dec σs w n).comps i).arity
  · have hk_lt := (((heuristicRun nba dec σs w n).comps i).rank ⟨0, har⟩).isLt
    have hev := heuristicBreakpointEventOfCompRank nba _ (w n) dec i hbrk hacc
      ⟨⟨0, har⟩, rfl⟩
    have hmk_le_k := heuristicMKLeOfTupleEvent nba _ (w n) dec i hev
    rw [hmk] at hmk_le_k
    have hr_pool : r < (heuristicRun nba dec σs w n).poolSize := by omega
    have hsp : (heuristicRun nba dec σs w n).poolSize
        ≤ (heuristicRun nba dec σs w n).stepPool := by
      have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
      omega
    have hexr := heuristicBreakpointOldRankOfGreen nba _ (w n) dec i hbrk hsp hg hr_pool
    have hreg := heuristicBreakpointRegimeFromExists nba dec σs w i r n hbrk
      (fun m hm => hT' m (by omega)) hexr
    exact heuristicBreakpointAcceptsOfRegime nba dec σs w i hbrk hacc htotal ⟨n, hreg⟩
  · have h0 : ((heuristicRun nba dec σs w n).comps i).arity = 0 := by omega
    obtain ⟨K, hKle, pK, hpK⟩ :=
      heuristicBreakpointNextRankLeOfEmpty nba _ (w n) dec σs i hbrk h0 hg
    have hexK : ∃ p : Fin ((heuristicRun nba dec σs w (n + 1)).comps i).arity,
        (((heuristicRun nba dec σs w (n + 1)).comps i).rank p).val = K := by
      rw [heuristicRun_succ]
      exact ⟨pK, hpK⟩
    by_cases hKr : K = r
    · rw [hKr] at hexK
      have hreg := heuristicBreakpointRegimeFromExists nba dec σs w i r (n + 1) hbrk
        (fun m hm => hT' m (by omega)) hexK
      exact heuristicBreakpointAcceptsOfRegime nba dec σs w i hbrk hacc htotal ⟨n + 1, hreg⟩
    · exfalso
      have hKlt : K < r := by omega
      have hexK' := hexK
      obtain ⟨pK', hpK'⟩ := hexK'
      have hev := heuristicBreakpointEventOfCompRank nba _ (w (n + 1)) dec i hbrk hacc
        ⟨pK', hpK'⟩
      have hmk_le_K := heuristicMKLeOfTupleEvent nba _ (w (n + 1)) dec i hev
      have hlt : (heuristicRun nba dec σs w (n + 1)).mKFam
          (heuristicFamily nba) nba (w (n + 1)) dec < r := by omega
      have hprio_lt := heuristicPrioLtOfMKLt nba _ (w (n + 1)) dec hlt
      have hge' := (hT' (n + 1) (by omega)).1
      omega





set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- **Family language theorem with settledness, with the breakpoint transfer
discharged.**  Only the deterministic-tuple transfer remains as a hypothesis. -/
theorem heuristicDPAFam_language_of_settled_of_det [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hsettled : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop, heuristicSettledAt nba dec σs w i n)
    (hdet : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      (heuristicFamily nba).component.ruleOf i = deterministicComponentRule →
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_settled nba dec σs w hne htotal hsettled hdet
    (fun i j r hacc hbrk hT =>
      heuristicBreakpointTailCompleteTransferFam nba dec σs w i j r hbrk hacc htotal hT)




end LeanNbadet.Determinize.GenericHeuristic
