/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ChildSlot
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
    simp only [stepC, RawState.stepCompFam, RawState.stepCompOf, hbrk,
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
  have hrank : (((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).get
      ⟨2 * (j : ℕ) + 1, hlenStep⟩).r = ((s.comps i).rank j).val := by
    rw [List.get_eq_getElem, hstepEntry]
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · exact heuristicRelocRightChildRankOfShape nba s x i
      (by simpa only [F] using heuristicToPreSliceOfEmpty nba s x i hbrk hQt) j hlenStep hrank
  · exact heuristicRelocRightChildRankOfShape (extra := []) nba s x i
      (by simpa only [F, List.append_nil] using
        heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt)
      j hlenStep hrank

end LeanNbadet.Determinize.GenericHeuristic
