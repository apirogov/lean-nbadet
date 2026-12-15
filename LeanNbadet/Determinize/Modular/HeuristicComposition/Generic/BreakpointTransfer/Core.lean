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
  have hpre : ∃ extra : PreSlice Q,
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
            (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
          ++ extra := by
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · exact ⟨[(⟨s.SnewFam (heuristicFamily nba) nba x i
          ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
            s.stepPool + (i : ℕ)⟩ : PreEntry Q)],
        heuristicToPreSliceOfEmpty nba s x i hbrk hQt⟩
    · exact ⟨[], by simpa using heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt⟩
  obtain ⟨pE, hpE, b, hpEeq, hqE⟩ := heuristicChildSlotOfSpec nba s x i
    (acceptingBreakpointComponentRule ((extSetup nba).prt i)) hbrk
    (acceptingBreakpointChildSlotSpec ((extSetup nba).prt i)) hpre j hqprt hq
  obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
    (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice pE hpE ⟨q, hqE⟩
  refine ⟨pE, hpE, ⟨u, hu⟩, ?_, ?_, ?_⟩
  · rw [hpEeq]
    fin_cases b
    · left; simp [acceptingBreakpointChildSlotSpec, splitSlotOf]
    · right; simp [acceptingBreakpointChildSlotSpec, splitSlotOf]
  · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice.get ⟨u, hu⟩).s
    rw [List.get_eq_getElem, huset]; exact hqE
  · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice.get ⟨u, hu⟩).s = _
    rw [List.get_eq_getElem]; exact huset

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
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i
      ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
    s.stepPool + (i : ℕ)⟩
  have hps : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)))
        ++ [e] := by
    simpa only [e] using heuristicToPreSliceOfEmpty nba s x i hbrk hQt
  obtain ⟨q, hqS⟩ := hne
  exact heuristicKSlotLtLastOfRelocLast nba s x dec i hps ⟨q, hqS⟩ (by rfl) kSlot hslot hklt

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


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
  refine heuristicMemReducedSuccOfRelocEntry nba s x dec σs i j' hq ?_
  intro e he_mem hq_e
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
  let s := heuristicRun nba dec σs w t
  let x := w t
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i
      ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
    s.stepPool + (i : ℕ)⟩
  have hps : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)))
        ++ [e] := by
    simpa only [e, s, x] using heuristicToPreSliceOfEmpty nba s x i hbrk hQt
  intro hqU
  exact heuristicGoodSetNotLastOfRelocLast nba dec σs w i
    (by simpa only [s, x] using hm) (by simpa only [s, x] using hk_le)
    (by simpa only [s, x] using hfrozen) kSlot (by simpa only [s, x] using hslot) hk'
    (by simpa only [s, x] using hklt) hps (by rfl) j' hj' hqj'
    (by simpa only [e, s, x] using hqU)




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
  refine heuristicMemReducedSuccOfRelocEntry nba s x dec σs i j' hq ?_
  intro e he_mem hq_e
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
  obtain ⟨a, ha, haeq, harank⟩ :=
    heuristicBreakpointRelocRightChildRankK nba s x i hbrk rIdx
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1)
      (by simpa [heuristicRun] using hqQt)
  obtain ⟨b, hb, c', hpEeq, hq_slot, huset⟩ :=
    heuristicBreakpointChildSlot nba s x dec i hbrk j hqprt hq
  have ha2 : a = 2 * (rIdx : ℕ) + 1 := haeq
  refine heuristicRightCoreOfSlot nba dec σs w i hk_le hnred hfrozen rIdx hrIdx
    (a := a) (by simpa only [s, x] using ha) (by simpa only [s, x] using harank)
    j' hqj' hk' ?_
  rcases hpEeq with h | h
  · exact ⟨b, by rw [h, ha2]; omega, hb, huset ▸ hq_slot⟩
  · exact ⟨b, by rw [h, ha2]; omega, hb, huset ▸ hq_slot⟩


end LeanNbadet.Determinize.GenericHeuristic
