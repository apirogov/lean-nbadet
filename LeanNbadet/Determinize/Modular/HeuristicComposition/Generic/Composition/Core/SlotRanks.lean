/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.GoodSets

/-!
# Generic heuristic family: slot and merge-rank relations

Relations between the last merge group, `Snew`, rank-`k` slots, right-child
positions, completeness of accepted steps, and rank-`k` run-tracking steps.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **A state in the last relocated entry lies in the last merge group.**  The
entry is the fresh tail of the relocated pre-slice, independent of the rule that
produced the prefix. -/
lemma heuristicLastMemImpliesGrpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    {e : PreEntry Q}
    (hps : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)))
        ++ [e])
    {q : Q} (hqe : q ∈ e.s)
    (j : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hqj : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j) :
    (j : ℕ) = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.dominantRankFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps' : ps = front ++ [e] := hps
  have hne : e.s.Nonempty := ⟨q, hqe⟩
  have hhead := pruneWalk_append_singleton_head front e hne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps', hhead]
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
    exact hlast_entry ▸ hqe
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

/-- **The rank-`k` slot is before the last relocated entry** whenever that entry
is nonempty and carries the fresh rank. -/
lemma heuristicKSlotLtLastOfRelocLast [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    {e : PreEntry Q}
    (hps : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)))
        ++ [e])
    (hne : e.s.Nonempty) (he : e.r = s.stepPool + (i : ℕ)) {k : ℕ}
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k))
    (hklt : k < s.stepPool + (i : ℕ)) :
    kSlot < ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1, by
      have := kSlot.isLt; omega⟩ := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps' : ps = front ++ [e] := hps
  have hhead := pruneWalk_append_singleton_head front e hne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps', hhead]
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
    rw [List.get_eq_getElem, h4, he]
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

/-- **No good-set state lies in the fresh last entry:** its merge group would be
`grpMax`, but the rank index is strictly below `grpMax`. -/
lemma heuristicGoodSetNotLastOfRelocLast [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    {e : PreEntry Q}
    (hps : ((heuristicRun nba dec σs w t).relocCompFam
        (heuristicFamily nba) nba (w t) i).toPreSlice
      = (((heuristicRun nba dec σs w t).stepCompFam
            (heuristicFamily nba) nba (w t) i).toPreSlice.map
          (fun e => (⟨e.s \ (heuristicRun nba dec σs w t).WiFam
            (heuristicFamily nba) nba (w t) i, e.r⟩ : PreEntry Q))) ++ [e])
    (he : e.r = (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (j' : Fin (((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity))
    (hj' : (j' : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ))
    {q : Q}
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j') :
    q ∉ e.s := by
  classical
  intro hqe
  have hne : e.s.Nonempty := ⟨q, hqe⟩
  have hlast := heuristicLastMemImpliesGrpMax nba
    (heuristicRun nba dec σs w t) (w t) dec σs i hm hps hqe j' hqj'
  have hlt := heuristicKSlotLtLastOfRelocLast nba (heuristicRun nba dec σs w t) (w t)
    dec i hps hne he kSlot hslot hklt
  have hIdxLt := heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen
    kSlot hslot hk' hlt
  rw [← hlast] at hIdxLt
  omega

/-- **An `S_new` state lies in the last merge group (family standard rule).** -/
lemma heuristicSnewMemImpliesGrpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (_hne : (s.SnewFam (heuristicFamily nba) nba x i).Nonempty) {q : Q}
    (hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i)
    (j : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hqj : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j) :
    (j : ℕ) = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax := by
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  exact heuristicLastMemImpliesGrpMax nba s x dec σs i hm
    (by simpa only [e] using heuristicStandardRelocPreSliceOfRule nba s x i hstd)
    (by simpa only [e] using hqSnew) j hqj

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **The successor rank-`k` index is below `grpMax` when `S_new` is nonempty
(family).** -/
lemma heuristicRankIdxLtGrpMaxOfSnewHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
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
          ((heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  have hlt := heuristicKSlotLtLastOfSnewHne nba (heuristicRun nba dec σs w t) (w t) dec i
    hstd kSlot hslot hklt hne
  exact heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen kSlot hslot hk' hlt

/-- **No good-set state is an `S_new` state (family standard rule).** -/
lemma heuristicGoodSetNotSnew [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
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
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec)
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
  have hk_le' : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec := hk_le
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
      rw [RawState.eventsFam_eq, Set.mem_union]
      rcases hmem with hg | hrr
      · refine Or.inl ?_
        rw [RawState.greenFam_eq]
        exact Set.mem_iUnion.mpr ⟨i, by rw [hstd]; exact hg⟩
      · refine Or.inr ?_
        rw [RawState.redFam_eq]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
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
      RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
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
    (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) {q : Q}
    (hq : q ∈ MComponent.rightChild nba (s.comps i) j x) (hqprt : q ∈ (extSetup nba).prt i) :
    ((s.comps i).rank j : ℕ) ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green := by
  classical
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- An unmarked family DAG edge carries a non-accepting reduced successor. -/
lemma heuristicExistsNaccSpecN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **The family rank-`k` run-tracking step** (standard rule): an unmarked edge out
of the rank-`k` set lands on the rank-`k` set at the next level and keeps `k`
from being green. -/
lemma heuristicKRunTrackingStepOfRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec)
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

end LeanNbadet.Determinize.GenericHeuristic

