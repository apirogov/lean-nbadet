/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core
public import LeanNbadet.Determinize.Correctness.Completeness.SliceSources

/-!
# Generic composition: good pieces

The good set `good(i)` is defined in `def:dpanbadefs` (`det:1691–1707`) and
the good-pieces lemma is `lem:goodpieces` (`det:1849–1874`).  This module
provides the right-side no-entry, good predecessors, good reachability, the
unmarked bound, and the good-pieces assembly.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
variable {Q Symbol : Type*}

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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **Right-core engine (rule-generic).**  Given the rank-`k` source position
    `a` in the relocated pre-slice and *some* entry strictly right of it that
    carries the queried state, the successor rank index of the final component
    lies strictly left of the target slot.  The per-rule right-core theorems
    differ only in how that entry is produced. -/
lemma heuristicRightCoreOfSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (rIdx : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hrIdx : (((heuristicRun nba dec σs w t).comps i).rank rIdx).val = k)
    {a : ℕ} (ha : a < ((heuristicRun nba dec σs w t).relocCompFam
      (heuristicFamily nba) nba (w t) i).toPreSlice.length)
    (harank : (((heuristicRun nba dec σs w t).relocCompFam
      (heuristicFamily nba) nba (w t) i).toPreSlice[a]'ha).r
      = (((heuristicRun nba dec σs w t).comps i).rank rIdx).val)
    {q : Q}
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hchild : ∃ (pE : ℕ), a < pE ∧ ∃ (hpE : pE < ((heuristicRun nba dec σs w t).relocCompFam
        (heuristicFamily nba) nba (w t) i).toPreSlice.length),
      q ∈ (((heuristicRun nba dec σs w t).relocCompFam
        (heuristicFamily nba) nba (w t) i).toPreSlice[pE]'hpE).s) :
    heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
  classical
  let : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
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
  have hk_le' : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec := by
    simpa only [s, x] using hk_le
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
      rw [show (ps.get ⟨a, ha⟩).r = ((s.comps i).rank rIdx).val from by
        rw [List.get_eq_getElem]; exact harank, hrIdx]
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
  obtain ⟨pE, hgt, hpE, hqE⟩ := hchild
  exact core pE hpE hgt hqE

/-- **Right-side no-entry (family standard rule):** a successor of a position
strictly right of the rank-`k` position lands strictly right of the rank-`k`
position at the next level. -/
theorem heuristicRightCore [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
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
  let : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1)
      (by simpa [heuristicRun] using hqQt)
  obtain ⟨a, ha, haeq, harank⟩ :=
    heuristicRelocRightChildRankK nba s x i hstd rIdx
  obtain ⟨b, hb, u, hpEeq, hq_slot, huset⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd j hqprt hq
  have ha2 : a = 2 * (rIdx : ℕ) + 1 := haeq
  refine heuristicRightCoreOfSlot nba dec σs w i hk_le hnred hfrozen rIdx hrIdx
    (a := a) (by simpa only [s, x, MComponent.toPreSlice_length] using ha)
    (by simpa only [s, x, List.get_eq_getElem] using harank) j' hqj' hk' ?_
  rcases hpEeq with h | h
  · exact ⟨b, by rw [h, ha2]; omega, hb, huset ▸ hq_slot⟩
  · exact ⟨b, by rw [h, ha2]; omega, hb, huset ▸ hq_slot⟩




/-- A non-`S_new` state of a final-component set has a same-tuple reduced
successor (family standard rule). -/
lemma heuristicMemReducedSuccSameOfMemFinalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j')
    (hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i) :
    ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x := by
  refine heuristicMemReducedSuccOfRelocEntry nba s x dec σs i j' hq ?_
  intro e he_mem hq_e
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
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **`mGoodPred` analogue (family standard rule):** a state of the good set at
`t+1` has a predecessor in the good set at `t` connected by a run edge. -/
theorem heuristicGoodPred [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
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
      k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec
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
  have hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i :=
    heuristicGoodSetNotSnew nba dec σs w i hstd (by simpa only [s, x] using hm)
      (by simpa only [s, x] using hk_le) (by simpa only [s, x] using hfrozen)
      (by simpa only [s, x] using kSlot) (by simpa only [s, x] using hslot)
      (by simpa only [s, x] using hk_t1) (by simpa only [s, x] using hklt)
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using j')
      (by simpa only [s, x] using hj'r)
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
  obtain ⟨p, hqred⟩ :=
    heuristicMemReducedSuccSameOfMemFinalComp nba s x dec σs i hstd j'
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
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
    [heuristicData : HeuristicData Q Symbol nba]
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **Good-pieces path half (family standard rule):** every state of the good
set at `t+S` is reached from a good-set state at `t` by an accepting segment. -/
theorem heuristicGoodReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRunStabilization nba dec σs w k t0 i) {t S : ℕ} (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hS : ∀ (p : ℕ → ℕ),
      p 0 ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) →
      (∀ l, heuristicGoodLeftBoundary nba dec σs w t i k hk_t = some l → l < p 0) →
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
        k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec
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
      (∀ l, heuristicGoodLeftBoundary nba dec σs w (t + r) i k (hkAt r) = some l → l < (j : ℕ))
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin (extSetup nba).m) : ℕ → ℕ → Prop :=
  heuristicMReach nba dec σs w t0 j₀ i (fun _ _ => True)

lemma heuristicUReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin (extSetup nba).m}
    (h : heuristicUReach nba dec σs w t0 j₀ i s j) :
    j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity := by
  induction h with
  | zero hb _ => exact hb
  | step _ _ _ hb' _ _ _ => exact hb'

lemma heuristicUReach.start [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin (extSetup nba).m}
    (h : heuristicUReach nba dec σs w t0 j₀ i s j) (h0 : s = 0) : j = j₀ := by
  subst h0; cases h with | zero => rfl

/-- A family unmarked edge from level `L` to `L+1`. -/
def heuristicBadRel [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 s : ℕ) (i : Fin (extSetup nba).m) (j j' : ℕ) : Prop :=
  ∃ (hb : j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity)
    (hb' : j' < ((heuristicRun nba dec σs w (t0 + (s + 1))).comps i).arity),
    heuristicDagEdgeXN nba dec σs (heuristicRun nba dec σs w (t0 + s)) (w (t0 + s))
      i j hb i j' hb'
    ∧ ¬ heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w (t0 + s)) (w (t0 + s))
        i j hb i j' hb'

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- `heuristicGoodLeftBoundary = none` iff there is no bad-left candidate. -/
lemma heuristicGoodLeftBoundary_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicGoodLeftBoundary nba dec σs w t i k hk = none
      ↔ heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk = ∅ := by
  unfold heuristicGoodLeftBoundary
  by_cases h : (heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

/-- **The uniform unmarked bound (family standard rule).** -/
theorem heuristicUnmarkedLengthBound [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 t k : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRunStabilization nba dec σs w k t0 i)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    ∃ S, ∀ (p : ℕ → ℕ),
      p 0 ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) →
      (∀ l, heuristicGoodLeftBoundary nba dec σs w t i k hk_t = some l → l < p 0) →
      ¬ heuristicUnmarkedRun nba dec σs w t S i p := by
  classical
  let : ∀ (s : Set Q), Decidable s.Nonempty := dec
  by_contra hcon
  push Not at hcon
  set S : ℕ → Set ℕ := fun s => {j | ∃ j₀ : ℕ,
    j₀ ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) ∧
    (∀ l, heuristicGoodLeftBoundary nba dec σs w t i k hk_t = some l → l < j₀) ∧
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
  · have hmem : f 0 ∈ heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk_t := by
      rw [heuristicGoodLeftBoundaryCandidates, Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_trans hlt (heuristicRankIdx nba dec σs w t i k hk_t).isLt, ?_⟩
      rw [ite_eq_left hlt]
      exact hbad
    obtain ⟨l, hl⟩ : ∃ l, heuristicGoodLeftBoundary nba dec σs w t i k hk_t = some l := by
      cases hgl : heuristicGoodLeftBoundary nba dec σs w t i k hk_t with
      | none =>
        rw [heuristicGoodLeftBoundary_none_iff nba dec σs w t i k hk_t] at hgl
        exact absurd hmem (by rw [hgl]; simp)
      | some l => exact ⟨l, rfl⟩
    have hle := heuristicGoodLeftBoundary_mem_bounds nba dec σs w t i k hk_t hl hmem
    rw [hf0] at hle
    exact absurd hle (not_le.mpr (hj₀l l hl))
  · rw [heq] at hbad
    have hregNot : ∀ n ≥ t,
        k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **Good-pieces reachability (family standard rule):** there is a positive
length `S` such that every good-set state at `t+S` is reachable by an accepting
segment from a good-set state at `t`. -/
theorem heuristicGoodpieces [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRunStabilization nba dec σs w k t0 i) {t : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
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
      le_rfl (fun l hl => heuristicGoodLeftBoundary_lt nba dec σs w t i k hk_t hl) ?_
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
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q} {i : Fin (extSetup nba).m}
    {j : Fin ((heuristicRun nba dec σs w n).comps i).arity}
    (hq : q ∈ ((heuristicRun nba dec σs w n).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs n = q ∧
      ∀ r < n, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  have htracked : q ∈ (heuristicRun nba dec σs w n).Tracked := by
    rw [RawState.mem_tracked]
    exact Or.inr ⟨i, Set.mem_iUnion.mpr ⟨j, hq⟩⟩
  obtain ⟨u, hu0, hustep, hun⟩ := (hfacts nba).reach dec σs w n htracked
  exact ⟨u 0, hu0, u, rfl, hun, hustep⟩


/-- Every managed set of the family run is nonempty after the first step. -/
lemma heuristicRunCompsSetsNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) (i : Fin (extSetup nba).m)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity) :
    (((heuristicRun nba dec σs w n).comps i).sets j).Nonempty := by
  cases n with
  | zero => omega
  | succ m =>
    exact finalCompCFamSetsNonempty nba (heuristicRun nba dec σs w m) (w m) dec σs i j

private lemma natFind_eq_iff_of_monotone {ts : ℕ → ℕ}
    (hmono : ∀ a b, a ≤ b → ts a ≤ ts b)
    (hunbdd : ∀ n, ∃ jj, n ≤ ts jj) (n jj : ℕ) :
    Nat.find (hunbdd n) = jj ↔ n ≤ ts jj ∧ (jj = 0 ∨ ts (jj - 1) < n) := by
  constructor
  · intro h
    refine ⟨by rw [← h]; exact Nat.find_spec (hunbdd n), ?_⟩
    rcases jj with _ | jj'
    · exact Or.inl rfl
    · refine Or.inr ?_
      by_contra hcon; push Not at hcon
      have hle : Nat.find (hunbdd n) ≤ jj' := Nat.find_min' (hunbdd n) hcon
      have hmono' := hmono _ _ hle
      rw [h] at hmono'; omega
  · rintro ⟨hj, rfl | hjlt⟩
    · apply Nat.le_zero.mp; exact Nat.find_min' (hunbdd n) hj
    · apply le_antisymm
      · exact Nat.find_min' (hunbdd n) hj
      · by_contra hcon; push Not at hcon
        have hle : Nat.find (hunbdd n) ≤ jj - 1 := Nat.le_pred_of_lt hcon
        have hmono' := hmono _ _ hle
        have hsp := Nat.find_spec (hunbdd n)
        omega

private lemma one_le_of_ts_pred_lt {ts : ℕ → ℕ} {n m : ℕ}
    (hn : n ≤ ts m) (hlt : ts (m - 1) < n) : 1 ≤ m := by
  by_contra hcon
  have hm0 : m = 0 := by omega
  subst hm0
  have hlt' : ts 0 < n := by simpa using hlt
  omega

theorem heuristicCompletenessConditionTransferFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j r : ℕ) (hT : CompletenessConditionFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  classical
  obtain ⟨t0, hreg⟩ := heuristicRunStabilizationOfCompletenessConditionFam nba dec σs w i j r hstd
      hT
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
      ⟨t.val + ckLen t.val t.property.2 t.property.1, by
        refine ⟨le_trans t.property.1 (Nat.le_add_right _ _), ?_⟩
        exact lt_of_lt_of_le t.property.2 (Nat.le_add_right _ _)⟩)
  let ts : ℕ → ℕ := fun jj => (tsAux jj).val
  have ts_zero : ts 0 = i0 := rfl
  have ts_ge : ∀ jj, t0 ≤ ts jj := fun jj => (tsAux jj).property.1
  have ts_pos : ∀ jj, 0 < ts jj := fun jj => (tsAux jj).property.2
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
  have segIdx_eq : ∀ n jj, segIdx n = jj ↔ n ≤ ts jj ∧ (jj = 0 ∨ ts (jj - 1) < n) :=
    fun n jj => natFind_eq_iff_of_monotone ts_mono_le ts_unbdd n jj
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
      · have hpos : 1 ≤ m := one_le_of_ts_pred_lt hnj hlt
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
      · have hpos : 1 ≤ m := one_le_of_ts_pred_lt hnj hlt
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





end LeanNbadet.Determinize.GenericHeuristic
