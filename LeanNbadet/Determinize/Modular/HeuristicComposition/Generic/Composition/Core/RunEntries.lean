/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.SlotRanks

/-!
# Generic heuristic family: run entries, child slots, and left no-entry

Run-level rank-`k` and bad-path facts, standard child-slot geometry, relocated
left/right child facts, source-slot counting, and the family left no-entry and
relocation-entry successor lemmas.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **A rank-`k` node starts no bad path (family standard rule).** -/
lemma heuristicNotBadFromSameNOfRankEqK [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (ht0 : 0 < t0) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : ∀ n ≥ t0,
      k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec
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
    have hres := heuristicKRunTrackingStepOfRightChild nba dec σs w (t0 + s) (by omega)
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
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (u : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)) {q : Q}
    (hqmem : q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s))
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity))
    (hqj' : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j') :
    ∃ (hg : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp u
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      j' = ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp u, hg⟩ := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
    [heuristicData : HeuristicData Q Symbol nba]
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
  obtain ⟨pE, hpE, b, hpEeq, hqE⟩ := heuristicChildSlotOfSpec nba s x i
    standardComponentRule hstd standardChildSlotSpec
    ⟨[(⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩ : PreEntry Q)],
      heuristicStandardRelocPreSliceOfRule nba s x i hstd⟩ j hqprt hq
  obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
    (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice pE hpE ⟨q, hqE⟩
  refine ⟨pE, hpE, ⟨u, hu⟩, ?_, ?_, ?_⟩
  · rw [hpEeq]
    fin_cases b
    · left; simp [standardChildSlotSpec, splitSlotOf]
    · right; simp [standardChildSlotSpec, splitSlotOf]
  · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice.get ⟨u, hu⟩).s
    rw [List.get_eq_getElem, huset]
    exact hqE
  · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice.get ⟨u, hu⟩).s = _
    rw [List.get_eq_getElem]
    exact huset

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- The left-child entry of the relocated pre-slice is accepting (family). -/
lemma heuristicRelocLeftChildSubsetAccept (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpE : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hpE).s
      ⊆ nba.accept) := by
  rw [heuristicRelocSetLeft nba s x i hstd j hpE]
  intro y hy
  exact hy.1.2

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **The relocated right child at flat position `2 * j + 1` inherits the
source rank.**  Only the prefix shape of the relocation and the stepped-entry
rank are needed, so this covers every left/right-splitting rule. -/
lemma heuristicRelocRightChildRankOfShape (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {extra : PreSlice Q}
    (hpre : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)))
        ++ extra)
    (j : Fin (s.comps i).arity)
    (hstep : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hrank : (((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).get
      ⟨2 * (j : ℕ) + 1, hstep⟩).r = ((s.comps i).rank j).val) :
    ∃ (p_k : ℕ) (hp_k : p_k < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      p_k = 2 * (j : ℕ) + 1
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).r
          = ((s.comps i).rank j).val) := by
  classical
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [hpre]
    simp only [List.length_append, List.length_map]
    omega
  refine ⟨2 * (j : ℕ) + 1, hpE, rfl, ?_⟩
  have hchain : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE
      = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
          2 * (j : ℕ) + 1]'hstep) :=
    (List.getElem_of_eq hpre hpE).trans <|
      (List.getElem_append_left (as := List.map F
        (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice) (bs := extra)
        (by simp only [List.length_map]; exact hstep)).trans
        (List.getElem_map F)
  rw [hchain]
  exact hrank

/-- The relocated pre-slice position of the rank-`k` right child (family). -/
lemma heuristicRelocRightChildRankK (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ∃ (p_k : ℕ) (hp_k : p_k < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      p_k = 2 * (j : ℕ) + 1
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).r
          = ((s.comps i).rank j).val) := by
  classical
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hstep : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hrank : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hstep).r = ((s.comps i).rank j).val := by
    rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ)) hstep
      (by rw [MComponent.toPreSlice_length, harity]; have := j.isLt; omega)]
    exact heuristicStepPreSliceRightRank nba s x i hstd j
  exact heuristicRelocRightChildRankOfShape nba s x i
    (heuristicStandardRelocPreSliceOfRule nba s x i hstd) j hstep hrank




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
lemma heuristicGoodLeftBoundarySomeOfMemCandidate [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    {j : ℕ} (hj : j ∈ heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk) :
    ∃ l', heuristicGoodLeftBoundary nba dec σs w t i k hk = some l' ∧ j ≤ l' := by
  have hne : (heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk).Nonempty := ⟨j, hj⟩
  set l' := (heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk).max' hne with hl'
  have hl : heuristicGoodLeftBoundary nba dec σs w t i k hk = some l' := by
    unfold heuristicGoodLeftBoundary
    rw [dite_eq_left hne]
  exact ⟨l', hl, heuristicGoodLeftBoundary_mem_bounds nba dec σs w t i k hk hl hj⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


private lemma mcomponent_toPreSlice_rank_injective {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) {a b : ℕ}
    (ha : a < c.toPreSlice.length) (hb : b < c.toPreSlice.length)
    (hab : (c.toPreSlice[a]'ha).r = (c.toPreSlice[b]'hb).r) : a = b := by
  rw [toPreSlice_getElem, toPreSlice_getElem] at hab
  have hidx := c.rank_injective (Fin.ext (by simpa using hab))
  exact congrArg Fin.val hidx

private lemma heuristicMemPrtOfMemNextQt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) {q : Q}
    (hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt) :
    q ∈ (extSetup nba).prt i :=
  heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1)
    (by simpa [heuristicRun] using hqQt)

/-- **Left-side no-entry (family standard rule):** a successor entering the
pruned slice from a position at or left of the bad-left boundary stays at or
left of the next bad-left boundary. -/
theorem heuristicLeftNoEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    {l : ℕ} (hl : heuristicGoodLeftBoundary nba dec σs w t i k hk_t = some l)
    (j : Fin ((heuristicRun nba dec σs w t).comps i).arity) (hjle : (j : ℕ) ≤ l)
    {q : Q} (hq : q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hreg1 : ∀ n ≥ t + 1,
      k ≤ (heuristicRun nba dec σs w n).dominantRankFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green) :
    ∃ l', heuristicGoodLeftBoundary nba dec σs w (t + 1) i k hk_t1 = some l'
      ∧ (j' : ℕ) ≤ l' := by
  classical
  let : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i :=
    heuristicMemPrtOfMemNextQt nba dec σs w t i (by
      rw [heuristicRun_succ]; exact Set.mem_iUnion.mpr ⟨j', hqj'⟩)
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i hk_t (by simpa only [s, x] using hnred)
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_of_mem he
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  -- destruct the bad path from l and canonicalise
  have hl_bad : heuristicBadFromSameN nba dec σs w t i l :=
    heuristicGoodLeftBoundary_bad nba dec σs w t i k hk_t hl
  obtain ⟨v, xx, hv, h0, hx, jj, hj, hj0, hedge, hnm⟩ := hl_bad
  have hv_eq : v = fun r => heuristicRun nba dec σs w (t + r) :=
    funext (fun r => by simpa [heuristicRun] using h0 r)
  have hx_eq : xx = fun r => w (t + r) := funext hx
  subst hv_eq
  subst hx_eq
  have hj0' : jj 0 = l := hj0
  have hjle' : (j : ℕ) ≤ jj 0 := hj0'.symm ▸ hjle
  have hl_lt : jj 0 < (s.comps i).arity := by
    have h3 := heuristicGoodLeftBoundary_lt nba dec σs w t i k hk_t hl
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
  have hq_l_prt : q_l ∈ (extSetup nba).prt i :=
    heuristicMemPrtOfMemNextQt nba dec σs w t i (by
      rw [heuristicRun_succ]; exact Set.mem_iUnion.mpr ⟨⟨jj 1, hj 1⟩, hq_l_fc⟩)
  obtain ⟨pE_l, hpE_l, u_l, hpE_l_eq, hq_l_slot, huset_l⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd ⟨jj 0, hl_lt⟩ hq_l_prt hq_l_red_l
  have hpE_l_lt : pE_l < ps.length := by simpa only [ps] using hpE_l
  have hne_l : (ps[pE_l]'hpE_l_lt).s.Nonempty := ⟨q_l, huset_l ▸ hq_l_slot⟩
  have hpE_l_right : pE_l = 2 * (jj 0) + 1 := by
    rcases hpE_l_eq with h | h
    · exfalso; have hpE_num : 2 * (jj 0) < ps.length := h ▸ hpE_l_lt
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
    have huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
        (ps[a]'ha).r = (ps[b]'hb).r → a = b := by
      intro a b ha hb hab
      exact mcomponent_toPreSlice_rank_injective
        (s.relocCompFam (heuristicFamily nba) nba x i)
        (by simpa only [ps] using ha) (by simpa only [ps] using hb)
        (by simpa only [ps] using hab)
    have hlt : pE_l < p_k := by
      rw [hpE_l_right, hp_k_eq]
      have hle : (jj 0) < (heuristicRankIdx nba dec σs w t i k hk_t : Fin _) :=
        hj0'.symm ▸ heuristicGoodLeftBoundary_lt nba dec σs w t i k hk_t hl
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
  · have hcand : jj 1 ∈ heuristicGoodLeftBoundaryCandidates nba dec σs w (t + 1) i k hk_t1 := by
      rw [heuristicGoodLeftBoundaryCandidates, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1).isLt; omega
      · rw [ite_eq_left hj1lt]; exact htail
    obtain ⟨l', hl', hle⟩ :=
      heuristicGoodLeftBoundarySomeOfMemCandidate nba dec σs w (t + 1) i k hk_t1 hcand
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


/-- **Final-component successor through the relocation slice (rule-generic).**
    A state of a final-component set descends, through the merge and the prune,
    to an entry of the relocated pre-slice carrying it; the rule then only has
    to exhibit a reduced successor for *entries* of that slice. -/
lemma heuristicMemReducedSuccOfRelocEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j')
    (hstep : ∀ e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      q ∈ e.s → ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x) :
    ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  by_cases hm : 0 < sl.length
  · set σm := σs.choose sl (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
      rw [hset, hget] at hq
      exact hq
    obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σm jm hq')
    obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp
      (prune_slice_entry_s_subset (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice a hqa)
    exact hstep _ (List.get_mem _ _) hqb
  · have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]; rfl
    exact absurd j'.isLt (by omega)



end LeanNbadet.Determinize.GenericHeuristic

