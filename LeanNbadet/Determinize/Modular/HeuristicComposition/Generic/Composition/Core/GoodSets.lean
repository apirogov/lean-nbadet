/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import
    LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.Core.SourceFacts

/-!
# Generic heuristic family: good sets and slots

Rank indices, good-left and good-set selection, entry-shape facts, slot
selection, rank/slot correspondence, and merged-component set membership.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}


/-- Position of the rank-`k` set in the family run's tuple `i` at time `t`. -/
noncomputable def heuristicRankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    Fin ((heuristicRun nba dec σs w t).comps i).arity :=
  Classical.choose hk

lemma heuristicRankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    (((heuristicRun nba dec σs w t).comps i).rank
      (heuristicRankIdx nba dec σs w t i k hk)).val = k :=
  Classical.choose_spec hk

/-- `heuristicRankIdx` is independent of the existence witness. -/
lemma heuristicRankIdx_eq_of_heq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
noncomputable def heuristicGoodLeftBoundaryCandidates [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
noncomputable def heuristicGoodLeftBoundary [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Option ℕ :=
  if h : (heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk).Nonempty then
    some ((heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk).max' h)
  else none

lemma heuristicGoodLeftBoundary_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeftBoundary nba dec σs w t i k hk = some l) :
    (heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk).Nonempty
    ∧ l ∈ heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk
    ∧ ∀ j ∈ heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk, j ≤ l := by
  unfold heuristicGoodLeftBoundary at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma heuristicGoodLeftBoundary_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeftBoundary nba dec σs w t i k hk = some l) :
    l < (heuristicRankIdx nba dec σs w t i k hk : Fin _) := by
  have hmem := (heuristicGoodLeftBoundary_spec nba dec σs w t i k hk hl).2.1
  rw [heuristicGoodLeftBoundaryCandidates, Finset.mem_filter] at hmem
  by_cases hl' : l < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · exact hl'
  · simp only [hl', Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

/-- The family good set on the `k`-cut. -/
def heuristicGoodSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Set Q :=
  {q | ∃ j : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (∀ l, heuristicGoodLeftBoundary nba dec σs w t i k hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (heuristicRankIdx nba dec σs w t i k hk : Fin _)
      ∧ q ∈ ((heuristicRun nba dec σs w t).comps i).sets j}

/-- `heuristicGoodSet` is independent of the rank-`k` existence witness. -/
lemma heuristicGoodSet_congr_hk [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hne : ∀ j, (((heuristicRun nba dec σs w t).comps i).sets j).Nonempty) :
    (heuristicGoodSet nba dec σs w t i k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (heuristicRankIdx nba dec σs w t i k hk)
  exact ⟨q, heuristicRankIdx nba dec σs w t i k hk,
    fun l hl => heuristicGoodLeftBoundary_lt nba dec σs w t i k hk hl, le_rfl, hq⟩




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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


attribute [local instance] Classical.propDecidable

/-- `heuristicGoodLeftBoundary` is a bad-path start. -/
lemma heuristicGoodLeftBoundary_bad [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeftBoundary nba dec σs w t i k hk = some l) :
    heuristicBadFromSameN nba dec σs w t i l := by
  have hmem := (heuristicGoodLeftBoundary_spec nba dec σs w t i k hk hl).2.1
  rw [heuristicGoodLeftBoundaryCandidates, Finset.mem_filter] at hmem
  by_cases hlt : l < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · have := hmem.2
    simp only [hlt] at this
    exact this
  · simp only [hlt, Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

lemma heuristicGoodLeftBoundary_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l j : ℕ}
    (hl : heuristicGoodLeftBoundary nba dec σs w t i k hk = some l)
    (hj : j ∈ heuristicGoodLeftBoundaryCandidates nba dec σs w t i k hk) : j ≤ l :=
  (heuristicGoodLeftBoundary_spec nba dec σs w t i k hk hl).2.2 j hj

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- The slot carrying rank `r` in tuple `i'` at time `t`. -/
noncomputable def heuristicSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- A non-red old rank of a family tuple survives in the pruned slice. -/
lemma heuristicExistsSliceEntryOfNred [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k) :
    ∃ (hg : (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec) hm).grp kSlot
        < ((heuristicRun nba dec σs w t).finalCompCFam
            (heuristicFamily nba) nba (w t) dec σs i).arity),
      heuristicRankIdx nba dec σs w (t + 1) i k hk'
        = ⟨(σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
              (heuristicFamily nba) nba (w t) dec i).slice
              ((heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
              ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec) hm).grp
            kSlot, hg⟩ := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
    simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using
      heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm




/-- **Group order of the rank-`k` slot (family):** if the rank-`k` slot is
before the last slot, the successor rank-`k` index is below `grpMax`. -/
lemma heuristicRankIdxLtGrpMaxOfSlotLt [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hlt : kSlot < ⟨((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length - 1, by have := hm; omega⟩) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).dominantRankFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.dominantRankFam (heuristicFamily nba) nba x dec)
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **The rank-`k` slot is before the last slot when `S_new` is nonempty
(family standard rule).** -/
lemma heuristicKSlotLtLastOfSnewHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
  obtain ⟨q, hqS⟩ := hne
  have hhne : e.s.Nonempty := ⟨q, hqS⟩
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

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A merged-entry state lies in the final-component set of the group slot. -/
lemma heuristicFinalCompSetsMergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g).s) :
    ∃ (hg : (g : ℕ) < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets ⟨(g : ℕ), hg⟩ := by
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.dominantRankFam (heuristicFamily nba) nba x dec)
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

end LeanNbadet.Determinize.GenericHeuristic

