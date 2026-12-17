/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Soundness
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc

/-!
# Generic heuristic family: ProfileMono

Setup-generic continuation of the per-SCC heuristic-family development,
parameterized by `HeuristicData` and importing the previous generic stage.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}



/-- Run-level prune-slice ingredient: the tracked standard tuple has a
    nonempty prune slice at every tracked step. -/
lemma heuristicPrunedSliceLengthPosFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
noncomputable def heuristicProfileConstruction [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (m : ℕ) : List ℕ :=
  ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple.rankProfileOf
    (u (N + m)) (htrack (N + m) (by omega))

lemma heuristicProfileConstruction_eq_rankProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (m : ℕ) :
    ∃ pos : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
      ((heuristicRun nba dec σs w (N + m)).comps i).idxOf (u (N + m)) = some pos ∧
      heuristicProfileConstruction nba dec σs w i N htrack m
        = RankTuple.rankProfile
            ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  have hmem : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  · unfold heuristicProfileConstruction
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u (N + m)) _ pos hpos

/-- Uniform pool-size bound along the heuristic run. -/
lemma heuristicRun_poolSize_le_card [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
lemma heuristicProfileConstruction_hbounded [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (k : ℕ) :
    ∃ bound : ℕ, ∀ m,
      (Soundness.kcut k (heuristicProfileConstruction nba dec σs w i N htrack m)).length ≤ bound ∧
      ∀ r ∈ Soundness.kcut k (heuristicProfileConstruction nba dec σs w i N htrack m),
        r ≤ bound + k := by
  let B := (extSetup nba).m * max 1 (Fintype.card Q)
  refine ⟨max (k + 1) B, ?_⟩
  intro m
  obtain ⟨pos, _hidx, hprof⟩ :=
    heuristicProfileConstruction_eq_rankProfile nba dec σs w i N htrack m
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
lemma heuristicProfileConstruction_succ_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt) (m : ℕ) :
    ∃ h : u (N + m + 1) ∈ (((heuristicRun nba dec σs w (N + m)).finalStepFam
        (heuristicFamily nba) nba (w (N + m)) dec σs).comps i).Qt,
      heuristicProfileConstruction nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfileOf
            (((heuristicRun nba dec σs w (N + m)).finalStepFam
              (heuristicFamily nba) nba (w (N + m)) dec σs).comps i).toRankTuple
            (u (N + m + 1)) h := by
  have hstep : N + (m + 1) = (N + m) + 1 := by omega
  refine ⟨?_, ?_⟩
  · simpa [heuristicRun_succ] using htrack (N + m + 1) (by omega)
  · unfold heuristicProfileConstruction
    rfl

/-- The final component of a tracked standard-tuple step has positive arity. -/
lemma heuristicFinalCompArityPosFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (k m : ℕ)
    (hstep_mono : ∀ p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
        u (N + m + 1) ∈ MComponent.reducedSucc nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)) →
        Soundness.profileLEk k (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
          (RankTuple.rankProfile
            ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)) :
    Soundness.profileLEk k (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
      (heuristicProfileConstruction nba dec σs w i N htrack m) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  have h_rc_i : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_tr := hrun (N + m)
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    heuristicProfileConstruction_eq_rankProfile nba dec σs w i N htrack m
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
      rw [MComponent.leftUnion, RankTuple.leftUnion]
      exact Set.mem_iUnion.mpr ⟨⟨pos_n, hp_gt⟩, hq⟩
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

/-- **Family `dominantRank ≤ domRank` bridge for the standard rule:** the global
    dominating rank is below the standard tuple's prune `domRank` whenever its
    active-rank list is nonempty. -/
lemma dominantRankFam_le_pruneDomRankOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hA : pruneA ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) ≠ []) :
    s.dominantRankFam (heuristicFamily nba) nba x dec
      ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank := by
  apply RawState.dominantRankFam_le_of_mem_events
  rw [RawState.eventsFam_eq, Set.mem_union, RawState.greenFam_eq, RawState.redFam_eq]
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
lemma heuristicStandardRelocPreSliceOfRule (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf j = standardComponentRule) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x j,
            s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam_eq, hstd]
  simp only [standardComponentRule]
  rw [toPreSlice_standardRelocate]

/-- **Weakened right-child nonemptiness for the standard rule:** a position of
    rank `< k` (with `k ≤ domRank`) has a nonempty `Wᵢ`-weakened right child. -/
lemma heuristicRcWeakenedNonemptyOfRankLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
lemma heuristicStandardRelocEntryRightMem (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
  change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = _
  rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos,
    mergeSlice_length]

/-- Family weakened right-child group: for a standard-rule position `p`,
    `heuristicMergedRightChildSlot p` is the merge-spec group of the canonical surviving entry
    of `p`'s `Wᵢ`-weakened right child. -/
noncomputable def heuristicMergedRightChildSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grpMax
        + 1) :=
  ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
    ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose,
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)
        ).grp_le_grpMax _)⟩

/-- Family `mergedRightChildFinalCompSlot`: `heuristicMergedRightChildSlot` cast to the
    final-component arity, i.e.
    the final-component slot index of the merge group containing the surviving
    weakened right-child entry of `p`. -/
noncomputable def heuristicMergedRightChildFinalCompSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)

@[simp] lemma heuristicMergedRightChildFinalCompSlot_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val
      = (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne).val := rfl

/-- The surviving weakened right child has a prune entry with its exact source rank. -/
lemma heuristicPruneCompRcSurvivorRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- The merged entry at `mergedRightChildSlot p` is exactly the surviving
    weakened right-child entry. -/
lemma heuristicMergedRightChildSlot_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose))
        (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)
      = (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose]'
        (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose := by
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  have hle := hsp.choose_spec.choose_spec.2
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).r < k := lt_of_le_of_lt hle hjk
  rw [heuristicMergedRightChildSlot]
  exact mergedEntry_of_lt_k (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm) hk
    ⟨hsp.choose, hsp.choose_spec.choose⟩ hlt

/-- **`hmerged_at` for the family standard rule:** the merged rank at
    `mergedRightChildSlot p` is exactly the source rank of `p` when `rank p < k`. -/
lemma heuristicMergedRightChildSlot_mergedEntry_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose))
        (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)).r
      = ((s.comps i).rank p : ℕ) := by
  classical
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne with hhsp
  have hme := heuristicMergedRightChildSlot_mergedEntry nba s x dec σs i hstd hk p hne hjk
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    heuristicPruneCompRcSurvivorRank nba s x i dec hstd k kdom p hjk hne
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
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1)) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(g0 : ℕ), by
          have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos) g0).r := by
  rw [List.get_eq_getElem]
  simp only [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos]
  rw [mergeSlice_getElem]

/-- Total family weakened right-child slot map: `heuristicMergedRightChildFinalCompSlot` on nonempty
    weakened right children, and the supplied default otherwise. -/
noncomputable def heuristicMergedRightChildSlotOrDefault [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity) :
    Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
  if h : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
  then heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p h else dflt

@[simp] lemma heuristicMergedRightChildSlotOrDefault_of_nonempty [Fintype Q] (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (h : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt p
      = heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p h := by
  unfold heuristicMergedRightChildSlotOrDefault
  rw [dite_eq_left h]

/-- **Merged-family rank transport:** for any get index (not necessarily the
    constructed merge-spec index), the merged rank equals the merge-entry rank.
    Uses `getElem?` transport to avoid dependent `List.get` rewriting. -/
lemma heuristicMergedFam_get_rank_eq_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (j : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hj : (j : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(j : ℕ), hj⟩).r := by
  have hL : s.mergedFam (heuristicFamily nba) nba x dec σs i
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos) :=
    RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
  have hsomeL : (s.mergedFam (heuristicFamily nba) nba x dec σs i)[(j : ℕ)]?
      = some ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j) := by
    rw [List.get_eq_getElem, List.getElem?_eq_getElem]
  have hsomeM : (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos))[(j : ℕ)]?
      = some (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(j : ℕ), hj⟩) := by
    rw [mergeSlice_eq, List.getElem?_ofFn]
    simp [hj]
  have hsomeLM : (s.mergedFam (heuristicFamily nba) nba x dec σs i)[(j : ℕ)]?
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos))[(j : ℕ)]? :=
    congrArg (fun L => L[(j : ℕ)]?) hL
  have hsome : some ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j)
      = some (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(j : ℕ), hj⟩) := by
    rw [← hsomeL, hsomeLM, hsomeM]
  exact congrArg PreEntry.r (Option.some.inj hsome)

/-- **ψ-map rank bound:** the final rank at `mergedRightChildFinalCompSlot p` is at most the source
    rank of `p` for `rank p < k`. -/
lemma heuristicMergedRightChildFinalCompSlot_rank_le [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have hval : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).r := rfl
  rw [hval]
  have hj : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
    exact (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hpos
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne) hj]
  have hfin : (⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val, hj⟩
      : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
      = heuristicMergedRightChildSlot nba s x dec σs i hstd p hne := by
    apply Fin.ext
    rfl
  rw [show (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val, hj⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)).r from by rw [hfin]]
  rw [heuristicMergedRightChildSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom p hne hjk]
  exact rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _

/-- **Step rank shape for the standard rule:** a stepped entry rank is either
    fresh (`≥ poolSize`) or an inherited old component rank. -/
lemma heuristicStepRankShape (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- The value of `heuristicMergedRightChildSlot` is the merge-spec group value of the
    survivor position. -/
@[simp] lemma heuristicMergedRightChildSlot_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose,
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩ := rfl

/-- **Relocated right-child set:** at index `2j+1` the standard relocated
    pre-slice carries the `Wᵢ`-weakened right child of `j`. -/
lemma heuristicRelocSetRight (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
lemma heuristicMergedRightChildSlot_pos_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hr₁ : ((s.comps i).rank j₁ : ℕ) < k) (hr₂ : ((s.comps i).rank j₂ : ℕ) < k) :
    (heuristicMergedRightChildSlot nba s x dec σs i hstd j₁ hne₁).val
      < (heuristicMergedRightChildSlot nba s x dec σs i hstd j₂ hne₂).val := by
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  have hv₁ : (heuristicMergedRightChildSlot nba s x dec σs i hstd j₁ hne₁).val
      = σm.grp ⟨a₁, ha₁⟩ := by
    rw [heuristicMergedRightChildSlot_val]
  have hv₂ : (heuristicMergedRightChildSlot nba s x dec σs i hstd j₂ hne₂).val
      = σm.grp ⟨a₂, ha₂⟩ := by
    rw [heuristicMergedRightChildSlot_val]
  rw [hv₁, hv₂]
  omega

/-- **ψ order injectivity:** strict order of ψ survivor groups reflects the
    source position order. -/
lemma heuristicMergedRightChildSlot_lt_of_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (j m : Fin (s.comps i).arity)
    (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (h : (heuristicMergedRightChildSlot nba s x dec σs i hstd j hne_j).val
      < (heuristicMergedRightChildSlot nba s x dec σs i hstd m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  by_contra hne
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne) with hmlt | hmeq
  · have := heuristicMergedRightChildSlot_pos_lt nba s x dec σs i hstd hk m j hmlt
      hne_m hne_j hmk hjk
    omega
  · have hmj : m = j := Fin.ext hmeq
    subst hmj
    omega

lemma heuristicMergedRightChildFinalCompSlot_lt_of_val_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (j m : Fin (s.comps i).arity)
    (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (h : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j).val
      < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  rw [heuristicMergedRightChildFinalCompSlot_val, heuristicMergedRightChildFinalCompSlot_val] at h
  exact heuristicMergedRightChildSlot_lt_of_lt nba s x dec σs i hstd hk j m hjk hmk hne_j hne_m h

/-- **Final-rank comparison:** on the global dense ranking, final ranks
    compare exactly as the underlying merged ranks. -/
lemma heuristicFinalCompRankLtIff [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- The merged rank at `mergedRightChildFinalCompSlot p` equals the source rank
    (family `hmergedj`). -/
lemma heuristicMergedRightChildFinalCompSlot_mergedEntry_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).r = ((s.comps i).rank
            p : ℕ) := by
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have hj : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
    exact (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hpos
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne) hj]
  have hfin : (⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val, hj⟩
      : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
      = heuristicMergedRightChildSlot nba s x dec σs i hstd p hne := by
    apply Fin.ext
    rfl
  rw [show (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val, hj⟩).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos)
        (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)).r from by rw [hfin]]
  exact heuristicMergedRightChildSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom p hne hjk

/-- **ψ position monotonicity:** the ψ-map preserves the strict source order
    on `< k` positions. -/
lemma heuristicMergedRightChildFinalCompSlot_pos_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hr₁ : ((s.comps i).rank j₁ : ℕ) < k) (hr₂ : ((s.comps i).rank j₂ : ℕ) < k) :
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j₁ hne₁).val
      < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j₂ hne₂).val := by
  rw [heuristicMergedRightChildFinalCompSlot_val, heuristicMergedRightChildFinalCompSlot_val]
  exact heuristicMergedRightChildSlot_pos_lt nba s x dec σs i hstd hk j₁ j₂ hjj hne₁ hne₂ hr₁ hr₂

/-- **Family ψ parent correspondence:** for a `< k` position, the final-component
    parent of `mergedRightChildSlotOrDefault j` is its image under the map. -/
lemma heuristicMergedRightChildSlotOrDefault_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hjk : ((s.comps i).rank j : ℕ) < k) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt j)
      = Option.map (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt) ((s.comps
          i).parent j) := by
  classical
  have hne_j := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hjk
  have hpsiOr_j : heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt j
      = heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j :=
    heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt j hne_j
  rw [hpsiOr_j]
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd j hne_j).choose_spec.choose
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j)).r = ((s.comps
            i).rank j : ℕ) :=
    heuristicMergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom j hne_j
        hjk
  have hlej : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j)).val
      ≤ ((s.comps i).rank j : ℕ) :=
    heuristicMergedRightChildFinalCompSlot_rank_le nba s x dec σs i hstd hk kdom j hne_j hjk
  by_cases hpar : (s.comps i).parent j = none
  · rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j) = some z' := hz'.symm
    have h_psi_lt_z : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j).val <
        (z' : ℕ) :=
      RankTuple.parent_right_of
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hz'_eq
    have h_rk_z_lt : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z'
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j) :=
      RankTuple.parent_rank_lt
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hz'_eq
    have hmerged_z_lt : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z').r
        < ((s.comps i).rank j : ℕ) := by
      have h := (heuristicFinalCompRankLtIff nba s x dec σs i).mp h_rk_z_lt
      rwa [hmergedj] at h
    have hme_z_lt : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨(z' : ℕ), hgtop z'⟩).r < s.dominantRankFam (heuristicFamily nba) nba x dec := by
      rw [← hget_me z']; omega
    obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(z' : ℕ), hgtop z'⟩
    have ha_lt_k : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r < k := by
      rw [← ha_eq, ← hget_me z']; omega
    rcases heuristicPrunedLtDomRankOrigin nba s x i dec hstd hsp k kdom
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt).r
        (List.mem_map.mpr ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'a.isLt,
          List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
      have hne_m := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom m hm_lt_k
      have hz_rank : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z').r
          = ((s.comps i).rank m : ℕ) := by rw [hget_me z', ha_eq, hm_rk]
      have hz_eq_m : z' = heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd m hne_m :=
        heuristicMergedFam_get_inj nba s x dec σs i (hz_rank.trans
            (heuristicMergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom m
                hne_m hm_lt_k).symm)
      have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
        have hlt : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j).val
            < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd m hne_m).val := by
          rw [← hz_eq_m]; exact h_psi_lt_z
        exact heuristicMergedRightChildFinalCompSlot_lt_of_val_lt nba s x dec σs i hstd hk j m hjk
            hm_lt_k hne_j hne_m hlt
      have hle := RankTuple.parent_none_no_smaller (c := (s.comps i).toRankTuple) hpar h_j_lt_m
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
    have hq_lt_k : ((s.comps i).rank q : ℕ) < k := by rw [Fin.lt_def] at hq_rk_lt; omega
    have hne_q := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hq_lt_k
    have hpsiOr_q : heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q
        = heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hne_q :=
      heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt q hne_q
    have h_psi_lt : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j).val
        < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hne_q).val :=
      heuristicMergedRightChildFinalCompSlot_pos_lt nba s x dec σs i hstd hk j q hj_lt_q hne_j hne_q
          hjk hq_lt_k
    have h_rk_q_lt_j : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hne_q)
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j) := by
      rw [heuristicFinalCompRankLtIff,
        heuristicMergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom q
            hne_q hq_lt_k,
        heuristicMergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom j
            hne_j hjk]
      exact hq_rk_lt
    have hmin : ∀ (k' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j).val < (k' : ℕ) →
        (k' : ℕ) < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hne_q).val →
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j)).val
          ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val := by
      intro k' hkj' hkq'
      by_contra hcon
      have hrk' : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
          < ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j)).val := by omega
      have hlt_dense : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r
          < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j)).r :=
        (heuristicFinalCompRankLtIff nba s x dec σs i).mp (Fin.lt_def.mpr hrk')
      rw [hmergedj] at hlt_dense
      have hme_k_lt : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(k' : ℕ), hgtop k'⟩).r < s.dominantRankFam (heuristicFamily nba) nba x dec := by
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
        have hk'_eq_m : k' = heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd m hne_m :=
          heuristicMergedFam_get_inj nba s x dec σs i (hk'_rank.trans
              (heuristicMergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hstd hk kdom
                  m hne_m hm_lt_k).symm)
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          have hlt : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd j hne_j).val
              < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd m hne_m).val := by
            rw [← hk'_eq_m]; exact hkj'
          exact heuristicMergedRightChildFinalCompSlot_lt_of_val_lt nba s x dec σs i hstd hk j m hjk
              hm_lt_k
            hne_j hne_m hlt
        have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
          have hlt : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd m hne_m).val
              < (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hne_q).val := by
            rw [← hk'_eq_m]; exact hkq'
          exact heuristicMergedRightChildFinalCompSlot_lt_of_val_lt nba s x dec σs i hstd hk m q
              hm_lt_k hq_lt_k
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


end LeanNbadet.Determinize.GenericHeuristic
