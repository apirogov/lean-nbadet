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



/-- Run-level `stepRegime` ingredient: the tracked standard tuple has a
    nonempty prune slice at every tracked step. -/
lemma heuristicStepRegimeHlenFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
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
noncomputable def heuristicProfileFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (m : ℕ) : List ℕ :=
  ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple.rankProfileOf
    (u (N + m)) (htrack (N + m) (by omega))

lemma heuristicProfileFrom_eq_rankProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
lemma heuristicProfileFrom_hbounded [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- **Family `mK ≤ domRank` bridge for the standard rule:** the global
    dominating rank is below the standard tuple's prune `domRank` whenever its
    active-rank list is nonempty. -/
lemma mKFam_le_pruneDomRankOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hrule : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hA : pruneA ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) ≠ []) :
    s.mKFam (heuristicFamily nba) nba x dec
      ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank := by
  apply RawState.mKFam_le_of_mem_events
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
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
  change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = _
  rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos,
    mergeSlice_length]

/-- Family `mhpsiR`: the merge-spec group of the surviving weakened right child. -/
noncomputable def heuristicMhpsiR [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    (heuristicMhpsiR nba s x dec σs i hstd p hne)

@[simp] lemma heuristicMhpsiF_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- The merged entry at `mhpsiR p` is exactly the surviving weakened right-child entry. -/
lemma heuristicMhpsiR_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
  then heuristicMhpsiF nba s x dec σs i hstd p h else dflt

@[simp] lemma heuristicMhpsiFOr_of_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- The value of `heuristicMhpsiR` is the merge-spec group value of the
    survivor position. -/
@[simp] lemma heuristicMhpsiR_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
lemma heuristicMhpsiR_pos_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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

/-- The merged rank at `mhpsiF p` equals the source rank (family `hmergedj`). -/
lemma heuristicMhpsiF_mergedEntry_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
lemma heuristicRelocSetLeft (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1 = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
lemma heuristicStandardRelocPreSliceRank (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
lemma heuristicRelocWindowRankGe (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
lemma heuristicStepPreSliceRightRank (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
            simp [MComponent.step]]
          have := j.isLt; omega)).r
      = ((s.comps i).rank j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    dsimp only [stepC]
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
lemma heuristicRelocEntryRight (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
              rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
              simp [MComponent.step]]
            have := j.isLt; omega)).r := by
    have hmstep : 1 + 2 * (j : ℕ)
        < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
          = (s.comps i).arity * 2 from by
        rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
      rw [RawState.relocCompFam_eq, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    [heuristicData : HeuristicData Q Symbol nba]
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
      rw [RawState.relocCompFam_eq, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
lemma heuristicRelocEntryRightOdd (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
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
    (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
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
    (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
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
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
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
    [heuristicData : HeuristicData Q Symbol nba]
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
        rw [RawState.relocCompFam_eq, hstd]
        simp only [standardComponentRule]
        change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
          = (s.comps i).arity * 2 + 1
        rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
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

end LeanNbadet.Determinize.GenericHeuristic
