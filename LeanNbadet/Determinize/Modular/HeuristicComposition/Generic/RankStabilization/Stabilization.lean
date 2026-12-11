/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RankStabilization.Core

/-!
# Rank stabilization: left-child seams and profile stabilization

Left-child profile domination, one-step monotonicity, and profile
stabilization.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

/-- **Left-child `≥k` seam, `hneP`-free (both RC cases, family).** -/
lemma heuristicLeftChildProfileLEkGe [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    profileLEk k
      (RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨q, hq, hqW⟩
  by_cases hrc : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
  · exact heuristicMhpsiF_profileLEk_ge_leftChild nba s x dec σs i hstd hk kdom hdense dlt
      p hrc hge q hqt hq hqW
  · have hqset : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
        (heuristicMlpsiF nba s x dec σs i hstd p hne) :=
      heuristicMlpsiF_subset nba s x dec σs i hstd p hne ⟨hq, hqW⟩
    have hprof : RankTuple.rankProfileOf
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt
        = RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          (heuristicMlpsiF nba s x dec σs i hstd p hne) :=
      RankTuple.rankProfileOf_eq_of_mem
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        q hqt (heuristicMlpsiF nba s x dec σs i hstd p hne) hqset
    rw [hprof]
    exact heuristicMlpsiF_profileLEk_ge nba s x dec σs i hstd hk kdom hdense dlt p hne hrc hge

/-- **Family one-step successor profile monotonicity (`rank ≥ k`).** -/
lemma heuristicStepProfileMonoSuccGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hge : k ≤ (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ))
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
    obtain ⟨h, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
    rw [heq]
    exact heuristicLeftChildProfileLEkGe nba s x dec σs i hstd hk kdom hdense
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hge
      (u (N + m + 1)) hq_mem hleft huW
  · have hright : u (N + m + 1) ∈ MComponent.rightChild nba (s.comps i) p x := ⟨hu, hacc⟩
    have hne : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨_, hright, huW⟩
    have heq := heuristicProfileFromSuccEqRightChild nba dec σs w i N htrack m hstd
      p hne hright huW
    rw [heq]
    exact heuristicMhpsiF_profileLEk_ge nba s x dec σs i hstd hk kdom hdense
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hne hge

/-- **Family one-step successor profile monotonicity (all claimers).** -/
lemma heuristicStepProfileMono [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  by_cases hp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k
  · exact heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
      hk kdom p hp hu
  · exact heuristicStepProfileMonoSuccGe nba dec σs w i N m htrack hrun hprt hstd
      hk kdom hdense p (Nat.le_of_not_lt hp) hu

/-- **Family global `hmono`:** iterating `heuristicHmonoStep`, the run's profile
    at any later relative time is `profileLEk k`-dominated by its profile at the
    base time. -/
lemma heuristicHmono [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (k : ℕ)
    (hstep_mono : ∀ m p,
      u (N + m + 1) ∈ MComponent.reducedSucc nba
        ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)) →
      Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)) :
    ∀ m, Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack 0) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact Soundness.profileLEk_trans k
      (heuristicHmonoStep nba dec σs w i N htrack hrun k m (hstep_mono m)) ih

/-- **Family profile stabilization:** a `profileLEk k`-monotone family profile
    with bounded `k`-cuts eventually has constant `k`-cut. -/
lemma heuristicProfileStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (k M : ℕ)
    (hstep : ∀ m, M ≤ m →
      Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (heuristicProfileFrom nba dec σs w i N htrack m)) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  obtain ⟨bound, hbounded⟩ :=
    heuristicProfileFrom_hbounded nba dec σs w i N htrack k
  obtain ⟨i₀', hstab⟩ := profile_stabilizes
    (fun m => heuristicProfileFrom nba dec σs w i N htrack (M + m)) k bound
    (fun m => hstep (M + m) (by omega)) (fun m => hbounded (M + m))
  refine ⟨M + i₀', fun m hm => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = M + t := ⟨m - M, by omega⟩
  exact hstab t (by omega)

/-- **Family Step 2 (profile stabilization from dense data).** -/
lemma heuristicProfileStabilizesOfDense [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k M : ℕ)
    (hk : ∀ m, M ≤ m → k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m, M ≤ m → k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ m, M ≤ m → ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  apply heuristicProfileStabilizes nba dec σs w i N htrack k M
  intro m hm
  have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
      nba dec σs w (N + m)
  exact heuristicHmonoStep nba dec σs w i N htrack hrun k m
    (fun p hp => heuristicStepProfileMono nba dec σs w i N m htrack hrun hprt hstd hsp
      (hk m hm) (kdom m hm) (hdense m hm) p hp)

/-- **Red ranks are relocated ranks (family).** -/
lemma heuristicPrunedRedSubset [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) :
    (s.pruneCompFam (heuristicFamily nba) nba x dec i).red ⊆
      { r : ℕ | r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) } := by
  intro r hr
  have hri : r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).red := hr
  rw [prune_red, Set.mem_ofPred_eq, List.mem_filter] at hri
  have hsub := pruneWalk_imgAlphaHat_subset
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice none [] ⟨[], [], []⟩
    (dec := dec) r hri.1
  rcases hsub with h | h
  · simp at h
  · exact h

/-- **Merged ranks survive in the pruned slice (family).** -/
lemma heuristicMergedFamRankMemPruned [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (r : ℕ)
    (hr : r ∈ (s.mergedFam (heuristicFamily nba) nba x dec σs i).map (·.r)) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    by_contra h0
    have hnil : (s.mergedFam (heuristicFamily nba) nba x dec σs i) = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      rw [dite_eq_right h0]
    rw [hnil] at he
    exact absurd he List.not_mem_nil
  have hpos : (s.mergedFam (heuristicFamily nba) nba x dec σs i)
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm) := by
    unfold RawState.mergedFam RawState.mergedOf
    rw [dite_eq_left hm]
  rw [hpos, mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨g, rfl⟩ := he
  obtain ⟨m, _, hmr⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm) g
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, hmr.symm.trans her⟩

/-- **A relocated rank of one tuple is never red in another (family).** -/
lemma heuristicPrunedRedNotMemOfRelocMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {i j : Fin (extSetup nba).m} (hij : i ≠ j) {r : ℕ}
    (hr : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r)) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec j).red := by
  intro hrj
  have hj := heuristicPrunedRedSubset nba s x dec j hrj
  simp only [MComponent.toPreSlice, List.map_ofFn, List.mem_ofFn] at hr hj
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hj
  have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank p
      = (s.relocCompFam (heuristicFamily nba) nba x j).rank q :=
    Fin.ext (hp.trans hq.symm)
  have hdisj := RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
    (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (fun i j hij => s.rank_disjoint i j hij))
  exact Set.disjoint_left.mp (hdisj i j hij)
    (Set.mem_range.mpr ⟨p, rfl⟩)
    (by rw [heq]; exact Set.mem_range.mpr ⟨q, rfl⟩)

/-- **A red rank disappears from the global rank pool (family).** -/
lemma heuristicPrunedRedNotMemAllRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {i : Fin (extSetup nba).m} {r : ℕ}
    (hr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  intro hmem
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq, List.mem_flatten] at hmem
  obtain ⟨l, hl, hrl⟩ := hmem
  rw [List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  have hrpr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.map (·.r) :=
    heuristicMergedFamRankMemPruned nba s x dec σs j r hrl
  by_cases hji : j = i
  · subst j
    exact (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec) r).mp hr |>.2 hrpr
  · have hrreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice.map (·.r) :=
      prune_slice_ranks_subset _ (dec := dec) r hrpr
    exact heuristicPrunedRedNotMemOfRelocMem nba s x dec hji hrreloc hr

/-- **A red rank lowers every larger surviving rank (family).** -/
lemma heuristicFinalCompRankLePredOfRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {j : Fin (extSetup nba).m} {r : ℕ}
    (hr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec j).red)
    (i : Fin (extSetup nba).m)
    (p : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hlt : r < ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get p).r) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val
      ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get p).r - 1 := by
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get p).r from rfl]
  exact rankShift_le_pred_of_missing
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hlt
    (heuristicPrunedRedNotMemAllRanks nba s x dec σs hr)

/-- **Density forces the next pool bound (family).** -/
lemma heuristicPoolSizeSuccGeOfDense [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n k : ℕ)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w n).allRanksFam (heuristicFamily nba) nba (w n) dec σs) :
    k ≤ (heuristicRun nba dec σs w (n + 1)).poolSize := by
  let ranks := (heuristicRun nba dec σs w n).allRanksFam
    (heuristicFamily nba) nba (w n) dec σs
  have hsub : (Finset.Iio k) ⊆ ranks.toFinset := by
    intro v hv
    rw [Finset.mem_Iio] at hv
    exact List.mem_toFinset.mpr (hdense v hv)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Iio, List.toFinset_card_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba (heuristicRun nba dec σs w n)
      (w n) dec σs)] at hc
  rw [heuristicRun_succ]
  simpa [ranks, RawState.finalStepFam, RawState.finalStepOf] using hc

/-- **Step pre-slice rank at a right-child index `1 + 2j`, for a rule whose
    step is `MComponent.step`.** -/
lemma heuristicStepPreSliceRightRankOfEq (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i))
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [hstepEq0]; rfl]
          have := j.isLt; omega)).r
      = ((s.comps i).rank j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    dsimp only [stepC]
    exact hstepEq0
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




/-- **Every current component rank survives into the step pre-slice (family,
    all rules).** -/
lemma heuristicStepOldRankMem (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_, hbrk⟩
  · have hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
      rfl
    have hrank := heuristicStepPreSliceRightRankOfEq nba s x i hstepEq0 j
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hrank⟩
  · have hstep : s.stepCompFam (heuristicFamily nba) nba x i
        = (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
            (s.comps i) x (s.offset i) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, hdet]
    let detC := (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    have hpre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
        = detC.toPreSlice := congrArg MComponent.toPreSlice hstep
    have hlen : j.val < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [hpre]
      simp only [detC, deterministicComponentRule, MComponent.toPreSlice_length]
      exact j.isLt
    have hlen0 : j.val < detC.toPreSlice.length := by
      rw [← hpre]; exact hlen
    have hentry : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[j]'hlen).r
        = ((s.comps i).rank j : ℕ) := by
      have hentry_eq : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[j]'hlen)
          = detC.toPreSlice[j]'hlen0 := List.getElem_of_eq hpre hlen
      rw [hentry_eq]
      exact congrArg PreEntry.r (detStep_entry nba (s.comps i) x (s.offset i) s.stepPool
        (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) j)
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hentry⟩
  · have hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
      rfl
    have hrank := heuristicStepPreSliceRightRankOfEq nba s x i hstepEq0 j
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hrank⟩


/-- Removing wrong states from a pre-slice keeps its rank list. -/
lemma mem_map_rank_removeWrong {Q : Type*} (ps : PreSlice Q) (W : Set Q) {r : ℕ}
    (h : r ∈ ps.map (·.r)) :
    r ∈ (ps.map (fun e => (⟨e.s \ W, e.r⟩ : PreEntry Q))).map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨(⟨e.s \ W, e.r⟩ : PreEntry Q),
    List.mem_map.mpr ⟨e, he, rfl⟩, her⟩

/-- **Every current component rank survives into the relocated pre-slice
    (family, all rules).** -/
lemma heuristicCompRankMemReloc (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
  have hstep := heuristicStepOldRankMem nba s x i j
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_, hbrk⟩
  · rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd, List.map_append]
    exact List.mem_append_left _
      (mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep)
  · rw [detRelocPreSliceOfRule (heuristicFamily nba) nba s x i hdet, List.map_append]
    exact List.mem_append_left _
      (mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep)
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    unfold acceptingBreakpointRelocateStore
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [dite_eq_left hQt, toPreSlice_standardRelocate, List.map_append]
      exact List.mem_append_left _
        (mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep)
    · rw [dite_eq_right hQt, toPreSlice_removeWrong]
      exact mem_map_rank_removeWrong _ (s.WiFam (heuristicFamily nba) nba x i) hstep

/-- **Density below the pool size from a red-free zone (family).** If the
    current rank pool is dense (`poolSize = totalArity`), `k ≤ poolSize`,
    `k ≤ mKFam`, and no rank below `k` is an event, then every `v < k` occurs
    in the raw merged rank pool. -/
lemma heuristicAllRanksDenseBelowOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {k : ℕ}
    (hpool : s.poolSize = s.totalArity) (hk : k ≤ s.poolSize)
    (hK : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hnotEv : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec) :
    ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  intro v hv
  have hvcur := currentRanks_dense s hpool v (lt_of_lt_of_le hv hk)
  rw [currentRanks, List.mem_flatten] at hvcur
  obtain ⟨l, hl, hvl⟩ := hvcur
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨e, he, her⟩ := List.mem_map.mp hvl
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  let jf : Fin (s.comps i).arity := ⟨j, by rwa [MComponent.toPreSlice_length] at hj⟩
  have hvj : ((s.comps i).rank jf).val = v := by
    rw [← her]
    rw [show ((s.comps i).rank jf).val = ((s.comps i).toPreSlice[j]'hj).r from by
      rw [toPreSlice_getElem]]
    rw [hje]
  have hreloc : v ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    rw [← hvj]
    exact heuristicCompRankMemReloc nba s x i jf
  obtain ⟨e_reloc, he_reloc, her_reloc⟩ := List.mem_map.mp hreloc
  have hnotRed : v ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
    intro hred
    refine hnotEv v hv ?_
    rw [RawState.eventsFam_eq]
    exact Or.inr ((heuristicRedFam nba s x dec).mpr ⟨i, hred⟩)
  have hpr : v ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
    by_contra hnot
    have himg : v ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        none [] ⟨[], [], []⟩).imgAlphaHat := by
      rw [← her_reloc]
      exact imgAlphaHat_mem_of_mem _ e_reloc he_reloc
    exact hnotRed ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice v).mpr
      ⟨himg, hnot⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hpr
  obtain ⟨sl, hsl, hse⟩ := List.mem_iff_getElem.mp he
  have hslr : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl).r = v := by
    rw [hse]; exact her
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have hvK : v < s.mKFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hv hK
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨σg.grp ⟨sl, hsl⟩, Nat.lt_succ_of_le (σg.grp_le_grpMax ⟨sl, hsl⟩)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := ⟨sl, hsl⟩) σg hslr hvK
  have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i
      = mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg := by
    unfold RawState.mergedFam RawState.mergedOf
    rw [dite_eq_left hpos]
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq]
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
  rw [hms]
  refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
  rw [mergeSlice_eq]
  exact List.mem_ofFn.mpr ⟨⟨σg.grp ⟨sl, hsl⟩,
    Nat.lt_succ_of_le (σg.grp_le_grpMax ⟨sl, hsl⟩)⟩, rfl⟩

/-- **Family one-step profile monotonicity from the minimal-event bound.** The
    density input of the `rank ≥ k` seam is derived on demand: that seam is only
    entered when `k ≤ rank p < poolSize`, where old ranks are dense. -/
lemma heuristicStepProfileMonoOfMinEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ}
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  by_cases hp : ((s.comps i).rank p : ℕ) < k
  · exact heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
      hkmin kdom p hp hu
  · have hklt : k < s.poolSize :=
      lt_of_le_of_lt (Nat.le_of_not_lt hp) ((s.comps i).rank p).isLt
    have hpoolEq : s.poolSize = s.totalArity := by
      dsimp only [s]
      exact runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (N + m)
    have hnotEv : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
      intro v hv hmem
      have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem
      dsimp only [s, x] at hle hkmin
      omega
    have hdense : ∀ v : ℕ, v < k →
        v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs :=
      heuristicAllRanksDenseBelowOfPool nba s x dec σs hpoolEq (le_of_lt hklt) hkmin hnotEv
    exact heuristicStepProfileMonoSuccGe nba dec σs w i N m htrack hrun hprt hstd
      hkmin kdom hdense p (Nat.le_of_not_lt hp) hu

/-- **Family Step 2 from the minimal-event bound:** no raw-density hypothesis is
    needed; the per-step seam derives it on demand. -/
lemma heuristicProfileStabilizesOfMinEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k M : ℕ)
    (hk : ∀ m, M ≤ m → k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m, M ≤ m → k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  apply heuristicProfileStabilizes nba dec σs w i N htrack k M
  intro m hm
  have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
      nba dec σs w (N + m)
  exact heuristicHmonoStep nba dec σs w i N htrack hrun k m
    (fun p hp => heuristicStepProfileMonoOfMinEvent nba dec σs w i N m htrack hrun hprt
      hstd hsp (hk m hm) (kdom m hm) p hp)

/-- **Left-child rank floor from the pool bound (family).** -/
lemma heuristicMlpsiF_rank_ge_of_pool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hpool : k ≤ s.poolSize) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen2p)
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      have hkdom : k ≤ (prune ps).domRank := by
        simpa [hps, RawState.pruneCompFam] using kdom
      omega
  -- merge spec + get bridge
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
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
  have hget_me : ∀ (g : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i)).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hu_val : (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = σm.grp ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hne).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hne)
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (heuristicMlpsiF nba s x dec σs i hstd p hne).val →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.mKFam (heuristicFamily nba) nba x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
            haL_lt⟩ : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
        Fin.ext hsingle.symm
      rw [show ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
          = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val,
        hgtop (heuristicMlpsiF nba s x dec σs i hstd p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, hgtop _⟩ k hmem
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl,
    hget_me (heuristicMlpsiF nba s x dec σs i hstd p hne)]
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1



/-- **Normalized left-visit bound (family).** If `K ≤ mKFam`, `K` is below the
    tuple's dominating rank, `K ≤ poolSize`, and `allRanks` is dense below `K`,
    then a left (accepting) visit forces the `K`-cut's last rank to be `≥ K`. -/
lemma heuristicLeftVisitKcutLastGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {K : ℕ}
    (hkmin : K ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : K ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ v : ℕ, v < K →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hpool : K ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    {p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity}
    (hl : u (N + m + 1) ∈ MComponent.leftChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉ (heuristicRun nba dec σs w (N + m)).WiFam
      (heuristicFamily nba) nba (w (N + m)) i) :
    K ≤ kcutLast K (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨u (N + m + 1), hl, huW⟩
  obtain ⟨h, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hqset : u (N + m + 1) ∈
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
        (heuristicMlpsiF nba s x dec σs i hstd p hne)) :=
    heuristicMlpsiF_subset nba s x dec σs i hstd p hne ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (u (N + m + 1)) h
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hne) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
      (u (N + m + 1)) h (heuristicMlpsiF nba s x dec σs i hstd p hne) hqset
  have hge : K ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val := by
    exact heuristicMlpsiF_rank_ge_of_pool nba s x dec σs i hstd hkmin kdom hdense
      p hne hpool
  rw [heq, hprof]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hne)).val, ?_, hge⟩
  have hl2 := RankTuple.rankProfile_last
    ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
    (heuristicMlpsiF nba s x dec σs i hstd p hne)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Accepting visits are left-child visits (family).** -/
lemma heuristicRunVisitsLeftChildInf [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ n in Filter.atTop, N ≤ n ∧
      ∃ j : Fin ((heuristicRun nba dec σs w n).comps i).arity,
        u (n + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w n).comps i) j (w n) := by
  have hfreq : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept ∧ N ≤ n :=
    hinf.and_eventually (Filter.eventually_ge_atTop N)
  refine hfreq.mono ?_
  rintro n ⟨hnacc, hnN⟩
  have hq : u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt := htrack n hnN
  have himg : u (n + 1) ∈ nba.setImage
      (((heuristicRun nba dec σs w n).comps i).Qt) (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, hq, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((heuristicRun nba dec σs w n).comps i) (w n)] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨hnN, j, ⟨hj, hnacc⟩⟩

/-- **Relative accepting visits are left-child visits (family).** -/
lemma heuristicProfileVisitsLeftChildInf [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ m in Filter.atTop, M ≤ m ∧
      ∃ j : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
        u (N + m + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) j (w (N + m)) := by
  have hfreq : ∃ᶠ m in Filter.atTop, M ≤ m ∧ u (N + m + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro K
    obtain ⟨n, hnK, hacc⟩ := (Filter.frequently_atTop.mp hinf) (max K M + N)
    have hNn : N ≤ n := by omega
    refine ⟨n - N, by omega, by omega, ?_⟩
    have hNm : N + (n - N) = n := Nat.add_sub_cancel' hNn
    simpa [hNm] using hacc
  refine hfreq.mono ?_
  rintro m ⟨hmM, hmacc⟩
  have hq : u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).Qt :=
    htrack (N + m) (by omega)
  have himg : u (N + m + 1) ∈ nba.setImage
      (((heuristicRun nba dec σs w (N + m)).comps i).Qt) (w (N + m)) := by
    rw [LTS.mem_setImage]
    exact ⟨u (N + m), hq, hrun (N + m)⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((heuristicRun nba dec σs w (N + m)).comps i) (w (N + m))] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨hmM, j, ⟨hj, hmacc⟩⟩


end LeanNbadet.Determinize.GenericHeuristic
