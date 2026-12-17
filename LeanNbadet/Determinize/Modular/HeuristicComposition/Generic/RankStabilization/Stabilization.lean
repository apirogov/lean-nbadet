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
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  · exact heuristicMergedRightChildFinalCompSlot_profileLEk_ge_leftChild nba s x dec σs i hstd hk
      kdom hdense dlt
      p hrc hge q hqt hq hqW
  · have hqset : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) :=
      heuristicMergedLeftChildFinalCompSlot_subset nba s x dec σs i hstd p hne ⟨hq, hqW⟩
    have hprof : RankTuple.rankProfileOf
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt
        = RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) :=
      RankTuple.rankProfileOf_eq_of_mem
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        q hqt (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) hqset
    rw [hprof]
    exact heuristicMergedLeftChildFinalCompSlot_profileLEk_ge nba s x dec σs i hstd hk kdom hdense
        dlt p hne hrc hge

/-- **Family one-step successor profile monotonicity (`rank ≥ k`).** -/
lemma heuristicStepProfileMonoSuccGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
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
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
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
    obtain ⟨h, heq⟩ := heuristicProfileConstruction_succ_eq nba dec σs w i N htrack m
    rw [heq]
    exact heuristicLeftChildProfileLEkGe nba s x dec σs i hstd hk kdom hdense
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hge
      (u (N + m + 1)) hq_mem hleft huW
  · have hright : u (N + m + 1) ∈ MComponent.rightChild nba (s.comps i) p x := ⟨hu, hacc⟩
    have hne : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨_, hright, huW⟩
    have heq := heuristicProfileConstructionSuccEqRightChild nba dec σs w i N htrack m hstd
      p hne hright huW
    rw [heq]
    exact heuristicMergedRightChildFinalCompSlot_profileLEk_ge nba s x dec σs i hstd hk kdom hdense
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
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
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
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  by_cases hp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k
  · exact heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
      hk kdom p hp hu
  · exact heuristicStepProfileMonoSuccGe nba dec σs w i N m htrack hrun hprt hstd
      hk kdom hdense p (Nat.le_of_not_lt hp) hu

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
        (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
        (heuristicProfileConstruction nba dec σs w i N htrack m)) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileConstruction nba dec σs w i N htrack m)
        (heuristicProfileConstruction nba dec σs w i N htrack (m + 1)) := by
  obtain ⟨bound, hbounded⟩ :=
    heuristicProfileConstruction_hbounded nba dec σs w i N htrack k
  obtain ⟨i₀', hstab⟩ := profile_stabilizes
    (fun m => heuristicProfileConstruction nba dec σs w i N htrack (M + m)) k bound
    (fun m => hstep (M + m) (by omega)) (fun m => hbounded (M + m))
  refine ⟨M + i₀', fun m hm => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = M + t := ⟨m - M, by omega⟩
  exact hstab t (by omega)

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
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm) := by
    unfold RawState.mergedFam RawState.mergedOf
    rw [dite_eq_left hm]
  rw [hpos, mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨g, rfl⟩ := he
  obtain ⟨m, _, hmr⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) :=
  (hobl nba i).reloc_rank_mem s x j

/-- **Density below the pool size from a red-free zone (family).** If the
    current rank pool is dense (`poolSize = totalArity`), `k ≤ poolSize`,
    `k ≤ dominantRankFam`, and no rank below `k` is an event, then every `v < k` occurs
    in the raw merged rank pool. -/
lemma heuristicAllRanksDenseBelowOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {k : ℕ}
    (hpool : s.poolSize = s.totalArity) (hk : k ≤ s.poolSize)
    (hK : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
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
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have hvK : v < s.dominantRankFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hv hK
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
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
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
      have hle := RawState.dominantRankFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem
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
    (hk : ∀ m, M ≤ m → k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m, M ≤ m → k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileConstruction nba dec σs w i N htrack m)
        (heuristicProfileConstruction nba dec σs w i N htrack (m + 1)) := by
  apply heuristicProfileStabilizes nba dec σs w i N htrack k M
  intro m hm
  have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
    simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
      nba dec σs w (N + m)
  exact heuristicHmonoStep nba dec σs w i N htrack hrun k m
    (fun p hp => heuristicStepProfileMonoOfMinEvent nba dec σs w i N m htrack hrun hprt
      hstd hsp (hk m hm) (kdom m hm) p hp)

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
