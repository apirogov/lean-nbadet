/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RankStabilization

/-!
# Generic heuristic family: Engine

Setup-generic continuation of the per-SCC heuristic-family development,
parameterized by `HeuristicData` and importing the previous generic stage.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}



/-- **One-step profile monotonicity at a frozen cut `K ≤ k`.** The density
    input is derived from `K ≤ poolSize`, `K ≤ mKFam`, and no events below `K`. -/
lemma heuristicStepProfileMonoAtCut [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {K k : ℕ} (hKk : K ≤ k)
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hKdom : K ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hKpool : K ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hpoolEq : (heuristicRun nba dec σs w (N + m)).poolSize
      = (heuristicRun nba dec σs w (N + m)).totalArity)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk K
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p) := by
  have hKmin : K ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec := le_trans hKk hkmin
  have hnotEv : ∀ v : ℕ, v < K →
      v ∉ (heuristicRun nba dec σs w (N + m)).eventsFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
      (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec hmem
    omega
  have hdense : ∀ v : ℕ, v < K →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs :=
    heuristicAllRanksDenseBelowOfPool nba (heuristicRun nba dec σs w (N + m))
      (w (N + m)) dec σs hpoolEq hKpool hKmin hnotEv
  exact heuristicStepProfileMono nba dec σs w i N m htrack hrun hprt hstd hsp
    hKmin hKdom hdense p hu

/-- `rankShift` of a list is at most its length. -/
lemma rankShift_le_length (ranks : List ℕ) (r : ℕ) : rankShift ranks r ≤ ranks.length :=
  List.length_filter_le _ _

/-- **The frozen cut of a family state is bounded by the successor pool.** -/
lemma heuristicFrozenCutLeSuccPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n k : ℕ) :
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
      ≤ (heuristicRun nba dec σs w (n + 1)).poolSize := by
  rw [heuristicRun_succ]
  exact le_trans (rankShift_le_length _ _) (le_of_eq rfl)

set_option maxHeartbeats 4000000 in
-- The dependent profile terms are large; elaboration needs extra budget.
/-- **Profile stabilization at a frozen cut.** If the minimal event rank `k`
    is bounded below from `N₀`, the frozen cut `K_n = rankShift (allRanks at
    s_n) k` is eventually constant from `M`, then the tracked profile at base
    `M+1` has constant `K_M`-cut. -/
lemma heuristicProfileStabilizesAtFrozenCut [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N₀ M : ℕ)
    {k : ℕ}
    (htrack : ∀ n ≥ N₀, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N₀, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hkmin : ∀ n ≥ N₀, k ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec)
    (hKdom : ∀ n ≥ N₀,
      rankShift ((heuristicRun nba dec σs w M).allRanksFam
          (heuristicFamily nba) nba (w M) dec σs) k
        ≤ ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i).domRank)
    (hstabCut : ∀ n ≥ M,
      rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k
        = rankShift ((heuristicRun nba dec σs w (n + 1)).allRanksFam
            (heuristicFamily nba) nba (w (n + 1)) dec σs) k)
    (hMN : N₀ ≤ M + 1) :
    ∃ i₀, ∀ m ≥ i₀,
      Soundness.profileEqk
        (rankShift ((heuristicRun nba dec σs w M).allRanksFam
          (heuristicFamily nba) nba (w M) dec σs) k)
        (heuristicProfileFrom nba dec σs w i (M + 1)
          (fun n hn => htrack n (le_trans hMN hn)) m)
        (heuristicProfileFrom nba dec σs w i (M + 1)
          (fun n hn => htrack n (le_trans hMN hn)) (m + 1)) := by
  classical
  let K : ℕ → ℕ := fun n =>
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
  have hKconst : ∀ t, K (M + t) = K M := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : K (M + t + 1) = K (M + t) := (hstabCut (M + t) (by omega)).symm
      change K (M + t + 1) = K M
      rw [h2, ih]
  let htrack' : ∀ n ≥ M + 1, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt :=
    fun n hn => htrack n (le_trans hMN hn)
  have hKk : K M ≤ k :=
    rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba
        (heuristicRun nba dec σs w M) (w M) dec σs) k
  have hstep : ∀ m, Soundness.profileLEk (K M)
      (heuristicProfileFrom nba dec σs w i (M + 1) htrack' (m + 1))
      (heuristicProfileFrom nba dec σs w i (M + 1) htrack' m) := by
    intro m
    have hstep_mono : ∀ p : Fin ((heuristicRun nba dec σs w ((M + 1) + m)).comps i).arity,
        u ((M + 1) + m + 1) ∈ MComponent.reducedSucc nba
          ((heuristicRun nba dec σs w ((M + 1) + m)).comps i) p (w ((M + 1) + m)) →
        Soundness.profileLEk (K M)
          (heuristicProfileFrom nba dec σs w i (M + 1) htrack' (m + 1))
          (RankTuple.rankProfile
            ((heuristicRun nba dec σs w ((M + 1) + m)).comps i).toRankTuple p) := by
      intro p hp
      have hKpool : K M ≤ (heuristicRun nba dec σs w ((M + 1) + m)).poolSize := by
        have hcut := heuristicFrozenCutLeSuccPool nba dec σs w (M + m) k
        change K (M + m) ≤ (heuristicRun nba dec σs w (M + m + 1)).poolSize at hcut
        rw [hKconst m] at hcut
        simpa only [show (M + 1) + m = M + m + 1 from by omega] using hcut
      have hN₀ : N₀ ≤ (M + 1) + m := by omega
      exact heuristicStepProfileMonoAtCut nba dec σs w i (M + 1) m htrack' hrun
        (fun n hn => hprt n (le_trans hMN hn)) hstd
        (runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w ((M + 1) + m))
        hKk (hkmin ((M + 1) + m) hN₀) (hKdom ((M + 1) + m) hN₀) hKpool
        (runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w ((M + 1) + m))
        p hp
    exact heuristicHmonoStep nba dec σs w i (M + 1) htrack' hrun (K M) m hstep_mono
  exact heuristicProfileStabilizes nba dec σs w i (M + 1) htrack' (K M) 0
    (fun m _ => hstep m)

/-- **Death lemma (family):** if a pruned survivor has rank `< k` (with
    `k ≤ mKFam`) and ranks are dense below `k`, then the final-component
    profile at its merged group has `k`-cut last `< k`. -/
lemma heuristicDeathSurvivor [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n : ℕ) (hn : n < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hrk : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r < k) :
    kcutLast k (RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
      (⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩)) < k := by
  classical
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hmlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = σm.grpMax + 1 := by
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm, mergeSlice_length]
  set g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨σm.grp ⟨n, hn⟩, by
      rw [hmlen]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)⟩ with hg
  have hgtop : (g : ℕ) < σm.grpMax + 1 := by
    rw [hg]
    exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)
  have hmerged : (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨(g : ℕ), hgtop⟩).r
      = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r := by
    have h := mergedEntry_rank_of_lt_k σm (sl := ⟨n, hn⟩)
      (v := ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r)
      rfl (hrk.trans_le hk)
    simpa only [hg, Fin.val_mk] using h
  have hrankval : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
      = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r = _
    rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g hgtop,
      hmerged]
    exact rankShift_eq_of_dense
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
      (fun v hv => hdense v (lt_trans hv hrk))
  have hri :
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank g : ℕ) < k := by
    rw [hrankval]
    exact hrk
  exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
    (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) g hri

/-- **`k`-never-red survivor floor (family):** for a step entry `e_star` that
    contains the tracked successor, every pruned survivor of `e_star`'s set has
    rank `> k`, given Step 3/4 at `m+1`, `k ≤ mKFam`, density below `k`, and
    `k` absent from the tuple's pruned slice. -/
lemma heuristicKNeverRedSurvivorGt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    {k : ℕ}
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hnotMem : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r))
    (e_star : PreEntry Q) (hstar : u (N + m + 1) ∈ e_star.s) :
    ∀ e' ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice,
      e'.s = e_star.s → k < e'.r := by
  classical
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  intro e' he' hs'
  have hne : e'.r ≠ k := fun hr => hnotMem (List.mem_map.mpr ⟨e', he', hr⟩)
  rcases Nat.lt_or_ge e'.r k with hlt | hge
  · exfalso
    obtain ⟨n₀, hn₀, hn₀_eq⟩ := List.mem_iff_getElem.mp he'
    have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e', he'⟩
    have h_rho_n : u (N + m + 1)
        ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n₀]'hn₀).s := by
      rw [hn₀_eq, hs']; exact hstar
    have hrk : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n₀]'hn₀).r)
        < k := by rw [hn₀_eq]; exact hlt
    have hdeath := heuristicDeathSurvivor nba s x dec σs i hk hdense hm n₀ hn₀ hrk
    set gfin : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n₀, hn₀⟩,
        by
          have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n₀, hn₀⟩
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]; omega⟩ with hgfin
    have hdeath' : kcutLast k
        (RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          gfin) < k := hdeath
    set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec) :=
      σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
    have hgtop : (σm.grp ⟨n₀, hn₀⟩) < σm.grpMax + 1 :=
      Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n₀, hn₀⟩)
    have hq_me : u (N + m + 1) ∈ (mergedEntry
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩).s := by
      rw [mem_mergedEntry_s]; exact ⟨⟨n₀, hn₀⟩, rfl, h_rho_n⟩
    have hq_fin : u (N + m + 1) ∈
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
        ⟨σm.grp ⟨n₀, hn₀⟩, by
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]; exact hgtop⟩ :=
      heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩ hq_me
    obtain ⟨h', heq'⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
    have hprof : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          gfin := by
      rw [heq']
      exact RankTuple.rankProfileOf_eq_of_mem
        (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        (u (N + m + 1)) h' gfin (by rw [hgfin]; exact hq_fin)
    rw [hprof] at h34
    omega
  · omega

/-- **RC-case rank constraints (family):** if the tracked successor's entry is
    the weakened right child of `p`, then `k < rank p` (given the survivor floor
    and the empty rank-`k` entry at `j₀`). -/
lemma heuristicKNeverRedRcRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (e_k : PreEntry Q) (_h_empty : ¬ e_k.s.Nonempty)
    (j₀ : Fin (s.comps i).arity)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ s.WiFam (heuristicFamily nba) nba x i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (hr_k : e_k.r = k) (p : Fin (s.comps i).arity) :
    e_star.s = (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) → k < ((s.comps i).rank p : ℕ) := by
  intro hq
  have hne_RC : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := by rw [← hq]; exact hne_star
  by_contra hge
  rcases Nat.lt_or_ge ((s.comps i).rank p : ℕ) k with hlt | hge2
  · obtain ⟨e', he'mem, he's, he'r⟩ :=
      heuristicPruneOfRcSurvivorRank nba s x i dec hstd k kdom p hlt hne_RC
    have hgt := h_gt e' he'mem (he's.trans hq.symm)
    rw [he'r] at hgt
    omega
  · have hrp : ((s.comps i).rank p : ℕ) = k :=
      le_antisymm (Nat.le_of_not_lt hge) hge2
    have hp_j0 : p = j₀ := (s.comps i).rank_injective
      (Fin.ext (by rw [hrp]; exact (hj₀r.symm.trans hr_k).symm))
    rw [hp_j0] at hq
    rw [hq, ← hj₀s] at hne_star
    exact _h_empty hne_star

/-- **Absorber contradiction (family):** if `e_star` (slot `nE`, nonempty)
    precedes the empty entry `e_k` (slot `nK`, rank `k`) and all entries
    strictly between are empty, then a `prune` survivor of `e_star`'s set has
    rank `≤ k`, contradicting the floor `h_gt`. -/
lemma heuristicPruneAbsorbBetween [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (ps : PreSlice Q) (k : ℕ) (e_star e_k : PreEntry Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (h_gt : ∀ e' ∈ (prune ps).slice, e'.s = e_star.s → k < e'.r)
    (nE nK : ℕ) (hnE : nE < ps.length) (hnK : nK < ps.length) (hlt : nE < nK)
    (hgetE : ps[nE]'hnE = e_star) (hgetK : ps[nK]'hnK = e_k)
    (hbetween : ∀ m, nE < m → m < nK → ∀ hm : m < ps.length,
      ¬ (ps[m]'hm).s.Nonempty) :
    False := by
  obtain ⟨s', hs_mem, hs_set, hs_r⟩ :=
    prune_survivor_le_of_empty_between ps nE nK hnE hnK hlt
      (by rw [hgetE]; exact hne_star) (by rw [hgetK]; exact h_empty) hbetween
  have h_slice : (prune ps).slice
      = (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s' ∈ (prune ps).slice := by
    rw [h_slice]; exact List.mem_reverse.mpr hs_mem
  have hgt := h_gt s' hs_prune (by rw [hs_set, hgetE])
  have hrk : s'.r ≤ k := by rw [hgetK, hr_k] at hs_r; exact hs_r
  omega

/-- **Positional split (family):** either the rank-`k` position `j₀` is left of
    `p`, or a nonempty entry sits strictly between `p`'s RC slot and `e_k`'s
    slot (else the absorber contradicts the survivor floor). -/
lemma heuristicKNeverRedPosSplit [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (e_star e_k : PreEntry Q) (j₀ p : Fin (s.comps i).arity) (rho : Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ s.WiFam (heuristicFamily nba) nba x i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (h_rho_star : rho ∈ e_star.s)
    (h_or : rho ∈ (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i)
      ∨ rho ∈ (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i))
    (hp2 : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp21 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h_slot : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'hp2 = e_star
      ∨ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (p : ℕ)]'hp21 = e_star) :
    (j₀ : ℕ) < (p : ℕ) ∨ ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (j₀ : ℕ) ∧
      ∃ (hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty := by
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hlen : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length, harity]
  have hposj0 : 1 + 2 * (j₀ : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j₀.isLt; omega
  have hj0lt : 1 + 2 * (j₀ : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [hlen]; have := j₀.isLt; omega
  have hslotK : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j₀ : ℕ)]'hj0lt = e_k := by
    cases e_k with
    | mk sk rk =>
      rw [heuristicRelocEntryRight nba s x i hstd j₀ hposj0]
      rw [← hj₀s, ← hj₀r]
  have hlcrc : ∀ q ∈ (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i),
      q ∉ (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
    intro q hq hr
    simp only [MComponent.leftChild, MComponent.rightChild, Set.mem_sdiff,
      Set.mem_inter_iff] at hq hr
    exact hr.1.2 hq.1.2
  rcases h_or with hLc | hRc
  · have hslotE : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (p : ℕ)]'(by rw [hlen]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exact h
      · exfalso
        have hsetRC : (MComponent.rightChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) = e_star.s := by
          rw [← congrArg PreEntry.s h, heuristicRelocEntryRight nba s x i hstd p
            (by rw [harity]; have := p.isLt; omega)]
        exact hlcrc _ hLc (by rw [hsetRC]; exact h_rho_star)
    by_cases hj0p : (j₀ : ℕ) < (p : ℕ)
    · exact Or.inl hj0p
    · right
      by_contra hcon
      push Not at hcon
      exact (heuristicPruneAbsorbBetween (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k
        e_star e_k hne_star h_empty hr_k h_gt (2 * (p : ℕ)) (1 + 2 * (j₀ : ℕ))
        (by rw [hlen]; have := p.isLt; omega) hj0lt (by omega) hslotE hslotK
        (fun m h1 h2 hm => Set.not_nonempty_iff_eq_empty.mpr (hcon m h1 h2 hm))).elim
  · have hslotE : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'(by rw [hlen]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exfalso
        have hsetLC : (MComponent.leftChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) = e_star.s := by
          rw [← congrArg PreEntry.s h, heuristicRelocEntryLeft nba s x i hstd p
            (by rw [harity]; have := p.isLt; omega)]
        exact hlcrc _ (by rw [hsetLC]; exact h_rho_star) hRc
      · exact h
    rcases Nat.lt_trichotomy (j₀ : ℕ) (p : ℕ) with hj0p | hj0p | hj0p
    · exact Or.inl hj0p
    · exfalso
      have hfin : j₀ = p := Fin.ext hj0p
      subst hfin
      exact h_empty (by rw [hslotK.symm.trans hslotE]; exact hne_star)
    · right
      by_contra hcon
      push Not at hcon
      exact (heuristicPruneAbsorbBetween (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k
        e_star e_k hne_star h_empty hr_k h_gt (1 + 2 * (p : ℕ)) (1 + 2 * (j₀ : ℕ))
        (by rw [hlen]; have := p.isLt; omega) hj0lt (by omega) hslotE hslotK
        (fun m h1 h2 hm => Set.not_nonempty_iff_eq_empty.mpr (hcon m (by omega) h2 hm))).elim

/-- **Every member of `e_star`'s group has rank `> k` (family):** a `≤ k`
    member would be `= k` (contra `k ∉` slice) or `< k` (a `<k` singleton,
    hence `n_s`, whose rank is `> k`). -/
lemma heuristicKNeverRedGrpGt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (h_not_mem : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hs_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s
      = e_star.s) :
    ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp i'
        = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
  intro i' hig
  by_contra hle
  have hmem' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
      ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt),
      List.getElem_mem i'.isLt, rfl⟩
  have hne_k : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
      ≠ k := by
    intro h; rw [h] at hmem'; exact h_not_mem hmem'
  rcases Nat.lt_or_ge ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r k
    with hlt' | hge'
  · have hsingle :=
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single i'
        (Nat.lt_of_lt_of_le hlt' hk) ⟨n_s, hn_s⟩ hig.symm
    have hfin : (⟨n_s, hn_s⟩ : Fin
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) = i' := Fin.ext hsingle
    subst hfin
    exact hle (h_gt _ (List.getElem_mem hn_s) hs_set)
  · omega

/-- **The merged image misses `k` (family).** -/
lemma heuristicKNeverRedMergedMissing [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (h_not_mem : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)) :
    k ∉ (s.mergedFam (heuristicFamily nba) nba x dec σs i).map (·.r) := by
  intro hmem
  rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm] at hmem
  obtain ⟨idx, hidx, hidx_r⟩ := List.mem_iff_getElem.mp hmem
  have hidx_len : (idx : ℕ) <
      (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
    rw [List.length_map] at hidx; exact hidx
  have hidx_grp : (idx : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    rw [← mergeSlice_length]
    exact hidx_len
  have hMent := mergeSlice_getElem (σs.choose
    (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm)
    ⟨(idx : ℕ), hidx_grp⟩ hidx_len
  have hmap_idx :
      ((mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)).map (·.r))[idx]'hidx
      = ((mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm))[idx]'hidx_len).r := by
    simp only [List.getElem_map]
  obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    ⟨(idx : ℕ), hidx_grp⟩
  have hk_mem : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i'']'i''.isLt).r
      ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr
      ⟨((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i'']'i''.isLt),
        List.getElem_mem i''.isLt, rfl⟩
  have hkey : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i'']'i''.isLt).r = k := by
    rw [← hi''r, ← congrArg PreEntry.r hMent, ← hmap_idx]; exact hidx_r
  rw [hkey] at hk_mem
  exact h_not_mem hk_mem

/-- **Pruned-slot → final-component membership (family):** a state in pruned
    slot `n`'s set lies in the final component's set at the merged position of
    `n`. -/
lemma heuristicPrunedSlotMemFinalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n : ℕ) (hn : n < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (q : Q) (hq : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).s) :
    q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩ := by
  have hgtop : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 :=
    Nat.lt_succ_of_le ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n, hn⟩)
  have hq_me : q ∈ (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n, hn⟩, hgtop⟩).s := by
    rw [mem_mergedEntry_s]
    exact ⟨⟨n, hn⟩, rfl, hq⟩
  exact heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm _ hq_me

/-- **Dense-rerank drop (family):** the final-component rank at the merged
    position of `n_s` is `≤ pr[n_s].r - 1`. -/
lemma heuristicKNeverRedDropSigma [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk_all : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hk_lt_merged : k < (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩).r)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hpos_val : (pos_i1 : ℕ) = (mergeSlotOf (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ)) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  let g0 : Fin (σm.grpMax + 1) :=
    ⟨(mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ), mergeSlotOf_lt_grpMax σm ⟨n_s, hn_s⟩⟩
  have hg0v : (g0 : ℕ) = (mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ) := rfl
  let gj : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(g0 : ℕ), by
      have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
      rw [hms, mergeSlice_length]; exact g0.isLt⟩
  have hfin : (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) = gj := by
    apply Fin.ext
    change (pos_i1 : ℕ) = (g0 : ℕ)
    rw [hpos_val, hg0v]
  have hkey : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
      = (s.mergedFam (heuristicFamily nba) nba x dec σs i).get gj :=
    congrArg (fun f => (s.mergedFam (heuristicFamily nba) nba x dec σs i).get f) hfin
  have hrankval : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)).r = _
    rw [hkey, heuristicMergedFam_rank_eq_mergedEntry nba s x dec σs i hm g0]
  have hdrop : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r - 1 :=
    rankShift_le_pred_of_missing
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hk_lt_merged hk_all
  have hle : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g0).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r :=
    mergedEntry_rank_le_of_grp' σm ⟨n_s, hn_s⟩ g0
      (by rw [hg0v]; exact (mergeSlotOf_val σm ⟨n_s, hn_s⟩).symm)
  rw [hrankval]
  exact hdrop.trans (Nat.pred_le_pred hle)

/-- **Landing engine (family):** any node `v'` strictly right of `pos_i1` with
    rank below the old boundary forces a chain node `z` on the new σ-path (rank
    `< k`), using `walkUp_landing` + the boundary engine. -/
lemma heuristicKNeverRedLanding [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p0 p1 : List ℕ)
    (h_at_i1 : p1 = RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
    (h_fact3 : kcutLast k p1
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k p0 = kcutLast k p1) :
    ∀ v' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      (pos_i1 : ℕ) < (v' : ℕ) →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank v').val
        < kcutLast k p0 →
      ∃ z : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val
          ∈ RankTuple.rankProfile
            (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 ∧
        ((z : ℕ) ≤ (v' : ℕ)) ∧
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val < k := by
  intro v' hv'_lt hv'_le
  have harity_pos :
      1 ≤ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity := by
    have := pos_i1.isLt; omega
  have hfuel : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity
    - 1 + 1 = (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity
    := by omega
  obtain ⟨z, hz_mem, hz_le, hz_rank⟩ :=
    RankTuple.walkUp_landing
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple v'
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.arity - 1) pos_i1
      hv'_lt (by have h3 := h_fact3; have hme := h_meq; omega)
      (by have := v'.isLt; omega)
  rw [hfuel] at hz_mem
  have hmem_prof : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank z).val
      ∈ RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 := by
    rw [RankTuple.rankProfile, List.mem_reverse]; exact hz_mem
  have hlt_cut : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank z).val
      < kcutLast k p1 := by
    rw [← h_meq]; omega
  refine ⟨z, hmem_prof, hz_le, ?_⟩
  by_contra hge
  push Not at hge
  have hlt_k := RankTuple.rankProfile_lt_kcutLast_lt_k
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    pos_i1 k ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.rank z).val
    hmem_prof (by rw [← h_at_i1]; exact hlt_cut)
  omega

/-- **The maximal nonempty slot below a bound** (generic slice fact): if some
    nonempty position lies in `(lo, k₀]` of `L`, there is a MAXIMAL such position.
    Descending induction on `k₀`. -/
lemma heuristicExistsMaxNonemptyLe (L : PreSlice Q) (lo k₀ : ℕ)
    (h : ∃ m, lo < m ∧ m ≤ k₀ ∧
      ∃ hm : m < L.length, (L[m]'hm).s.Nonempty) :
    ∃ m, lo < m ∧ m ≤ k₀ ∧
      (∃ hm : m < L.length, (L[m]'hm).s.Nonempty) ∧
      (∀ m', m < m' → m' ≤ k₀ →
        ∀ hm' : m' < L.length, ¬((L[m']'hm').s.Nonempty)) := by
  classical
  revert h
  induction k₀ with
  | zero =>
    intro hex
    obtain ⟨m, hm1, hm2, _, _⟩ := hex
    omega
  | succ k₁ ih =>
    intro hex
    by_cases htop : ∃ hm : k₁ + 1 < L.length, (L[k₁+1]'hm).s.Nonempty
    · refine ⟨k₁+1, ?_, by omega, htop, ?_⟩
      · obtain ⟨mm, hmm1, hmm2, _, _⟩ := hex; omega
      · intro m' hm'1 hm'2 hm'len hcon
        omega
    · obtain ⟨mm, hmm1, hmm2, hmm3⟩ := hex
      have hmm2' : mm ≤ k₁ := by
        rcases Nat.lt_or_ge mm (k₁ + 1) with hlt' | hge'
        · omega
        · have heq'' : mm = k₁ + 1 := by omega
          subst heq''
          exact absurd hmm3 htop
      obtain ⟨m'', hm1'', hm2'', hm3'', hm4''⟩ := ih ⟨mm, hmm1, hmm2', hmm3⟩
      refine ⟨m'', hm1'', by omega, hm3'', ?_⟩
      intro m' hm'1 hm'2 hm'len hcon
      rcases Nat.lt_or_ge m' (k₁ + 1) with hlt' | hge'
      · exact hm4'' m' hm'1 (by omega) hm'len hcon
      · have heq' : m' = k₁ + 1 := by omega
        subst heq'
        exact htop ⟨hm'len, hcon⟩

/-- **Case-3 residual (family):** if the rank-`b` entry at slot `1+2B` is empty
    and every entry strictly between an `e_star`-slot `lo < 1+2B` and `1+2B`
    includes a nonempty one, the maximal such nonempty entry's survivor is a
    witness for the recursive residual `h_res`. -/
lemma heuristicKNeverRedRes3 [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (b : ℕ) (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (n_s : ℕ)
    (h_res : ∀ (t : ℕ)
      (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s),
      False)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b) :
    ∀ lo : ℕ, lo < 1 + 2 * (B : ℕ) →
      (∃ hlo' : lo < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[lo]'hlo') = e_star) →
      ¬((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty →
      (∃ m, lo < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty) → False
    := by
  intro lo hlo hlo_star hj_empty hbet
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hprune : s.pruneCompFam (heuristicFamily nba) nba x dec i = prune ps (dec := dec) := by
    rw [RawState.pruneCompFam, hps]
  have hdesc : ∀ k₀ : ℕ, k₀ ≤ 1 + 2 * (B : ℕ) →
      (∃ m, lo < m ∧ m ≤ k₀ ∧
        ∃ hm : m < ps.length, (ps[m]'hm).s.Nonempty) →
      ∃ m, lo < m ∧ m ≤ k₀ ∧ (∃ hm : m < ps.length, (ps[m]'hm).s.Nonempty) ∧
        (∀ m', m < m' → m' ≤ k₀ → ∀ hm' : m' < ps.length, ¬((ps[m']'hm').s.Nonempty)) :=
    fun k₀ _ hk => heuristicExistsMaxNonemptyLe ps lo k₀ hk
  obtain ⟨m, hm1, hm2, ⟨hm, hmne⟩, hmaxi⟩ := hdesc (2 * (B : ℕ))
    (by have h := hB_slot_lt; omega)
    (by obtain ⟨m₀, hm01, hm02, hm03⟩ := hbet
        exact ⟨m₀, hm01, by omega, by simpa [hps] using hm03⟩)
  obtain ⟨s', hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between ps m (1 + 2 * (B : ℕ)) (by simpa [hps] using hm)
      (by simpa [hps] using hB_slot_lt)
      (by omega) (by simpa [hps] using hmne)
      (by simpa [hps] using hj_empty)
      (by intro m'' hm''1 hm''2 hm''len hcon
          exact hmaxi m'' hm''1 (by omega) (by simpa [hps] using hm''len) hcon)
  have hs_prune : s' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := by
    change s' ∈ (prune ps (dec := dec)).slice
    rw [prune_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hv''_ord : n_s < v'' := by
    have hstep_disj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
    have hn_s' : n_s < (prune ps (dec := dec)).slice.length := by
      simpa only [RawState.pruneCompFam, hps] using hn_s
    have hn_s_eq' : (prune ps (dec := dec)).slice[n_s]'hn_s' = e_s := by
      simpa only [RawState.pruneCompFam, hps] using hn_s_eq
    have hps_star : ((prune ps (dec := dec)).slice[n_s]'hn_s').s = e_star.s :=
      (congrArg PreEntry.s hn_s_eq').trans he_s_s
    obtain ⟨hlo'', hlo_get⟩ := hlo_star
    have hv''_lt' : v'' < (prune ps (dec := dec)).slice.length := by
      simpa only [RawState.pruneCompFam, hps] using hv''_lt
    have hv''_eq' : (prune ps (dec := dec)).slice[v'']'hv''_lt' = s' := by
      simpa only [RawState.pruneCompFam, hps] using hv''_eq
    have hv''_set : ((prune ps (dec := dec)).slice[v'']'hv''_lt').s = (ps[m]'hm).s := by
      rw [hv''_eq']; exact hs_set
    exact prune_survivor_index_lt ps hstep_disj (by simpa [hps] using hlo'')
      (by simpa [hps] using hm) (by omega) (by rw [hlo_get]; exact hne_star) hmne
      hn_s' hv''_lt' (by rw [hps_star, hlo_get]) hv''_set
  have hrle'' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r ≤ b := by
    have h1 : s'.r ≤ (ps[1 + 2 * (B : ℕ)]'hB_slot_lt).r := hs_rle
    have h2 : (ps[1 + 2 * (B : ℕ)]'hB_slot_lt).r = b := by
      simpa only [hps] using hB_r
    have h3 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r = s'.r := by
      rw [hv''_eq]
    omega
  exact (h_res m (by simpa [hps] using hm) (by omega) (by simpa [hps] using hmne)
    v'' hv''_lt hv''_ord hrle'' (by rw [hv''_eq]; exact hs_set)).elim

/-- **Case 2 of the k-never-red endgame (family):** if the `e_star` slot
    `nE < 2B+1`, all entries strictly between `nE` and `2B+1` are empty, and the
    rank-`b` entry `2B+1` is empty, then False (the `α` chain
    `slice[n_s].r ≤ b ≤ rho1 ≤ slice[n_s].r - 1` contradicts itself). -/
lemma heuristicKNeverRedCase2 [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b bnew rho1 : ℕ)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hgrp_gt : ∀ (i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp i' =
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1) :
    ∀ (nE : ℕ)
      (hnE : nE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_hnEj : nE < 1 + 2 * (B : ℕ))
      (_hgetE : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[nE]'hnE) = e_star)
      (_hbetween : ∀ m, nE < m → m < 1 + 2 * (B : ℕ) →
        ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty)
      (_hemptyB : ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty), False := by
  intro nE hnE hnEj hgetE hbetween hemptyB
  obtain ⟨s', hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice nE
      (1 + 2 * (B : ℕ)) hnE hB_slot_lt hnEj
      (by rw [hgetE]; exact hne_star) hemptyB hbetween
  rw [hgetE] at hs_set
  have hs_prune : s' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := by
    change s' ∈ (prune ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)).slice
    rw [prune_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hsame2 : nE2 = n_s := by
    by_contra hne
    have hdisj := prune_slice_pairwise_disjoint
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
      (toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i))
    have hm1 : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
      rw [hnE2_eq, hs_set]; exact h_rho_star
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hd : Disjoint ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s :=
        List.pairwise_iff_get.mp hdisj _ _ hlt
      exact Set.disjoint_left.mp hd hm1 h_rho_pruned_ns
    · have hd : Disjoint ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s :=
        List.pairwise_iff_get.mp hdisj _ _ hgt
      exact Set.disjoint_left.mp hd h_rho_pruned_ns hm1
  have halpha_le : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r ≤ b := by
    have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r
        = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).r := by
      subst hsame2; rfl
    rw [h1, hnE2_eq]
    exact hs_rle.trans hB_r.le
  have h_alpha_gt : k < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r :=
    hgrp_gt ⟨n_s, hn_s⟩ rfl
  omega

/-- **The `n_s < v''` order fact of the residual kill (family):** the
    run-successor slot `n_s` lies strictly left of the RC(`B`)-survivor slot
    `v''` (the `p = B` case is excluded by the skeleton-chain contradiction). -/
lemma heuristicKNeverRedTailOrd [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b bnew rho1 : ℕ)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (_hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (e_v : PreEntry Q)
    (he_v_set : e_v.s = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s)
    (v'' : ℕ) (hv''_lt : v'' < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hv''_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt) = e_v)
    (hRCB : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty) :
    n_s < v'' := by
  have hstep_disj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hps_star : ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice[n_s]'hn_s).s = e_star.s := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s
    exact (congrArg PreEntry.s hn_s_eq).trans he_s_s
  have hv''_set : ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice[v'']'hv''_lt).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).s = _
    rw [hv''_eq]; exact he_v_set
  rcases h_slot with hE | hE
  · exact prune_survivor_index_lt (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      hstep_disj h2p hB_slot_lt (by have h1 := hp_le; have h2 := hB_ge; omega)
      (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt (by rw [hps_star, hE]) hv''_set
  · rcases Nat.lt_or_ge (p : ℕ) (B : ℕ) with hpb | hpB
    · exact prune_survivor_index_lt (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        hstep_disj h2p1 hB_slot_lt (by omega)
        (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt (by rw [hps_star, hE]) hv''_set
    · have hpB_eq : (B : ℕ) = (p : ℕ) := by omega
      have hBp : B = p := Fin.ext hpB_eq
      subst hBp
      have he_r : e_star.r = b := by rw [← hE]; exact hB_r
      obtain ⟨e_s2, he_s2_mem, he_s2_set, he_s2_rle⟩ :=
        nonempty_entry_survives_prune_rank_le
          (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e_star he_star hne_star
      have hps2 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r
        = e_s2.r := by
        have hstep_pair := prune_slice_pairwise_disjoint
          (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice hstep_disj
        obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp he_s2_mem
        have hsame2 : nE2 = n_s := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hd : Disjoint
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s := by
              change Disjoint ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[nE2]'hnE2).s
                ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                  (dec := dec)).slice[n_s]'hn_s).s
              exact List.pairwise_iff_get.mp hstep_pair _ _ hlt
            have hm1 : rho
                ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
              change rho ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[nE2].s
              rw [hnE2_eq, he_s2_set]; exact h_rho_star
            exact Set.disjoint_left.mp hd hm1 h_rho_pruned_ns
          · have hd : Disjoint
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s
                ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
              change Disjoint ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[n_s]'hn_s).s
                ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                  (dec := dec)).slice[nE2]'hnE2).s
              exact List.pairwise_iff_get.mp hstep_pair _ _ hgt
            have hm1 : rho
                ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[nE2]'hnE2).s := by
              change rho ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
                (dec := dec)).slice[nE2].s
              rw [hnE2_eq, he_s2_set]; exact h_rho_star
            exact Set.disjoint_left.mp hd h_rho_pruned_ns hm1
        obtain rfl : nE2 = n_s := hsame2
        exact congrArg PreEntry.r hnE2_eq
      have hchain1 : b ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i)[(pos_i1 : ℕ)]'hn_n).r := by
        rw [← hrank_c, h_meq]
        exact h_fact3
      have h_dropσ' : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i)[(pos_i1 : ℕ)]'hn_n).r
          ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 := by
        rw [← hrank_c]; exact h_dropσ
      have hchain2 :
          b ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 :=
        hchain1.trans h_dropσ'
      have hRpos : 0 < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (h_gt _ (List.getElem_mem hn_s)
          ((congrArg PreEntry.s hn_s_eq).trans he_s_s))
      have h8 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r ≤ b := by
        rw [hps2]
        exact le_trans he_s2_rle he_r.le
      have hcon : b < b :=
        lt_of_le_of_lt hchain2 (lt_of_lt_of_le (Nat.sub_lt hRpos (by omega)) h8)
      exact absurd hcon (Nat.lt_irrefl _)

/-- **The `< k` landing index `j_z` lies strictly right of the cut witness `B`**
    (family): a pure rank-profile argument. -/
lemma heuristicKNeverRedResJzGtB {poolSize : ℕ} (c : RankTuple Q poolSize)
    (k b : ℕ) (h_step3_4 : k ≤ b) (pos_i B j_z : Fin c.arity)
    (hB_rank : (c.rank B : ℕ) = b)
    (h_mi_prof : b ∈ RankTuple.rankProfile c pos_i)
    (hjz_prof : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c pos_i)
    (hjz_lt_k : (c.rank j_z : ℕ) < k) :
    (B : ℕ) < (j_z : ℕ) := by
  obtain ⟨restB, hrestB⟩ := RankTuple.rankProfile_prefix_of_mem c (i := pos_i) (u := B)
    (by rw [hB_rank]; exact h_mi_prof)
  obtain ⟨restz, hrestz⟩ := RankTuple.rankProfile_prefix_of_mem c (i := pos_i) (u := j_z)
    hjz_prof
  have hlastB := RankTuple.rankProfile_last c B
  have hlastz := RankTuple.rankProfile_last c j_z
  rcases Nat.le_total (RankTuple.rankProfile c B).length
    (RankTuple.rankProfile c j_z).length with hlen | hlen
  · exfalso
    have h1 : (RankTuple.rankProfile c j_z ++ restz).take (RankTuple.rankProfile c B).length
        = RankTuple.rankProfile c B := by
      rw [← hrestz, hrestB, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hpfx : RankTuple.rankProfile c B <+: RankTuple.rankProfile c j_z := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemB : (c.rank B : ℕ) ∈ RankTuple.rankProfile c B :=
      List.mem_of_getLast? hlastB
    have hmemB' : (c.rank B : ℕ) ∈ RankTuple.rankProfile c j_z := by
      rw [← ht']; exact List.mem_append_left _ hmemB
    have hmemB'' : (c.rank B : ℕ) ∈ RankTuple.walkUp c c.arity j_z := by
      simp only [RankTuple.rankProfile, List.mem_reverse] at hmemB'
      exact hmemB'
    have hle := RankTuple.walkUp_rank_le_head c c.arity j_z _ hmemB''
    omega
  · have h1 : (RankTuple.rankProfile c B ++ restB).take (RankTuple.rankProfile c j_z).length
        = RankTuple.rankProfile c j_z := by
      rw [← hrestB, hrestz, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hpfx : RankTuple.rankProfile c j_z <+: RankTuple.rankProfile c B := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemz : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c j_z :=
      List.mem_of_getLast? hlastz
    have hmemz' : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c B := by
      rw [← ht']; exact List.mem_append_left _ hmemz
    have hmemz'' : (c.rank j_z : ℕ) ∈ RankTuple.walkUp c c.arity B := by
      simp only [RankTuple.rankProfile, List.mem_reverse] at hmemz'
      exact hmemz'
    obtain ⟨u', hu_rk, _hu_ge⟩ := RankTuple.walkUp_mem_rank_pos c c.arity B _ hmemz''
    have hueq : u' = j_z := c.rank_injective (Fin.ext (by rw [hu_rk]))
    have hne : (j_z : ℕ) ≠ (B : ℕ) := by
      intro hcon
      have hcon' : j_z = B := Fin.ext hcon
      subst hcon'
      omega
    omega

/-- **Final rank floor from a merged-rank floor (family):** with density below
    `k`, a merged group rank `≥ k` normalizes to a final rank `≥ k`. -/
lemma heuristicFinalCompRankGeOfMergedGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : k ≤ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val := by
  change k ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hg

/-- **A `< k` final rank has a `< k` merged raw rank (family)** (contrapositive
    of `heuristicFinalCompRankGeOfMergedGe`). -/
lemma heuristicMergedRankLtOfFinalRankLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val < k) :
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r < k := by
  by_contra hcon
  push Not at hcon
  have := heuristicFinalCompRankGeOfMergedGe nba s x dec σs i hdense g hcon
  omega

/-- **The `hrle'` rank bound of the family k-never-red residual:** the merged
    group of the residual slot `n_v` lands at a final rank `< b`.  Strictness
    comes from the missing-`k` drop (`k ∉ allRanks`) or, when `b = k`, from
    `h_hat_not`. -/
lemma heuristicKNeverRedResGrpRankLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_step3_4 : k ≤ b)
    (hbnd : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val < b := by
  have hpos_bnd' : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    have h1 : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
        < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
      rw [← RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm]; exact hbnd
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    omega
  have hbndM : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
    rw [← RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm]; exact hbnd
  have hkey : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩
        : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)).r =
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r := by
    have h1 : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        (⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩
          : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity) =
        (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm))[
              (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩]'hbndM :=
      List.getElem_of_eq (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm) _
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩ hbndM)
  have hMv : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r :=
    mergedEntry_rank_le_of_grp'
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_v, hnv⟩
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩ rfl
  have hrank : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val =
      rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).r = _
    exact congrArg (rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)) hkey
  have hE1 := rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
  rcases Nat.lt_or_ge (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r)
    b with hlt | hge
  · omega
  · rcases Nat.lt_or_ge k b with hmik | hmike
    · by_cases hklt : k < (mergedEntry
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
      · have hdrop : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm)
              ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩,
                  hpos_bnd'⟩).r ≤
            (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm)
              ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
                (s.mKFam (heuristicFamily nba) nba x dec)
                (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩,
                  hpos_bnd'⟩).r - 1 := by
          apply rankShift_le_pred_of_missing
            (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _ hk_not_allRanks
          omega
        omega
      · omega
    · have hb_eq : b = k := by omega
      have hslice_eq :
          ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r = k := by
        omega
      have hmemk : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
        List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
      exact absurd hmemk h_hat_not

/-- **The `huv_gt` drop-chain of the family k-never-red residual:** the
    residual slot `n_v > n_s` merges strictly right of `pos_i1`. -/
lemma heuristicKNeverRedResGrpGtPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (n_s n_v : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hnslt : n_s < n_v)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_fact3 : bnew ≤ rho1)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_meq : b = bnew) (h_step3_4 : k ≤ b) :
    (pos_i1 : ℕ) < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ := by
  by_contra hle
  push Not at hle
  have hmono := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).mono ⟨n_s, hn_s⟩ ⟨n_v, hnv⟩
    (Nat.le_of_lt hnslt)
  have heq : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ = (pos_i1 : ℕ) := by
    omega
  have hbndM : (pos_i1 : ℕ) < (mergeSlice
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)).length := by
    have h1 : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      pos_i1.isLt
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm] at h1
    exact h1
  have hpos_bnd : (pos_i1 : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    omega
  have hinf : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r :=
    mergedEntry_rank_le_of_grp'
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_v, hnv⟩
      ⟨(pos_i1 : ℕ), hpos_bnd⟩ heq
  have hkey : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r =
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    have h1 : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1 =
        (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm))[(pos_i1 : ℕ)]'hbndM :=
      List.getElem_of_eq (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
        pos_i1.isLt
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(pos_i1 : ℕ), hpos_bnd⟩ hbndM)
  have hE1 := rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
  have hrankE : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    rw [hrank_c, hkey]
  have hfactb : b ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    rw [h_meq, ← hrankE]
    exact h_fact3
  rcases Nat.lt_or_ge k b with hmik | hmike
  · have hdrop : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
        ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          ⟨(pos_i1 : ℕ), hpos_bnd⟩).r - 1 := by
      apply rankShift_le_pred_of_missing
        (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _ hk_not_allRanks
      have : k < rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.mKFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hm)
            ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
        omega
      exact lt_of_lt_of_le this hE1
    omega
  · have hb_eq : b = k := by omega
    have hslice_eq :
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r = k := by
      omega
    have hmemk : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
      List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
    exact h_hat_not hmemk
/-- **The group member of `z` (family):** the merged group of `z` contains a
    slice slot `n'` whose pruned rank is `z`'s raw rank. -/
lemma heuristicKNeverRedResGroupMem [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_raw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r < k) :
    ∃ n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r =
        ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) := by
  have hmlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm, mergeSlice_length]
  have hbndz : (z : ℕ) < (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1 := by
    rw [← hmlen]; exact z.isLt
  have hkey : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r =
      (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm)
        ⟨(z : ℕ), hbndz⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm z hbndz
  obtain ⟨n', hn'grp, hn'r⟩ := mergedEntry_rank_mem
    (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨(z : ℕ), hbndz⟩
  exact ⟨n', hn'grp, by rw [← hn'r, ← hkey], by rw [← hn'r, ← hkey]; exact hz_raw⟩

/-- **Pruned-slice rank injectivity (family):** distinct slots of the pruned
    family slice carry distinct ranks. -/
lemma heuristicPrunedSliceRankInj [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    {n m : ℕ}
    (hn : n < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hm : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (h : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n]'hn).r
      = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm).r) :
    n = m := by
  by_contra hne
  have hnod : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)).Nodup := by
    change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).slice.map (·.r)).Nodup
    exact prune_ranks_nodup _ (toPreSlice_ranks_nodup _) (dec := dec)
  exact ranks_injective_of_map_nodup hnod n m hn hm hne h

/-- **Provenance to a non-empty pre-slice entry (family):** a pruned rank `< k`
    comes from a non-empty relocated-pre-slice entry (not from an emptied rank,
    which would be green `< k`, contradicting `k ≤ domRank`). -/
lemma heuristicKNeverRedResProvenanceEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) (k : ℕ)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) :
    ∃ e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice, e.s.Nonempty ∧
      e.r = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r := by
  have hz_r_mem : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r ∈
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have htrack := consolidated_rank_tracking
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice _ hz_r_mem
  rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
  · exfalso
    have h_green : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r ∈
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice _).mpr ⟨hz_r_mem, h_rae⟩
    have hmemEv : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r
        ∈ s.eventsFam (heuristicFamily nba) nba x dec := by
      rw [RawState.eventsFam_eq, RawState.greenFam_eq]
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      rw [hstd]
      exact h_green
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmemEv
    omega
  · exact ⟨e, he_mem, he_ne, he_r⟩

/-- **Relocated-pre-slice entries with the same set have the same rank
    (family).** -/
lemma heuristicRelocRankEqOfSetEq (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (e₀ e' : PreEntry Q)
    (he₀ : e₀ ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (he' : e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')

/-- **The survivor's set (family residual):** the group member `n'` of `z` is
    the survivor of the provenance entry `e`, so its set is `e.s`. -/
lemma heuristicKNeverRedResSurvivorSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) (k : ℕ)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k)
    (e : PreEntry Q) (he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (he_ne : e.s.Nonempty)
    (he_r : e.r = ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s = e.s := by
  have hunique : ∀ e' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e'.s = e.s → e'.r = e.r :=
    fun e' he' hs' => heuristicRelocRankEqOfSetEq nba s x i e e' he_mem he' hs' he_ne
  obtain ⟨ez, hez_mem, hez_s, hez_rle⟩ :=
    nonempty_entry_survives_prune_rank_le
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he_mem he_ne
  have hez_r : ez.r = e.r := by
    by_contra hne
    have hlt : ez.r < e.r := lt_of_le_of_ne hez_rle hne
    have h_rae : ez.r
        ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
            none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he_mem he_ne hunique ez.r
        ⟨ez, hez_mem, hez_s, rfl⟩ hne
    have hz_slice : ez.r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
      List.mem_map.mpr ⟨ez, by simpa [RawState.pruneCompFam] using hez_mem, rfl⟩
    have h_green : ez.r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice ez.r).mpr ⟨hz_slice, h_rae⟩
    have hmemEv : ez.r ∈ s.eventsFam (heuristicFamily nba) nba x dec := by
      rw [RawState.eventsFam_eq, RawState.greenFam_eq]
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      rw [hstd]
      exact h_green
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmemEv
    have : ez.r < k := by rw [he_r] at hlt; exact lt_trans hlt hn'lt
    omega
  obtain ⟨n_z, hn_z, hn_z_eq⟩ := List.mem_iff_getElem.mp
    (show ez ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from hez_mem)
  have hnz_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_z]'hn_z).r = e.r := by
    rw [hn_z_eq]; exact hez_r
  have hsame : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r =
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_z]'hn_z).r :=
    (hnz_r.trans he_r).symm
  have hn_eq : n' = ⟨n_z, hn_z⟩ :=
    Fin.ext (heuristicPrunedSliceRankInj nba s x dec i n'.isLt hn_z hsame)
  have hz_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt) = ez := by
    rw [hn_eq]; exact hn_z_eq
  exact (congrArg PreEntry.s hz_eq).trans hez_s

/-- **Step pre-slice entry shape (family):** every entry is a left child with a
    fresh rank or a right child with its inherited rank. -/
lemma heuristicStepEntryShape (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice) :
    (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.leftChild nba (s.comps i) p x,
          s.poolSize + s.offset i + (p : ℕ)⟩)
    ∨ (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.rightChild nba (s.comps i) p x, ((s.comps i).rank p : ℕ)⟩) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have hpf : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
      = List.ofFn (fun (j : Fin ((s.comps i).arity * 2)) =>
          (⟨(s.comps i).stepSet nba x j,
            ((s.comps i).stepRank (s.offset i) s.stepPool hstepb j).val⟩ : PreEntry Q)) := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    rfl
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj]
  by_cases hb : ((s.comps i).stepSplit j).2.val = 0
  · left
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_left nba (s.comps i) x hb,
      MComponent.stepRank_left (s.comps i) (s.offset i) s.stepPool hstepb hb]
  · right
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_right nba (s.comps i) x hb,
      MComponent.stepRank_right (s.comps i) (s.offset i) s.stepPool hstepb hb]

/-- **A rank-`< poolSize` step pre-slice entry is a right child (family).** -/
lemma heuristicStepEntryRightOfLt (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = MComponent.rightChild nba (s.comps i) p x ∧
      e.r = ((s.comps i).rank p : ℕ) := by
  rcases heuristicStepEntryShape nba s x i hstd e he with ⟨p, hpe⟩ | ⟨p, hpe⟩
  · exfalso
    rw [hpe] at hr
    change s.poolSize + s.offset i + (p : ℕ) < s.poolSize at hr
    omega
  · refine ⟨p, ?_, ?_⟩
    · rw [hpe]
    · rw [hpe]

/-- **Relocated-pre-slice rank `< poolSize` entries are right-child entries
    (family).** -/
lemma heuristicRelocRankLtPoolIsRightChild (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) ∧
      e.r = ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he
  rcases List.mem_append.mp he with he' | he'
  · obtain ⟨e0, he0, heeq⟩ := List.mem_map.mp he'
    rw [← heeq] at hr ⊢
    have hr0 : e0.r < s.poolSize := hr
    obtain ⟨p, hsp, hrp⟩ :=
      heuristicStepEntryRightOfLt nba s x i hstd e0 he0 hr0
    refine ⟨p, ?_, ?_⟩
    · simpa only [PreEntry.s] using
        congrArg (fun st => st \ s.WiFam (heuristicFamily nba) nba x i) hsp
    · simpa only [PreEntry.r] using hrp
  · rw [List.mem_singleton] at he'
    subst he'
    exfalso
    change s.stepPool + (i : ℕ) < s.poolSize at hr
    omega

/-- **Provenance assembly (family residual):** from the landing `z` with `< k`
    merged raw rank, produce the group member `n'` and the right-child index
    `j_z` — the ψ-image of a `< k` old-chain member. -/
lemma heuristicKNeverRedResProvenanceJz [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hpool : k ≤ s.poolSize)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_raw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r < k) :
    ∃ (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (j_z : Fin (s.comps i).arity),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ) ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s =
        (MComponent.rightChild nba (s.comps i) j_z x
          \ s.WiFam (heuristicFamily nba) nba x i) ∧
      (((s.comps i).rank j_z : ℕ)
        = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) := by
  obtain ⟨n', hn'grp, hn'r, hn'lt⟩ :=
    heuristicKNeverRedResGroupMem nba s x dec σs i k hm z hz_raw
  obtain ⟨e, he_mem, he_ne, he_r⟩ :=
    heuristicKNeverRedResProvenanceEntry nba s x dec i hstd k hkmin n' hn'lt
  have he_pool : e.r < s.poolSize := by
    rw [he_r]; exact lt_of_lt_of_le hn'lt hpool
  obtain ⟨j_z, he_s, hjz_r⟩ :=
    heuristicRelocRankLtPoolIsRightChild nba s x i hstd e he_mem he_pool
  have hz_set := heuristicKNeverRedResSurvivorSet nba s x dec i hstd k hkmin n' hn'lt e
    he_mem he_ne he_r
  exact ⟨n', j_z, hn'grp, by rw [hz_set]; exact he_s,
    by rw [← hjz_r, he_r, hn'r], hn'lt⟩

/-- **The slot-order endgame of the family k-never-red residual:** the residual
    slot `n_v` (set `= toPreSlice[t].s`, `t ≤ 2B+1`) sits strictly left of `n'`
    (set `= toPreSlice[2 j_z+1].s`, `2B+1 < 2 j_z+1` since `B < j_z`), so
    `grp n_v < z`, contradicting the landing `z ≤ grp n_v`. -/
lemma heuristicKNeverRedResSlotOrder [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hdom : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (B : Fin (s.comps i).arity) (t : ℕ)
    (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (htle : t ≤ 2 * (B : ℕ) + 1)
    (htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
    (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_le : (z : ℕ) ≤ (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'grp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ))
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k)
    (j_z : Fin (s.comps i).arity)
    (hjz_gt_B : (B : ℕ) < (j_z : ℕ))
    (hz_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s
      = MComponent.rightChild nba (s.comps i) j_z x
        \ s.WiFam (heuristicFamily nba) nba x i) :
    False := by
  have hdisj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hpos : 1 + 2 * (j_z : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j_z.isLt; omega
  have h21 : 1 + 2 * (j_z : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hset21 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s
      = MComponent.rightChild nba (s.comps i) j_z x
        \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [heuristicRelocEntryRight nba s x i hstd j_z hpos]
  have hne21 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s.Nonempty := by
    rw [hset21, ← hz_set]
    exact prune_keeps_nonempty _ _ (List.getElem_mem _)
  have hm_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[(n' : ℕ)]'n'.isLt).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s := by
    rw [hset21]; exact hz_set
  let cnt : ℕ → ℕ := fun n =>
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take n).filter
      (·.s.Nonempty)).length
  have hz_slot : (n' : ℕ) = cnt (1 + 2 * (j_z : ℕ)) :=
    prune_slice_slot_eq_filter_count _ hdisj _ h21 hne21 _ n'.isLt hm_s
  have hv_slot : (n_v : ℕ) = cnt t :=
    prune_slice_slot_eq_filter_count _ hdisj t ht htne _ hnv hset
  have hσ : cnt t < cnt (1 + 2 * (j_z : ℕ)) :=
    filter_nonempty_position_lt _ t _ ht h21 (by omega) htne
  rw [← hz_slot, ← hv_slot] at hσ
  have hnslt2 : n_v < (n' : ℕ) := by omega
  have hmono2 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).mono ⟨n_v, hnv⟩ n' (Nat.le_of_lt hnslt2)
  have hstrict : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ < (z : ℕ) := by
    rcases Nat.lt_or_ge ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩) (z : ℕ) with h | h
    · exact h
    · have hn'veq : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' := by omega
      have hsing := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single n'
        (lt_of_lt_of_le hn'lt hdom) ⟨n_v, hnv⟩ hn'veq
      exact absurd hsing (Nat.ne_of_lt hnslt2)
  exact (Nat.not_le.mpr hstrict) hz_le

/-- **Final rank equals merged rank below `k` (family),** given density. -/
lemma heuristicFinalCompRankEqMergedOfLtK [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r < k) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r := by
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r = _
  exact rankShift_eq_of_dense
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (fun v hv => hdense v (lt_trans hv hg))

/-- **The family k-never-red residual kill:** a residual slot `n_v > n_s` with
    rank `≤ b` and set `= toPreSlice[t].s` (`t ≤ 2B+1`) is impossible. -/
lemma heuristicKNeverRedRes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hdom : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hpool : k ≤ s.poolSize)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_step3_4 : k ≤ b)
    (p_old p_new : List ℕ)
    (h_at' : p_old = RankTuple.rankProfile (s.comps i).toRankTuple
      ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩)
    (p_old_mi : b ∈ p_old)
    (h_prof_new : kcutLast k p_new = bnew)
    (h_at_i1 : p_new = RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
    (hcut_eq : kcut k p_new = kcut k p_old)
 :
    ∀ (t : ℕ) (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 2 * (B : ℕ) + 1)
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s), False := by
  intro t ht _htle _htne n_v hnv _hnslt _hrle _hset
  have huv := heuristicKNeverRedResGrpGtPos nba s x dec σs i k b bnew rho1 hm pos_i1
    n_s n_v hn_s hnv _hnslt hgrp_s _hrle h_hat_not hk_not_allRanks h_fact3 hrank_c h_meq h_step3_4
  have hbnd : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n_v, hnv⟩
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    have h3 := congrArg List.length
      (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
    omega
  have hrk := heuristicKNeverRedResGrpRankLt nba s x dec σs i k b hm n_v hnv _hrle
    h_hat_not hk_not_allRanks h_step3_4 hbnd
  have hprof_new_eq : kcutLast k p_new
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val := by
    change kcutLast k p_new ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r
    rw [h_prof_new, ← hrank_c]
    exact h_fact3
  obtain ⟨z, hz_mem, hz_le, hz_rk⟩ := heuristicKNeverRedLanding nba s x dec σs i k
    pos_i1 p_new p_new h_at_i1 hprof_new_eq rfl
    ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩ huv
    (by rw [h_prof_new, ← h_meq]; exact hrk)
  have hz_raw := heuristicMergedRankLtOfFinalRankLt nba s x dec σs i hdense z hz_rk
  obtain ⟨n', j_z, hn'grp, hz_set, hjz_rank_m, hn'lt⟩ :=
    heuristicKNeverRedResProvenanceJz nba s x dec σs i hstd k hm hdom hpool z hz_raw
  have hz_dense := heuristicFinalCompRankEqMergedOfLtK nba s x dec σs i hdense z hz_raw
  have hjz_rank : ((s.comps i).rank j_z : ℕ)
      = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val := by
    rw [hjz_rank_m, ← hz_dense]
  have hjz_prof : ((s.comps i).rank j_z : ℕ) ∈
      RankTuple.rankProfile (s.comps i).toRankTuple
        ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩ := by
    have hinc : (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1).Pairwise
          (· < ·) :=
      RankTuple.rankProfile_strictly_increasing
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) pos_i1
    have hz_in_cut : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val ∈
        kcut k (RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1) :=
      kcut_mem_lt (p := RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
        hinc hz_mem hz_rk
    rw [← h_at_i1] at hz_in_cut
    rw [hcut_eq, h_at'] at hz_in_cut
    have h1 := kcut_subset_self k _ _ hz_in_cut
    exact hjz_rank.symm ▸ h1
  have hjz_lt_k : ((s.comps i).rank j_z : ℕ) < k := by rw [hjz_rank]; exact hz_rk
  have hB_rank : ((s.comps i).rank B : ℕ) = b := by
    have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
        = (s.comps i).arity * 2 + 1 := by
      rw [RawState.relocCompFam_eq, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
      simp [MComponent.step]
    have hpos : 1 + 2 * (B : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; have := B.isLt; omega
    have hentry := heuristicRelocEntryRight nba s x i hstd B hpos
    rw [← hB_r]
    exact (congrArg PreEntry.r hentry).symm
  have hjz_gt_B := heuristicKNeverRedResJzGtB (s.comps i).toRankTuple k b h_step3_4
    ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩ B j_z hB_rank (h_at' ▸ p_old_mi)
    hjz_prof hjz_lt_k
  exact heuristicKNeverRedResSlotOrder nba s x dec σs i hstd k hm hdom B t ht
    (by omega) _htne n_v hnv _hset z hz_le n' hn'grp hn'lt j_z hjz_gt_B hz_set

/-- **The family k-never-red tail:** given the residual proposition `h_res`,
    the case-2 proposition `h_case2`, and the run's successor entry `e*` with
    its slot, the mᵢ-entry at `1 + 2B` cannot exist. -/
lemma heuristicKNeverRedTail [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (h_case2 : ∀ (nE : ℕ)
      (hnE : nE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_hnEj : nE < 1 + 2 * (B : ℕ))
      (_hgetE : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[nE]'hnE) = e_star)
      (_hbetween : ∀ m, nE < m → m < 1 + 2 * (B : ℕ) →
        ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty)
      (_hemptyB : ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty), False)
    (h_res : ∀ (t : ℕ)
      (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s), False) :
    False := by
  have h_res3 := heuristicKNeverRedRes3 nba s x dec i b B hB_slot_lt n_s h_res e_star
    hne_star e_s he_s_s hn_s hn_s_eq hB_r
  by_cases hRCB : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty
  · obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
      nonempty_entry_survives_prune_rank_le
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
          1 + 2 * (B : ℕ)]'hB_slot_lt) (List.getElem_mem hB_slot_lt) hRCB
    obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp
      (show e_v ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from he_v_mem)
    have hv''_ord := heuristicKNeverRedTailOrd nba s x dec σs i k b bnew rho1
      pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hm h_rho_pruned_ns
      h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
      h_slot e_v he_v_set v'' hv''_lt hv''_eq hRCB
    have hrle'' :
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r ≤ b := by
      have h1 := he_v_rle
      have h2 := hB_r
      have h3 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r
          = e_v.r := by
        rw [hv''_eq]
      omega
    exact (h_res (1 + 2 * (B : ℕ)) hB_slot_lt (Nat.le_refl _) hRCB v'' hv''_lt hv''_ord hrle''
      (by rw [hv''_eq]; exact he_v_set)).elim
  · rcases h_slot with hE | hE
    · by_cases hbet : ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) →
          ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
            ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (2 * (p : ℕ)) h2p (by omega) hE hbet2 hRCB).elim
    · have hpb : (p : ℕ) < (B : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hpeq : (B : ℕ) = (p : ℕ) := by have h1 := hp_le; have h2 := hB_ge; omega
        have hE4 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            1 + 2 * (B : ℕ)]'hB_slot_lt) = e_star := by
          have hBp : B = p := Fin.ext hpeq
          subst hBp
          exact hE
        exact hRCB (by rw [hE4]; exact hne_star)
      by_cases hbet : ∃ m, 1 + 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (1 + 2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p1, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 1 + 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) →
          ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
            ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (1 + 2 * (p : ℕ)) h2p1 (by omega) hE hbet2 hRCB).elim

/-- **Profile facts (family `σ_lt_pool` stage 1):** the run's positions at times
    `m` and `m+1`, the global-profile equations, the boundary bound, and the cut
    stability. -/
lemma heuristicKNeverRedSigmaProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstable : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))) :
    ∃ (pos_i : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
      (pos_i1 : Fin ((heuristicRun nba dec σs w (N + (m + 1))).comps i).arity),
      heuristicProfileFrom nba dec σs w i N htrack m
        = RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos_i ∧
      heuristicProfileFrom nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + (m + 1))).comps i).toRankTuple pos_i1 ∧
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        ≤ (((heuristicRun nba dec σs w (N + (m + 1))).comps i).rank pos_i1).val) ∧
      kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)
        = kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  have hstate : N + (m + 1) = N + m + 1 := by omega
  obtain ⟨pos_i, _hidx, h_at⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
  obtain ⟨pos_i1, _hidx1, h_at1⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack (m + 1)
  refine ⟨pos_i, pos_i1, h_at, h_at1, ?_, ?_⟩
  · rw [h_at1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  · rw [kcutLast, kcutLast, hstable]

/-- **Rank-`k` relocated entries are empty when `domRank = k` and `k` is red
    (family).** -/
lemma heuristicRelocRankKEntryEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) (k : ℕ)
    (hdom_eq : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank = k)
    (hk_red : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    ∀ e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  have hdisj : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  change (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).domRank = k at hdom_eq
  change k ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).red at hk_red
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he hne
  have hle : e'.r ≤ k := by rw [hrk] at he'r_le; exact he'r_le
  have h_r_map : e'.r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).slice.map
      (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ :=
      (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k).mp hk_red
    exact h2 h_r_map
  · have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
        e''.s = e.s → e''.r = e.r := by
      intro e'' he'' hs''
      have heq := pairwise_set_entry_eq _ hdisj e e'' he he'' hne (hs''.symm)
      exact congrArg PreEntry.r heq.symm
    have h_rae : e'.r ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he hne h_uniq e'.r
        ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega

/-- **The rank-`k` entry (`e_k` construction, family σ_lt_pool part 1):** from
    `domRank = k` and `k ∈ red`, produce a rank-`k` relocated entry `e_k` — the
    right child of some `j₀`, with `e_k.r = rank j₀ = k`, which is empty. -/
lemma heuristicKNeverRedSigmaEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (k n : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hklt : k < (heuristicRun nba dec σs w n).poolSize)
    (hdom_eq : ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).domRank = k)
    (hk_red : k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).red) :
    ∃ (e_k : PreEntry Q) (j₀ : Fin ((heuristicRun nba dec σs w n).comps i).arity),
      e_k ∈ ((heuristicRun nba dec σs w n).relocCompFam
        (heuristicFamily nba) nba (w n) i).toPreSlice ∧
      (e_k.s = (MComponent.rightChild nba ((heuristicRun nba dec σs w n).comps i) j₀ (w n)
          \ (heuristicRun nba dec σs w n).WiFam (heuristicFamily nba) nba (w n) i)) ∧
      (e_k.r = (((heuristicRun nba dec σs w n).comps i).rank j₀ : ℕ)) ∧
      (e_k.r = k) ∧ ¬ e_k.s.Nonempty := by
  obtain ⟨h_hat, _⟩ := (red_iff ((heuristicRun nba dec σs w n).relocCompFam
    (heuristicFamily nba) nba (w n) i).toPreSlice k).mp hk_red
  obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ((heuristicRun nba dec σs w n).relocCompFam
    (heuristicFamily nba) nba (w n) i).toPreSlice k h_hat
  have he_k_pool : e_k.r < (heuristicRun nba dec σs w n).poolSize := by
    rw [hr_k]; exact hklt
  obtain ⟨j₀, hj₀s, hj₀r⟩ := heuristicRelocRankLtPoolIsRightChild nba
    (heuristicRun nba dec σs w n) (w n) i hstd e_k he_k he_k_pool
  have h_empty := heuristicRelocRankKEntryEmpty nba (heuristicRun nba dec σs w n) (w n)
    dec i k hdom_eq hk_red e_k he_k hr_k
  exact ⟨e_k, j₀, he_k, hj₀s, hj₀r, hr_k, h_empty⟩

/-- **Run successor lies in a step entry (family):** the run's position `pos` has
    index `idxOf (u (N+m))`, and the successor `u (N+m+1)` lies in `leftChild` or
    `rightChild` of a claimer `p ≤ pos`. -/
lemma heuristicSuccInStepEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (_hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∃ pos p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
      ((heuristicRun nba dec σs w (N + m)).comps i).idxOf (u (N + m)) = some pos ∧
      u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).sets pos ∧
      (p : ℕ) ≤ (pos : ℕ) ∧
      (u (N + m + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
        ∨ u (N + m + 1) ∈ MComponent.rightChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  let x := w (N + m)
  have h_rc_qt : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_rc_i := h_rc_qt
  rw [MComponent.mem_Qt] at h_rc_i
  obtain ⟨pos, hpos⟩ := h_rc_i
  have hidx : c.idxOf (u (N + m)) = some pos :=
    RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  have h_img_pos : u (N + m + 1) ∈ nba.setImage (c.sets pos) x := by
    rw [LTS.mem_setImage]; exact ⟨u (N + m), hpos, hrun (N + m)⟩
  have h_img_qt : u (N + m + 1) ∈ nba.setImage c.Qt x := by
    rw [LTS.mem_setImage]; exact ⟨u (N + m), h_rc_qt, hrun (N + m)⟩
  rw [← MComponent.reducedSucc_union_eq_image nba c x] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos : ℕ) := by
    by_contra hnot
    have hp_gt : (pos : ℕ) < (p : ℕ) := by omega
    have h_subset : c.sets pos ⊆ c.leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage (c.sets pos) x ⊆ nba.setImage (c.leftUnion p) x := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hpd := hp_reduced
    rw [MComponent.reducedSucc] at hpd
    exact absurd (h_img_sub h_img_pos) hpd.2
  refine ⟨pos, p, hidx, hpos, hp_le, ?_⟩
  by_cases hacc : u (N + m + 1) ∈ nba.accept
  · exact Or.inl ⟨hp_reduced, hacc⟩
  · exact Or.inr ⟨hp_reduced, hacc⟩

/-- **The run's successor entry (`e*` construction, family σ_lt_pool part 2):**
    the run's successor lies in a left/right child of some `p ≤ pos`; that
    child's relocated pre-slice entry `e*` is nonempty and contains the
    successor, and every pruned survivor of `e*`'s set has rank `> k`. -/
lemma heuristicKNeverRedSigmaEstar [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hnotMem : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r)) :
    ∃ (e_star : PreEntry Q) (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
      (pos : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity),
      e_star ∈ ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice ∧
      e_star.s.Nonempty ∧ (u (N + m + 1) ∈ e_star.s) ∧ ((p : ℕ) ≤ (pos : ℕ)) ∧
      (u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).sets pos) ∧
      ((∃ h : 2 * (p : ℕ) < ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice.length,
          ((heuristicRun nba dec σs w (N + m)).relocCompFam
            (heuristicFamily nba) nba (w (N + m)) i).toPreSlice[2 * (p : ℕ)]'h = e_star) ∨
       (∃ h : 1 + 2 * (p : ℕ) < ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice.length,
          ((heuristicRun nba dec σs w (N + m)).relocCompFam
            (heuristicFamily nba) nba (w (N + m)) i).toPreSlice[
              1 + 2 * (p : ℕ)]'h = e_star)) ∧
      (∀ e' ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice,
        e'.s = e_star.s → k < e'.r) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  obtain ⟨pos, p, _hidx, hpos_mem, hp_le, hp_lr⟩ :=
    heuristicSuccInStepEntry nba dec σs w i N m htrack hrun hprt
  have hprt' := hprt (N + m + 1) (by omega)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  rcases hp_lr with hL | hR
  · have hposL : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; dsimp only [s]; have := p.isLt; omega
    have hlenL : 2 * (p : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [MComponent.toPreSlice_length]; exact hposL
    let e_star : PreEntry Q :=
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'hlenL
    have he_s : e_star.s = (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
      rw [show e_star = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
          : PreEntry Q) from by
        simpa only [e_star] using heuristicRelocEntryLeft nba s x i hstd p hposL]
    have hnotW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hprt'
    have hmem : u (N + m + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hL, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (N + m + 1), hmem⟩
    have h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      heuristicKNeverRedSurvivorGt nba dec σs w i N m htrack hk hdense h34 hnotMem e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem hlenL, hs_ne, hmem, hp_le, hpos_mem,
      Or.inl ⟨hlenL, rfl⟩, h_gt⟩
  · have hposR : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; dsimp only [s]; have := p.isLt; omega
    have hlenR : 1 + 2 * (p : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [MComponent.toPreSlice_length]; exact hposR
    let e_star : PreEntry Q :=
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (p : ℕ)]'hlenR
    have he_s : e_star.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
      rw [show e_star = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
          : PreEntry Q) from by
        simpa only [e_star] using heuristicRelocEntryRight nba s x i hstd p hposR]
    have hnotW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hprt'
    have hmem : u (N + m + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hR, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (N + m + 1), hmem⟩
    have h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      heuristicKNeverRedSurvivorGt nba dec σs w i N m htrack hk hdense h34 hnotMem e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem hlenR, hs_ne, hmem, hp_le, hpos_mem,
      Or.inr ⟨hlenR, rfl⟩, h_gt⟩

/-- **Residual config (family σ_lt_pool stage 2a):** the run successor's
    survivor `e_s` at slot `n_s`, with `grp n_s = pos_i1`, the pruned-slice
    membership, and the `mᵢ` holder `B` on the old profile. -/
lemma heuristicKNeverRedSigmaResconfig [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (b : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (p_old : List ℕ)
    (h_at' : p_old = RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_mi_prof : b ∈ p_old)
    {rho : Q} (h_rho_i1 : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      pos_i1)
    (e_star : PreEntry Q)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hne_star : e_star.s.Nonempty) (h_rho_star : rho ∈ e_star.s) :
    ∃ (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (e_s : PreEntry Q),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s ∧
      e_s.s = e_star.s ∧
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ)) ∧
      (rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s) ∧
      ∃ (B : Fin (s.comps i).arity),
        ((s.comps i).rank B : ℕ) = b ∧ (pos_i : ℕ) ≤ (B : ℕ) := by
  obtain ⟨e_s, he_s_mem, he_s_s⟩ := nonempty_entry_survives_prune
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e_star he_star hne_star
  obtain ⟨n_s, hn_s, hn_s_eq⟩ := List.mem_iff_getElem.mp
    (show e_s ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from he_s_mem)
  have h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      n_s]'hn_s).s := by
    rw [hn_s_eq]; rw [he_s_s]; exact h_rho_star
  let g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩, by
      have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n_s, hn_s⟩
      have hmlen := congrArg List.length
        (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
      have h2 := mergeSlice_length (σs.choose
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      omega⟩
  have h_rho_merged : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g :=
    heuristicPrunedSlotMemFinalComp nba s x dec σs i hm n_s hn_s rho h_rho_pruned_ns
  have hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ) := by
    have hfin_eq : g = pos_i1 := by
      by_contra hne
      have hd := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint g pos_i1 hne
      rw [Set.disjoint_iff_inter_eq_empty] at hd
      have hmem : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g ∩
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets pos_i1 :=
        ⟨h_rho_merged, h_rho_i1⟩
      rw [hd] at hmem
      exact hmem
    exact congrArg Fin.val hfin_eq
  obtain ⟨B, hB_rank, hB_ge⟩ := RankTuple.rankProfile_mem_pos (s.comps i).toRankTuple pos_i b
    (by rw [← h_at']; exact h_mi_prof)
  exact ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, B, hB_rank, hB_ge⟩

/-- **Tail config (family σ_lt_pool stage 2b):** `hB_slot_lt`/`hB_r` (rank `b` at
    `1+2B`), the `finalComp` bound `hn_n`/`hrank_c`, and the drop `h_dropσ`. -/
lemma heuristicKNeverRedSigmaTailconfig [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k b rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (hs_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s)
    (B : Fin (s.comps i).arity)
    (hB_rank : ((s.comps i).rank B : ℕ) = b)
    (hrho1 : rho1 = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val) :
    (1 + 2 * (B : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) ∧
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (B : ℕ)]'(by
        rw [MComponent.toPreSlice_length, show
          (s.relocCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 + 1 from by
            rw [RawState.relocCompFam_eq, hstd]
            simp only [standardComponentRule]
            change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
              = (s.comps i).arity * 2 + 1
            rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
            simp [MComponent.step]]; have := B.isLt; omega)).r = b) ∧
    ((pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) ∧
    (rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r) ∧
    (rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1) := by
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := B.isLt; omega
  have hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b := by
    have hpos : 1 + 2 * (B : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; have := B.isLt; omega
    have hentry := heuristicRelocEntryRight nba s x i hstd B hpos
    rw [← hB_rank]
    exact congrArg PreEntry.r hentry
  have hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    pos_i1.isLt
  have hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r := by
    rw [hrho1]
    rfl
  have hgrp_gt := heuristicKNeverRedGrpGt nba s x dec σs i k hm hk h_hat_not
    e_star h_gt n_s hn_s hs_set
  have hk_lt_merged : k < (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩).r := by
    obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩
    rw [hi''r]
    exact hgrp_gt i'' (hi''grp.trans (mergeSlotOf_val
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩))
  have hpos_val : (pos_i1 : ℕ) = (mergeSlotOf
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ) :=
    hgrp_s.symm.trans (mergeSlotOf_val _ _).symm
  have h_dropσ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 :=
    heuristicKNeverRedDropSigma nba s x dec σs i k hm n_s hn_s hk_not_allRanks
      hk_lt_merged pos_i1 hpos_val
  exact ⟨hB_slot_lt, hB_r, hn_n, hrank_c, by rw [hrho1]; exact h_dropσ⟩

/-- **`σ_lt_pool` assembly (family):** with `k < poolSize`, the config layer
    (`estar`/`ek`/`resconfig`/`tailconfig`) feeds the residual/tail killers,
    contradicting `k ∈ red`. -/
lemma heuristicKNeverRedSigmaLtPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hdom : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hstable : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hdense : ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h_hat_not : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs) :
    False := by
  classical
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have h_meq : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)
      = kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
    rw [kcutLast, kcutLast, hstable]
  have h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
    rw [← h_meq]; exact h_step3_4
  obtain ⟨e_star, p, pos_i, he_star, hne_star, h_rho_star, hp_le, hpos_mem, h_slot, h_gt⟩ :=
    heuristicKNeverRedSigmaEstar nba dec σs w i N m k htrack hrun hprt hstd hdom hdense h34
      h_hat_not
  obtain ⟨hq_succ, heq_succ⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hq_qt : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    have hqt : u (N + m + 1)
        ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt := by
      simpa only [s, x, heuristicRun_succ] using htrack (N + m + 1) (by omega)
    simpa only [RawState.finalStepFam, RawState.finalStepOf] using hqt
  have hq_qt' : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := hq_qt
  rw [MComponent.mem_Qt] at hq_qt
  obtain ⟨pos_i1, hpos_i1⟩ := hq_qt
  have hidx_i1 : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).idxOf
      (u (N + m + 1)) = some pos_i1 :=
    RankTuple.idxOf_eq_some_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hpos_i1
  have heq_succ' : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (u (N + m + 1)) hq_qt' := by
    simpa only [RawState.finalStepFam, RawState.finalStepOf] using heq_succ
  have h_at_i1 : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 := by
    rw [heq_succ']
    exact RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      (u (N + m + 1)) hq_qt' pos_i1 hpos_i1
  have h_rho_i1 : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets pos_i1 := hpos_i1
  have h_at' : heuristicProfileFrom nba dec σs w i N htrack m
      = RankTuple.rankProfile (s.comps i).toRankTuple pos_i := by
    unfold heuristicProfileFrom
    exact RankTuple.rankProfileOf_eq_of_mem (c := (s.comps i).toRankTuple)
      (u (N + m)) _ pos_i hpos_mem
  have h_fact3 : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val := by
    rw [h_at_i1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  have h_mi_prof : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) ∈
      heuristicProfileFrom nba dec σs w i N htrack m := by
    have hne : kcut k (heuristicProfileFrom nba dec σs w i N htrack m) ≠ [] := by
      obtain ⟨q, _hidxq, hq⟩ := heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
      rw [hq]
      have hne_prof : ((s.comps i).rankProfile q) ≠ [] := by
        intro hnil
        have h := RankTuple.rankProfile_nonempty (s.comps i).toRankTuple q
        rw [hnil] at h
        exact Nat.not_succ_le_zero 0 h
      exact kcut_ne_nil_of_ne_nil hne_prof
    have hmem : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) ∈
        kcut k (heuristicProfileFrom nba dec σs w i N htrack m) := by
      rw [kcutLast]
      cases hgl : (kcut k (heuristicProfileFrom nba dec σs w i N htrack m)).getLast? with
      | none => exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
      | some y => exact List.mem_of_getLast? hgl
    exact kcut_subset_self k _ _ hmem
  obtain ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, B, hB_rank, hB_ge⟩ :=
    heuristicKNeverRedSigmaResconfig nba s x dec σs i
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)) hm pos_i pos_i1
      (heuristicProfileFrom nba dec σs w i N htrack m) h_at' h_mi_prof
      h_rho_i1 e_star he_star hne_star h_rho_star
  have hs_set :
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s := by
    rw [hn_s_eq]; exact he_s_s
  obtain ⟨hB_slot_lt, hB_r, hn_n, hrank_c, h_dropσ⟩ :=
    heuristicKNeverRedSigmaTailconfig nba s x dec σs i hstd k
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      hm hdom h_hat_not n_s hn_s pos_i1 hgrp_s hk_not_allRanks e_star h_gt hs_set B hB_rank rfl
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have h2p1 : 1 + 2 * (p : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have h_slot' :
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star := by
    rcases h_slot with ⟨h, hEq⟩ | ⟨h, hEq⟩
    · exact Or.inl hEq
    · exact Or.inr hEq
  have hgrp_gt := heuristicKNeverRedGrpGt nba s x dec σs i k hm hdom h_hat_not
    e_star h_gt n_s hn_s hs_set
  have h_case2 := heuristicKNeverRedCase2 nba s x dec σs i k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    n_s hn_s e_star hne_star h_rho_star h_rho_pruned_ns hm hgrp_gt B hB_slot_lt hB_r
    h_fact3 h_meq h_dropσ
  have h_res := heuristicKNeverRedRes nba s x dec σs i hstd k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    hm hdom hpool hdense pos_i1 n_s hn_s B hB_slot_lt hB_r pos_i hB_ge hrank_c
    h_fact3 h_meq hgrp_s h_hat_not hk_not_allRanks h_step3_4
    (heuristicProfileFrom nba dec σs w i N htrack m)
    (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) h_at' h_mi_prof rfl h_at_i1
    hstable.symm
  exact heuristicKNeverRedTail nba s x dec σs i k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    hm pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star h_rho_pruned_ns
    h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
    h_slot' h_case2 (fun t ht htle htne n_v hnv hnslt hrle hset =>
      h_res t ht (by omega) htne n_v hnv hnslt hrle hset)

/-- **`k_never_redσ` (family wrapper):** for every `m ≥ i₀`, `k` cannot be a red
    rank of the pruned step. Case `k = poolSize` dies via `kcutLast < k`; case
    `k < poolSize` is `heuristicKNeverRedSigmaLtPool`. -/
lemma heuristicKNeverRedSigma [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N i₀ k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm_ev : ∀ m ≥ i₀,
      0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hstable_ev : ∀ m ≥ i₀, Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hpool_ev : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4_ev : ∀ m ≥ i₀,
      k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hdense_ev : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hdom_mK_ev : ∀ m ≥ i₀,
      k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec) :
    ∀ m ≥ i₀,
      ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).domRank = k →
      k ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).red → False := by
  intro m hm hdom_eq hk_red
  by_cases hkpool : k = (heuristicRun nba dec σs w (N + m)).poolSize
  · exfalso
    obtain ⟨pos_i, _hidx, h_at'⟩ :=
      heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
    have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
      rw [h_at']
      have hri :
          (((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple.rank pos_i : ℕ) < k := by
        rw [hkpool]; exact Fin.isLt _
      exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
        (c := ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple) pos_i hri
    have h34 := h_step3_4_ev m hm
    omega
  · have hklt : k < (heuristicRun nba dec σs w (N + m)).poolSize := by
      have := hpool_ev m hm; omega
    have h_hat_not : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r) :=
      ((red_iff (dec := dec) ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice k).mp hk_red).2
    have hk_not_allRanks : k ∉ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs :=
      heuristicPrunedRedNotMemAllRanks nba (heuristicRun nba dec σs w (N + m))
        (w (N + m)) dec σs hk_red
    exact heuristicKNeverRedSigmaLtPool nba dec σs w i N m k htrack hrun hprt hstd
      (hm_ev m hm) (hdom_mK_ev m hm) (hpool_ev m hm) (h_step3_4_ev m hm)
      (hstable_ev m hm) (hdense_ev m hm) h_hat_not hk_not_allRanks

/-- **Global `k`-never-red engine (family):** a red event in any tuple disappears
    from `allRanks`; rank disjointness excludes it from the run tuple's pruned
    slice, so the σ engine applies to the run profile. -/
lemma heuristicKNeverRedGlobal [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N i₀ k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm_ev : ∀ m ≥ i₀,
      0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hstable_ev : ∀ m ≥ i₀, Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hpool_ev : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4_ev : ∀ m ≥ i₀,
      k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hdense_ev : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hdom_mK_ev : ∀ m ≥ i₀,
      k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec) :
    ∀ m ≥ i₀,
      k ∉ (heuristicRun nba dec σs w (N + m)).redFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
  intro m hm hred
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  rw [heuristicRedFam] at hred
  obtain ⟨j, hredj⟩ := hred
  have h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
    intro hmem
    have hreloc :=
      prune_slice_ranks_subset (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) k hmem
    by_cases hji : j = i
    · subst j
      exact (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) k).mp hredj |>.2 hmem
    · exact heuristicPrunedRedNotMemOfRelocMem nba s x dec (Ne.symm hji) hreloc hredj
  exact heuristicKNeverRedSigmaLtPool nba dec σs w i N m k htrack hrun hprt hstd
    (hm_ev m hm) (hdom_mK_ev m hm) (hpool_ev m hm) (h_step3_4_ev m hm)
    (hstable_ev m hm) (hdense_ev m hm) h_hat_not
    (heuristicPrunedRedNotMemAllRanks nba s x dec σs hredj)

/-- **Global never-red pack from the pool bound (family):** the pool bound
    supplies density, profile stabilization, Step 3/4, and the global
    never-red engine. -/
lemma rawOffsetNatOf_eq_sum {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) :
    ∀ (n : ℕ) (hn : n ≤ σ.m),
      rawOffsetNatOf comps n hn
        = ∑ i : Fin n, (comps ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).arity
  | 0, _ => by simp [rawOffsetNatOf]
  | n + 1, h => by
    rw [rawOffsetNatOf, rawOffsetNatOf_eq_sum comps n (Nat.le_of_succ_le h)]
    rw [Fin.sum_univ_castSucc]
    simp

/-- **Total arity bound from disjointness and the responsibility partition.**
    If every set of every component is nonempty and each component's tracked
    set lies in its responsibility set, the total arity is at most `|Q|`. -/
lemma totalArityLeCardOfSets [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba))
    (hne : ∀ i j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ i, (s.comps i).Qt ⊆ (extSetup nba).prt i) :
    s.totalArity ≤ Fintype.card Q := by
  classical
  let q : (Σ i : Fin (extSetup nba).m, Fin ((s.comps i).arity)) → Q :=
    fun p => Classical.choose (hne p.1 p.2)
  have hq : ∀ p, q p ∈ (s.comps p.1).sets p.2 :=
    fun p => Classical.choose_spec (hne p.1 p.2)
  have hinj : Function.Injective q := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hEq
    have hii : i = i' := by
      by_contra hne
      have h1 : q ⟨i, j⟩ ∈ (extSetup nba).prt i :=
        hsub i (Set.mem_iUnion.mpr ⟨j, hq ⟨i, j⟩⟩)
      have h2 : q ⟨i, j⟩ ∈ (extSetup nba).prt i' :=
        hEq ▸ hsub i' (Set.mem_iUnion.mpr ⟨j', hq ⟨i', j'⟩⟩)
      exact Set.disjoint_left.mp ((extSetup nba).prt_disjoint i i' hne) h1 h2
    refine Sigma.ext hii ?_
    cases hii
    have hq1 : q ⟨i, j⟩ ∈ (s.comps i).sets j := hq ⟨i, j⟩
    have hq2 : q ⟨i, j⟩ ∈ (s.comps i).sets j' := hEq ▸ hq ⟨i, j'⟩
    have hjj : j = j' := by
      by_contra hne
      exact Set.disjoint_left.mp ((s.comps i).disjoint j j' hne) hq1 hq2
    exact heq_of_eq hjj
  have hcard : (Finset.univ.image q).card
      = Fintype.card (Σ i : Fin (extSetup nba).m, Fin ((s.comps i).arity)) :=
    Finset.card_image_of_injective _ hinj
  have hle : (Finset.univ.image q).card ≤ Fintype.card Q := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have htot : Fintype.card (Σ i : Fin (extSetup nba).m, Fin ((s.comps i).arity))
      = s.totalArity := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [RawState.totalArity, RawState.rawOffsetNat,
      rawOffsetNatOf_eq_sum s.comps (extSetup nba).m le_rfl]
  omega

/-- **Along the heuristic run (from step 1 on), the total arity is at most
    `|Q|`,** because all sets are nonempty and lie in the disjoint responsibility
    sets. -/
lemma mergedEntrySetNonempty {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hne : ∀ e ∈ ps, e.s.Nonempty) (j : Fin (σ.grpMax + 1)) :
    (mergedEntry ps σ j).s.Nonempty := by
  obtain ⟨i, hi⟩ := σ.grp_surj (j : ℕ) (Nat.lt_succ_iff.mp j.isLt)
  refine Set.Nonempty.mono ?_ (hne _ (List.getElem_mem i.isLt))
  intro q hq
  exact (mem_mergedEntry_s σ j q).mpr ⟨i, hi, hq⟩

/-- **Family final-component sets are nonempty.** -/
lemma finalCompCFamSetsNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (j : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j).Nonempty := by
  classical
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    by_contra h0
    have hnil : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      rw [dite_eq_right h0]
    have hjlen : (j : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := j.isLt
    rw [hnil] at hjlen
    simp at hjlen
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hgrp : (j : ℕ) < σm.grpMax + 1 := by
    rw [← mergeSlice_length σm, ← hms]
    exact j.isLt
  set j' : Fin (σm.grpMax + 1) := ⟨(j : ℕ), hgrp⟩ with hj'
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get j
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm)[
          (j : ℕ)]'(by rw [mergeSlice_length]; exact hgrp) :=
    List.getElem_of_eq hms j.isLt
  have hsets : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).s := rfl
  rw [hsets, hget]
  rw [mergeSlice_getElem σm j' (by rw [mergeSlice_length]; exact hgrp)]
  exact mergedEntrySetNonempty σm (fun e he => prune_keeps_nonempty _ e he) j'

lemma heuristicRun_totalArity_le_card [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, 1 ≤ n → (heuristicRun nba dec σs w n).totalArity ≤ Fintype.card Q := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let s := heuristicRun nba dec σs w (k + 1)
  have hs : s = (heuristicRun nba dec σs w k).finalStepFam (heuristicFamily nba)
      nba (w k) dec σs := heuristicRun_succ nba dec σs w k
  have hne : ∀ i j, ((s.comps i).sets j).Nonempty := by
    intro i j
    exact finalCompCFamSetsNonempty nba (heuristicRun nba dec σs w k) (w k) dec σs i j
  have hsub : ∀ i, (s.comps i).Qt ⊆ (extSetup nba).prt i := by
    intro i
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (k + 1)
  have := totalArityLeCardOfSets nba s hne hsub
  simpa only [s] using this

/-- **Along the heuristic run, `stepPool = 2 * totalArity`.** -/
lemma heuristicRun_stepPool_eq_two_totalArity [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n, (heuristicRun nba dec σs w n).stepPool
      = 2 * (heuristicRun nba dec σs w n).totalArity := by
  intro n
  induction n with
  | zero =>
    have htot : (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)).totalArity
        = (extSetup nba).m := by
      rw [RawState.totalArity, RawState.rawOffsetNat, rawOffsetNatOf_eq_sum]
      simp [RawState.initFam]
    rw [heuristicRun_zero]
    change (extSetup nba).m + (extSetup nba).m
      = 2 * (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)).totalArity
    rw [htot]
    ring
  | succ n ih =>
    rw [heuristicRun_succ]
    rw [show ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
        nba (w n) dec σs).stepPool
        = ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
            nba (w n) dec σs).poolSize
          + ((heuristicRun nba dec σs w n).finalStepFam (heuristicFamily nba)
              nba (w n) dec σs).totalArity from rfl]
    rw [finalStepFam_poolSize_eq_totalArity]
    ring

/-- **Merged entries are nonempty** when all pre-slice entries are. -/
lemma heuristicKNeverRedGlobalPackOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hM : 1 ≤ M)
    (hk : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ m in Filter.atTop,
      k ∉ (heuristicRun nba dec σs w (N + m)).redFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
  have hkbound : k < 2 * Fintype.card Q + 1 := by
    have hkM := hpool M le_rfl
    have harity := heuristicRun_totalArity_le_card nba dec σs w (N + M) (by omega)
    have hpoolEq : (heuristicRun nba dec σs w (N + M)).poolSize
        = (heuristicRun nba dec σs w (N + M)).totalArity := by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w (N + M)
    omega
  have hkdom : ∀ m ≥ M, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank := by
    intro m hm
    have hne : 0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length :=
      heuristicStepRegimeHlenFrom nba dec σs w i N (N + m) (by omega) htrack hprt hrun
    by_cases hA : pruneA ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice = []
    · have hdr : ((heuristicRun nba dec σs w (N + m)).pruneCompFam
          (heuristicFamily nba) nba (w (N + m)) dec i).domRank = 2 * Fintype.card Q + 1 := by
        change (prune ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice).domRank = _
        rw [prune_domRank', hA]
        rfl
      rw [hdr]; omega
    · exact le_trans (hk m hm)
        (mKFam_le_pruneDomRankOfStandard nba _ (w (N + m)) dec i hstd hA)
  have hdense : ∀ m ≥ M, ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs := by
    intro m hm v hv
    have hnotEv : ∀ w' : ℕ, w' < k → w' ∉ (heuristicRun nba dec σs w (N + m)).eventsFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
      intro w' hw' hmem
      have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
        (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec hmem
      have := hk m hm
      omega
    have hpoolEq : (heuristicRun nba dec σs w (N + m)).poolSize
        = (heuristicRun nba dec σs w (N + m)).totalArity := by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w (N + m)
    exact heuristicAllRanksDenseBelowOfPool nba _ (w (N + m)) dec σs hpoolEq
      (hpool m hm) (hk m hm) hnotEv v hv
  obtain ⟨i₁, hstab⟩ := heuristicProfileStabilizesOfMinEvent nba dec σs w i N
    htrack hrun hprt hstd k M hk hkdom
  have h34 : ∀ m ≥ max i₁ M, k ≤ kcutLast k
      (heuristicProfileFrom nba dec σs w i N htrack m) :=
    heuristicStep34OfPool nba dec σs w i N htrack hrun hprt hstd
      (fun m => by
        simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
          nba dec σs w (N + m))
      (fun m => by
        simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
          nba dec σs w (N + m))
      k (max i₁ M) (fun m hm => hstab m (by omega)) (fun m hm => hk m (by omega))
      (fun m hm => hkdom m (by omega)) (fun m hm => hpool m (by omega)) hinf
  set i₀ := max i₁ M
  have kill := heuristicKNeverRedGlobal nba dec σs w i N i₀ k htrack hrun hprt hstd
    (fun m _ => heuristicStepRegimeHlenFrom nba dec σs w i N (N + m) (by omega) htrack hprt hrun)
    (fun m hm => hstab m (by omega))
    (fun m hm => hpool m (by omega)) (fun m hm => h34 m (by omega))
    (fun m hm => hdense m (by omega)) (fun m hm => hk m (by omega))
  exact Filter.eventually_atTop.mpr ⟨i₀, kill⟩

/-- **Weak `hnred` from the global pack (family):** global red elimination is
    stronger than the required implication at `mKFam = k`. -/
lemma heuristicHnredOfPack [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hM : 1 ≤ M)
    (hk : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ m in Filter.atTop,
      (heuristicRun nba dec σs w (N + m)).mKFam
          (heuristicFamily nba) nba (w (N + m)) dec = k →
        (heuristicRun nba dec σs w (N + m)).mKFam
            (heuristicFamily nba) nba (w (N + m)) dec
          ∉ (heuristicRun nba dec σs w (N + m)).redFam
            (heuristicFamily nba) nba (w (N + m)) dec := by
  filter_upwards [heuristicKNeverRedGlobalPackOfPool nba dec σs w i N M k htrack hrun hprt
    hstd hM hk hpool hinf] with m hm
  intro hmk
  rw [hmk]
  exact hm

/-- **Eventual pool bound (family):** the minimal event rank is eventually below
    the run pool size, obtained from the frozen-cut stabilization and Step 3/4. -/
lemma heuristicEventuallyPoolSizeGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N M k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hM : 1 ≤ M)
    (hkmin : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ M', ∀ m ≥ M', k ≤ (heuristicRun nba dec σs w (N + m)).poolSize := by
  classical
  let N₀ := N + M
  have hM0 : 1 ≤ N₀ := by omega
  have hkmin_abs : ∀ n ≥ N₀, k ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec := by
    intro n hn
    have h := hkmin (n - N) (by omega)
    rwa [show N + (n - N) = n from by omega] at h
  have hnotEv_abs : ∀ n ≥ N₀, ∀ v : ℕ, v < k →
      v ∉ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
    intro n hn v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec hmem
    have := hkmin_abs n hn
    omega
  obtain ⟨M₀, hstab₀⟩ := heuristicFrozenCountStabilizes nba dec σs w N₀ hkmin_abs hnotEv_abs
  let Mabs := max M₀ N₀
  have hstab : ∀ n ≥ Mabs,
      rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k
        = rankShift ((heuristicRun nba dec σs w (n + 1)).allRanksFam
            (heuristicFamily nba) nba (w (n + 1)) dec σs) k :=
    fun n hn => hstab₀ n (le_trans (le_max_left _ _) hn)
  let Kloc : ℕ → ℕ := fun n =>
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
  let K := Kloc Mabs
  have hKconst : ∀ t, Kloc (Mabs + t) = K := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : Kloc (Mabs + t + 1) = Kloc (Mabs + t) := (hstab (Mabs + t) (by omega)).symm
      change Kloc (Mabs + t + 1) = K
      rw [h2, ih]
  have hK_le_pool : K ≤ (heuristicRun nba dec σs w (Mabs + 1)).poolSize :=
    heuristicFrozenCutLeSuccPool nba dec σs w Mabs k
  have hK_le_card : K ≤ Fintype.card Q := by
    have h1 : (heuristicRun nba dec σs w (Mabs + 1)).poolSize
        = (heuristicRun nba dec σs w (Mabs + 1)).totalArity := by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w (Mabs + 1)
    have h2 := heuristicRun_totalArity_le_card nba dec σs w (Mabs + 1) (by omega)
    omega
  have hK_le_k : K ≤ k := by
    have h := rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba
        (heuristicRun nba dec σs w Mabs) (w Mabs) dec σs) k
    simpa only [K, Kloc] using h
  have hKdom_abs : ∀ n ≥ N₀,
      rankShift ((heuristicRun nba dec σs w Mabs).allRanksFam
          (heuristicFamily nba) nba (w Mabs) dec σs) k
        ≤ ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i).domRank := by
    intro n hn
    by_cases hA : pruneA ((heuristicRun nba dec σs w n).relocCompFam
        (heuristicFamily nba) nba (w n) i).toPreSlice = []
    · have hdr : ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i).domRank = 2 * Fintype.card Q + 1 := by
        change (prune ((heuristicRun nba dec σs w n).relocCompFam
          (heuristicFamily nba) nba (w n) i).toPreSlice).domRank = _
        rw [prune_domRank', hA]
        rfl
      rw [hdr]
      change K ≤ 2 * Fintype.card Q + 1
      omega
    · have hle : (heuristicRun nba dec σs w n).mKFam
          (heuristicFamily nba) nba (w n) dec
          ≤ ((heuristicRun nba dec σs w n).pruneCompFam
              (heuristicFamily nba) nba (w n) dec i).domRank :=
        mKFam_le_pruneDomRankOfStandard nba _ (w n) dec i hstd hA
      change K ≤ _
      exact le_trans hK_le_k (le_trans (hkmin_abs n hn) hle)
  have htrack' : ∀ n ≥ Mabs + 1,
      u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt :=
    fun n hn => htrack n (by omega)
  have hprt' : ∀ n ≥ Mabs + 1, u n ∈ (extSetup nba).prt i :=
    fun n hn => hprt n (by omega)
  have hMN : N₀ ≤ Mabs + 1 := by omega
  obtain ⟨i₀, hstableK⟩ := heuristicProfileStabilizesAtFrozenCut nba dec σs w i N₀ Mabs
    (fun n hn => htrack n (by omega)) hrun (fun n hn => hprt n (by omega)) hstd
    hkmin_abs hKdom_abs hstab hMN
  have hkK : ∀ m ≥ i₀, K ≤ (heuristicRun nba dec σs w ((Mabs + 1) + m)).mKFam
      (heuristicFamily nba) nba (w ((Mabs + 1) + m)) dec := by
    intro m _
    exact le_trans hK_le_k (hkmin_abs ((Mabs + 1) + m) (by omega))
  have hdomK : ∀ m ≥ i₀, K ≤ ((heuristicRun nba dec σs w ((Mabs + 1) + m)).pruneCompFam
      (heuristicFamily nba) nba (w ((Mabs + 1) + m)) dec i).domRank := by
    intro m _
    exact hKdom_abs ((Mabs + 1) + m) (by omega)
  have hpoolK : ∀ m ≥ i₀, K ≤ (heuristicRun nba dec σs w ((Mabs + 1) + m)).poolSize := by
    intro m _
    have hcut := heuristicFrozenCutLeSuccPool nba dec σs w (Mabs + m) k
    change Kloc (Mabs + m) ≤ (heuristicRun nba dec σs w (Mabs + m + 1)).poolSize at hcut
    rw [hKconst m] at hcut
    simpa only [show Mabs + m + 1 = (Mabs + 1) + m from by omega] using hcut
  have h34 := heuristicStep34OfPool nba dec σs w i (Mabs + 1) htrack' hrun hprt' hstd
    (fun m => by
      simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
        nba dec σs w ((Mabs + 1) + m))
    (fun m => by
      simpa [heuristicRun] using runFam_poolSize_eq_totalArity (heuristicFamily nba)
        nba dec σs w ((Mabs + 1) + m))
    K i₀ hstableK hkK hdomK hpoolK hinf
  refine ⟨max (N + max M (Mabs + 1 + i₀)) (Mabs + 1), fun m' hm' => ?_⟩
  let n := N + m'
  have hnMabs : Mabs ≤ n := by omega
  by_contra hnot
  have hlt : (heuristicRun nba dec σs w n).poolSize < k := Nat.lt_of_not_le hnot
  have hnN₀ : N₀ ≤ n := by omega
  have hKn : Kloc n = K := by
    conv_lhs => rw [show n = Mabs + (n - Mabs) from by omega]
    exact hKconst (n - Mabs)
  have hcount : (heuristicRun nba dec σs w n).poolSize ≤ Kloc n := by
    let s := heuristicRun nba dec σs w n
    let L := s.allRanksFam (heuristicFamily nba) nba (w n) dec σs
    have hnod : L.Nodup := RawState.allRanksFam_nodup (heuristicFamily nba) nba s (w n) dec σs
    have hsub : Finset.range s.poolSize ⊆ (L.filter (· < k)).toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      have hklt' : s.poolSize < k := by simpa only [s] using hlt
      have hvk : v < k := by omega
      have hpoolEq : s.poolSize = s.totalArity := by
        dsimp only [s]
        exact runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
      have hcur := currentRanks_dense s hpoolEq v hv
      rw [currentRanks, List.mem_flatten] at hcur
      obtain ⟨l, hl, hvl⟩ := hcur
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      rw [List.mem_map] at hvl
      obtain ⟨e, he, her⟩ := hvl
      obtain ⟨jj, hjj, hje⟩ := List.mem_iff_getElem.mp he
      let jf : Fin (s.comps j).arity := ⟨jj, by rwa [MComponent.toPreSlice_length] at hjj⟩
      have hjrank : ((s.comps j).rank jf).val = v := by
        rw [← her, ← hje, toPreSlice_getElem]
      have hjlt : ((s.comps j).rank jf).val < k := by rw [hjrank]; exact hvk
      have hmemL := heuristicCompRankMemAllRanks nba s (w n) dec σs j
        (hkmin_abs n hnN₀) (hnotEv_abs n hnN₀) jf hjlt
      have hmemL' : v ∈ s.allRanksFam (heuristicFamily nba) nba (w n) dec σs := by
        rw [← hjrank]
        exact hmemL
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨by simpa only [L] using hmemL', decide_eq_true hvk⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup (hnod.filter _)] at hcard
    simpa only [rankShift, L, Kloc] using hcard
  have hKge : (heuristicRun nba dec σs w n).poolSize ≤ K := by
    rw [← hKn]; exact hcount
  let p := n - (Mabs + 1)
  have hp_ge : i₀ ≤ p := by omega
  have hstate : (Mabs + 1) + p = n := by omega
  have h34n : K ≤ kcutLast K (heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p) := by
    have h := h34 p hp_ge
    simpa only [hstate] using h
  have hbound : kcutLast K (heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p) < K := by
    obtain ⟨pos, _hidx, heq⟩ :=
      heuristicProfileFrom_eq_rankProfile nba dec σs w i (Mabs + 1) htrack' p
    have hpne : heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p ≠ [] := by
      rw [heq]
      intro hnil
      have h := RankTuple.rankProfile_nonempty
        ((heuristicRun nba dec σs w ((Mabs + 1) + p)).comps i).toRankTuple pos
      rw [hnil] at h
      exact Nat.not_succ_le_zero 0 h
    have hforall : ∀ x ∈ heuristicProfileFrom nba dec σs w i (Mabs + 1) htrack' p, x < K := by
      intro x hx
      rw [heq] at hx
      have hxlt : x < (heuristicRun nba dec σs w ((Mabs + 1) + p)).poolSize :=
        RankTuple.rankProfile_elements_lt_poolSize
          ((heuristicRun nba dec σs w ((Mabs + 1) + p)).comps i).toRankTuple pos x hx
      rw [hstate] at hxlt
      omega
    have hKpos : 0 < K := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hpne
      have := hforall x hx
      omega
    have hle := kcutLast_le_of_forall_le (k := K) (K - 1) (fun x hx => by
      have := hforall x hx
      omega)
    omega
  omega

/-- **Standard-tuple sound analysis (family):** an accepting run tracked in a
    standard-rule tuple from `N` yields `TailSoundFam`. -/
lemma heuristicSoundAnalysisOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt) :
    TailSoundFam (heuristicFamily nba) nba dec σs w i N := by
  obtain ⟨k, _hkbound, hdom_all, hhits⟩ := heuristicExistsMKFamEvent nba dec σs w
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hdom_all
  let M := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  have hkmin : ∀ m ≥ M, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec := by
    intro m hm
    exact hM₀ (N + m) (by have := le_max_right 1 M₀; omega)
  have hinf' : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N'
    obtain ⟨n, hn, hacc⟩ := hinf (N' + 1)
    refine ⟨n - 1, by omega, ?_⟩
    have hidx : n - 1 + 1 = n := by omega
    rwa [hidx]
  obtain ⟨Mpool, hpool⟩ := heuristicEventuallyPoolSizeGe nba dec σs w i N M k
    htrack hrun hprt hstd hM hkmin hinf'
  let Mbig := max M Mpool
  have hMbig : 1 ≤ Mbig := le_trans hM (le_max_left _ _)
  have hkminBig : ∀ m ≥ Mbig, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec :=
    fun m hm => hkmin m (by have := le_max_left M Mpool; omega)
  have hpoolBig : ∀ m ≥ Mbig, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize :=
    fun m hm => hpool m (by have := le_max_right M Mpool; omega)
  have hnred := heuristicHnredOfPack nba dec σs w i N Mbig k htrack hrun hprt hstd hMbig
    hkminBig hpoolBig hinf'
  have hpoolEv : ∀ᶠ m in Filter.atTop,
      k ≤ (heuristicRun nba dec σs w (N + m)).poolSize :=
    Filter.eventually_atTop.2 ⟨Mpool, hpool⟩
  have hev : ∀ᶠ m in Filter.atTop,
      (heuristicRun nba dec σs w (N + m)).mKFam (heuristicFamily nba) nba (w (N + m)) dec = k →
      k ∈ (heuristicRun nba dec σs w (N + m)).eventsFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
    filter_upwards [hpoolEv] with m hp hmk
    have hle : (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec ≤ k := le_of_eq hmk
    have hsp : (heuristicRun nba dec σs w (N + m)).poolSize
        ≤ (heuristicRun nba dec σs w (N + m)).stepPool := by
      simpa [heuristicRun] using runFam_poolSize_le_stepPool (heuristicFamily nba)
        nba dec σs w (N + m)
    have hR : k < (heuristicRun nba dec σs w (N + m)).stepPool
        + (extSetup nba).m + 1 := by omega
    have hmem := mKFam_mem_events_of_le (heuristicFamily nba) nba
      (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec hle hR
    rwa [hmk] at hmem
  have hgreen : ∀ᶠ n in Filter.atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
    rw [Filter.eventually_atTop] at hnred hev ⊢
    obtain ⟨M₁, hM₁⟩ := hnred
    obtain ⟨M₂, hM₂⟩ := hev
    refine ⟨N + max M₁ M₂, fun n hn hmk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
    have hm1 : M₁ ≤ m := by omega
    have hm2 : M₂ ≤ m := by omega
    have hmem := hM₂ m hm2 hmk
    rw [RawState.eventsFam_eq, Set.mem_union] at hmem
    rcases hmem with hg | hr
    · exact hg
    · have hnr := hM₁ m hm1 hmk
      rw [hmk] at hnr
      exact absurd hr hnr
  exact heuristicTailSoundFamOfEventGreen nba dec σs w i N hstart hrun hinf htrack k
    hdom_all hhits hgreen

/-- **Full sound analysis (family):** every accepting NBA run yields a
    `TailSoundFam` in the tuple containing its terminal SCC, dispatched by the
    SCC heuristic. -/
lemma heuristicSoundAnalysisAll [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept) :
    ∃ (i : Fin (extSetup nba).m) (N : ℕ),
      TailSoundFam (heuristicFamily nba) nba dec σs w i N := by
  obtain ⟨N, i, hprt⟩ :=
    family_eventually_mem_prt nba (extSetup nba) (hSCC nba) hrun
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · have htrack := heuristicRunTrackedFromOfMemPrt nba dec σs w i N (Or.inr hstd)
      hstart hrun hprt
    exact ⟨i, N + 1,
      heuristicSoundAnalysisOfStandard nba dec σs w i (N + 1) hstart hrun hinf
        (fun n hn => hprt n (by omega)) hstd htrack⟩
  · exact ⟨i, N + 1,
      heuristicDetTailSoundFamOfSettles nba dec σs w i N hdet hstart hrun hinf hprt⟩
  · obtain ⟨M, hM⟩ :=
      heuristicBreakpointTailSoundFamOfSettlesAcc nba dec σs w i N hbrk hacc
        hstart hrun hinf hprt
    exact ⟨i, M, hM⟩

/-- **NBA-to-DPA inclusion (family, all mixed SCCs included):** the heuristic
    DPA accepts every word accepted by the NBA. -/
lemma heuristicDPAFam_accepts_of_nba [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts nba w →
      ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w := by
  rintro ⟨u, ⟨hstart, hrun⟩, hinf⟩
  obtain ⟨i, N, hS⟩ := heuristicSoundAnalysisAll nba dec σs w hstart hrun hinf
  exact pluginDPAFam_accepts_of_tailSoundFam (heuristicFamily nba) nba dec σs w i N hS

/-- **Family language theorem reduced to completeness:** soundness is fully
    discharged; the remaining inputs are the complete analysis and its
    transfer. -/
theorem heuristicDPAFam_language_of_complete [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hCompleteAnalysis : ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w →
      ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
        TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_analyses nba dec σs w
    (fun hacc => by
      obtain ⟨u, ⟨hstart, hrun⟩, hinf⟩ := hacc
      exact heuristicSoundAnalysisAll nba dec σs w hstart hrun hinf)
    hCompleteAnalysis hCompleteTransfer

/-- **Priority floor gives the event-rank bound (family).** -/
lemma le_mKFam_of_prioFamFaithful_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : 2 * (k + 1) ≤ s.prioFamFaithful (heuristicFamily nba) nba x dec) :
    k ≤ s.mKFam (heuristicFamily nba) nba x dec := by
  unfold RawState.prioFamFaithful at h
  dsimp only at h
  by_cases hg : s.mKFam (heuristicFamily nba) nba x dec
      ∈ s.greenFam (heuristicFamily nba) nba x dec
  · rw [ite_eq_left hg] at h
    omega
  · rw [ite_eq_right hg] at h
    by_contra hcon
    push Not at hcon
    have hmk : max 1 (s.mKFam (heuristicFamily nba) nba x dec) ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · omega
      · exact max_le hkpos (le_of_lt hcon)
    omega

/-- **A green rank is a nonempty pruned-slice entry (family).** -/
lemma heuristicExistsSliceEntryOfGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e.r = r ∧ e.s.Nonempty := by
  have hslice := (green_iff_in_slice_and_ranksAtEmpty
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice (dec := dec) r).mp h |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  refine ⟨e, ?_, her, prune_keeps_nonempty _ (dec := dec) e he⟩
  simpa only [RawState.pruneCompFam] using he

/-- **A slice entry of rank `r` survives to a final-component position of rank
    `r` (family),** given `r ≤ mKFam` and the frozen-rerank identity. -/
lemma heuristicFinalCompExistsRankOfSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    {r : ℕ}
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r)
    (sl : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hsl : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl).r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  let sp : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hsl' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl.val]'sl.isLt).r = r := by
    have h := hsl; rw [List.get_eq_getElem] at h; exact h
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp
      ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩).r = r :=
    mergedEntry_rank_eq_of_member sp hk_le sl hsl'
  have hgrpMax : sp.grp sl ≤ sp.grpMax := sp.grp_le_grpMax sl
  have hmlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = sp.grpMax + 1 := by
    rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm, mergeSlice_length]
  have hgK_lt : (sp.grp sl : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hmlen]; omega
  have hget := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    ⟨sp.grp sl, hgK_lt⟩ (by
      change (sp.grp sl : ℕ) < sp.grpMax + 1
      omega)
  have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      ⟨sp.grp sl, hgK_lt⟩).r = r := by
    rw [hget]; exact hmerged
  refine ⟨⟨sp.grp sl, hgK_lt⟩, ?_⟩
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r
  rw [hraw, hfrozen]

/-- **Frozen rerank identity (family):** with no events below `r`, `r ≤ mKFam`
    and `r ≤ poolSize`, the raw rank `r` is unchanged by `rankShift`. -/
lemma heuristicRankShiftAllRanksEqOfNoEvents [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {r : ℕ}
    (hpoolEq : s.poolSize = s.totalArity)
    (hpool : r ≤ s.poolSize)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hno : ∀ v < r, v ∉ s.eventsFam (heuristicFamily nba) nba x dec) :
    rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r :=
  rankShift_eq_of_dense
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (heuristicAllRanksDenseBelowOfPool nba s x dec σs hpoolEq hpool hk hno)

/-- **A rank present in the relocated pre-slice and not red survives prune
    (family).** -/
lemma heuristicNotRedMemSliceOfRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (hr : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r))
    (h : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  by_contra hc
  refine h ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice r).mpr ⟨?_, hc⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hmem := imgAlphaHat_mem_of_mem (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he
  rwa [her] at hmem

/-- **Rank persistence across a standard step (family):** a current rank `r`
    that is not red survives into a final-component position of the successor. -/
lemma heuristicExistsCompRankSuccOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hpos : 1 + 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j.isLt; omega
  have hlen : 1 + 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hentry := heuristicRelocEntryRight nba s x i hstd j hpos
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) :=
    List.mem_map.mpr ⟨(s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hlen, List.getElem_mem hlen, by rw [hentry]; exact hj⟩
  have hsl_mem := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk hfrozen slF hsl_r

/-- **Deterministic relocated pre-slice decomposition (family):** the stepped
    entries with the wrong states removed, followed by the fresh incoming entry. -/
lemma heuristicDetRelocPreSlice (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf j = deterministicComponentRule) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x j,
            s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam_eq, hdet]
  simp only [deterministicComponentRule]
  rw [toPreSlice_standardRelocate]

set_option maxHeartbeats 4000000 in
-- Large relocation/merge terms.
/-- **Rank persistence across a deterministic step (family).** -/
lemma heuristicExistsCompRankSuccOfDet [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have hstepArity : (s.stepCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hdet]
    rfl
  have hjlt : (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, hstepArity]
    exact j.isLt
  have hcomp : s.stepCompFam (heuristicFamily nba) nba x i
      = deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hdet]
  have hentry : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hjlt).r
      = r := by
    have hlist : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
        = (deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using
              s.stepPool_bound i)).toPreSlice := by
      rw [hcomp]
    rw [List.getElem_of_eq hlist (i := (j : ℕ)) hjlt]
    rw [toPreSlice_getElem (deterministicComponentRule.step nba (s.comps i) x (s.offset i)
      s.stepPool (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i))
      (j : ℕ)]
    change ((Fin.castLE (show s.poolSize ≤ s.stepPool from by
      have := s.stepPool_bound i; omega) ((s.comps i).rank j)) : Fin s.stepPool).val = r
    exact hj
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    rw [heuristicDetRelocPreSlice nba s x i hdet, List.map_append]
    let e0 : PreEntry Q :=
      (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hjlt
    let F : PreEntry Q → PreEntry Q :=
      fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
    refine List.mem_append_left _ (List.mem_map.mpr ⟨F e0, ?_, ?_⟩)
    · exact List.mem_map.mpr ⟨e0, List.getElem_mem hjlt, rfl⟩
    · exact hentry
  have hsl_mem := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk hfrozen slF hsl_r

/-- **Rank persistence across a breakpoint step (family).** -/
lemma heuristicExistsCompRankSuccOfBreakpoint [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length,
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have hstepEq0 : s.stepCompFam (heuristicFamily nba) nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
    rfl
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 := by
    rw [hstepEq0]; rfl
  have hlen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hstepRank : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hlen).r = r := by
    have h := heuristicStepPreSliceRightRankOfEq nba s x i hstepEq0 j
    rw [h, hj]
  let e0 : PreEntry Q :=
    (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (j : ℕ)]'hlen
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have hmap_step : r
      ∈ ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F).map (·.r) := by
    refine List.mem_map.mpr ⟨F e0, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨e0, List.getElem_mem hlen, rfl⟩
    · exact hstepRank
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    by_cases hemp : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [heuristicToPreSliceOfEmpty nba s x i hbrk hemp, List.map_append]
      exact List.mem_append_left _ hmap_step
    · rw [heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hemp]
      exact hmap_step
  have hsl_mem := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk hfrozen slF hsl_r

/-- The family per-step good-regime condition at time `n`. -/
def heuristicRegimeStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k n : ℕ) (i : Fin (extSetup nba).m) : Prop :=
  k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
  ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
  ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec)
  ∧ k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).red
  ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k = k
  ∧ (∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = k)
  ∧ k < (heuristicRun nba dec σs w n).stepPool + i

/-- The family good-regime on a tail: per-step facts plus `k` green infinitely
    often. -/
def heuristicRegime [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (k t0 : ℕ) (i : Fin (extSetup nba).m) : Prop :=
  (∀ n ≥ t0, heuristicRegimeStep nba dec σs w k n i)
  ∧ (∃ᶠ n in Filter.atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green)

/-- Dec-generic `exists_source_of_filter_getElem`. -/
lemma existsSourceOfFilterGetElemDec
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q) :
    ∀ (q : ℕ) (hq : q < (ps.filter (·.s.Nonempty)).length),
      ∃ (i : ℕ) (hi : i < ps.length),
        ((ps.take i).filter (·.s.Nonempty)).length = q
        ∧ (ps.get ⟨i, hi⟩).s.Nonempty
        ∧ ps.get ⟨i, hi⟩ = (ps.filter (·.s.Nonempty)).get ⟨q, hq⟩ := by
  induction ps with
  | nil => intro q hq; simp at hq
  | cons e rest ih =>
    intro q hq
    by_cases he : e.s.Nonempty
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = e :: (rest.filter (·.s.Nonempty)) := by
        simp only [List.filter_cons, decide_eq_true_iff.mpr he, ite_eq_left]
      cases q with
      | zero =>
        refine ⟨0, by simp, by simp, he, ?_⟩
        exact (List.get_of_eq hfil ⟨0, hq⟩).symm
      | succ q' =>
        have hq0 : q' + 1 < ((e :: rest).filter (·.s.Nonempty)).length := hq
        rw [hfil, List.length_cons] at hq
        have hq' : q' < (rest.filter (·.s.Nonempty)).length := by omega
        obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q' hq'
        refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
        · rw [List.take_succ_cons, List.filter_cons_of_pos
            (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
            (decide_eq_true_iff.mpr he), List.length_cons]
          omega
        · change (e :: rest).get ⟨i + 1, _⟩
            = ((e :: rest).filter (·.s.Nonempty)).get ⟨q' + 1, hq0⟩
          rw [List.get_of_eq hfil ⟨q' + 1, hq0⟩]
          simp only [List.get_cons_succ]
          exact hentry
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr he,
          Bool.false_eq_true, ite_false]
      have hq0 : q < ((e :: rest).filter (·.s.Nonempty)).length := hq
      rw [hfil] at hq
      obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q hq
      refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
      · rw [List.take_succ_cons, List.filter_cons_of_neg
          (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
          (by
            intro hc
            rw [decide_eq_false_iff_not.mpr he] at hc
            exact Bool.false_ne_true hc)]
        omega
      · change (e :: rest).get ⟨i + 1, _⟩
          = ((e :: rest).filter (·.s.Nonempty)).get ⟨q, hq0⟩
        rw [List.get_of_eq hfil ⟨q, hq0⟩]
        simp only [List.get_cons_succ]
        exact hentry


end LeanNbadet.Determinize.GenericHeuristic
