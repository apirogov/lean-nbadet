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


end LeanNbadet.Determinize.GenericHeuristic
