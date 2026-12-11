/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Engine.Sigma

/-!
# Generic engine: pool bounds and sound analysis

Arity/pool bounds, the eventual pool bound, and the soundness analysis.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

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
