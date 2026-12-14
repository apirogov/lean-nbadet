/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.DetTransfer.Core

/-!
# Deterministic transfer: final regime and language theorem

The deterministic accepting-run transfer, the unconditional completeness
analysis, and the final family language theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- **Deterministic transfer from a rank regime.**  Green witnesses in the
rank carrier yield an accepting tracked run by finite-set pigeonhole and König's
lemma; a reachable prefix extends it to an accepting NBA run. -/
theorem heuristicDetAcceptsOfRegime [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) {r : ℕ}
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hreg : ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i)
    (hgreen : ∃ᶠ n in atTop,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1) :
    ωAcceptor.Accepts nba w := by
  classical
  obtain ⟨t0, hreg⟩ := hreg
  have hreg' : ∀ n ≥ t0 + 1, heuristicRegimeStep nba dec σs w r n i :=
    fun n hn => hreg n (by omega)
  have hsubset := heuristicDetCompRankSetSubsetIterImageSeq nba dec σs w (t0 + 1) r i
    hdet hreg'
  have hS : heuristicCompRankSet nba dec σs w (t0 + 1) i r ⊆ (extSetup nba).prt i := by
    rintro q ⟨j, -, hqj⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t0 + 1)
      (Set.mem_iUnion.mpr ⟨j, hqj⟩)
  have hfreq : ∃ᶠ d in atTop,
      (iterImageSeq nba ((extSetup nba).prt i)
        (heuristicCompRankSet nba dec σs w (t0 + 1) i r)
        (fun d => w (t0 + 1 + d)) d ∩ nba.accept).Nonempty := by
    refine (heuristicDetFrequentlyAcceptCompRankSet nba dec σs w t0 r i hdet hreg
      hgreen).mono ?_
    rintro d ⟨q, hq, hqacc⟩
    exact ⟨q, hsubset d hq, hqacc⟩
  have hD := (hobl nba i).det_region (w 0) hdet
  obtain ⟨u, hu0, -, hurun, huacc⟩ := existsAcceptingRunOfIterImageSeq nba hD hS
    (fun d => w (t0 + 1 + d)) hfreq
  obtain ⟨j, -, huj⟩ := hu0
  obtain ⟨p, hpstart, qs, hqs0, hqslen, hqsrun⟩ :=
    heuristicReachFromStartOfQs nba dec σs w (t0 + 1) huj
  let N := t0 + 1
  let v : ℕ → Q := fun n => if n ≤ N then qs n else u (n - N)
  have hv0 : v 0 = qs 0 := by simp [v, N]
  have hvN : v N = u 0 := by
    have h : v N = qs N := by simp [v]
    rw [h]
    exact hqslen
  have hvstep : ∀ n, nba.Tr (v n) (w n) (v (n + 1)) := by
    intro n
    by_cases hn : n < N
    · have h1 : n ≤ N := le_of_lt hn
      have h2 : n + 1 ≤ N := Nat.succ_le_of_lt hn
      have hvn : v n = qs n := by simp [v, h1]
      have hvn1 : v (n + 1) = qs (n + 1) := by simp [v, h2]
      rw [hvn, hvn1]
      exact hqsrun n hn
    · by_cases hnN : n = N
      · subst n
        have h2 : ¬ N + 1 ≤ N := by omega
        have hvn1 : v (N + 1) = u (N + 1 - N) := by simp [v, h2]
        rw [hvN, hvn1, show N + 1 - N = 1 from by omega]
        simpa [N, Nat.add_comm] using hurun 0
      · have hgt : N < n := by omega
        have h1 : ¬ n ≤ N := by omega
        have h2 : ¬ n + 1 ≤ N := by omega
        have hvn : v n = u (n - N) := by simp [v, h1]
        have hvn1 : v (n + 1) = u (n + 1 - N) := by simp [v, h2]
        rw [hvn, hvn1, show n + 1 - N = (n - N) + 1 from by omega]
        have h := hurun (n - N)
        simpa [N, show t0 + 1 + (n - (t0 + 1)) = n from by omega] using h
  refine ⟨v, ⟨?_, hvstep⟩, ?_⟩
  · change v 0 ∈ nba.start
    rw [hv0, hqs0]
    exact hpstart
  · rw [Filter.frequently_atTop] at huacc ⊢
    intro M
    obtain ⟨d, hdM, hdacc⟩ := huacc M
    refine ⟨N + d, by omega, ?_⟩
    change v (N + d) ∈ nba.accept
    by_cases hd0 : d = 0
    · subst d
      rw [Nat.add_zero, hvN]
      exact hdacc
    · have hnot : ¬ N + d ≤ N := by omega
      simp only [v, hnot, Nat.add_sub_cancel_left]
      exact hdacc


/-- **Old-rank deterministic completeness transfer.** -/
theorem heuristicDetTailCompleteTransferFamOld [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hgreen_old : ∀ T : ℕ, ∃ n ≥ T,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ r < (heuristicRun nba dec σs w n).poolSize) :
    ωAcceptor.Accepts nba w := by
  have hreg := heuristicDetRegimeOfTailCompleteFamOld nba dec σs w i j r hdet hT hgreen_old
  exact heuristicDetAcceptsOfRegime nba dec σs w i hdet hreg hT.2.2.1


/-- A pruned rank slot has a successor component rank equal to its normalized
rank, without any old-rank or frozenness assumption. -/
lemma heuristicFinalCompExistsRankShiftOfSlice [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {r : ℕ}
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = r)) :
    ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val =
        rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r := by
  classical
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let g : Fin (σm.grpMax + 1) :=
    ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩
  have har : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = σm.grpMax + 1 :=
    finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  let j : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨g.val, by rw [har]; exact g.isLt⟩
  have hmr := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm j g.isLt
  have hmerged : (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g).r = r := by
    apply mergedEntry_rank_eq_of_member σm hk_le kSlot
    rw [List.get_eq_getElem] at hslot
    exact hslot
  refine ⟨j, ?_⟩
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).r = _
  have hge : (⟨(j : ℕ), g.isLt⟩ : Fin (σm.grpMax + 1)) = g := Fin.ext rfl
  rw [hmr, hge, hmerged]


/-- Strict growth of a normalized rank count when all normalized old values and
the normalized boundary value survive below the cut. -/
lemma rankShiftLtOfImage {L L' : List ℕ} (hnod : L.Nodup) (hnod' : L'.Nodup)
    {r : ℕ} (hr : r ∈ L) (hKr : rankShift L r < r)
    (hsub : ∀ v ∈ L, rankShift L v < r → rankShift L v ∈ L') :
    rankShift L r < rankShift L' r := by
  classical
  let A := L.filter (· < r)
  let B := L'.filter (· < r)
  have hAB : A.toFinset.image (rankShift L) ⊆ B.toFinset := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨v, hvA, rfl⟩ := hm
    have hvL : v ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hvA)).1
    have hvr : v < r := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hvA)).2
    have hlt : rankShift L v < r :=
      lt_of_le_of_lt (rankShift_le_self_of_nodup hnod v) hvr
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hsub v hvL hlt, decide_eq_true hlt⟩
  have hnot : rankShift L r ∉ A.toFinset.image (rankShift L) := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨v, hvA, heq⟩ := hm
    have hvL : v ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hvA)).1
    have hvr : v < r := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hvA)).2
    have hlt : rankShift L v < rankShift L r := (rankShift_lt_iff_of_mem hvL hr).mpr hvr
    exact (ne_of_lt hlt) heq
  have hmem : rankShift L r ∈ B.toFinset := by
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hsub r hr hKr, decide_eq_true hKr⟩
  have hproper : A.toFinset.image (rankShift L) ⊂ B.toFinset := by
    refine ssubset_iff_subset_ne.mpr ⟨hAB, ?_⟩
    intro heq
    exact hnot (by rw [heq]; exact hmem)
  have hinj : Set.InjOn (rankShift L) ↑A.toFinset := by
    intro a ha b hb hab
    have haL : a ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hbL : b ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    exact rankShift_inj_of_mem haL hbL hab
  have hcard := Finset.card_lt_card hproper
  rw [Finset.card_image_of_injOn hinj,
    List.toFinset_card_of_nodup (hnod.filter _),
    List.toFinset_card_of_nodup (hnod'.filter _)] at hcard
  simpa only [rankShift, A, B] using hcard


/-- The normalized rank of a merged boundary strictly increases the frozen
count when it lies below the cut and the next step has no smaller events. -/
lemma heuristicFrozenCountLtOfNormalizedRank [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (xstep xnext : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {r : ℕ}
    (hr : r ∈ s.allRanksFam (heuristicFamily nba) nba xstep dec σs)
    (hKr : rankShift (s.allRanksFam (heuristicFamily nba) nba xstep dec σs) r < r)
    (hK' : r ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).mKFam
      (heuristicFamily nba) nba xnext dec)
    (hnotEv' : ∀ v : ℕ, v < r →
      v ∉ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).eventsFam
        (heuristicFamily nba) nba xnext dec) :
    rankShift (s.allRanksFam (heuristicFamily nba) nba xstep dec σs) r <
      rankShift ((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
        (heuristicFamily nba) nba xnext dec σs) r := by
  classical
  let L := s.allRanksFam (heuristicFamily nba) nba xstep dec σs
  let L' := (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
    (heuristicFamily nba) nba xnext dec σs
  apply rankShiftLtOfImage (RawState.allRanksFam_nodup (heuristicFamily nba) nba s xstep dec σs)
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs) hr hKr
  intro v hvL hvlt
  obtain ⟨i, g, hrank⟩ := heuristicAllRanksMemFinalRank nba s xstep dec σs hvL
  have hmem : (((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).comps i).rank g).val
      ∈ L' := by
    exact heuristicCompRankMemAllRanks nba
      (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs i hK' hnotEv' g
      (by simpa only [RawState.finalStepFam, RawState.finalStepOf, hrank, L] using hvlt)
  simpa only [RawState.finalStepFam, RawState.finalStepOf, hrank, L, L'] using hmem


/-- A pruned slot's rank belongs to the global merged rank pool. -/
lemma heuristicRankMemAllRanksOfSlice [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {r : ℕ}
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = r)) :
    r ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  classical
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let g : Fin (σm.grpMax + 1) :=
    ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩
  have har : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = σm.grpMax + 1 :=
    finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  let j : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨g.val, by rw [har]; exact g.isLt⟩
  have hmr := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm j g.isLt
  have hmerged : (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g).r = r := by
    apply mergedEntry_rank_eq_of_member σm hk_le kSlot
    rw [List.get_eq_getElem] at hslot
    exact hslot
  have hmem := RawState.memAllRanksGetFam s (heuristicFamily nba) nba x dec σs i j
  have hge : (⟨(j : ℕ), g.isLt⟩ : Fin (σm.grpMax + 1)) = g := Fin.ext rfl
  rwa [hmr, hge, hmerged] at hmem


/-- **Deterministic regime, including fresh green ranks.**  Once the frozen
rank count is stable, a green rank cannot normalize below itself: that would
strictly increase the count.  The green successor therefore carries the old
rank and starts the regime. -/
theorem heuristicDetRegimeOfTailCompleteFam [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  have hmin : ∀ n ≥ T, r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec := by
    intro n hn
    exact le_mKFam_of_prioFamFaithful_ge nba _ _ _ (hT' n hn).1
  have hnotEv : ∀ n ≥ T, ∀ v : ℕ, v < r →
      v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
    intro n hn v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    have hge := hmin n hn
    omega
  obtain ⟨M, hM⟩ := heuristicFrozenCountStabilizes nba dec σs w T hmin hnotEv
  obtain ⟨n, hg, hn⟩ := (hT.2.2.1.and_eventually
    (Filter.eventually_atTop.2 ⟨max M T, fun m hm => hm⟩)).exists
  have hnM : n ≥ M := le_trans (le_max_left _ _) hn
  have hnT : n ≥ T := le_trans (le_max_right _ _) hn
  have hk_le := hmin n hnT
  obtain ⟨e, he, her, -⟩ := heuristicDetExistsSliceEntryOfGreen nba
    (heuristicRun nba dec σs w n) (w n) dec i hdet hg
  have hm : 0 < ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  obtain ⟨sl, hsl, hse⟩ := List.mem_iff_getElem.mp he
  let kSlot : Fin ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice.length := ⟨sl, hsl⟩
  have hslot : (((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice.get kSlot).r = r := by
    change (((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice[sl]'hsl).r = r
    rw [hse, her]
  have hr := heuristicRankMemAllRanksOfSlice nba (heuristicRun nba dec σs w n)
    (w n) dec σs i hm hk_le kSlot hslot
  have hex := heuristicFinalCompExistsRankShiftOfSlice nba (heuristicRun nba dec σs w n)
    (w n) dec σs i hm hk_le kSlot hslot
  have hKle := rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec σs) r
  have hK : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) r = r := by
    by_contra hne
    have hKlt : rankShift ((heuristicRun nba dec σs w n).allRanksFam
        (heuristicFamily nba) nba (w n) dec σs) r < r := by omega
    have hnext : r ≤ ((heuristicRun nba dec σs w n).finalStepFam
        (heuristicFamily nba) nba (w n) dec σs).mKFam
        (heuristicFamily nba) nba (w (n + 1)) dec := by
      rw [← heuristicRun_succ]
      exact hmin (n + 1) (by omega)
    have hnotNext : ∀ v : ℕ, v < r →
        v ∉ ((heuristicRun nba dec σs w n).finalStepFam
          (heuristicFamily nba) nba (w n) dec σs).eventsFam
          (heuristicFamily nba) nba (w (n + 1)) dec := by
      intro v hv
      rw [← heuristicRun_succ]
      exact hnotEv (n + 1) (by omega) v hv
    have hstrict := heuristicFrozenCountLtOfNormalizedRank nba
      (heuristicRun nba dec σs w n) (w n) (w (n + 1)) dec σs hr hKlt hnext hnotNext
    have hstable := hM n hnM
    rw [heuristicRun_succ] at hstable
    rw [← hstable] at hstrict
    exact (lt_irrefl _ hstrict)
  rw [hK] at hex
  have hex' : ∃ p : Fin ((heuristicRun nba dec σs w (n + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n + 1)).comps i).rank p).val = r := by
    rw [heuristicRun_succ]
    exact hex
  exact ⟨n + 1, heuristicRegimeFromExists nba dec σs w i r (n + 1)
    (fun m hm => hT' m (by omega)) hex'⟩


/-- **Deterministic completeness transfer.** -/
theorem heuristicDetTailCompleteTransferFam [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ωAcceptor.Accepts nba w := by
  have hreg := heuristicDetRegimeOfTailCompleteFam nba dec σs w i j r hdet hT
  exact heuristicDetAcceptsOfRegime nba dec σs w i hdet hreg hT.2.2.1


/-- A red signal in one tuple excludes the green signal of the same rank in
every tuple, including rule-specific green signals. -/
lemma heuristicSignalNotGreenOfRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i j : Fin (extSetup nba).m) {r : ℕ}
    (hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (((heuristicFamily nba).component.ruleOf j).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec j)).1 := by
  intro hgreen
  have hslice := heuristicSignalGreenMemSlice nba s x dec j hgreen
  by_cases hij : i = j
  · subst j
    have hred' : r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).red := hred
    exact ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice r).mp hred').2
      hslice
  · obtain ⟨a, ha⟩ := heuristicPruneRedRankOf
      (s.relocCompFam (heuristicFamily nba) nba x i) hred
    obtain ⟨b, hb⟩ := heuristicSliceRankRelocRank nba s x dec j hslice
    have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank a
        = (s.relocCompFam (heuristicFamily nba) nba x j).rank b := by
      apply Fin.ext
      omega
    exact (Set.disjoint_left.mp
      (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
          (fun i j hij => s.rank_disjoint i j hij)) i j hij))
      (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)


/-- **Rank zero is eventually non-red from the minimal-priority condition.**
Unlike positive ranks, this needs no settledness hypothesis: red zero excludes
green zero in every tuple and therefore emits odd priority `1`. -/
theorem heuristicZeroRedFinOfNoSmaller [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hno : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = p) :
    ∀ᶠ n in atTop,
      0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 := by
  classical
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = 1 := by
    refine hfreq.mono ?_
    intro n hred
    have hred' : 0 ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
      simpa only [heuristicSignalRedEq nba i] using hred
    have hev : 0 ∈ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      rw [RawState.eventsFam_eq, Set.mem_union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩)
    have hmk0 : (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec = 0 := by
      have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hev
      omega
    have hng : (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec ∉
        (heuristicRun nba dec σs w n).greenFam
          (heuristicFamily nba) nba (w n) dec := by
      intro hg
      rw [hmk0, RawState.greenFam_eq] at hg
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
      exact heuristicSignalNotGreenOfRed nba (heuristicRun nba dec σs w n) (w n) dec i j
        hred' hj
    rw [RawState.prioFamFaithful, ite_eq_right hng, hmk0]
  exact hno 1 (by omega) hodd


/-- **Unconditional completeness analysis:** DPA acceptance yields a family
`TailCompleteFam` witness, with rank-zero red finiteness proved directly from
red/green disjointness. -/
theorem heuristicTailCompleteOfAcceptsUnconditional [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts
      (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w) :
    ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r := by
  classical
  have hno2 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = p := by
    obtain ⟨e, heven, hefreq, hemin⟩ := hacc
    obtain ⟨r, hr⟩ := heven
    subst hr
    have hrpos : 0 < r := by
      by_contra h
      push Not at h
      have hr0 : r = 0 := by omega
      subst hr0
      obtain ⟨n, hn⟩ := hefreq.exists
      have hge : 1 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec := by
        unfold RawState.prioFamFaithful
        dsimp only
        split <;> omega
      have hn' : (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec = 0 := by
        simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun, two_mul] using hn
      omega
    intro p hp hf
    apply hemin p (by omega)
    exact hf.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun] using hn)
  exact heuristicTailCompleteOfAccepts nba dec σs w hne htotal hacc
    (fun i _ => heuristicZeroRedFinOfNoSmaller nba dec σs w i hno2)


/-- **Language correctness of the thesis-faithful per-SCC heuristic family.**
No settledness, old-rank, or per-rule transfer assumptions remain. -/
theorem heuristicDPAFam_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (analysis : ∀ i : Fin (extSetup nba).m,
      RuleAnalysis nba (extSetup nba) (heuristicFamily nba) i)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  refine heuristicDPAFam_language_of_analyses nba dec σs w ?_ ?_ ?_
  · intro hacc
    obtain ⟨u, ⟨hstart, hrun⟩, hinf⟩ := hacc
    exact heuristicSoundAnalysisAll nba analysis dec σs w hstart hrun hinf
  · intro hacc
    exact heuristicTailCompleteOfAcceptsUnconditional nba dec σs w hne htotal hacc
  · intro i j r hT
    exact (analysis i).tailComplete dec σs w j r hne htotal hT

/-! ## Concrete obligation instances for the three thesis rules

The following private lemmas discharge the structural obligations of
`RuleObligations` from the closed three-rule dispatch.  They are the only place
that mentions rule identities; the generic engine above never does. -/

private lemma ruleOb_step_Qt_of_cases (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol),
      (s.stepCompFam p nba x i).Qt = nba.setImage (s.comps i).Qt x := by
  intro s x
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp only [standardComponentRule, MComponent.step_Qt]
  · rw [RawState.stepCompFam, RawState.stepCompOf, hdet,
      deterministicComponentRule_step_Qt]
  · rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
    simp only [acceptingBreakpointComponentRule, MComponent.step_Qt]

private lemma ruleOb_reloc_Qt_subset_prt_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol), (s.relocCompFam p nba x i).Qt ⊆ σ.prt i := by
  intro s x
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _hacc⟩
  · exact relocCompFamQtSubsetPrtOfNoDeferral p nba s x i (Or.inl hstd)
  · exact relocCompFamQtSubsetPrtOfNoDeferral p nba s x i (Or.inr hdet)
  · intro q hq
    rw [RawState.relocCompFam_eq, hbrk] at hq
    simp only [acceptingBreakpointComponentRule] at hq
    by_cases hQt : (s.stepCompFam p nba x i).Qt = ∅
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt] at hq
      rcases hq with hq | hq
      · exact hq.1.2
      · exact hq.2
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt] at hq
      by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)

private lemma ruleOb_reloc_Qt_subset_step_or_wall_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (hcarrier : ∀ st : Set Q, p.store.carrier st = st)
    (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol),
      (s.relocCompFam p nba x i).Qt ⊆
        (s.stepCompFam p nba x i).Qt ∪ s.WallFam p nba x := by
  intro s x
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
      (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
    intro q hq
    rcases hq with ⟨hstep, _⟩ | hnew
    · exact Or.inl hstep
    · exact Or.inr hnew.1.1
  · rw [RawState.relocCompFam_eq, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
      (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
    intro q hq
    rcases hq with ⟨hstep, _⟩ | hnew
    · exact Or.inl hstep
    · exact Or.inr hnew.1.1
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam p nba x i).Qt = ∅
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      intro q hq
      rcases hq with hnew | hstore
      · exact Or.inr hnew.1.1
      · refine Or.inr ?_
        rw [RawState.WallFam, hcarrier]
        exact Or.inl ⟨hstore.1, Set.mem_iUnion.mpr ⟨i, hstore.2⟩⟩
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      intro q hq
      exact Or.inl hq.1

private lemma ruleOb_reloc_mem_of_mem_step_of_mem_prt_of_cases
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol) {q' : Q},
      q' ∈ (s.stepCompFam p nba x i).Qt → q' ∈ σ.prt i →
        q' ∈ (s.relocCompFam p nba x i).Qt := by
  intro s x q' hstep hprt
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
      (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam_eq, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
      (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam p nba x i).Qt = ∅
    · exact absurd hstep (by simp [hQt])
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      exact ⟨hstep, fun hqW => hqW.2 hprt⟩

private lemma ruleOb_new_mem_reloc_or_store_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol) {q : Q}, q ∈ s.SnewFam p nba x i →
      q ∈ (s.relocCompFam p nba x i).Qt ∨
        q ∈ (s.relocStateFam p nba x).store := by
  intro s x q hnew
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · left
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
      (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inr hnew
  · left
    rw [RawState.relocCompFam_eq, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
      (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inr hnew
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam p nba x i).Qt = ∅
    · left
      rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      exact Or.inl hnew
    · right
      unfold RawState.relocStateFam
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [RawState.relocCompStoreFam_eq, hbrk]
      simp only [acceptingBreakpointComponentRule]
      rw [acceptingBreakpointRelocateStore_deferred_of_nonempty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      exact Or.inr hnew

private lemma ruleOb_released_mem_reloc_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (_i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol) {q : Q},
      q ∈ ⋃ j, (s.relocCompStoreFam p nba x j).2.2 →
        ∃ j, q ∈ (s.relocCompFam p nba x j).Qt := by
  intro s x q hq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
  rcases h.ruleCases j with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.relocCompStoreFam_eq, hstd] at hj
    simp [standardComponentRule] at hj
  · rw [RawState.relocCompStoreFam_eq, hdet] at hj
    simp [deterministicComponentRule] at hj
  · exact ⟨j, RawState.relocCompFamQtOfReleased p nba s (σ.prt j) x j hbrk hj⟩

private lemma ruleOb_deferred_subset_step_or_new_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol),
      (s.relocCompStoreFam p nba x i).2.1 ⊆
        (s.stepCompFam p nba x i).Qt ∪ s.SnewFam p nba x i := by
  intro s x
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.relocCompStoreFam_eq, hstd]
    simp [standardComponentRule]
  · rw [RawState.relocCompStoreFam_eq, hdet]
    simp [deterministicComponentRule]
  · rw [RawState.relocCompStoreFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam p nba x i).Qt = ∅
    · rw [acceptingBreakpointRelocateStore_deferred_of_empty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      simp
    · rw [acceptingBreakpointRelocateStore_deferred_of_nonempty (σ.prt i)
        (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
        (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega) _ hQt]
      intro q hq
      rcases hq with hW | hnew
      · exact Or.inl hW.1
      · exact Or.inr hnew


/-- **Step pre-slice rank at a right-child index `1 + 2j`** for a rule whose
step is `MComponent.step`. -/
private lemma stepPreSliceRightRankOfEq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m)
    (hstepEq0 : s.stepCompFam p nba x i
      = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool
          (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i))
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam p nba x i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam p nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [hstepEq0]; rfl]
          have := j.isLt; omega)).r
      = ((s.comps i).rank j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstepEq : s.stepCompFam (p) nba x i = stepC := by
    dsimp only [stepC]
    exact hstepEq0
  have harity : (s.stepCompFam (p) nba x i).arity = (s.comps i).arity * 2 := by
    rw [hstepEq]; rfl
  have hlenStep : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (p) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hlenC : 1 + 2 * (j : ℕ) < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 1 + 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt; omega
  have hvalStep : (s.stepCompFam (p) nba x i).toPreSlice[
        1 + 2 * (j : ℕ)]'hlenStep
      = stepC.toPreSlice[1 + 2 * (j : ℕ)]'hlenC := by
    have hsome1 := List.getElem?_eq_getElem hlenStep
    have hsome2 := List.getElem?_eq_getElem hlenC
    have hpreS : (s.stepCompFam (p) nba x i).toPreSlice[1 + 2 * (j : ℕ)]?
        = stepC.toPreSlice[1 + 2 * (j : ℕ)]? := by rw [hstepEq]
    have : some ((s.stepCompFam (p) nba x i).toPreSlice[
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



/-- Pre-slice of a standard relocation, for an explicit rule family. -/
private lemma standardRelocPreSliceOfRule (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hstd : p.component.ruleOf j = standardComponentRule) :
    (s.relocCompFam p nba x j).toPreSlice
      = (s.stepCompFam p nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam p nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam p nba x j, s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam_eq, hstd]
  simp only [standardComponentRule]
  rw [toPreSlice_standardRelocate]

private lemma ruleOb_step_rank_mem_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol) (j : Fin (s.comps i).arity),
      ((s.comps i).rank j).val ∈ (s.stepCompFam p nba x i).toPreSlice.map (·.r) := by
  intro s x j
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · have hstepEq : s.stepCompFam p nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
      rfl
    have hrank := stepPreSliceRightRankOfEq nba σ p s x i hstepEq j
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hrank⟩
  · have hstep : s.stepCompFam p nba x i
        = (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
            (s.comps i) x (s.offset i) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, hdet]
    let detC := (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    have hpre : (s.stepCompFam p nba x i).toPreSlice
        = detC.toPreSlice := congrArg MComponent.toPreSlice hstep
    have hlen : j.val < (s.stepCompFam p nba x i).toPreSlice.length := by
      rw [hpre]
      simp only [detC, deterministicComponentRule, MComponent.toPreSlice_length]
      exact j.isLt
    have hlen0 : j.val < detC.toPreSlice.length := by
      rw [← hpre]; exact hlen
    have hentry : ((s.stepCompFam p nba x i).toPreSlice[j]'hlen).r
        = ((s.comps i).rank j : ℕ) := by
      have hentry_eq : ((s.stepCompFam p nba x i).toPreSlice[j]'hlen)
          = detC.toPreSlice[j]'hlen0 := List.getElem_of_eq hpre hlen
      rw [hentry_eq]
      exact congrArg PreEntry.r (detStep_entry nba (s.comps i) x (s.offset i) s.stepPool
        (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) j)
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hentry⟩
  · have hstepEq : s.stepCompFam p nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
      rfl
    have hrank := stepPreSliceRightRankOfEq nba σ p s x i hstepEq j
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, hrank⟩

private lemma ruleOb_reloc_rank_mem_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol) (j : Fin (s.comps i).arity),
      ((s.comps i).rank j).val ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r) := by
  intro s x j
  have hstep := ruleOb_step_rank_mem_of_cases nba σ p h i s x j
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [standardRelocPreSliceOfRule nba σ p s x i hstd, List.map_append]
    exact List.mem_append_left _
      (mem_map_rank_removeWrong _ (s.WiFam p nba x i) hstep)
  · rw [detRelocPreSliceOfRule p nba s x i hdet, List.map_append]
    exact List.mem_append_left _
      (mem_map_rank_removeWrong _ (s.WiFam p nba x i) hstep)
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    unfold acceptingBreakpointRelocateStore
    by_cases hQt : (s.stepCompFam p nba x i).Qt = ∅
    · rw [dite_eq_left hQt, toPreSlice_standardRelocate, List.map_append]
      exact List.mem_append_left _
        (mem_map_rank_removeWrong _ (s.WiFam p nba x i) hstep)
    · rw [dite_eq_right hQt, toPreSlice_removeWrong]
      exact mem_map_rank_removeWrong _ (s.WiFam p nba x i) hstep

private lemma ruleOb_red_signal_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (pr : PruneResult Q), (((p.component.ruleOf i).signals nba pr).2) = pr.red := by
  intro pr
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [hstd, standardComponentRule]
  · rw [hdet, deterministicComponentRule]
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule]

private lemma ruleOb_green_signal_mem_slice_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ [Fintype Q] (s : RawState Q σ) (x : Symbol)
      (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ},
      r ∈ (((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1) →
        r ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r) := by
  intro _ s x dec r hr
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [hstd, standardComponentRule] at hr
    exact ((green_iff_in_slice_and_ranksAtEmpty _ r).mp hr).1
  · rw [hdet, deterministicComponentRule] at hr
    obtain ⟨e, he, her, -⟩ := hr
    exact List.mem_map.mpr ⟨e, he, her⟩
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule] at hr
    obtain ⟨e, he, her, -⟩ := hr
    exact List.mem_map.mpr ⟨e, he, her⟩

private lemma ruleOb_signal_bounded_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ [Fintype Q] (s : RawState Q σ) (x : Symbol)
      (dec : ∀ t : Set Q, Decidable t.Nonempty) (r : ℕ),
      r ∈ (((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1) ∨
        r ∈ (((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).2) →
        r < s.stepPool + σ.m := by
  intro _ s x dec r hr
  have hinput : r ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r) →
      r < s.stepPool + σ.m := by
    intro hr'
    obtain ⟨e, he, her⟩ := List.mem_map.mp hr'
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
    have hk' : k < (s.relocCompFam p nba x i).arity := by
      have hlen := MComponent.toPreSlice_length (s.relocCompFam p nba x i)
      omega
    have hlt : e.r < s.stepPool + σ.m := by
      rw [← hek, toPreSlice_getElem]
      exact ((s.relocCompFam p nba x i).rank ⟨k, hk'⟩).isLt
    simpa [← her] using hlt
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [hstd] at hr
    simp only [standardComponentRule] at hr
    rcases hr with hg | hred
    · exact hinput (prune_green_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hg))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · rw [hdet] at hr
    simp only [deterministicComponentRule] at hr
    rcases hr with hg | hred
    · obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · rw [hbrk] at hr
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule] at hr
    rcases hr with hg | hred
    · obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))

private lemma ruleOb_det_region_of_cases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (h : AdmissibleRuleCases nba σ p) (i : Fin σ.m) :
    ∀ (_x : Symbol), p.component.ruleOf i = deterministicComponentRule →
      DeterministicOnIn nba (σ.prt i) := by
  intro x hdet
  exact AdmissibleRuleCases.detOnIn h x hdet

/-- The standard-rule relocation stays in the stepped tuple or the wall, without
    a store-carrier hypothesis (the empty store has no carrier contribution). -/
private lemma ruleOb_reloc_Qt_subset_step_or_wall_of_standard
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (hstd : ∀ i : Fin σ.m, p.component.ruleOf i = standardComponentRule)
    (i : Fin σ.m) :
    ∀ (s : RawState Q σ) (x : Symbol),
      (s.relocCompFam p nba x i).Qt ⊆
        (s.stepCompFam p nba x i).Qt ∪ s.WallFam p nba x := by
  intro s x
  rw [RawState.relocCompFam_eq, hstd i]
  simp only [standardComponentRule]
  rw [standardRelocate_Qt (s.stepCompFam p nba x i) (s.WiFam p nba x i)
    (s.SnewFam p nba x i) (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
  intro q hq
  rcases hq with ⟨hstep, _⟩ | hnew
  · exact Or.inl hstep
  · exact Or.inr hnew.1.1

/-- The structural obligations of an all-standard family, including the empty
    (no-buffer) store, where the store-carrier hypothesis of the three-rule
    constructor does not apply. -/
theorem ruleObligationsOfStandard (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ)
    (hstd : ∀ i : Fin σ.m, p.component.ruleOf i = standardComponentRule) :
    ∀ i : Fin σ.m, RuleObligations nba σ p i := by
  have hrules : AdmissibleRuleCases nba σ p := ⟨fun i => Or.inl (hstd i)⟩
  intro i
  exact
    { step_Qt := ruleOb_step_Qt_of_cases nba σ p hrules i
      reloc_Qt_subset_prt := ruleOb_reloc_Qt_subset_prt_of_cases nba σ p hrules i
      reloc_Qt_subset_step_or_wall :=
        ruleOb_reloc_Qt_subset_step_or_wall_of_standard nba σ p hstd i
      reloc_mem_of_mem_step_of_mem_prt :=
        ruleOb_reloc_mem_of_mem_step_of_mem_prt_of_cases nba σ p hrules i
      new_mem_reloc_or_store := ruleOb_new_mem_reloc_or_store_of_cases nba σ p hrules i
      released_mem_reloc := ruleOb_released_mem_reloc_of_cases nba σ p hrules i
      deferred_subset_step_or_new := ruleOb_deferred_subset_step_or_new_of_cases nba σ p hrules i
      step_rank_mem := ruleOb_step_rank_mem_of_cases nba σ p hrules i
      reloc_rank_mem := ruleOb_reloc_rank_mem_of_cases nba σ p hrules i
      red_signal := ruleOb_red_signal_of_cases nba σ p hrules i
      green_signal_mem_slice := ruleOb_green_signal_mem_slice_of_cases nba σ p hrules i
      signal_bounded := ruleOb_signal_bounded_of_cases nba σ p hrules i
      det_region := ruleOb_det_region_of_cases nba σ p hrules i }

/-- The structural obligations of the three thesis rules. -/
theorem ruleObligationsOfCases (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (h : AdmissibleRuleCases nba σ p)
    (hcarrier : ∀ st : Set Q, p.store.carrier st = st) :
    ∀ i : Fin σ.m, RuleObligations nba σ p i := by
  intro i
  exact
    { step_Qt := ruleOb_step_Qt_of_cases nba σ p h i
      reloc_Qt_subset_prt := ruleOb_reloc_Qt_subset_prt_of_cases nba σ p h i
      reloc_Qt_subset_step_or_wall :=
        ruleOb_reloc_Qt_subset_step_or_wall_of_cases nba σ p h hcarrier i
      reloc_mem_of_mem_step_of_mem_prt :=
        ruleOb_reloc_mem_of_mem_step_of_mem_prt_of_cases nba σ p h i
      new_mem_reloc_or_store := ruleOb_new_mem_reloc_or_store_of_cases nba σ p h i
      released_mem_reloc := ruleOb_released_mem_reloc_of_cases nba σ p h i
      deferred_subset_step_or_new := ruleOb_deferred_subset_step_or_new_of_cases nba σ p h i
      step_rank_mem := ruleOb_step_rank_mem_of_cases nba σ p h i
      reloc_rank_mem := ruleOb_reloc_rank_mem_of_cases nba σ p h i
      red_signal := ruleOb_red_signal_of_cases nba σ p h i
      green_signal_mem_slice := ruleOb_green_signal_mem_slice_of_cases nba σ p h i
      signal_bounded := ruleOb_signal_bounded_of_cases nba σ p h i
      det_region := ruleOb_det_region_of_cases nba σ p h i }

/-- The per-rule analyses of the three thesis rules. -/
theorem ruleAnalysisOfCases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (hSCC : SCCPreserving nba σ) (hrules : AdmissibleRuleCases nba σ p)
    (hobl : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (hfacts : FamilyFacts nba σ p) : ∀ i : Fin σ.m, RuleAnalysis nba σ p i := by
  let hdata : HeuristicData Q Symbol nba :=
    { σ := σ, p := p, scc := hSCC, obligations := hobl, facts := hfacts }
  intro i
  refine ⟨?_, ?_⟩
  · intro _ dec σs w u N hstart hrun hinf hprt
    rcases hrules.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, hacc⟩
    · have htrack := heuristicRunTrackedFromOfMemPrt (heuristicData := hdata) nba
        dec σs w i N (Or.inr hstd) hstart hrun hprt
      exact ⟨N + 1, heuristicSoundAnalysisOfStandard (heuristicData := hdata) nba
        dec σs w i (N + 1) hstart hrun hinf (fun n hn => hprt n (by omega)) hstd htrack⟩
    · exact ⟨N + 1, heuristicDetTailSoundFamOfSettles (heuristicData := hdata) nba
        dec σs w i N hdet hstart hrun hinf hprt⟩
    · exact heuristicBreakpointTailSoundFamOfSettlesAcc (heuristicData := hdata) nba
        dec σs w i N hbrk hacc hstart hrun hinf hprt
  · intro _ dec σs w j r hne htotal hT
    rcases hrules.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, hacc⟩
    · exact heuristicTailCompleteTransferFam (heuristicData := hdata) nba dec σs w
        hne i hstd j r hT
    · exact heuristicDetTailCompleteTransferFam (heuristicData := hdata) nba dec σs w
        i j r hdet hT
    · exact heuristicBreakpointTailCompleteTransferFam (heuristicData := hdata) nba
        dec σs w i j r hbrk hacc htotal hT

/-- Store facts of a background-store family from the obligations. -/
theorem backgroundFamilyFactsOfObligations (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (hSCC : SCCPreserving nba σ) (hobl : ∀ i : Fin σ.m, RuleObligations nba σ p i)
    (hstore : p.store = backgroundStoreRule (Set.univ : Set Q)) :
    FamilyFacts nba σ p := by
  refine
    { init_tracked := initFam_tracked_of_store nba hstore
      tracked_step := ?_
      reach := ?_
      step_eq_image := ?_
      carrier_eq := ?_ }
  · intro _ dec σs w n q q' hq htr
    simpa only [RawState.runFam_succ] using
      trackedStepOfObligations nba hSCC hobl hstore _ (w n) dec σs hq htr
  · intro _ dec σs w n q hq
    exact heuristicTrackedRunReach nba p hobl hstore dec σs w n hq
  · intro _ dec σs w n
    simp only [RawState.stepStoreFam, RawState.stepStoreOf, hstore,
      backgroundStoreRule_step, Set.inter_univ]
  · intro _ dec σs w n
    rw [hstore]
    rfl

/-- Admissibility from the closed rule dispatch, given the store facts. -/
theorem admissibleFamilyOfCasesOfFacts (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (hSCC : SCCPreserving nba σ) (hrules : AdmissibleRuleCases nba σ p)
    (hcarrier : ∀ st : Set Q, p.store.carrier st = st)
    (hfacts : FamilyFacts nba σ p) : AdmissibleFamily nba σ p :=
  let hobl := ruleObligationsOfCases nba σ p hrules hcarrier
  { toFamilyFacts := hfacts
    rules := hobl
    analysis := ruleAnalysisOfCases nba σ p hSCC hrules hobl hfacts }

/-- Admissibility of a background-store family from the closed rule dispatch. -/
theorem admissibleFamilyOfCases (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (hSCC : SCCPreserving nba σ) (hrules : AdmissibleRuleCases nba σ p)
    (hstore : p.store = backgroundStoreRule (Set.univ : Set Q)) :
    AdmissibleFamily nba σ p :=
  let hcarrier := carrier_eq_of_backgroundStore σ hstore
  let hobl := ruleObligationsOfCases nba σ p hrules hcarrier
  let hfacts := backgroundFamilyFactsOfObligations nba σ p hSCC hobl hstore
  { toFamilyFacts := hfacts
    rules := hobl
    analysis := ruleAnalysisOfCases nba σ p hSCC hrules hobl hfacts }


end LeanNbadet.Determinize.GenericHeuristic
