/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono
public import LeanNbadet.Determinize.Modular.ProfileMonoKNeverRed

/-!
# Generic heuristic family: RankStabilization

Setup-generic continuation of the per-SCC heuristic-family development,
parameterized by `HeuristicData` and importing the previous generic stage.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}




/-- **Left-child group bound (given nonempty right child).** -/
lemma heuristicLeftChildGroupLeMhpsiFOfNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    ∃ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g ∧
      (g : ℕ) ≤ (heuristicMhpsiF nba s x dec σs i hstd p hneP : ℕ) := by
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
  have hne_rc := hneP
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


/-- **Left-child `rank ≥ k` seam (family):** for an accepting successor
    `q ∈ leftChild p` (with weakened right child nonempty) and `rank p ≥ k`,
    the successor profile is `profileLEk k`-dominated by the source profile. -/
lemma heuristicMhpsiF_profileLEk_ge_leftChild [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i) :
    profileLEk k
      (RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  obtain ⟨g, hqmem, hgle⟩ :=
    heuristicLeftChildGroupLeMhpsiFOfNonempty nba s x dec σs i hstd p hneP q hq hqW
  have hsub := heuristicMhpsiF_subset nba s x dec σs i hstd p hneP
  have hneP' := hneP
  obtain ⟨elem, helem⟩ := hneP'
  have helem_set : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      (heuristicMhpsiF nba s x dec σs i hstd p hneP) := hsub helem
  have helem_qt : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k
    helem_qt hqt (heuristicMhpsiF nba s x dec σs i hstd p hneP) helem_set g hqmem hgle
  have helem_prof : RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        elem helem_qt
      = RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneP) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      elem helem_qt (heuristicMhpsiF nba s x dec σs i hstd p hneP) helem_set
  rw [helem_prof] at hmono
  exact profileLEk_trans k hmono
    (heuristicMhpsiF_profileLEk_ge nba s x dec σs i hstd hk kdom hdense dlt p hneP hge)

/-- **Step pre-slice rank at a left-child index `2j`.** -/
lemma heuristicStepPreSliceLeftRank (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
        by
          rw [MComponent.toPreSlice_length]
          rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
              = (s.comps i).arity * 2 from by
            rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
            simp [MComponent.step]]
          have := j.isLt; omega)).r
      = s.poolSize + s.offset i + (j : ℕ) := by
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
  have hlenStep : 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hlenC : 2 * (j : ℕ) < stepC.toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    change 2 * (j : ℕ) < (s.comps i).arity * 2
    have := j.isLt; omega
  have hvalStep : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ)]'hlenStep
      = stepC.toPreSlice[2 * (j : ℕ)]'hlenC := by
    have hsome1 := List.getElem?_eq_getElem hlenStep
    have hsome2 := List.getElem?_eq_getElem hlenC
    have hpreS : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]?
        = stepC.toPreSlice[2 * (j : ℕ)]? := by rw [hstepEq]
    have : some ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
          2 * (j : ℕ)]'hlenStep)
        = some (stepC.toPreSlice[2 * (j : ℕ)]'hlenC) := by
      rw [← hsome1, hpreS, hsome2]
    exact Option.some.inj this
  rw [hvalStep, toPreSlice_getElem]
  dsimp only [stepC]
  change ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
    ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).val
    = s.poolSize + s.offset i + (j : ℕ)
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) := by
    have hprod := MComponent.stepSplit_eq_prod (s.comps i) (j : ℕ) j.isLt ⟨0, by omega⟩
    have hfin : (⟨(⟨0, by omega⟩ : Fin 2).val + 2 * (j : ℕ),
        by have := j.isLt; omega⟩ : Fin ((s.comps i).arity * 2))
        = ⟨2 * (j : ℕ), by have := j.isLt; omega⟩ := by
      apply Fin.ext; simp
    rwa [hfin] at hprod
  have hvalL : ((s.comps i).stepSplit
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    simp [hsplit]
  have hp1 : ((s.comps i).stepSplit
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
    rw [hsplit]
  unfold MComponent.stepRank
  rw [ite_eq_left hvalL]
  change s.poolSize + s.offset i
    + (((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 : ℕ)
    = s.poolSize + s.offset i + (j : ℕ)
  rw [hp1]

/-- **Exact relocated entry at a left-child index `2j` (family).** -/
lemma heuristicRelocEntryLeft (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity) :
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.leftChild nba (s.comps i) j x
            \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hhlen : 2 * (j : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hset : ((s.relocCompFam (heuristicFamily nba) nba x i).sets
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩)
      = MComponent.leftChild nba (s.comps i) j x
          \ s.WiFam (heuristicFamily nba) nba x i := by
    have h := heuristicRelocSetLeft nba s x i hstd j hhlen
    have hget := toPreSlice_getElem (s.relocCompFam (heuristicFamily nba) nba x i)
      (2 * (j : ℕ)) hhlen
    have h2 := congrArg PreEntry.s hget
    exact h2.symm.trans h
  rw [hset]
  have hrankEq : ((s.relocCompFam (heuristicFamily nba) nba x i).rank
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
      = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
          by
            rw [MComponent.toPreSlice_length]
            rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
                = (s.comps i).arity * 2 from by
              rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
              simp [MComponent.step]]
            have := j.isLt; omega)).r := by
    have hmstep : 2 * (j : ℕ) < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [show (s.stepCompFam (heuristicFamily nba) nba x i).arity
          = (s.comps i).arity * 2 from by
        rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
        simp [MComponent.step]]
      have := j.isLt; omega
    calc ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
            by rw [MComponent.toPreSlice_length]; exact hpos)).r :=
          (congrArg PreEntry.r (toPreSlice_getElem (s.relocCompFam (heuristicFamily nba)
            nba x i) (2 * (j : ℕ))
            (by rw [MComponent.toPreSlice_length]; exact hpos))).symm
      _ = ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'(
            by rw [MComponent.toPreSlice_length]; exact hmstep)).r :=
          heuristicStandardRelocPreSliceRank nba s x i hstd (2 * (j : ℕ)) hmstep _
  rw [hrankEq]
  simp only [PreEntry.mk.injEq]
  exact ⟨trivial, heuristicStepPreSliceLeftRank nba s x i hstd j⟩

/-- **Survivor position of the weakened left child (family).** -/
lemma heuristicLeftChildSurvivorPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
        = (MComponent.leftChild nba (s.comps i) p x
            \ s.WiFam (heuristicFamily nba) nba x i) ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
        ≤ s.poolSize + s.offset i + (p : ℕ) := by
  have hpos : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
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
  have hentry := heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q)
      ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [← hentry]; exact List.getElem_mem _
  obtain ⟨e', he', hset, hrank⟩ := nonempty_entry_survives_prune_rank_le
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) he_mem hne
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

/-- Family `mlpsiR`: the merge-spec group of the surviving weakened left child. -/
noncomputable def heuristicMlpsiR [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grpMax
      + 1) :=
  ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
    ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp_le_grpMax
        _)⟩

/-- The merge-spec group value of `heuristicMlpsiR`. -/
@[simp] lemma heuristicMlpsiR_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiR nba s x dec σs i hstd p hne : ℕ)
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
        ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩ := rfl

/-- The `finalCompCFam`-typed left-child ψ-group. -/
noncomputable def heuristicMlpsiF [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
  Fin.cast (finalCompCFam_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).symm
    (heuristicMlpsiR nba s x dec σs i hstd p hne)

/-- The value of `heuristicMlpsiF` is the merge-spec group value of
    `heuristicMlpsiR`. -/
@[simp] lemma heuristicMlpsiF_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = (heuristicMlpsiR nba s x dec σs i hstd p hne).val := rfl

/-- **The weakened left child lies in the `mlpsiF` group.** -/
lemma heuristicMlpsiF_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i)
      ⊆ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
          (heuristicMlpsiF nba s x dec σs i hstd p hne) := by
  intro q hq
  set hsp := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1) :=
    heuristicMlpsiR nba s x dec σs i hstd p hne with hg0
  have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      hsp.choose]'hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (heuristicMlpsiR_val nba s x dec σs i hstd p hne).symm
  have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [heuristicMlpsiF_val, hg0]

/-- **The merged rank at `heuristicMlpsiF p` is `≤` the left-child fresh rank
    `poolSize + offset + p`.** -/
lemma heuristicMlpsiF_rank_le' [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      ≤ s.poolSize + s.offset i + (p : ℕ) := by
  set hsp := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    heuristicMlpsiR nba s x dec σs i hstd p hne with hg0
  have htop : (heuristicMlpsiF nba s x dec σs i hstd p hne).val < σm.grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact (heuristicMlpsiF nba s x dec σs i hstd p hne).isLt
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl]
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    (heuristicMlpsiF nba s x dec σs i hstd p hne) htop]
  rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, htop⟩
      : Fin (σm.grpMax + 1)) = g0 from by
    apply Fin.ext
    rw [heuristicMlpsiF_val, hg0]]
  calc rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          hsp.choose]'hsp.choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          σm ⟨hsp.choose, hsp.choose_spec.choose⟩
          (heuristicMlpsiR nba s x dec σs i hstd p hne)
          (heuristicMlpsiR_val nba s x dec σs i hstd p hne).symm
    _ ≤ s.poolSize + s.offset i + (p : ℕ) := hsp.choose_spec.choose_spec.2

/-- **`mlpsiF` rank bound against the source rank when the right child is empty.** -/
lemma heuristicMlpsiF_rank_le_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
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
  have hposR : 2 * (p : ℕ) + 1 < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have hentryR : (ps[2 * (p : ℕ) + 1]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryRightOdd nba s x i hstd p (by omega)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p hlen2p1
  have he_empty : ¬ (ps[2 * (p : ℕ) + 1]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [heuristicRelocSetLeft nba s x i hstd p hlen2p]; exact hne
  -- the absorbing survivor
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (2 * (p : ℕ) + 1)
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  -- identify the absorbing survivor with the canonical left survivor
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    hset_L
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hpr_le : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
      ≤ ((s.comps i).rank p : ℕ) := by
    have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
      have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
      rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
        ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
    have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := rfl
    calc ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := h1
      _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
      _ = e'.r := congrArg PreEntry.r hw_eq
      _ ≤ ((s.comps i).rank p : ℕ) := he'r
  -- now bound the finalComp rank via rankShift ≤ mergedEntry ≤ pruned rank
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hne)).r from rfl]
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    heuristicMlpsiR nba s x dec σs i hstd p hne with hg0
  have htop : (heuristicMlpsiF nba s x dec σs i hstd p hne).val < σm.grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact (heuristicMlpsiF nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    (heuristicMlpsiF nba s x dec σs i hstd p hne) htop]
  rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hne).val, htop⟩
      : Fin (σm.grpMax + 1)) = g0 from by
    apply Fin.ext
    rw [heuristicMlpsiF_val, hg0]]
  calc rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMlpsiR nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r :=
        mergedEntry_rank_le_of_grp' σm ⟨aL, haL_lt⟩
          (heuristicMlpsiR nba s x dec σs i hstd p hne)
          (heuristicMlpsiR_val nba s x dec σs i hstd p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hpr_le

/-- **Left-child `≥k` seam, root branch (family).** -/
lemma heuristicMlpsiF_profileLEk_ge_root [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p
    (heuristicMlpsiF nba s x dec σs i hstd p hne)
    hpar hge (heuristicMlpsiF_rank_le_rank nba s x dec σs i hstd p hne hrc_empty)

/-- **`mlpsiF p` lies left of `mhpsiFOr q`** for `p`'s parent `q` of rank `< k`. -/
lemma heuristicMlpsiF_lt_mhpsiFOr_of_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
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
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 2 * (q : ℕ) + 1 with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity, hJp]; omega
  have hposQ : Jq < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlenP)
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd q (by simpa only [hps, hJq] using hlenQ)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- survivors and their count identifications
  have haP := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have haP_s :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose haP haP_s'
  have haQ := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose
  have haQ_s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'haQ).r
      < s.mKFam (heuristicFamily nba) nba x dec := by
    have h1 := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≤ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
      ≤ (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
    omega
  have hne_slot : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≠ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ hanchor
      ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ heq
    have hs : ((heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
        = (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose := hsingle
    omega
  have hval : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ := by
    exact (heuristicMlpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneP)
  have hvalQ : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    exact (heuristicMhpsiF_val nba s x dec σs i hstd q hneQ).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot


/-- **Left survivor's pruned rank `≤ c.rank p` when the right child is empty.** -/
lemma heuristicMlpsiFSurvivorPrunedRankLeEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      ≤ ((s.comps i).rank p : ℕ) := by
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
  have hposR : 2 * (p : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have hentryR : (ps[2 * (p : ℕ) + 1]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryRightOdd nba s x i hstd p (by omega)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p hlen2p1
  have he_empty : ¬ (ps[2 * (p : ℕ) + 1]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [heuristicRelocSetLeft nba s x i hstd p hlen2p]; exact hne
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (2 * (p : ℕ) + 1)
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
    have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
    rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
      ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
  have h1 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r
      = ((prune ps).slice[aL]'haL_ps).r := rfl
  calc ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      = ((prune ps).slice[aL]'haL_ps).r := h1
    _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
    _ = e'.r := congrArg PreEntry.r hw_eq
    _ ≤ ((s.comps i).rank p : ℕ) := he'r



/-- **Window rank bound from the left slot (family).** -/
lemma heuristicRelocWindowRankGeLeft (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 2 * (p : ℕ) < m) (hm2 : m < 2 * (q : ℕ) + 1)
    (hmlen : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ)
      ≤ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hmlen).r := by
  rcases Nat.lt_or_ge m (2 * (p : ℕ) + 1) with hlt | hge
  · -- m = 2p + 1 is impossible (m > 2p and m < 2p+1); so m ∈ (2p, 2p+1) empty
    omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · -- m = 2p+1: the right-child entry of p, rank = c.rank p
      have hm : m = 2 * (p : ℕ) + 1 := heq.symm
      subst hm
      have hposR : 2 * (p : ℕ) + 1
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
        have h2 := q.isLt
        have hpq : (p : ℕ) < (q : ℕ) :=
          RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
        omega
      have hentry := heuristicRelocEntryRightOdd nba s x i hstd p hposR
      have hlen : 2 * (p : ℕ) + 1
          < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length]; exact hposR
      have hget : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (p : ℕ) + 1]'hmlen)
          = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            2 * (p : ℕ) + 1]'hlen) := rfl
      rw [hget, hentry]
    · -- m > 2p+1: defer to the right-child window lemma
      exact heuristicRelocWindowRankGe nba s x i hstd p q hpar m hgt hm2 hmlen



/-- **`mlpsiF`-window minimality (family).** -/
lemma heuristicMlpsiF_min_window [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ∀ (k' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (heuristicMlpsiF nba s x dec σs i hstd p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val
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
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 2 * (q : ℕ) + 1 with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd q (by simpa [hps, hJq] using hlenQ)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- p's survivor count
  have haP := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose
  have haP_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlenP)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((prune ps).slice[(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose haP haP_s'
  have haQ := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose
  have haQ_s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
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
  have hget_me : ∀ (g : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i)).arity),
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r
        = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    exact heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm g (hgtop g)
  have hu_val : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hneP).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (heuristicMhpsiF nba s x dec σs i hstd q hneQ).val
        = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
            ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ :=
      (heuristicMhpsiF_val nba s x dec σs i hstd q hneQ).trans
        (heuristicMhpsiR_val nba s x dec σs i hstd q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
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
    fun j hj1 hj2 hj => heuristicRelocWindowRankGeLeft nba s x i hstd p q hpar j hj1 hj2 hj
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
      ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
            ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          heuristicMlpsiFSurvivorPrunedRankLeEmpty nba s x dec i hstd p hneP hrc_empty
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMlpsiF nba s x dec σs i hstd p hneP)).r from rfl,
    show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r from rfl]
  apply rankShift_mono
  rw [hget_me (heuristicMlpsiF nba s x dec σs i hstd p hneP), hget_me k']
  exact le_trans hvu hM1




/-- **Left-child rank floor (`≥ k`, family).** -/
lemma heuristicMlpsiF_rank_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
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
    · have hlt : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      rw [hcons]; omega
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




/-- **Left-child `≥k` seam, `parent < k` branch (RC-empty, family).** -/
lemma heuristicMlpsiF_profileLEk_ge_parent [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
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
    fun j hj => heuristicMhpsiFOr_parent nba s x dec σs i hstd (by
      have h := s.stepPool_bound i
      omega) hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this; omega
  have hu_lt : (heuristicMlpsiF nba s x dec σs i hstd p hneP).val
      < (heuristicMhpsiFOr nba s x dec σs i hstd dflt q).val :=
    heuristicMlpsiF_lt_mhpsiFOr_of_parent nba s x dec σs i hstd hk kdom dflt p q hpar hqk hneP
  have hmin := heuristicMlpsiF_min_window nba s x dec σs i hstd kdom dflt p q hpar hqk
    hneP hrc_empty
  have hge₁ : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val :=
    heuristicMlpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge
  have hle₁ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneP)).val
        ≤ ((s.comps i).rank p : ℕ) :=
    heuristicMlpsiF_rank_le_rank nba s x dec σs i hstd p hneP hrc_empty
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p q
    (heuristicMlpsiF nba s x dec σs i hstd p hneP)
    (heuristicMhpsiFOr nba s x dec σs i hstd dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **The left-child group's slot form (family).** -/
lemma heuristicMlpsiF_slotEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMlpsiF nba s x dec σs i hstd p hne).val
      = mergeSlotMapω
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.mKFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
            (2 * (p : ℕ))).filter (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  let a := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose
  let ha := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have ha_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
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
  have hlen : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (p : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen)
  have hneP' : (ps[2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).s
      = (ps[2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps
      (toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i))
      (2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [heuristicMlpsiF_val, heuristicMlpsiR_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Left-child `≥k` seam (all branches, family).** -/
lemma heuristicMlpsiF_profileLEk_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
  obtain ⟨a0, ha0, _, _⟩ := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · -- root branch: dense-rank bound from the absorb/green-floor dichotomy
    exact heuristicMlpsiF_profileLEk_ge_root nba s x dec σs i hstd p hne hrc_empty hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact heuristicMlpsiF_profileLEk_ge_parent nba s x dec σs i hstd hk kdom hdense dlt
        p q hq.symm hqk hne hrc_empty hge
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
      let J := 2 * (p : ℕ)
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
          = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
        heuristicRelocSetLeft nba s x i hstd p (by simpa using hJ)
      have hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hne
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
      have hslot_ω : (heuristicMlpsiF nba s x dec σs i hstd p hne).val
          = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
              (·.s.Nonempty)).length :=
        heuristicMlpsiF_slotEq nba s x dec σs i hstd hm p hne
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
          p q t₀ child (heuristicMlpsiF nba s x dec σs i hstd p hne) J kdom h_inj ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm)
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (heuristicMlpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hne hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact heuristicGekRegimeAllGe nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q (heuristicMlpsiF nba s x dec σs i hstd p hne) J ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω
          hJ hJne hJp₁ hJp₂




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

set_option maxHeartbeats 2000000 in
-- The dependent profile/stabilization statements elaborate large terms, so
-- elaboration needs more heartbeats.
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

set_option maxHeartbeats 2000000 in
-- The dense-data stabilization term requires extra elaboration budget.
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

set_option maxHeartbeats 2000000 in
-- The dependent stabilization term elaborates large terms.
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

/-- **Family Step 3/4:** after the profile's `k`-cut stabilizes, the last rank
    of the cut is `≥ k` at all late times, given the event/domain/density/pool
    data and infinitely many accepting (left) visits. -/
lemma heuristicStep34 [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k i₀ : ℕ)
    (hstable : ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hk : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m ≥ i₀, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hdense : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hpool : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ m ≥ i₀, k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) := by
  intro m hm
  by_contra hcontra
  have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
    omega
  have hconst : ∀ j ≥ m,
      heuristicProfileFrom nba dec σs w i N htrack j
        = heuristicProfileFrom nba dec σs w i N htrack m := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'i₀ : i₀ ≤ j' := Nat.le_trans hm hj'
      have hstab := hstable j' hj'i₀
      have hlt_j' : kcutLast k
          (heuristicProfileFrom nba dec σs w i N htrack j') < k := by
        rw [ih]; exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt hstab hlt_j'
      rw [← hthis, ih]
  have hvis := heuristicProfileVisitsLeftChildInf nba dec σs w i N m htrack hrun hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨m', hm'_ge, _, p, hp_lc⟩ := hvis m
  have hm'i₀ : i₀ ≤ m' := Nat.le_trans hm hm'_ge
  have huW : u (N + m' + 1) ∉ (heuristicRun nba dec σs w (N + m')).WiFam
      (heuristicFamily nba) nba (w (N + m')) i := by
    intro hW
    exact hW.2 (hprt (N + m' + 1) (by omega))
  have hge_j1 : k ≤ kcutLast k
      (heuristicProfileFrom nba dec σs w i N htrack (m' + 1)) :=
    heuristicLeftVisitKcutLastGe nba dec σs w i N m' htrack hstd
      (hk m' hm'i₀) (kdom m' hm'i₀) (hdense m' hm'i₀) (hpool m' hm'i₀)
      (p := p) hp_lc huW
  rw [hconst (m' + 1) (by omega)] at hge_j1
  omega

/-- **Adjacent singleton groups below the merge threshold:** if `ps[a]` has
    rank `< K`, then the next position starts a new group, whose label is
    `grp a + 1`. -/
lemma mergeSpec_grp_succ {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {a : Fin ps.length} (ha1 : (a : ℕ) + 1 < ps.length)
    (hLa : (ps[a]'a.isLt).r < K) :
    σ.grp ⟨(a : ℕ) + 1, ha1⟩ = σ.grp a + 1 := by
  let a' : Fin ps.length := ⟨(a : ℕ) + 1, ha1⟩
  have hle : (a : ℕ) ≤ (a' : ℕ) := by simp [a']
  have hmono := σ.mono a a' hle
  have hskip : σ.grp a' ≤ σ.grp a + 1 := by
    simpa only [a'] using σ.noSkip a ha1
  have hne : a' ≠ a := by
    intro h
    have := congrArg Fin.val h
    simp only [a'] at this
    omega
  have hgrp_ne : σ.grp a' ≠ σ.grp a := by
    intro h
    have hv := σ.lt_k_single a hLa a' h
    simp only [a'] at hv
    omega
  have hlt : σ.grp a < σ.grp a' := lt_of_le_of_ne hmono (Ne.symm hgrp_ne)
  change σ.grp a' = σ.grp a + 1
  omega

/-- **Exact rank of the left survivor below `k`:** if the left survivor's
    pruned rank is `< k ≤ domRank`, it is the fresh left rank
    `poolSize + offset + p` (not a lowered green floor). -/
lemma heuristicMlpsiFSurvivorRankOfLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r < k) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      = s.poolSize + s.offset i + (p : ℕ) := by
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
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    heuristicRelocEntryLeft nba s x i hstd p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i) →
      e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose with haL
  have haL_lt := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haL_s := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  have hset_L : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    haL_s
  by_contra hcons
  have hdomc := consolidated_green_floor ps
    ⟨MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
    he_mem_L hne huniq_L
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt)
    (List.getElem_mem haL_lt) hset_L hcons
  have hlt' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r < k := by
    simpa [haL] using hlt
  have hdomc' : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r := by
    simpa [RawState.pruneCompFam] using hdomc
  omega

/-- **Exact rank of the right survivor below `k`.** -/
lemma heuristicMhpsiFSurvivorRankEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose]'
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r
      = ((s.comps i).rank p : ℕ) := by
  classical
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    heuristicMhpsiFRcSurvivorRank nba s x dec i hstd k kdom p hp hne
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  set aR := (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose with haRdef
  have haR : aR < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have haR_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = (MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i) :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.1
  obtain ⟨b, hb_len, hb_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hleft : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = e'.s := haR_s.trans he's.symm
  have hright : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb_len).s
      = e'.s := congrArg PreEntry.s hb_eq
  have hinj := prune_slice_set_injective ps hdisj aR b haR hb_len
    (by simpa [hps, RawState.pruneCompFam] using hleft.trans hright.symm)
  subst hinj
  rw [hb_eq]
  exact he'r

/-- **Parent of the left-child ψ group.** When the right sibling survives and
    the left survivor's rank is a fresh rank below the event threshold, the
    left group's parent in the final component is the right ψ position. -/
lemma heuristicMlpsiFParent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hkm : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hneR : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hLfresh : s.poolSize + s.offset i + (p : ℕ) < k) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMlpsiF nba s x dec σs i hstd p hneL)
      = some (heuristicMhpsiF nba s x dec σs i hstd p hneR) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have hlen2p1 : 2 * (p : ℕ) + 1 < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetLeft nba s x i hstd p (by simpa [hps] using hlen2p)
  have hsetR : (ps[2 * (p : ℕ) + 1]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
    heuristicRelocSetRight nba s x i hstd p (by simpa [hps] using hlen2p1)
  have hneL' : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hneL
  have hneR' : (ps[2 * (p : ℕ) + 1]'hlen2p1).s.Nonempty := by rw [hsetR]; exact hneR
  -- survivor slots and their filter counts
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose with haLdef
  have haL : aL < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose
  have haL_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).s
      = (ps[2 * (p : ℕ)]'hlen2p).s :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose_spec.1.trans
      hsetL.symm
  have hcntL : aL = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj (2 * (p : ℕ)) hlen2p hneL' aL haL haL_s
  set aR := (heuristicRightChildSurvivorPos nba s x i dec hstd p hneR).choose with haRdef
  have haR : aR < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hneR).choose_spec.choose
  have haR_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).s
      = (ps[2 * (p : ℕ) + 1]'hlen2p1).s :=
    (heuristicRightChildSurvivorPos nba s x i dec hstd p hneR).choose_spec.choose_spec.1.trans
      hsetR.symm
  have hcntR : aR = ((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj (2 * (p : ℕ) + 1) hlen2p1 hneR' aR haR haR_s
  have hAR : aR = aL + 1 := by
    rw [hcntR, hcntL]
    have htake : ps.take (2 * (p : ℕ) + 1)
        = ps.take (2 * (p : ℕ)) ++ [ps[2 * (p : ℕ)]'hlen2p] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlen2p, Option.toList_some]
    rw [htake, List.filter_append, List.length_append,
      show ([ps[2 * (p : ℕ)]'hlen2p].filter (·.s.Nonempty)).length = 1 from by
        simp [hneL']]
  -- exact survivor ranks
  have hLle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      ≤ s.poolSize + s.offset i + (p : ℕ) :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose_spec.2
  have hLlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
    lt_of_le_of_lt hLle hLfresh
  have hrankL : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      = s.poolSize + s.offset i + (p : ℕ) :=
    heuristicMlpsiFSurvivorRankOfLt nba s x dec i hstd kdom p hneL (by simpa [haLdef] using hLlt)
  have hrankR : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      = ((s.comps i).rank p : ℕ) :=
    heuristicMhpsiFSurvivorRankEq nba s x dec i hstd kdom p hp hneR
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r := by
    rw [hrankR, hrankL]
    have := ((s.comps i).rank p).isLt
    omega
  have hLK : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      < s.mKFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hLlt hkm
  have hRK : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      < s.mKFam (heuristicFamily nba) nba x dec := by
    rw [hrankR]; exact lt_of_lt_of_le hp hkm
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL with hhm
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
  have hgetL : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
            hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
      (hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL))
  have hgetR : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMhpsiF nba s x dec σs i hstd p hneR).val,
            hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)
      (hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR))
  have hvalL : (heuristicMlpsiF nba s x dec σs i hstd p hneL).val
      = σm.grp ⟨aL, haL⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hneL).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneL)
  have hvalR : (heuristicMhpsiF nba s x dec σs i hstd p hneR).val
      = σm.grp ⟨aR, haR⟩ :=
    (heuristicMhpsiF_val nba s x dec σs i hstd p hneR).trans
      (heuristicMhpsiR_val nba s x dec σs i hstd p hneR)
  have hgrp : σm.grp ⟨aR, haR⟩ = σm.grp ⟨aL, haL⟩ + 1 := by
    have ha1 : (aL : ℕ) + 1 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
      rw [← hAR]; exact haR
    have h := mergeSpec_grp_succ σm (a := ⟨aL, haL⟩) ha1 hLK
    have hidx : (⟨(aL : ℕ) + 1, ha1⟩
        : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) = ⟨aR, haR⟩ :=
      Fin.ext hAR.symm
    rwa [hidx] at h
  -- rank values at the two groups
  have hmeL : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r
      = s.poolSize + s.offset i + (p : ℕ) :=
    (mergedEntry_rank_of_lt_k (sl := ⟨aL, haL⟩) σm hrankL (by rw [← hrankL]; exact hLK))
  have hmeR : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩).r
      = ((s.comps i).rank p : ℕ) :=
    (mergedEntry_rank_of_lt_k (sl := ⟨aR, haR⟩) σm hrankR (by rw [← hrankR]; exact hRK))
  have hrankValL : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (s.poolSize + s.offset i + (p : ℕ)) := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r from rfl]
    rw [hgetL]
    rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl)]
    rw [hmeL]
  have hrankValR : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.comps i).rank p : ℕ) := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMhpsiF nba s x dec σs i hstd p hneR)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMhpsiF nba s x dec σs i hstd p hneR)).r from rfl]
    rw [hgetR]
    rw [show (⟨(heuristicMhpsiF nba s x dec σs i hstd p hneR).val,
          hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩ from
      Fin.ext (hvalR.trans rfl)]
    rw [hmeR]
  -- membership of the two raw ranks in the global pool
  have hmemL : (s.poolSize + s.offset i + (p : ℕ))
      ∈ (s.allRanksFam (heuristicFamily nba) nba x dec σs) := by
    have h := RawState.memAllRanksGetFam (s := s) (p := heuristicFamily nba) nba x dec σs i
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
    rwa [hgetL, show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl), hmeL] at h
  have hmemR : ((s.comps i).rank p : ℕ)
      ∈ (s.allRanksFam (heuristicFamily nba) nba x dec σs) := by
    have h := RawState.memAllRanksGetFam (s := s) (p := heuristicFamily nba) nba x dec σs i
      (heuristicMhpsiF nba s x dec σs i hstd p hneR)
    rwa [hgetR, show (⟨(heuristicMhpsiF nba s x dec σs i hstd p hneR).val,
          hgtop (heuristicMhpsiF nba s x dec σs i hstd p hneR)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩ from
      Fin.ext (hvalR.trans rfl), hmeR] at h
  have hltShift : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        ((s.comps i).rank p : ℕ)
      < rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (s.poolSize + s.offset i + (p : ℕ)) := by
    apply (rankShift_lt_iff_of_mem hmemR hmemL).mpr
    have := ((s.comps i).rank p).isLt
    omega
  -- assemble the parent
  change (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple.parent
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
    = some (heuristicMhpsiF nba s x dec σs i hstd p hneR)
  apply RankTuple.parent_eq_some
  · rw [hvalL, hvalR, hgrp]; omega
  · rw [Fin.lt_def, hrankValL, hrankValR]
    exact hltShift
  · intro k' h1 h2
    rw [hvalL] at h1
    rw [hvalR, hgrp] at h2
    exfalso
    omega

/-- **Path-length correspondence along a parent-preserving map.** If `f` maps
    the parent chain of every source position of rank `< k` into the parent
    chain of the target tuple, the rank profiles have the same length. -/
lemma rankProfile_length_of_parentMap {poolO poolN : ℕ} {Q : Type*}
    (c : RankTuple Q poolO) (c' : RankTuple Q poolN)
    (f : Fin c.arity → Fin c'.arity) {k : ℕ}
    (hroot : ∀ j : Fin c.arity, (c.rank j : ℕ) < k → c.parent j = none →
      c'.parent (f j) = none)
    (hpar : ∀ (j p : Fin c.arity), (c.rank j : ℕ) < k → c.parent j = some p →
      c'.parent (f j) = some (f p)) :
    ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      (c'.rankProfile (f j)).length = (c.rankProfile j).length := by
  intro j
  induction hn : (c.arity - (j : ℕ)) using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    intro hjk
    by_cases hrootj : c.parent j = none
    · rw [RankTuple.rankProfile_root c hrootj,
        RankTuple.rankProfile_root c' (hroot j hjk hrootj)]
      simp
    · obtain ⟨p, hp0⟩ := Option.ne_none_iff_exists.mp hrootj
      have hp : c.parent j = some p := hp0.symm
      have hjp : (j : ℕ) < (p : ℕ) := RankTuple.parent_right_of c hp
      have hpk : (c.rank p : ℕ) < k := by
        have := RankTuple.parent_rank_lt c hp
        omega
      rw [RankTuple.rankProfile_cons_parent c hp,
        RankTuple.rankProfile_cons_parent c' (hpar j p hjk hp), List.length_append,
        List.length_singleton, List.length_append, List.length_singleton]
      have hlt : c.arity - (p : ℕ) < n := by omega
      rw [ih (c.arity - (p : ℕ)) hlt p rfl hpk]

/-- **ψ-path length:** for a source position of rank `< k`, the `ψ` position's
    rank profile has the same length as the source rank profile. -/
lemma heuristicMhpsiFOr_rankProfile_length [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hj : ((s.comps i).rank j : ℕ) < k) :
    (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiFOr nba s x dec σs i hstd dlt j)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple j).length := by
  apply rankProfile_length_of_parentMap
    (c := (s.comps i).toRankTuple)
    (c' := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
    (f := fun j => heuristicMhpsiFOr nba s x dec σs i hstd dlt j)
  · intro j' hj' hrootj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hrootj]
    rfl
  · intro j' p hj' hparj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hparj]
    rfl
  · exact hj

/-- **Element bound along a parent-preserving map.** All ranks in the `f`-path
    of a source position of rank `< k` are `< k`, provided `f` is parent-
    preserving and rank-non-increasing on the source path. -/
lemma rankProfile_elems_lt_of_parentMap {poolO poolN : ℕ} {Q : Type*}
    (c : RankTuple Q poolO) (c' : RankTuple Q poolN)
    (f : Fin c.arity → Fin c'.arity) {k : ℕ}
    (hroot : ∀ j : Fin c.arity, (c.rank j : ℕ) < k → c.parent j = none →
      c'.parent (f j) = none)
    (hpar : ∀ (j p : Fin c.arity), (c.rank j : ℕ) < k → c.parent j = some p →
      c'.parent (f j) = some (f p))
    (hrank : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      (c'.rank (f j) : ℕ) ≤ (c.rank j : ℕ)) :
    ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ x ∈ c'.rankProfile (f j), x < k := by
  intro j
  induction hn : (c.arity - (j : ℕ)) using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    intro hjk x hx
    by_cases hrootj : c.parent j = none
    · rw [RankTuple.rankProfile_root c' (hroot j hjk hrootj), List.mem_singleton] at hx
      rw [hx]
      exact lt_of_le_of_lt (hrank j hjk) hjk
    · obtain ⟨p, hp0⟩ := Option.ne_none_iff_exists.mp hrootj
      have hp : c.parent j = some p := hp0.symm
      have hjp : (j : ℕ) < (p : ℕ) := RankTuple.parent_right_of c hp
      have hpk : (c.rank p : ℕ) < k := by
        have := RankTuple.parent_rank_lt c hp
        omega
      rw [RankTuple.rankProfile_cons_parent c' (hpar j p hjk hp)] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (c.arity - (p : ℕ)) (by omega) p rfl hpk x hx
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact lt_of_le_of_lt (hrank j hjk) hjk

/-- **ψ-path element bound:** for `rank j < k`, every rank in the `ψ` path is
    `< k`. -/
lemma heuristicMhpsiFOr_rankProfile_elems_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hj : ((s.comps i).rank j : ℕ) < k) :
    ∀ y ∈ RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
      (heuristicMhpsiFOr nba s x dec σs i hstd dlt j), y < k := by
  apply rankProfile_elems_lt_of_parentMap
    (c := (s.comps i).toRankTuple)
    (c' := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
    (f := fun j => heuristicMhpsiFOr nba s x dec σs i hstd dlt j)
  · intro j' hj' hrootj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hrootj]
    rfl
  · intro j' p hj' hparj
    have hpar := heuristicMhpsiFOr_parent nba s x dec σs i hstd hsp hk kdom dlt hj'
    rw [hpar, hparj]
    rfl
  · intro j' hj'
    have hne := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j' hj'
    rw [heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt j' hne]
    exact heuristicMhpsiF_rank_le' nba s x dec σs i hstd j' hne
  · exact hj

/-- **Cut-length contradiction:** a stable `k`-cut cannot be strictly shorter
    than a profile that is `profileLEk`-related to it on both sides and whose
    full profile has length one more than the related profile. -/
lemma kcut_length_contra {k : ℕ} {next mid base : List ℕ}
    (hstab : profileEqk k next base)
    (hnext_mid : profileLEk k next mid)
    (hmid_base : profileLEk k mid base)
    (hcutlt : kcutLast k base < k)
    (hlen : next.length = mid.length + 1)
    (hnext_full : kcut k next = next)
    (hmid_full : kcut k mid = mid) :
    False := by
  have hbase_full : kcut k base = base := kcut_eq_self_of_kcutLast_lt hcutlt
  have heq : kcut k next = kcut k mid := by
    rw [profileEqk] at hstab
    rcases hnext_mid with hlt | heq
    · rw [hstab] at hlt
      rcases hmid_base with hlt2 | heq2
      · exact absurd hlt2 (profileLT_asymm hlt)
      · rw [← heq2] at hlt
        exact absurd hlt (profileLT_irrefl _)
    · exact heq
  rw [hnext_full, hmid_full] at heq
  have hlen' := congrArg List.length heq
  rw [hlen] at hlen'
  omega

/-- **Nonempty-right left visit contradicts a stable short cut.** When the left
    survivor is a fresh rank `< k` and the right sibling survives, the accepting
    successor's profile is one rank longer than the claimer's; stability and the
    surrounding `profileLEk` chain force equality, contradiction. -/
lemma heuristicLeftVisitLengthContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    {k : ℕ}
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hstab : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hrankp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k)
    (hneR : (MComponent.rightChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
      \ (heuristicRun nba dec σs w (N + m)).WiFam
          (heuristicFamily nba) nba (w (N + m)) i).Nonempty)
    (hLfresh : (heuristicRun nba dec σs w (N + m)).poolSize
      + (heuristicRun nba dec σs w (N + m)).offset i + (p : ℕ) < k)
    (hle_next_p : Soundness.profileLEk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p))
    (hle_p_m : Soundness.profileLEk k
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (dlt : Fin ((heuristicRun nba dec σs w (N + m)).finalCompCFam
      (heuristicFamily nba) nba (w (N + m)) dec σs i).arity)
    (hl : u (N + m + 1) ∈ MComponent.leftChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉ (heuristicRun nba dec σs w (N + m)).WiFam
      (heuristicFamily nba) nba (w (N + m)) i) :
    False := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨u (N + m + 1), hl, huW⟩
  -- successor profile = mlpsiF profile
  obtain ⟨hq, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hqset : u (N + m + 1) ∈
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
        (heuristicMlpsiF nba s x dec σs i hstd p hneL)) :=
    heuristicMlpsiF_subset nba s x dec σs i hstd p hneL ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (u (N + m + 1)) hq
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneL) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
      (u (N + m + 1)) hq (heuristicMlpsiF nba s x dec σs i hstd p hneL) hqset
  have hnext_eq : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneL) := by
    rw [heq, hprof]
  -- parent and length
  have hparent := heuristicMlpsiFParent nba s x dec σs i hstd kdom hk p hrankp hneL hneR
    (by simpa only [s] using hLfresh)
  have hcons := RankTuple.rankProfile_cons_parent
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple hparent
  have hmh_eq : heuristicMhpsiF nba s x dec σs i hstd p hneR
      = heuristicMhpsiFOr nba s x dec σs i hstd dlt p :=
    (heuristicMhpsiFOr_of_nonempty nba s x dec σs i hstd dlt p hneR).symm
  have hlenψ : (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneR)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple p).length := by
    have h := heuristicMhpsiFOr_rankProfile_length nba s x dec σs i hstd hsp hk kdom dlt
      (j := p) (by simpa only [s] using hrankp)
    rwa [← hmh_eq] at h
  -- use the generic contradiction
  apply kcut_length_contra (mid := RankTuple.rankProfile (s.comps i).toRankTuple p) hstab
  · exact hle_next_p
  · exact hle_p_m
  · exact hcutlt
  · rw [hnext_eq]
    change (RankTuple.rankProfile
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
        (heuristicMlpsiF nba s x dec σs i hstd p hneL)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple p).length + 1
    rw [hcons, List.length_append, List.length_singleton, hlenψ]
  · rw [kcut_of_all_lt]
    intro y hy
    rw [hnext_eq] at hy
    change y ∈ RankTuple.rankProfile
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      (heuristicMlpsiF nba s x dec σs i hstd p hneL) at hy
    rw [hcons] at hy
    rcases List.mem_append.mp hy with hy | hy
    · have hy' : y ∈ RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt p) := by
        rwa [hmh_eq] at hy
      exact heuristicMhpsiFOr_rankProfile_elems_lt nba s x dec σs i hstd hsp hk kdom dlt
        (j := p) (by simpa only [s] using hrankp) y hy'
    · rw [List.mem_singleton] at hy
      rw [hy]
      exact lt_of_le_of_lt (heuristicMlpsiF_rank_le' nba s x dec σs i hstd p hneL)
        (by simpa only [s] using hLfresh)
  · rw [kcut_of_all_lt]
    intro y hy
    exact lt_of_le_of_lt (RankTuple.rankProfile_elems_le (s.comps i).toRankTuple p y hy)
      (by simpa only [s] using hrankp)

/-- **Cut-floor contradiction:** if the claimer's cut-last is `≥ k` and the
    `profileLEk` chain collapses to a stable cut, the tracked cut-last is
    also `≥ k`, contradicting it being `< k`. -/
lemma kcut_floor_contra {k : ℕ} {next mid base : List ℕ}
    (hstab : profileEqk k next base)
    (hnext_mid : profileLEk k next mid)
    (hmid_base : profileLEk k mid base)
    (hcutlt : kcutLast k base < k)
    (hmid_ge : k ≤ kcutLast k mid) : False := by
  have heq : kcut k next = kcut k mid := by
    rw [profileEqk] at hstab
    rcases hnext_mid with hlt | heq
    · rw [hstab] at hlt
      rcases hmid_base with hlt2 | heq2
      · exact absurd hlt2 (profileLT_asymm hlt)
      · rw [← heq2] at hlt
        exact absurd hlt (profileLT_irrefl _)
    · exact heq
  have heqm : profileEqk k mid base := by
    rw [profileEqk]
    rw [← heq]
    exact hstab
  have hlast := kcutLast_eq_of_profileEqk heqm
  omega

/-- **Claimer cut floor:** if `rank p ≥ k`, the claimer's `k`-cut-last is
    `≥ k`. -/
lemma heuristicClaimerCutLastGe (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba))
    (i : Fin (extSetup nba).m) {k : ℕ}
    (p : Fin (s.comps i).arity) (hrankp : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ kcutLast k (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hl2 := RankTuple.rankProfile_last (s.comps i).toRankTuple p
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  exact kcutLast_ge_of_exists_ge ⟨((s.comps i).rank p : ℕ),
    by rw [hys]; exact List.mem_append_right _ (List.mem_singleton_self _), hrankp⟩

/-- **`rank p ≥ k` left-visit contradiction (family).** -/
lemma heuristicLeftVisitGeContra (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba))
    (i : Fin (extSetup nba).m) {k : ℕ}
    (p : Fin (s.comps i).arity) (hrankp : k ≤ ((s.comps i).rank p : ℕ))
    {next base : List ℕ}
    (hstab : Soundness.profileEqk k next base)
    (hnext_p : Soundness.profileLEk k next
      (RankTuple.rankProfile (s.comps i).toRankTuple p))
    (hp_base : Soundness.profileLEk k
      (RankTuple.rankProfile (s.comps i).toRankTuple p) base)
    (hcutlt : kcutLast k base < k) : False :=
  kcut_floor_contra hstab hnext_p hp_base hcutlt
    (heuristicClaimerCutLastGe nba s i p hrankp)

/-- **The empty-right branch is impossible** under `rank p < k ≤ domRank`: the
    left survivor's rank would be `≤ rank p < k`, hence (by the fresh-floor
    dichotomy) the fresh rank, contradicting `≤ rank p`. -/
lemma heuristicEmptyRightContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    False := by
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose with haLdef
  have haL : aL < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose
  have hle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      ≤ ((s.comps i).rank p : ℕ) := by
    simpa [haLdef] using
      heuristicMlpsiFSurvivorPrunedRankLeEmpty nba s x dec i hstd p hneL hrc_empty
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
    lt_of_le_of_lt hle hp
  have hfresh := heuristicMlpsiFSurvivorRankOfLt nba s x dec i hstd kdom p hneL hlt
  have hfresh' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      = s.poolSize + s.offset i + (p : ℕ) := by
    simpa [haLdef] using hfresh
  have hplt : ((s.comps i).rank p : ℕ)
      < s.poolSize + s.offset i + (p : ℕ) := by
    have := ((s.comps i).rank p).isLt
    omega
  omega

/-- **Stable-cut floor contradiction (generic).** -/
lemma kcutLast_ge_stable_contra {k : ℕ} {next base : List ℕ}
    (hstab : profileEqk k next base) (hcutlt : kcutLast k base < k)
    (hge : k ≤ kcutLast k next) : False := by
  have := kcutLast_eq_of_profileEqk hstab
  omega

/-- **Left-visit successor final rank `≥ k` contradicts stability.** -/
lemma heuristicLeftVisitFinalRankGeContra [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    {m : ℕ}
    (hnext_eq : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMlpsiF nba s x dec σs i hstd p hneL))
    (hstab : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k)
    (hfinal : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val) : False := by
  apply kcutLast_ge_stable_contra hstab hcutlt
  rw [hnext_eq]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val, ?_, hfinal⟩
  have hl2 := RankTuple.rankProfile_last
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    (heuristicMlpsiF nba s x dec σs i hstd p hneL)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **If the left fresh rank is `≥ k`, the `mlpsiF` final rank is `≥ k`**
    (given `k ≤ poolSize` and density there). -/
lemma heuristicMlpsiFFinalRankGeOfFreshGe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (hpoolEq : s.poolSize = s.totalArity)
    (hpool : k ≤ s.poolSize)
    (hkm : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hfresh_ge : k ≤ s.poolSize + s.offset i + (p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val := by
  classical
  set aL := (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose with haLdef
  have haL : aL < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose
  have hle_fresh : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      ≤ s.poolSize + s.offset i + (p : ℕ) :=
    (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose_spec.2
  have hrL_ge : k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r := by
    by_contra hlt
    have hlt' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
      Nat.lt_of_not_le hlt
    have hlt'' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose]'
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneL).choose_spec.choose).r < k := by
      simpa [haLdef] using hlt'
    have heq := heuristicMlpsiFSurvivorRankOfLt nba s x dec i hstd kdom p hneL hlt''
    have heq' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
        = s.poolSize + s.offset i + (p : ℕ) := by
      simpa [haLdef] using heq
    omega
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = σm.grp ⟨aL, haL⟩ →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.mKFam (heuristicFamily nba) nba x dec
    · have hsingle := σm.lt_k_single i' hlt ⟨aL, haL⟩ hi'.symm
      have hidx : i' = ⟨aL, haL⟩ := Fin.ext hsingle.symm
      rw [hidx]; exact hrL_ge
    · exact le_trans hkm (Nat.le_of_not_lt hlt)
  have hmerged : k ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
      ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨σm.grp ⟨aL, haL⟩,
      Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ k hmem
  have hgtop : ∀ (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
            hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)
      (hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL))
  have hvalL : (heuristicMlpsiF nba s x dec σs i hstd p hneL).val = σm.grp ⟨aL, haL⟩ :=
    (heuristicMlpsiF_val nba s x dec σs i hstd p hneL).trans
      (heuristicMlpsiR_val nba s x dec σs i hstd p hneL)
  have hfinal_eq : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMlpsiF nba s x dec σs i hstd p hneL)).r from rfl]
    rw [hget_me]
    rw [show (⟨(heuristicMlpsiF nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMlpsiF nba s x dec σs i hstd p hneL)⟩ : Fin (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl)]
  rw [hfinal_eq]
  have hnoev : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem
    omega
  have hdense := heuristicAllRanksDenseBelowOfPool nba s x dec σs hpoolEq hpool hkm hnoev
  have hshift : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) k = k :=
    rankShift_eq_of_dense
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) hdense
  have hmono := rankShift_mono (ranks := s.allRanksFam (heuristicFamily nba) nba x dec σs)
    hmerged
  omega

/-- **Claimer profile domination:** a reduced-successor claimer's rank profile is
    `profileLEk k`-dominated by the tracked state's profile. -/
lemma heuristicClaimerProfileLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    {k : ℕ}
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hu : u (N + m + 1) ∈ MComponent.reducedSucc nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) :
    Soundness.profileLEk k
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)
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
    rw [MComponent.reducedSucc] at hu
    exact absurd (h_img_subset h_img_pos) hu.2
  have hq_p_mem : (c.sets p).Nonempty := by
    rw [MComponent.reducedSucc] at hu
    obtain ⟨h1, _⟩ := hu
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
  exact h_pos_mono

/-- **Left-visit contradiction under `k ≤ poolSize`.** -/
lemma heuristicLeftVisitContraOfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hpoolEq : (heuristicRun nba dec σs w (N + m)).poolSize
      = (heuristicRun nba dec σs w (N + m)).totalArity)
    (hpool : k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hstab : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      (heuristicProfileFrom nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hl : u (N + m + 1) ∈ MComponent.leftChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m)))
    (huW : u (N + m + 1) ∉ (heuristicRun nba dec σs w (N + m)).WiFam
      (heuristicFamily nba) nba (w (N + m)) i) :
    False := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have hu : u (N + m + 1) ∈ MComponent.reducedSucc nba (s.comps i) p x := hl.1
  have hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨u (N + m + 1), hl, huW⟩
  have hp_base : Soundness.profileLEk k
      (RankTuple.rankProfile (s.comps i).toRankTuple p)
      (heuristicProfileFrom nba dec σs w i N htrack m) :=
    heuristicClaimerProfileLe nba dec σs w i N m htrack hrun p hu
  by_cases hp : ((s.comps i).rank p : ℕ) < k
  · have hle_next_p : Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
      heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
        hkmin kdom p hp hu
    by_cases hneR : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
    · -- successor profile = mlpsiF profile
      obtain ⟨hq, heq⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
      have hqset : u (N + m + 1) ∈
          (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
            (heuristicMlpsiF nba s x dec σs i hstd p hneL)) :=
        heuristicMlpsiF_subset nba s x dec σs i hstd p hneL ⟨hl, huW⟩
      have hprof : RankTuple.rankProfileOf
            ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
            (u (N + m + 1)) hq
          = RankTuple.rankProfile
            ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
            (heuristicMlpsiF nba s x dec σs i hstd p hneL) :=
        RankTuple.rankProfileOf_eq_of_mem
          (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
          (u (N + m + 1)) hq (heuristicMlpsiF nba s x dec σs i hstd p hneL) hqset
      have hnext_eq : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
          = RankTuple.rankProfile
            (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
            (heuristicMlpsiF nba s x dec σs i hstd p hneL) := by
        rw [heq, hprof]
        rfl
      by_cases hfinal : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val < k
      · -- fresh rank must be < k
        have hLfresh : s.poolSize + s.offset i + (p : ℕ) < k := by
          by_contra hge
          have hge' : k ≤ s.poolSize + s.offset i + (p : ℕ) := Nat.le_of_not_lt hge
          have hfinalge := heuristicMlpsiFFinalRankGeOfFreshGe nba s x dec σs i hstd
            hpoolEq (by simpa only [s] using hpool) hkmin kdom p hneL hge'
          omega
        exact heuristicLeftVisitLengthContra nba dec σs w i N m htrack hstd hsp
          hkmin kdom hstab hcutlt p (by simpa only [s] using hp) hneR
          (by simpa only [s] using hLfresh) hle_next_p hp_base
          (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) hl huW
      · have hfinalge : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMlpsiF nba s x dec σs i hstd p hneL)).val := Nat.le_of_not_lt hfinal
        exact heuristicLeftVisitFinalRankGeContra nba s x dec σs w i N htrack hstd
          p hneL hnext_eq hstab hcutlt hfinalge
    · exact heuristicEmptyRightContra nba s x dec i hstd kdom p
        (by simpa only [s] using hp) hneL hneR
  · have hrankp : k ≤ ((s.comps i).rank p : ℕ) := Nat.le_of_not_lt hp
    have hle_next_p : Soundness.profileLEk k
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
      heuristicStepProfileMonoOfMinEvent nba dec σs w i N m htrack hrun hprt hstd hsp
        hkmin kdom p hu
    exact heuristicLeftVisitGeContra nba s i p hrankp hstab hle_next_p hp_base hcutlt

/-- **Family Step 3/4 under the pool bound.** Same as `heuristicStep34` but the
    left-visit step uses the density-free contradiction
    `heuristicLeftVisitContraOfPool`; only `k ≤ poolSize` is needed. -/
lemma heuristicStep34OfPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : ∀ m, (heuristicRun nba dec σs w (N + m)).poolSize
      ≤ (heuristicRun nba dec σs w (N + m)).stepPool)
    (hpoolEq : ∀ m, (heuristicRun nba dec σs w (N + m)).poolSize
      = (heuristicRun nba dec σs w (N + m)).totalArity)
    (k i₀ : ℕ)
    (hstable : ∀ m ≥ i₀,
      Soundness.profileEqk k
        (heuristicProfileFrom nba dec σs w i N htrack m)
        (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hk : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m ≥ i₀, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hpool : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ m ≥ i₀, k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) := by
  intro m hm
  by_contra hcontra
  have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
    omega
  have hconst : ∀ j ≥ m,
      heuristicProfileFrom nba dec σs w i N htrack j
        = heuristicProfileFrom nba dec σs w i N htrack m := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'i₀ : i₀ ≤ j' := Nat.le_trans hm hj'
      have hstab := hstable j' hj'i₀
      have hlt_j' : kcutLast k
          (heuristicProfileFrom nba dec σs w i N htrack j') < k := by
        rw [ih]; exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt hstab hlt_j'
      rw [← hthis, ih]
  have hvis := heuristicProfileVisitsLeftChildInf nba dec σs w i N m htrack hrun hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨m', hm'_ge, _, p, hp_lc⟩ := hvis m
  have hm'i₀ : i₀ ≤ m' := Nat.le_trans hm hm'_ge
  have huW : u (N + m' + 1) ∉ (heuristicRun nba dec σs w (N + m')).WiFam
      (heuristicFamily nba) nba (w (N + m')) i := by
    intro hW
    exact hW.2 (hprt (N + m' + 1) (by omega))
  have hcutlt' : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m') < k := by
    rw [hconst m' (by omega)]
    exact hlt
  exact heuristicLeftVisitContraOfPool nba dec σs w i N m' htrack hrun hprt hstd
    (hsp m') (hpoolEq m') (hpool m' hm'i₀) (hk m' hm'i₀) (kdom m' hm'i₀)
    (hstable m' hm'i₀).symm hcutlt' p hp_lc huW


/-- **A current component rank below the event threshold is in the raw merged
    pool** (no pool-size hypothesis needed). -/
lemma heuristicCompRankMemAllRanks [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hK : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hnotEv : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec)
    (j : Fin (s.comps i).arity) (hj : ((s.comps i).rank j).val < k) :
    ((s.comps i).rank j).val ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  classical
  set v : ℕ := ((s.comps i).rank j).val with hvdef
  have hv : v < k := by simpa only [hvdef] using hj
  have hreloc : v ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    rw [hvdef]
    exact heuristicCompRankMemReloc nba s x i j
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

/-- **Every global merged rank is a rankShift value at a final-component
    position.** -/
lemma heuristicAllRanksMemFinalRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {v : ℕ} (hv : v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs) :
    ∃ (i : Fin (extSetup nba).m)
      (g : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) v := by
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq, List.mem_flatten] at hv
  obtain ⟨l, hl, hvl⟩ := hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  rw [List.mem_map] at hvl
  obtain ⟨e, he, her⟩ := hvl
  obtain ⟨g, hgg, hge⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, ⟨g, hgg⟩, ?_⟩
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get ⟨g, hgg⟩).r
    = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) v
  rw [List.get_eq_getElem, hge, her]

/-- **Frozen-count monotonicity:** if the successor state has no events below
    `k`, the number of merged ranks below `k` does not decrease across a step. -/
lemma heuristicFrozenCountMono [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (xstep xnext : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {k : ℕ}
    (hK' : k ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).mKFam
      (heuristicFamily nba) nba xnext dec)
    (hnotEv' : ∀ v : ℕ, v < k →
      v ∉ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).eventsFam
        (heuristicFamily nba) nba xnext dec) :
    rankShift (s.allRanksFam (heuristicFamily nba) nba xstep dec σs) k
      ≤ rankShift ((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
          (heuristicFamily nba) nba xnext dec σs) k := by
  classical
  let L := s.allRanksFam (heuristicFamily nba) nba xstep dec σs
  let L' := (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
    (heuristicFamily nba) nba xnext dec σs
  let A := L.filter (· < k)
  have hLnod : L.Nodup := RawState.allRanksFam_nodup (heuristicFamily nba) nba s xstep dec σs
  have hL'nod : L'.Nodup :=
    RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs
  have hsub : A.toFinset.image (rankShift L) ⊆ (L'.filter (· < k)).toFinset := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨v, hvA, rfl⟩ := hm
    have hvL : v ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hvA)).1
    have hvk : v < k := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hvA)).2
    obtain ⟨i, g, hrank⟩ := heuristicAllRanksMemFinalRank nba s xstep dec σs hvL
    have hmlt : rankShift L v < k :=
      lt_of_le_of_lt (rankShift_le_self_of_nodup hLnod v) hvk
    have hmem' : (((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).comps i).rank g).val
        ∈ L' := by
      exact heuristicCompRankMemAllRanks nba
        (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs i hK' hnotEv' g
        (by simpa only [RawState.finalStepFam, RawState.finalStepOf, hrank, L] using hmlt)
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨by simpa only [RawState.finalStepFam, RawState.finalStepOf, hrank, L, L'] using hmem',
      decide_eq_true hmlt⟩
  have hinj : Set.InjOn (rankShift L) ↑A.toFinset := by
    intro a ha b hb hab
    have haL : a ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hbL : b ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    exact rankShift_inj_of_mem haL hbL hab
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  rw [List.toFinset_card_of_nodup (hLnod.filter _),
    List.toFinset_card_of_nodup (hL'nod.filter _)] at hcard
  simpa only [rankShift, L, L', A] using hcard

set_option maxHeartbeats 10000000 in
-- The explicit run terms are large; elaboration needs more heartbeats.
/-- **Frozen count eventually stabilizes.** If from `N` on no rank below `k` is
    an event, then the number of merged ranks below `k` is eventually constant
    across steps. -/
lemma heuristicFrozenCountStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (N : ℕ) {k : ℕ}
    (hK' : ∀ n ≥ N, k ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec)
    (hnotEv : ∀ n ≥ N, ∀ v : ℕ, v < k →
      v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec) :
    ∃ M, ∀ n ≥ M,
      rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k
        = rankShift ((heuristicRun nba dec σs w (n + 1)).allRanksFam
            (heuristicFamily nba) nba (w (n + 1)) dec σs) k := by
  classical
  let K : ℕ → ℕ := fun n =>
    rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k
  have hmono : ∀ n ≥ N, K n ≤ K (n + 1) := by
    intro n hn
    let s := heuristicRun nba dec σs w n
    let xstep := w n
    let xnext := w (n + 1)
    have hs : s.finalStepFam (heuristicFamily nba) nba xstep dec σs
        = heuristicRun nba dec σs w (n + 1) := by
      dsimp only [s, xstep]
      exact (heuristicRun_succ nba dec σs w n).symm
    have hK'' : k ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).mKFam
        (heuristicFamily nba) nba xnext dec := by
      simpa only [hs, xnext] using hK' (n + 1) (by omega)
    have hnotEv'' : ∀ v : ℕ, v < k →
        v ∉ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).eventsFam
          (heuristicFamily nba) nba xnext dec := by
      intro v hv
      simpa only [hs, xnext] using hnotEv (n + 1) (by omega) v hv
    exact heuristicFrozenCountMono nba s xstep xnext dec σs hK'' hnotEv''
  have hbound : ∀ n, K n ≤ k := by
    intro n
    exact rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (heuristicFamily nba) nba
        (heuristicRun nba dec σs w n) (w n) dec σs) k
  obtain ⟨m₀, hm₀⟩ := aux_anti_bounded_stabilizes
    (fun m => k - K (N + m)) 0 k
    (fun m => by
      have h := hmono (N + m) (by omega)
      have hEq : N + (m + 1) = N + m + 1 := by omega
      rw [hEq]
      omega)
    (fun m => Nat.zero_le _)
    (fun m => Nat.sub_le _ _)
  refine ⟨N + m₀, fun n hn => ?_⟩
  have hm : N + (n - N) = n := Nat.add_sub_cancel' (by omega)
  have hthis := hm₀ (n - N) (by omega)
  have hthis' : k - K (n + 1) = k - K n := by
    conv_lhs => rw [show n + 1 = N + (n - N + 1) from by omega]
    conv_rhs => rw [show n = N + (n - N) from by omega]
    exact hthis
  have h := hbound n
  have h' := hbound (n + 1)
  have hEq : K (n + 1) = K n := by omega
  simpa only [K] using hEq.symm

end LeanNbadet.Determinize.GenericHeuristic
