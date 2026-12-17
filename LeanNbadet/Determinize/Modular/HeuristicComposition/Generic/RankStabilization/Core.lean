/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono
public import LeanNbadet.Determinize.RankShift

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
lemma heuristicLeftChildGroupLeMergedRightChildFinalCompSlotOfNonempty [Fintype Q] (nba : NA.Buchi Q
    Symbol)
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
      (g : ℕ) ≤ (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP : ℕ) := by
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
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  · have hmval : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne_rc : ℕ)
        = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [heuristicMergedRightChildFinalCompSlot_val]
        exact heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p
        hne_rc : ℕ)
    omega


/-- **Left-child `rank ≥ k` seam (family):** for an accepting successor
    `q ∈ leftChild p` (with weakened right child nonempty) and `rank p ≥ k`,
    the successor profile is `profileLEk k`-dominated by the source profile. -/
lemma heuristicMergedRightChildFinalCompSlot_profileLEk_ge_leftChild [Fintype Q] (nba : NA.Buchi Q
    Symbol)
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
    heuristicLeftChildGroupLeMergedRightChildFinalCompSlotOfNonempty nba s x dec σs i hstd p hneP q
        hq hqW
  have hsub := heuristicMergedRightChildFinalCompSlot_subset nba s x dec σs i hstd p hneP
  have hneP' := hneP
  obtain ⟨elem, helem⟩ := hneP'
  have helem_set : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) := hsub helem
  have helem_qt : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k
    helem_qt hqt (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) helem_set g
        hqmem hgle
  have helem_prof : RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        elem helem_qt
      = RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      elem helem_qt (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) helem_set
  rw [helem_prof] at hmono
  exact profileLEk_trans k hmono
    (heuristicMergedRightChildFinalCompSlot_profileLEk_ge nba s x dec σs i hstd hk kdom hdense dlt p
        hneP hge)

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

/-- Family `mergedLeftChildSlot`: the merge-spec group of the surviving weakened left child. -/
noncomputable def heuristicMergedLeftChildSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grpMax
      + 1) :=
  ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
    ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp_le_grpMax
        _)⟩

/-- The merge-spec group value of `heuristicMergedLeftChildSlot`. -/
@[simp] lemma heuristicMergedLeftChildSlot_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne : ℕ)
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose)).grp
        ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose,
          (heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩ := rfl

/-- The `finalCompCFam`-typed left-child ψ-group. -/
noncomputable def heuristicMergedLeftChildFinalCompSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)

/-- The value of `heuristicMergedLeftChildFinalCompSlot` is the merge-spec group value of
    `heuristicMergedLeftChildSlot`. -/
@[simp] lemma heuristicMergedLeftChildFinalCompSlot_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val
      = (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne).val := rfl

/-- **The weakened left child lies in the `mergedLeftChildFinalCompSlot` group.** -/
lemma heuristicMergedLeftChildFinalCompSlot_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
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
          (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) := by
  intro q hq
  set hsp := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1) :=
    heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne with hg0
  have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      hsp.choose]'hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hne).symm
  have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [heuristicMergedLeftChildFinalCompSlot_val, hg0]

/-- **The merged rank at `heuristicMergedLeftChildFinalCompSlot p` is `≤` the left-child fresh rank
    `poolSize + offset + p`.** -/
lemma heuristicMergedLeftChildFinalCompSlot_rank_le' [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      ≤ s.poolSize + s.offset i + (p : ℕ) := by
  set hsp := heuristicLeftChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne with hg0
  have htop : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val < σm.grpMax +
      1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).isLt
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).r from rfl]
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) htop]
  rw [show (⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val, htop⟩
      : Fin (σm.grpMax + 1)) = g0 from by
    apply Fin.ext
    rw [heuristicMergedLeftChildFinalCompSlot_val, hg0]]
  calc rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          hsp.choose]'hsp.choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          σm ⟨hsp.choose, hsp.choose_spec.choose⟩
          (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)
          (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hne).symm
    _ ≤ s.poolSize + s.offset i + (p : ℕ) := hsp.choose_spec.choose_spec.2

/-- **`mergedLeftChildFinalCompSlot` rank bound against the source rank when the right child is
    empty.** -/
lemma heuristicMergedLeftChildFinalCompSlot_rank_le_rank [Fintype Q] (nba : NA.Buchi Q Symbol)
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
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).val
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
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).r from rfl]
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne with hg0
  have htop : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val < σm.grpMax +
      1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hm]
    exact (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).isLt
  rw [heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) htop]
  rw [show (⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val, htop⟩
      : Fin (σm.grpMax + 1)) = g0 from by
    apply Fin.ext
    rw [heuristicMergedLeftChildFinalCompSlot_val, hg0]]
  calc rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL_lt).r :=
        mergedEntry_rank_le_of_grp' σm ⟨aL, haL_lt⟩
          (heuristicMergedLeftChildSlot nba s x dec σs i hstd p hne)
          (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hpr_le

/-- **Left-child `≥k` seam, root branch (family).** -/
lemma heuristicMergedLeftChildFinalCompSlot_profileLEk_ge_root [Fintype Q] (nba : NA.Buchi Q Symbol)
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
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)
    hpar hge (heuristicMergedLeftChildFinalCompSlot_rank_le_rank nba s x dec σs i hstd p hne
        hrc_empty)

/-- **`mergedLeftChildFinalCompSlot p` lies left of `mergedRightChildSlotOrDefault q`** for `p`'s
    parent `q` of rank `<
    k`. -/
lemma heuristicMergedLeftChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent [Fintype Q]
    (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      < (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q).val := by
  classical
  have hneQ := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hqk
  rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt q hneQ]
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
      < s.dominantRankFam (heuristicFamily nba) nba x dec := by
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
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≤ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
      ≤ (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
    omega
  have hne_slot : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≠ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ hanchor
      ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ heq
    have hs : ((heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
        = (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose := hsingle
    omega
  have hval : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ := by
    exact (heuristicMergedLeftChildFinalCompSlot_val nba s x dec σs i hstd p hneP).trans
      (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hneP)
  have hvalQ : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hneQ).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    exact (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd q hneQ).trans
      (heuristicMergedRightChildSlot_val nba s x dec σs i hstd q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot


/-- **Left survivor's pruned rank `≤ c.rank p` when the right child is empty.** -/
lemma heuristicMergedLeftChildFinalCompSlotSurvivorPrunedRankLeEmpty [Fintype Q] (nba : NA.Buchi Q
    Symbol)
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



/-- **`mergedLeftChildFinalCompSlot`-window minimality (family).** -/
lemma heuristicMergedLeftChildFinalCompSlot_min_window [Fintype Q] (nba : NA.Buchi Q Symbol)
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
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q).val →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
        ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hqk
  rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt q hneQ] at h2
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
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  have hu_val : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
          ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMergedLeftChildFinalCompSlot_val nba s x dec σs i hstd p hneP).trans
      (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hneQ).val
        = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
            ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ :=
      (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd q hneQ).trans
        (heuristicMergedRightChildSlot_val nba s x dec σs i hstd q hneQ)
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
      ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val, hgtop _⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
            ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val, hgtop _⟩
                hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          heuristicMergedLeftChildFinalCompSlotSurvivorPrunedRankLeEmpty nba s x dec i hstd p hneP
              hrc_empty
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)).r from rfl,
    show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r from rfl]
  apply rankShift_mono
  rw [hget_me (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP), hget_me k']
  exact le_trans hvu hM1




/-- **Left-child rank floor (`≥ k`, family).** -/
lemma heuristicMergedLeftChildFinalCompSlot_rank_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).val := by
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
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  have hu_val : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val
      = σm.grp ⟨(heuristicLeftChildSurvivorPos nba s x i dec hstd p hne).choose, haL_lt⟩ :=
    (heuristicMergedLeftChildFinalCompSlot_val nba s x dec σs i hstd p hne).trans
      (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hne)
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.dominantRankFam (heuristicFamily nba) nba x dec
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
      ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val,
        hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val, hgtop _⟩ k hmem
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)).r from rfl,
    hget_me (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne)]
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1




/-- **Left-child `≥k` seam, `parent < k` branch (RC-empty, family).** -/
lemma heuristicMergedLeftChildFinalCompSlot_profileLEk_ge_parent [Fintype Q] (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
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
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt j
      (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)]
    exact heuristicMergedRightChildFinalCompSlot_rank_le' nba s x dec σs i hstd j
      (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt j)
        = Option.map (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt)
            ((s.comps i).parent j) :=
    fun j hj => heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd (by
      have h := s.stepPool_bound i
      omega) hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this; omega
  have hu_lt : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      < (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q).val :=
    heuristicMergedLeftChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent nba s x dec σs
        i hstd hk kdom dflt p
        q hpar hqk hneP
  have hmin := heuristicMergedLeftChildFinalCompSlot_min_window nba s x dec σs i hstd kdom dflt p q
      hpar hqk
    hneP hrc_empty
  have hge₁ : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)).val :=
    heuristicMergedLeftChildFinalCompSlot_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge
  have hle₁ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
        ≤ ((s.comps i).rank p : ℕ) :=
    heuristicMergedLeftChildFinalCompSlot_rank_le_rank nba s x dec σs i hstd p hneP hrc_empty
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p q
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneP)
    (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **The left-child group's slot form (family).** -/
lemma heuristicMergedLeftChildFinalCompSlot_slotEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val
      = mergeSlotMapω
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
            (2 * (p : ℕ))).filter (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  rw [heuristicMergedLeftChildFinalCompSlot_val, heuristicMergedLeftChildSlot_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Left-child `≥k` seam (all branches, family).** -/
lemma heuristicMergedLeftChildFinalCompSlot_profileLEk_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne))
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
    exact heuristicMergedLeftChildFinalCompSlot_profileLEk_ge_root nba s x dec σs i hstd p hne
        hrc_empty hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact heuristicMergedLeftChildFinalCompSlot_profileLEk_ge_parent nba s x dec σs i hstd hk kdom
        hdense dlt
        p q hq.symm hqk hne hrc_empty hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
        σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
        exact heuristicMergedRightChildFinalCompSlot_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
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
            (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dlt j
          (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j hj)]
        exact heuristicMergedRightChildFinalCompSlot_rank_le' nba s x dec σs i hstd j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
            (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j)
            = Option.map (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt)
                ((s.comps i).parent j) :=
        fun j hj => heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom
            dlt hj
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
        obtain ⟨l, hl, hgrp, hr⟩ := heuristicMergedRightChildFinalCompSlot_slotPrelude nba s x dec
            σs i hk hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne).val
          = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
              (·.s.Nonempty)).length :=
        heuristicMergedLeftChildFinalCompSlot_slotEq nba s x dec σs i hstd hm p hne
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j').val
            = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
                (2 * (j':ℕ) + 1)).filter (·.s.Nonempty)).length := by
        intro j' hj'
        rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dlt j'
          (heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j' hj')]
        exact heuristicMergedRightChildFinalCompSlot_slotEq nba s x dec σs i hstd hm j' _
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
      · exact heuristicParentProfileGap nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q t₀ child (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) J kdom
              h_inj ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMergedRightChildFinalCompSlot_bundleDLe nba s x dec σs i hm)
          (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt) hψ_rank hψ_parent
              h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (heuristicMergedLeftChildFinalCompSlot_rank_ge nba s x dec σs i hstd hk kdom hdense p
              hne hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact heuristicParentProfileAllGe nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hne) J ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMergedRightChildFinalCompSlot_bundleDLe nba s x dec σs i hm) hq.symm hall_ge hge
              hslot_ω
          hJ hJne hJp₁ hJp₂





end LeanNbadet.Determinize.GenericHeuristic
