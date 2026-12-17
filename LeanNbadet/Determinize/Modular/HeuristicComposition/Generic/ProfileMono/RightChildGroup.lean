/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.Core

/-!
# Generic profile monotonicity: weakened right-child group

Structural and rank facts for the merged slot of a surviving weakened right
child (`heuristicMergedRightChildFinalCompSlot`, `heuristicMergedRightChildSlotOrDefault`), the
single-step rank-profile
domination, and the merge-slot-map comparison.  For a source position `p`,
`heuristicMergedRightChildSlot p` is the merge-spec group of the canonical surviving entry
of `p`'s weakened right child, and `heuristicMergedRightChildFinalCompSlot p` is the same group
re-typed at the final component's arity; `heuristicMergedRightChildSlotOrDefault` is the total form
with a fallback default when that weakened right child is empty.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

/-- **Family single-step rank-profile monotonicity:** the successor rank
    profile at the weakened right-child group slot `heuristicMergedRightChildSlotOrDefault p` of a
    `< k` source position is `profileLEk`-dominated by the source position's
    rank profile. -/
lemma heuristicStepProfileMonoMergedRightChildSlotOrDefault [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    Soundness.profileLEk k
      (RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt p))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    (fun q => heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q)
    (fun q => ((s.comps i).rank q : ℕ) < k)
    (fun q hq => by
      have hne_q := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom q hq
      rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt q hne_q]
      exact heuristicMergedRightChildFinalCompSlot_rank_le nba s x dec σs i hstd hk kdom q hne_q hq)
    (fun q hq => heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom
        dflt hq)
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
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1))
    {q : Q} (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos) g0).s) :
    q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(g0 : ℕ), by
        rw [show (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.dominantRankFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 from
          finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
        exact g0.isLt⟩ := by
  rw [show (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(g0 : ℕ), by
        rw [show (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
    at `mergedRightChildFinalCompSlot p`. -/
lemma heuristicMergedRightChildFinalCompSlot_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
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
          (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne) := by
  intro q hq
  set hsp := heuristicRightChildSurvivorPos nba s x i dec hstd p hne with hhsp
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1) :=
    heuristicMergedRightChildSlot nba s x dec σs i hstd p hne with hg0
  have hq_slice : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hne).symm
  have hq_me : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := heuristicFinalComp_sets_mergedEntry nba s x dec σs i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [heuristicMergedRightChildFinalCompSlot_val, hg0]

/-- **Left-child merge group bound:** an accepting left-child successor survives
    in a final-component position at or left of `mergedRightChildFinalCompSlot p`. -/
lemma heuristicLeftChildGroupLeMergedRightChildFinalCompSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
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
      (g : ℕ) ≤ (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p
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

/-- **Left-child profile bridge:** an accepting successor profile is
    `profileLEk`-dominated by the `mergedRightChildSlotOrDefault` position profile. -/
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
        (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt p)) := by
  obtain ⟨elem, helem⟩ :=
    heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom p hp
  obtain ⟨g, hmem_g, hgle⟩ :=
    heuristicLeftChildGroupLeMergedRightChildFinalCompSlot nba s x dec σs i hstd kdom p hp q hq hqW
  have hsub := heuristicMergedRightChildFinalCompSlot_subset nba s x dec σs i hstd p ⟨elem, helem⟩
  have helem_set : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p ⟨elem, helem⟩) := hsub helem
  have helem_qt : elem ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k helem_qt hqt
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p ⟨elem, helem⟩) helem_set g
        hmem_g hgle
  have helem_prof : RankTuple.rankProfileOf
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple elem helem_qt
      = RankTuple.rankProfile (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p ⟨elem, helem⟩) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) elem helem_qt
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p ⟨elem, helem⟩) helem_set
  have hor : heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt p
      = heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p ⟨elem, helem⟩ :=
    heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dflt p ⟨elem, helem⟩
  rw [hor, ← helem_prof]
  exact hmono

/-- **Right-child successor profile:** a non-accepting tracked successor's
    profile equals the `mergedRightChildFinalCompSlot` position profile. -/
lemma heuristicProfileConstructionSuccEqRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    heuristicProfileConstruction nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
          (((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
            nba (w (N + m)) dec σs).comps i).toRankTuple
          (heuristicMergedRightChildFinalCompSlot nba (heuristicRun nba dec σs w (N + m)) (w (N +
              m)) dec σs i
            hstd p hne) := by
  obtain ⟨h, heq⟩ :=
    heuristicProfileConstruction_succ_eq nba dec σs w i N htrack m
  rw [heq]
  have hmem : u (N + m + 1) ∈
      (((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
        nba (w (N + m)) dec σs).comps i).sets
        (heuristicMergedRightChildFinalCompSlot nba (heuristicRun nba dec σs w (N + m)) (w (N + m))
            dec σs i
          hstd p hne) :=
    heuristicMergedRightChildFinalCompSlot_subset nba (heuristicRun nba dec σs w (N + m)) (w (N +
        m)) dec σs i
      hstd p hne ⟨hu, huW⟩
  exact RankTuple.rankProfileOf_eq_of_mem
    (c := (((heuristicRun nba dec σs w (N + m)).finalStepFam (heuristicFamily nba)
      nba (w (N + m)) dec σs).comps i).toRankTuple)
    (u (N + m + 1)) h
    (heuristicMergedRightChildFinalCompSlot nba (heuristicRun nba dec σs w (N + m)) (w (N + m)) dec
        σs i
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
    {k : ℕ} (hk : k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k)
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
    have hle1 := heuristicLeftChildProfileLe nba s x dec σs i hstd kdom
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hp
      (u (N + m + 1)) hq_mem hleft huW
    have hle2 := heuristicStepProfileMonoMergedRightChildSlotOrDefault nba s x dec σs i hstd hsp hk
        kdom
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hp
    obtain ⟨h, heq⟩ := heuristicProfileConstruction_succ_eq nba dec σs w i N htrack m
    rw [heq]
    exact Soundness.profileLEk_trans k hle1 hle2
  · have hright : u (N + m + 1) ∈ MComponent.rightChild nba (s.comps i) p x := ⟨hu, hacc⟩
    have hne : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty := ⟨_, hright, huW⟩
    have heq := heuristicProfileConstructionSuccEqRightChild nba dec σs w i N htrack m hstd
      p hne hright huW
    rw [heq, ← heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hne]
    exact heuristicStepProfileMonoMergedRightChildSlotOrDefault nba s x dec σs i hstd hsp hk kdom
      (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) p hp

/-- **Unconditional ψ rank bound:** the final rank at `mergedRightChildFinalCompSlot p` is at most
    the
    source rank, without any `< k` hypothesis. -/
lemma heuristicMergedRightChildFinalCompSlot_rank_le' [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose
  have hj : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).val
      < (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hpos).grpMax + 1 := by
    rw [← finalCompCFam_arity_eq_grpMax nba s x dec σs i hpos]
    exact (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne).isLt
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hne)).r from rfl]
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
  calc
    rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)).r
      ≤ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)).r :=
        rankShift_le_self_of_nodup
          (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs) _
    _ ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose]'
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hpos)
          ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose,
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose⟩
          (heuristicMergedRightChildSlot nba s x dec σs i hstd p hne)
          (heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) :=
        (heuristicRightChildSurvivorPos nba s x i dec hstd p hne).choose_spec.choose_spec.2

/-- **`rank ≥ k` root seam:** a parentless source position's profile dominates
    the ψ position profile at level `k`. -/
lemma heuristicMergedRightChildFinalCompSlot_profileLEk_ge_root [Fintype Q] (nba : NA.Buchi Q
    Symbol)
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
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) hpar hge
    (heuristicMergedRightChildFinalCompSlot_rank_le' nba s x dec σs i hstd p hneP)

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
lemma heuristicMergedRightChildFinalCompSlot_rank_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).val := by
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
  have hu_val : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨hsp.choose, haP⟩ :=
    (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd p hneP).trans
      (heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hneP)
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.dominantRankFam (heuristicFamily nba) nba x dec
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
      ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val, hgtop _⟩ k hmem
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).r from rfl]
  rw [hget_me (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)]
  exact heuristicRankShiftGeOfDense nba s x dec σs hdense hM1

/-- **Parent-side ψ order:** if `q` is the parent of `p`, `rank q < k` and the
    dense floor hypothesis holds, then the ψ position of `p` lies strictly left
    of the ψ position of `q`. -/
lemma heuristicMergedRightChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent [Fintype Q]
    (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ} (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dflt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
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
      < s.dominantRankFam (heuristicFamily nba) nba x dec := by
    have h1 := (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose_spec.choose_spec.2
    omega
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≤ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
      ≤ (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose
    omega
  have hne_slot : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
      ≠ (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ hanchor
      ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ heq
    have hs : ((heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose : ℕ)
        = (heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose := hsingle
    omega
  have hval : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd p hneP).trans
      (heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hneP)
  have hvalQ : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hneQ).val
      = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.dominantRankFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp
        ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose, haQ⟩ :=
    (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd q hneQ).trans
      (heuristicMergedRightChildSlot_val nba s x dec σs i hstd q hneQ)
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
    `mergedRightChildFinalCompSlot` group of `p` and that of its parent `q` (rank `< k`),
    `rank u ≤ rank k'`. -/
lemma heuristicMergedRightChildFinalCompSlot_min_window [Fintype Q] (nba : NA.Buchi Q Symbol)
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
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q).val →
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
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
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  have hu_val : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩ :=
    (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd p hneP).trans
      (heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd q hneQ).val
        = σm.grp ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd q hneQ).choose,
            haQ⟩ :=
      (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd q hneQ).trans
        (heuristicMergedRightChildSlot_val nba s x dec σs i hstd q hneQ)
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
      ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val,
        hgtop (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val, hgtop _⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
            (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose]'haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose, haP⟩
            ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val, hgtop _⟩
                hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          (heuristicRightChildSurvivorPos nba s x i dec hstd p hneP).choose_spec.choose_spec.2
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
            (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).r from rfl]
  rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank k').val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get k').r from rfl]
  apply rankShift_mono
  rw [hget_me (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP), hget_me k']
  exact le_trans hvu hM1

/-- **`rank ≥ k` parent seam (family):** if `q` is the parent of `p`,
    `rank q < k` and `rank p ≥ k`, then the ψ position of `p` dominates the
    source profile at level `k`. -/
lemma heuristicMergedRightChildFinalCompSlot_profileLEk_ge_parent [Fintype Q] (nba : NA.Buchi Q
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
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    Soundness.profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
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
    fun j hj => heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom dflt
        hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this
    omega
  have hu_lt : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      < (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dflt q).val :=
    heuristicMergedRightChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent nba s x dec σs
        i hstd hk kdom dflt
        p q hpar hqk hneP
  have hmin := heuristicMergedRightChildFinalCompSlot_min_window nba s x dec σs i hstd kdom dflt p q
      hpar hqk hneP
  have hge₁ : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).val :=
    heuristicMergedRightChildFinalCompSlot_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge
  have hle₁ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)).val
        ≤ ((s.comps i).rank p : ℕ) :=
    heuristicMergedRightChildFinalCompSlot_rank_le' nba s x dec σs i hstd p hneP
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple k p q
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP)
        (heuristicMergedRightChildSlotOrDefault nba s x
        dec σs i hstd dflt)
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
lemma heuristicMergedRightChildFinalCompSlot_mergeSlotMapω_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (m : ℕ) (hm_len : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :
    mergeSlotMapω
        (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) m
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
  unfold mergeSlotMapω
  rw [dite_eq_left hm_len]
  have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.dominantRankFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨m, hm_len⟩
  have h2 := finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  omega



/-- **`hD_le` bundle field (family):** the display slice at a slot-map image
    is `≤` the pruned rank. -/
lemma heuristicMergedRightChildFinalCompSlot_bundleDLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (m : ℕ) (hm_len : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω
            (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
              (s.dominantRankFam (heuristicFamily nba) nba x dec)
              (s.greenFam (heuristicFamily nba) nba x dec) hm) m,
          (by
            rw [MComponent.toPreSlice_length]
            exact heuristicMergedRightChildFinalCompSlot_mergeSlotMapω_lt nba s x dec σs i hm m
                hm_len)⟩).r
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm_len).r := by
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hωgrp : mergeSlotMapω σm m = σm.grp ⟨m, hm_len⟩ := by
    unfold mergeSlotMapω; rw [dite_eq_left hm_len]
  have hωlt : mergeSlotMapω σm m
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    heuristicMergedRightChildFinalCompSlot_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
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

/-- **Survivor slot identification (family):** the `mergedRightChildFinalCompSlot` group of position
    `p` equals the merge-slot-map image of the filter-count of its RC
    position `2p+1`. -/
lemma heuristicMergedRightChildFinalCompSlot_slotEq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty) :
    (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
      = mergeSlotMapω
          (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
            (s.dominantRankFam (heuristicFamily nba) nba x dec)
            (s.greenFam (heuristicFamily nba) nba x dec) hm)
          (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take
            (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
  rw [heuristicMergedRightChildFinalCompSlot_val, heuristicMergedRightChildSlot_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **Slot prelude (family):** a final position of rank `< k` is the merge
    image of a pruned-slice slot carrying rank `< k`. -/
lemma heuristicMergedRightChildFinalCompSlot_slotPrelude [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hj'k : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank j').val < k) :
    ∃ (l : ℕ) (hl : l < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.dominantRankFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨l, hl⟩ = (j' : ℕ)
      ∧ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[l]'hl).r < k := by
  classical
  let σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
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
lemma heuristicMergedRightChildFinalCompSlotRcSurvivorRank [Fintype Q] (nba : NA.Buchi Q Symbol)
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
lemma heuristicMergedRightChildFinalCompSlotRcSurvivorRankAtCount [Fintype Q] (nba : NA.Buchi Q
    Symbol)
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
    heuristicMergedRightChildFinalCompSlotRcSurvivorRank nba s x dec i hstd k kdom m hmk hne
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


end LeanNbadet.Determinize.GenericHeuristic
