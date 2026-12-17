/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import
    LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RankStabilization.Stabilization

/-!
# Rank stabilization: survivor ranks and Step 3/4

Survivor/parent rank identities, the pool version of Step 3/4, and frozen-count
stabilization.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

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

private lemma mergeSpec_grp_succ_of_succ {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {a b : Fin ps.length} (hb : (b : ℕ) = (a : ℕ) + 1)
    (hLa : (ps[a]'a.isLt).r < K) :
    σ.grp b = σ.grp a + 1 := by
  have hb' : b = ⟨(a : ℕ) + 1, by omega⟩ := Fin.ext hb
  rw [hb']
  exact mergeSpec_grp_succ σ (a := a) (by omega) hLa

/-- **Exact rank of the left survivor below `k`:** if the left survivor's
    pruned rank is `< k ≤ domRank`, it is the fresh left rank
    `poolSize + offset + p` (not a lowered green floor). -/
lemma heuristicMergedLeftChildFinalCompSlotSurvivorRankOfLt [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1 = (s.comps i).arity * 2 + 1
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
lemma heuristicMergedRightChildFinalCompSlotSurvivorRankEq [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    heuristicMergedRightChildFinalCompSlotRcSurvivorRank nba s x dec i hstd k kdom p hp hne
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
lemma heuristicMergedLeftChildFinalCompSlotParent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (hkm : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hneR : (MComponent.rightChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hLfresh : s.poolSize + s.offset i + (p : ℕ) < k) :
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).parent
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
      = some (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR) := by
  classical
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1 = (s.comps i).arity * 2 + 1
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
    have htake : ps.take (2 * (p : ℕ) + 1) = ps.take (2 * (p : ℕ)) ++ [ps[2 * (p : ℕ)]'hlen2p] := by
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
    heuristicMergedLeftChildFinalCompSlotSurvivorRankOfLt nba s x dec i hstd kdom p hneL (by simpa
        [haLdef] using hLlt)
  have hrankR : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      = ((s.comps i).rank p : ℕ) :=
    heuristicMergedRightChildFinalCompSlotSurvivorRankEq nba s x dec i hstd kdom p hp hneR
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      < ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r := by
    rw [hrankR, hrankL]
    have := ((s.comps i).rank p).isLt
    omega
  have hLK : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
      < s.dominantRankFam (heuristicFamily nba) nba x dec := lt_of_lt_of_le hLlt hkm
  have hRK : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aR]'haR).r
      < s.dominantRankFam (heuristicFamily nba) nba x dec := by
    rw [hrankR]; exact lt_of_lt_of_le hp hkm
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL with hhm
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
  have hgetL : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val,
            hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
      (hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL))
  have hgetR : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR).val,
            hgtop (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)
      (hgtop (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR))
  have hvalL : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val = σm.grp
      ⟨aL, haL⟩ :=
    (heuristicMergedLeftChildFinalCompSlot_val nba s x dec σs i hstd p hneL).trans
      (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hneL)
  have hvalR : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR).val
      = σm.grp ⟨aR, haR⟩ :=
    (heuristicMergedRightChildFinalCompSlot_val nba s x dec σs i hstd p hneR).trans
      (heuristicMergedRightChildSlot_val nba s x dec σs i hstd p hneR)
  have hgrp : σm.grp ⟨aR, haR⟩ = σm.grp ⟨aL, haL⟩ + 1 := mergeSpec_grp_succ_of_succ σm hAR hLK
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
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (s.poolSize + s.offset i + (p : ℕ)) := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).r from rfl]
    rw [hgetL]
    rw [show (⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)⟩ : Fin
              (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl)]
    rw [hmeL]
  have hrankValR : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) ((s.comps i).rank p : ℕ) := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)).r from rfl]
    rw [hgetR]
    rw [show (⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR).val,
          hgtop (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)⟩ : Fin
              (σm.grpMax + 1))
        = ⟨σm.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aR, haR⟩)⟩ from
      Fin.ext (hvalR.trans rfl)]
    rw [hmeR]
  -- membership of the two raw ranks in the global pool
  have hmemL : (s.poolSize + s.offset i + (p : ℕ))
      ∈ (s.allRanksFam (heuristicFamily nba) nba x dec σs) := by
    have h := RawState.memAllRanksGetFam (s := s) (p := heuristicFamily nba) nba x dec σs i
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
    rwa [hgetL, show (⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)⟩ : Fin
              (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl), hmeL] at h
  have hmemR : ((s.comps i).rank p : ℕ) ∈ (s.allRanksFam (heuristicFamily nba) nba x dec σs) := by
    have h := RawState.memAllRanksGetFam (s := s) (p := heuristicFamily nba) nba x dec σs i
      (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)
    rwa [hgetR, show (⟨(heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR).val,
          hgtop (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)⟩ : Fin
              (σm.grpMax + 1))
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
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
    = some (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)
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
lemma heuristicMergedRightChildSlotOrDefault_rankProfile_length [Fintype Q] (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hj : ((s.comps i).rank j : ℕ) < k) :
    (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple j).length := by
  apply rankProfile_length_of_parentMap
    (c := (s.comps i).toRankTuple)
    (c' := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
    (f := fun j => heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j)
  · intro j' hj' hrootj
    have hpar := heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom dlt
        hj'
    rw [hpar, hrootj]
    rfl
  · intro j' p hj' hparj
    have hpar := heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom dlt
        hj'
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
lemma heuristicMergedRightChildSlotOrDefault_rankProfile_elems_lt [Fintype Q] (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hsp : s.poolSize ≤ s.stepPool) {k : ℕ}
    (hk : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (dlt : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    {j : Fin (s.comps i).arity}
    (hj : ((s.comps i).rank j : ℕ) < k) :
    ∀ y ∈ RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
      (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j), y < k := by
  apply rankProfile_elems_lt_of_parentMap
    (c := (s.comps i).toRankTuple)
    (c' := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
    (f := fun j => heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt j)
  · intro j' hj' hrootj
    have hpar := heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom dlt
        hj'
    rw [hpar, hrootj]
    rfl
  · intro j' p hj' hparj
    have hpar := heuristicMergedRightChildSlotOrDefault_parent nba s x dec σs i hstd hsp hk kdom dlt
        hj'
    rw [hpar, hparj]
    rfl
  · intro j' hj'
    have hne := heuristicRcWeakenedNonemptyOfRankLt nba s x i dec hstd kdom j' hj'
    rw [heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dlt j' hne]
    exact heuristicMergedRightChildFinalCompSlot_rank_le' nba s x dec σs i hstd j' hne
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
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hstab : Soundness.profileEqk k
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
      (heuristicProfileConstruction nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileConstruction nba dec σs w i N htrack m) < k)
    (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
    (hrankp : (((heuristicRun nba dec σs w (N + m)).comps i).rank p : ℕ) < k)
    (hneR : (MComponent.rightChild nba
      ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
      \ (heuristicRun nba dec σs w (N + m)).WiFam
          (heuristicFamily nba) nba (w (N + m)) i).Nonempty)
    (hLfresh : (heuristicRun nba dec σs w (N + m)).poolSize
      + (heuristicRun nba dec σs w (N + m)).offset i + (p : ℕ) < k)
    (hle_next_p : Soundness.profileLEk k
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p))
    (hle_p_m : Soundness.profileLEk k
      (RankTuple.rankProfile
        ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple p)
      (heuristicProfileConstruction nba dec σs w i N htrack m))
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
  -- successor profile = mergedLeftChildFinalCompSlot profile
  obtain ⟨hq, heq⟩ := heuristicProfileConstruction_succ_eq nba dec σs w i N htrack m
  have hqset : u (N + m + 1) ∈
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)) :=
    heuristicMergedLeftChildFinalCompSlot_subset nba s x dec σs i hstd p hneL ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (u (N + m + 1)) hq
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
      (u (N + m + 1)) hq (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL) hqset
  have hnext_eq : heuristicProfileConstruction nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL) := by
    rw [heq, hprof]
  -- parent and length
  have hparent := heuristicMergedLeftChildFinalCompSlotParent nba s x dec σs i hstd kdom hk p hrankp
      hneL hneR
    (by simpa only [s] using hLfresh)
  have hcons := RankTuple.rankProfile_cons_parent
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple hparent
  have hmh_eq : heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR
      = heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt p :=
    (heuristicMergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i hstd dlt p hneR).symm
  have hlenψ : (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneR)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple p).length := by
    have h := heuristicMergedRightChildSlotOrDefault_rankProfile_length nba s x dec σs i hstd hsp hk
        kdom dlt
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
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).length
      = (RankTuple.rankProfile (s.comps i).toRankTuple p).length + 1
    rw [hcons, List.length_append, List.length_singleton, hlenψ]
  · rw [kcut_of_all_lt]
    intro y hy
    rw [hnext_eq] at hy
    change y ∈ RankTuple.rankProfile
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL) at hy
    rw [hcons] at hy
    rcases List.mem_append.mp hy with hy | hy
    · have hy' : y ∈ RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt p) := by
        rwa [hmh_eq] at hy
      exact heuristicMergedRightChildSlotOrDefault_rankProfile_elems_lt nba s x dec σs i hstd hsp hk
          kdom dlt
        (j := p) (by simpa only [s] using hrankp) y hy'
    · rw [List.mem_singleton] at hy
      rw [hy]
      exact lt_of_le_of_lt (heuristicMergedLeftChildFinalCompSlot_rank_le' nba s x dec σs i hstd p
          hneL)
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
      heuristicMergedLeftChildFinalCompSlotSurvivorPrunedRankLeEmpty nba s x dec i hstd p hneL
          hrc_empty
  have hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r < k :=
    lt_of_le_of_lt hle hp
  have hfresh := heuristicMergedLeftChildFinalCompSlotSurvivorRankOfLt nba s x dec i hstd kdom p
      hneL hlt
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
    (hnext_eq : heuristicProfileConstruction nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL))
    (hstab : Soundness.profileEqk k
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
      (heuristicProfileConstruction nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileConstruction nba dec σs w i N htrack m) < k)
    (hfinal : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val) : False := by
  apply kcutLast_ge_stable_contra hstab hcutlt
  rw [hnext_eq]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val, ?_, hfinal⟩
  have hl2 := RankTuple.rankProfile_last
    (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
    (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **If the left fresh rank is `≥ k`, the `mergedLeftChildFinalCompSlot` final rank is `≥ k`**
    (given `k ≤ poolSize` and density there). -/
lemma heuristicMergedLeftChildFinalCompSlotFinalRankGeOfFreshGe [Fintype Q] (nba : NA.Buchi Q
    Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {k : ℕ}
    (hpoolEq : s.poolSize = s.totalArity)
    (hpool : k ≤ s.poolSize)
    (hkm : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (p : Fin (s.comps i).arity)
    (hneL : (MComponent.leftChild nba (s.comps i) p x
      \ s.WiFam (heuristicFamily nba) nba x i).Nonempty)
    (hfresh_ge : k ≤ s.poolSize + s.offset i + (p : ℕ)) :
    k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val := by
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
    have heq := heuristicMergedLeftChildFinalCompSlotSurvivorRankOfLt nba s x dec i hstd kdom p hneL
        hlt''
    have heq' : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[aL]'haL).r
        = s.poolSize + s.offset i + (p : ℕ) := by
      simpa [haLdef] using heq
    omega
  set hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL with hhm
  set σm : MergeSpec (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec) :=
    σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.dominantRankFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm with hσm
  have hmem : ∀ i' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length,
      σm.grp i' = σm.grp ⟨aL, haL⟩ →
      k ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[i']'i'.isLt).r
        < s.dominantRankFam (heuristicFamily nba) nba x dec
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
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).r
      = (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
          ⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val,
            hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)⟩).r :=
    heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
      (hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL))
  have hvalL : (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val = σm.grp
      ⟨aL, haL⟩ :=
    (heuristicMergedLeftChildFinalCompSlot_val nba s x dec σs i hstd p hneL).trans
      (heuristicMergedLeftChildSlot_val nba s x dec σs i hstd p hneL)
  have hfinal_eq : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val
      = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
          (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm
            ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩).r := by
    rw [show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
              (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).r from rfl]
    rw [hget_me]
    rw [show (⟨(heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL).val,
          hgtop (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)⟩ : Fin
              (σm.grpMax + 1))
        = ⟨σm.grp ⟨aL, haL⟩, Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ from
      Fin.ext (hvalL.trans rfl)]
  rw [hfinal_eq]
  have hnoev : ∀ v : ℕ, v < k → v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
    intro v hv hmem
    have hle := RawState.dominantRankFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem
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
      (heuristicProfileConstruction nba dec σs w i N htrack m) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  have h_rc_i : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_tr := hrun (N + m)
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    heuristicProfileConstruction_eq_rankProfile nba dec σs w i N htrack m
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
    (hkmin : k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hstab : Soundness.profileEqk k
      (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
      (heuristicProfileConstruction nba dec σs w i N htrack m))
    (hcutlt : kcutLast k (heuristicProfileConstruction nba dec σs w i N htrack m) < k)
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
      (heuristicProfileConstruction nba dec σs w i N htrack m) :=
    heuristicClaimerProfileLe nba dec σs w i N m htrack hrun p hu
  by_cases hp : ((s.comps i).rank p : ℕ) < k
  · have hle_next_p : Soundness.profileLEk k
        (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
        (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
      heuristicStepProfileMonoSucc nba dec σs w i N m htrack hrun hprt hstd hsp
        hkmin kdom p hp hu
    by_cases hneR : (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
    · -- successor profile = mergedLeftChildFinalCompSlot profile
      obtain ⟨hq, heq⟩ := heuristicProfileConstruction_succ_eq nba dec σs w i N htrack m
      have hqset : u (N + m + 1) ∈
          (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).sets
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)) :=
        heuristicMergedLeftChildFinalCompSlot_subset nba s x dec σs i hstd p hneL ⟨hl, huW⟩
      have hprof : RankTuple.rankProfileOf
            ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
            (u (N + m + 1)) hq
          = RankTuple.rankProfile
            ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL) :=
        RankTuple.rankProfileOf_eq_of_mem
          (c := ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).toRankTuple)
          (u (N + m + 1)) hq (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)
              hqset
      have hnext_eq : heuristicProfileConstruction nba dec σs w i N htrack (m + 1)
          = RankTuple.rankProfile
            (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL) := by
        rw [heq, hprof]
        rfl
      by_cases hfinal : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val < k
      · -- fresh rank must be < k
        have hLfresh : s.poolSize + s.offset i + (p : ℕ) < k := by
          by_contra hge
          have hge' : k ≤ s.poolSize + s.offset i + (p : ℕ) := Nat.le_of_not_lt hge
          have hfinalge := heuristicMergedLeftChildFinalCompSlotFinalRankGeOfFreshGe nba s x dec σs
              i hstd
            hpoolEq (by simpa only [s] using hpool) hkmin kdom p hneL hge'
          omega
        exact heuristicLeftVisitLengthContra nba dec σs w i N m htrack hstd hsp
          hkmin kdom hstab hcutlt p (by simpa only [s] using hp) hneR
          (by simpa only [s] using hLfresh) hle_next_p hp_base
          (heuristicRunDlt nba dec σs w i N htrack hprt hrun m) hl huW
      · have hfinalge : k ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
            (heuristicMergedLeftChildFinalCompSlot nba s x dec σs i hstd p hneL)).val :=
                Nat.le_of_not_lt hfinal
        exact heuristicLeftVisitFinalRankGeContra nba s x dec σs w i N htrack hstd
          p hneL hnext_eq hstab hcutlt hfinalge
    · exact heuristicEmptyRightContra nba s x dec i hstd kdom p
        (by simpa only [s] using hp) hneL hneR
  · have hrankp : k ≤ ((s.comps i).rank p : ℕ) := Nat.le_of_not_lt hp
    have hle_next_p : Soundness.profileLEk k
        (heuristicProfileConstruction nba dec σs w i N htrack (m + 1))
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
        (heuristicProfileConstruction nba dec σs w i N htrack m)
        (heuristicProfileConstruction nba dec σs w i N htrack (m + 1)))
    (hk : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).dominantRankFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (kdom : ∀ m ≥ i₀, k ≤ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).domRank)
    (hpool : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ m ≥ i₀, k ≤ kcutLast k (heuristicProfileConstruction nba dec σs w i N htrack m) := by
  intro m hm
  by_contra hcontra
  have hlt : kcutLast k (heuristicProfileConstruction nba dec σs w i N htrack m) < k := by
    omega
  have hconst : ∀ j ≥ m,
      heuristicProfileConstruction nba dec σs w i N htrack j
        = heuristicProfileConstruction nba dec σs w i N htrack m := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'i₀ : i₀ ≤ j' := Nat.le_trans hm hj'
      have hstab := hstable j' hj'i₀
      have hlt_j' : kcutLast k
          (heuristicProfileConstruction nba dec σs w i N htrack j') < k := by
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
  have hcutlt' : kcutLast k (heuristicProfileConstruction nba dec σs w i N htrack m') < k := by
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
    (hK : k ≤ s.dominantRankFam (heuristicFamily nba) nba x dec)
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
    (hK' : k ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).dominantRankFam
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

/-- **Frozen count eventually stabilizes.** If from `N` on no rank below `k` is
    an event, then the number of merged ranks below `k` is eventually constant
    across steps. -/
lemma heuristicFrozenCountStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (N : ℕ) {k : ℕ}
    (hK' : ∀ n ≥ N, k ≤ (heuristicRun nba dec σs w n).dominantRankFam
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
    have hK'' : k ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).dominantRankFam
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
