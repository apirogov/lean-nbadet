/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import
    LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.RightChildGroup

/-!
# Generic profile monotonicity: parent-profile seams

The parent-chain gap and all-`≥k` seams and the final `mergedRightChildFinalCompSlot` profile
domination.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

/-- **All-`≥k` parent-profile seam (`all` profile entries `≥ k`), family port.**  If the
    parent's source profile is entirely `≥ k`, then the slot-mapped profile of
    the ψ-position dominates the source profile extended by `rank p`. -/
lemma heuristicParentProfileAllGe {poolSizeN : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p : Fin (s.comps i).arity) (u : Fin c₁.arity) (J : ℕ)
    (ωs : SlotMap (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice k)
    (hω_lt : ∀ m : ℕ, m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm).r)
    (hpar_p : ((s.comps i).parent p = some parent_p))
    (hall_ge : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple parent_p, k ≤ x)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hslot_ω : u.val = ωs.ω
      (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
        (·.s.Nonempty)).length)
    (hJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J) (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have harity : ps.length = (s.comps i).arity * 2 + 1 := by
    change (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1
    rw [MComponent.toPreSlice_length]
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  let := dec
  refine parentProfileAllGeOfSlice nba (c := (s.comps i)) (x := x)
    (wi := s.WiFam (heuristicFamily nba) nba x i) (ps := ps) (k := k) (c₁ := c₁)
    (p := p) (parent_p := parent_p) (u := u) (J := J)
    harity hdisj_ps ?_ ωs ?_ D hD_len hrk ?_ hpar_p hall_ge hge hslot_ω hJ hJne hJp₁ hJp₂
  · intro j₀ hj
    have hpos : 2 * (j₀ : ℕ) + 1 < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa [ps, MComponent.toPreSlice_length] using hj
    simpa [ps] using heuristicRelocEntryRightOdd nba s x i hstd j₀ hpos
  · intro m hm
    exact hω_lt m hm
  · intro m hm
    exact hD_le m hm

/-- **Parent-chain gap seam (`parent` chain descends below `k`), family port.** -/
lemma heuristicParentProfileGap {poolSizeN : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p t₀ child : Fin (s.comps i).arity)
    (u : Fin c₁.arity) (J : ℕ)
    (kdom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (hb : b < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length), a ≠ b →
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[a]'ha).r
        ≠ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[b]'hb).r)
    (ωs : SlotMap (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice k)
    (hω_lt : ∀ m : ℕ, m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[m]'hm).r)
    (ψ : Fin (s.comps i).arity → Fin c₁.arity)
    (hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ ((s.comps i).rank j : ℕ))
    (hψ_parent : ∀ j, ((s.comps i).rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ ((s.comps i).parent j))
    (h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q : Fin (s.comps i).arity, (s.comps i).parent j = some q → ((s.comps i).rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ)
      (hz : z < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r < k →
      (∃ m : Fin (s.comps i).arity,
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r
          = ((s.comps i).rank m : ℕ))
        ∨ s.poolSize ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[z]'hz).r)
    (hpar_p : (s.comps i).parent p = some parent_p)
    (hq_ge : k ≤ ((s.comps i).rank parent_p : ℕ))
    (ht₀_ge : (parent_p : ℕ) ≤ (t₀ : ℕ))
    (ht₀_k : ((s.comps i).rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin (s.comps i).arity, (parent_p : ℕ) < (m : ℕ) → (m : ℕ) < (t₀ : ℕ) →
      k ≤ ((s.comps i).rank m : ℕ))
    (hchild_ge : (parent_p : ℕ) ≤ (child : ℕ))
    (hchild_lt : (child : ℕ) < (t₀ : ℕ))
    (hchild_par : (s.comps i).parent child = some t₀)
    (hchild_k : k ≤ ((s.comps i).rank child : ℕ))
    (hchild_chain : ∃ rest : List ℕ,
      RankTuple.rankProfile (s.comps i).toRankTuple parent_p
        = RankTuple.rankProfile (s.comps i).toRankTuple child ++ rest)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω
      (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
        (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
      (ψ j').val = ωs.ω
        (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take (2 * (j':ℕ) + 1)).filter
          (·.s.Nonempty)).length)
    (hJ : J < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  have harityArity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length]
    exact harityArity
  have hdisj_ps : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  let := dec
  refine parentProfileGapOfSlice nba (c := (s.comps i)) (x := x)
    (wi := s.WiFam (heuristicFamily nba) nba x i)
    (ps := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (k := k) (c₁ := c₁) harity hdisj_ps ?_ ?_ p parent_p t₀ child u J h_inj ωs hω_lt
    D hD_len hrk hD_le ψ hψ_rank hψ_parent h_parent_stays hclassify hpar_p hq_ge ht₀_ge
    ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain hge hge₁ hpre_lt_k
    hslot_ω ?_ hJ hJne hJp₁ hJp₂
  · intro j₀ hj
    have hpos : 2 * (j₀ : ℕ) + 1
        < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harityArity]; omega
    simpa [Nat.add_comm] using heuristicRelocEntryRightOdd nba s x i hstd j₀ hpos
  · intro m hm
    simpa [Nat.add_comm] using
      heuristicMergedRightChildFinalCompSlotRcSurvivorRankAtCount nba s x dec i hstd kdom m hm
  · intro j' hjk'
    simpa [Nat.add_comm] using hψ_img j' hjk'

/-- **Full right-child `rank ≥ k` seam (family).**  Dispatches root /
    `parent<k` / parent-chain gap / all-`≥k` with the constructed slot-map bundle. -/
lemma heuristicMergedRightChildFinalCompSlot_profileLEk_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
  obtain ⟨a0, ha0, _, _⟩ := heuristicRightChildSurvivorPos nba s x i dec hstd p hneP
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · exact heuristicMergedRightChildFinalCompSlot_profileLEk_ge_root nba s x dec σs i hstd p hneP
      hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact heuristicMergedRightChildFinalCompSlot_profileLEk_ge_parent nba s x dec σs i hstd hk
        kdom hdense dlt
        p q hq.symm hqk hneP hge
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
      let J := 2 * (p : ℕ) + 1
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
          = MComponent.rightChild nba (s.comps i) p x \ s.WiFam (heuristicFamily nba) nba x i :=
        heuristicRelocSetRight nba s x i hstd p hJ
      have hJne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hneP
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
      have hslot_ω : (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP).val
          = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
              (·.s.Nonempty)).length :=
        heuristicMergedRightChildFinalCompSlot_slotEq nba s x dec σs i hstd hm p hneP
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
          p q t₀ child (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) J kdom
              h_inj ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMergedRightChildFinalCompSlot_bundleDLe nba s x dec σs i hm)
          (heuristicMergedRightChildSlotOrDefault nba s x dec σs i hstd dlt) hψ_rank hψ_parent
              h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (heuristicMergedRightChildFinalCompSlot_rank_ge nba s x dec σs i hstd hk kdom hdense p
              hneP hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact heuristicParentProfileAllGe nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q (heuristicMergedRightChildFinalCompSlot nba s x dec σs i hstd p hneP) J ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMergedRightChildFinalCompSlot_bundleDLe nba s x dec σs i hm) hq.symm hall_ge hge
              hslot_ω
          hJ hJne hJp₁ hJp₂

end LeanNbadet.Determinize.GenericHeuristic
