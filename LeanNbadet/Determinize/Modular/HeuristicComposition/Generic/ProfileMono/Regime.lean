/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ProfileMono.Mhpsi

/-!
# Generic profile monotonicity: regime seams

Regime-(i)/(ii) seams and the final `mhpsiF` profile domination.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

/-- **Regime-(ii) seam (`all` profile entries `≥ k`), family port.**  If the
    parent's source profile is entirely `≥ k`, then the slot-mapped profile of
    the ψ-position dominates the source profile extended by `rank p`. -/
lemma heuristicGekRegimeAllGe {poolSizeN : ℕ} [Fintype Q]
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
  have hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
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
  have hp_lt_q : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar_p
  obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
    RankTuple.rankProfile_head_le (s.comps i).toRankTuple parent_p
  obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
    RankTuple.rankProfile_head_le c₁ u
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  have hj021 : 2 * (j₀ : ℕ) + 1 < ps.length := by rw [harity]; omega
  have hpos0 : 2 * (j₀ : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [← MComponent.toPreSlice_length (s.relocCompFam (heuristicFamily nba) nba x i)]
    exact hj021
  have hrc_j0 : (ps[2 * (j₀ : ℕ) + 1]'hj021)
      = ⟨MComponent.rightChild nba (s.comps i) j₀ x
          \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank j₀ : ℕ)⟩ :=
    heuristicRelocEntryRightOdd nba s x i hstd j₀ hpos0
  have hRC_mem : (⟨MComponent.rightChild nba (s.comps i) j₀ x
      \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank j₀ : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hrc_j0]; exact List.getElem_mem _
  have h₁_le : h₁ ≤ r₀ := by
    by_cases hne_j0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).s.Nonempty
    · obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps (ps[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem_mem _) hne_j0
      have he's' : e'.s = (ps[2 * (j₀ : ℕ) + 1]'hj021).s := he's
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u (2 * (j₀ : ℕ) + 1)
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hj021 hne_j0
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J (2 * (j₀ : ℕ) + 1) (by omega) hj021))
        e' he'mem he's'
      have hb := hbound_new z hzu
      have hrj0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).r = ((s.comps i).rank j₀ : ℕ) := by
        rw [hrc_j0]
      omega
    · obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (j₀ : ℕ) + 1) (by omega) hj021 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (j₀ : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q) (ps[2 * (j₀ : ℕ) + 1]'hj021)
          (List.getElem?_eq_getElem hiM_len) (List.getElem?_eq_getElem hj021)
          (by omega) hwin_empty hxs_get hne_j0
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u iM
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hb := hbound_new z hzu
      have hrj0 : (ps[2 * (j₀ : ℕ) + 1]'hj021).r = ((s.comps i).rank j₀ : ℕ) := by
        rw [hrc_j0]
      omega
  have hall_p : ∀ x ∈ (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]), k ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall_ge x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hge
  have hL_old : (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]) = r₀ :: (tR ++ [((s.comps i).rank p : ℕ)]) := by
    rw [hrp_old, List.cons_append]
  have hcut_old : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]) = [r₀] := by
    rw [hL_old]
    exact kcut_cons_ge _ (hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self))
  obtain ⟨t₁, hcut_new⟩ := kcut_cons_head (k := k) (h := h₁) tN
  simp only [profileLEk]
  rcases Nat.lt_or_eq_of_le h₁_le with hlt | heq
  · refine Or.inl ?_
    rw [hrp_new, hcut_new, hcut_old]
    exact profileLT_cons_singleton t₁ hlt
  · refine Or.inr ?_
    rw [hcut_old, hrp_new]
    rw [kcut_cons_ge tN (by
      have hk0 : k ≤ r₀ := hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self)
      omega)]
    rw [heq]

/-- **Regime-(i) seam (`parent` chain descends below `k`), family port.** -/
lemma heuristicGekRegimeGap {poolSizeN : ℕ} [Fintype Q]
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
  have hpos_child : 2 * (child : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harityArity]
    omega
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let pr := prune ps
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    fun j₁ j₂ hle _ => filter_nonempty_position_mono ps j₁ j₂ hle
  -- (α) the RC(t₀) survivor anchor: the pruned entry at σ(2t₀ + 1) has rank t₀
  have hq21 : 2 * (t₀ : ℕ) + 1 < ps.length := by
    rw [harity]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    heuristicMhpsiFRcSurvivorRankAtCount nba s x dec i hstd kdom t₀ ht₀_k
  -- (γ) position order: u < ψ t₀ (right-anchored strictness at the anchor)
  have h_p_lt_t0 : (p : ℕ) < (t₀ : ℕ) :=
    Nat.lt_of_lt_of_le (RankTuple.parent_right_of (s.comps i).toRankTuple hpar_p) ht₀_ge
  obtain ⟨haJ, haJ_len, -, haJ_count⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have huJ_len : ((ps.take J).filter (·.s.Nonempty)).length
      < (prune ps).slice.length := haJ_count ▸ haJ_len
  have hu_lt_ψt0 : u.val < (ψ t₀).val := by
    rw [hslot_ω, hψt0_sigma]
    exact ωs.noskip_at ⟨_, huJ_len⟩ ⟨_, hct₀⟩
      (filter_nonempty_position_lt ps J (2 * (t₀ : ℕ) + 1) hJ hq21 (by omega) hJne)
      (lt_of_eq_of_lt ht₀rank ht₀_k)
  have hu_lt_ψt0' : (u : ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
  -- (δ)+(ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k —
  -- via the pipeline prelude (a <k slot has a <k pruned position in the
  -- slot map's image) and the shared classify/pinning core
  have hexcl_c1 : ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) := by
    intro j' huj' hj't₀
    by_contra hlt_k
    obtain ⟨l, hl_len, hl_img, hl_r⟩ := hpre_lt_k j' (by omega)
    -- place l in the pruned window [σ(J), σ(2t₀ + 1))
    have hJl : ((ps.take J).filter (·.s.Nonempty)).length ≤ l := by
      by_contra hgt
      have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
        (Nat.le_of_lt (by omega))
      rw [hl_img, ← hslot_ω] at h1
      omega
    have hlt₀ : l < ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length := by
      by_contra hge'
      have h1 := ωs.mono ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length l
        (Nat.le_of_not_lt hge')
      rw [← hψt0_sigma, hl_img] at h1
      omega
    -- classify l: its pruned rank < k is some component m's rank, or fresh
    rcases hclassify l hl_len hl_r with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact hl_r
      -- the survivor of RC(m) sits at σ(2m + 1) with exactly rank m
      have hm21 : 2 * (m : ℕ) + 1 < ps.length := by
        rw [harity]; omega
      obtain ⟨hmm, hmrank⟩ :=
        heuristicMhpsiFRcSurvivorRankAtCount nba s x dec i hstd kdom m hm_lt_k
      have hlm : l = ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length := by
        by_contra hne
        exact h_inj l ((ps.take (2 * (m : ℕ) + 1)).filter (·.s.Nonempty)).length
          hl_len hmm hne (by rw [hm_rk]; exact hmrank.symm)
      -- the ψ-order pinnings
      have hψm_img := hψ_img m hm_lt_k
      have hu_lt_ψm : u.val < (ψ m).val := by
        rw [hψm_img, ← hlm, hl_img]; exact huj'
      have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by
        rw [hψm_img, ← hlm, hl_img]; exact hj't₀
      -- m < t₀: else σ(2t₀ + 1) ≤ l and monotonicity flips the order
      have h_m_lt_t0 : (m : ℕ) < (t₀ : ℕ) := by
        by_contra hge2
        have h1 := ωs.mono ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length l
          (by rw [hlm]; exact hcount_mono (2 * (t₀ : ℕ) + 1) (2 * (m : ℕ) + 1) (by omega) hm21)
        rw [← hψt0_sigma, hl_img] at h1
        omega
      -- m > p: else l ≤ σ(J) and monotonicity flips the order
      have h_m_gt_p : (p : ℕ) < (m : ℕ) := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · exfalso
          have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
            (by rw [hlm]; exact hcount_mono (2 * (m : ℕ) + 1) J (by omega) hJ)
          rw [hl_img, ← hslot_ω] at h1
          omega
        · exfalso
          have hmp : m = p := Fin.eq_of_val_eq heq
          rw [hmp] at hm_lt_k
          omega
      -- m ∈ (p, t₀): excluded (m = parent_p, parent_interval, hexcl_t₀)
      by_cases hmp2 : (m : ℕ) = (parent_p : ℕ)
      · have hme : m = parent_p := Fin.eq_of_val_eq hmp2
        rw [hme] at hm_lt_k
        have hq := hq_ge
        omega
      rcases Nat.lt_or_ge (m : ℕ) (parent_p : ℕ) with hmlt | hmge
      · have hrk_p_le_m := RankTuple.parent_interval (s.comps i).toRankTuple hpar_p
          (k := m) (by omega) (by omega)
        omega
      · have hexcl' := hexcl_t₀ m (by omega) (by omega)
        omega
    · -- fresh: the slot's pruned rank ≥ s.poolSize > rank p ≥ k — contra
      have hfresh' : s.poolSize ≤ ((prune ps).slice.get ⟨l, hl_len⟩).r :=
        hfresh
      have h1 : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      have hthis : s.poolSize < ((s.comps i).rank p : ℕ) :=
        lt_of_le_of_lt hfresh' (lt_of_lt_of_le hl_r hge)
      exact absurd hthis (not_lt.mpr (le_of_lt h1))
  -- (η) old side: parent_p's chain down to t₀; child lies on the chain
  obtain ⟨tail₀, hsplit₀, htail₀_k⟩ :=
    RankTuple.chain_split_of_bounded_candidate (s.comps i).toRankTuple k parent_p t₀
      hq_ge ht₀_k ht₀_ge
      hexcl_t₀
  obtain ⟨rest₀, hchain_child⟩ := hchild_chain
  have hrp_child : RankTuple.rankProfile (s.comps i).toRankTuple child
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++ [((s.comps i).rank child : ℕ)] :=
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hchild_par
  have hA0_lt : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple t₀, x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le (s.comps i).toRankTuple t₀ x hx
    omega
  have hcut_old : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)])
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++ [((s.comps i).rank child : ℕ)] := by
    have h1 : RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]
        = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++
            (((s.comps i).rank child : ℕ) :: (rest₀ ++ [((s.comps i).rank p : ℕ)])) := by
      rw [hchain_child, hrp_child]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [h1]
    exact kcut_append_ge_cons (rest₀ ++ [((s.comps i).rank p : ℕ)]) hA0_lt hchild_k
  -- (θ) new side: chain split of rp c₁ u at ψ t₀ (with the head bound)
  have hc1_t0_lt : (c₁.rank (ψ t₀) : ℕ) < k := by
    have h1 := hψ_rank t₀ ht₀_k
    omega
  obtain ⟨b, tailN, hsplitN, hb_k, htailN_k, hhead_bound⟩ :=
    RankTuple.chain_split_head_le c₁ k u (ψ t₀) hge₁ hc1_t0_lt hu_lt_ψt0'
      hexcl_c1
  have hA1_lt : ∀ x ∈ RankTuple.rankProfile c₁ (ψ t₀), x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c₁ (ψ t₀) x hx
    omega
  have hcut_new : kcut k (RankTuple.rankProfile c₁ u)
      = RankTuple.rankProfile c₁ (ψ t₀) ++ [b] := by
    rw [hsplitN]
    exact kcut_append_ge_cons tailN hA1_lt hb_k
  -- (ι) the <k prefixes correspond (cross-component chain at t₀)
  have h_chain_t0 : profileLEk k (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile (s.comps i).toRankTuple t₀) :=
    RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple c₁ ψ
      (fun j => ((s.comps i).rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k t₀ ht₀_k
  have hkcX : kcut k (RankTuple.rankProfile c₁ (ψ t₀))
      = RankTuple.rankProfile c₁ (ψ t₀) := kcut_of_all_lt hA1_lt
  have hkcY : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple t₀)
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ :=
    kcut_of_all_lt hA0_lt
  have hkc_chain : profileLT (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile (s.comps i).toRankTuple t₀) ∨
      RankTuple.rankProfile c₁ (ψ t₀) = RankTuple.rankProfile (s.comps i).toRankTuple t₀ := by
    have h2' := h_chain_t0
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  -- (κ) the boundary crux: b ≤ rank child, via the survivor slot of
  -- the RC(child) step entry (its own survivor if nonempty, else the
  -- nearest absorber to its left, per prune_absorb_empty_rank_le)
  have hp_lt_pp : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (s.comps i).toRankTuple hpar_p
  have hp_lt_child : (p : ℕ) < (child : ℕ) := by omega
  have hc21 : 2 * (child : ℕ) + 1 < ps.length := by
    rw [harity]; omega
  have hrc_child_s : (ps[2 * (child : ℕ) + 1]'hc21).s
      = MComponent.rightChild nba (s.comps i) child x \ s.WiFam (heuristicFamily nba) nba x i :=
    congrArg PreEntry.s (heuristicRelocEntryRightOdd nba s x i hstd child hpos_child)
  have hrj_child : (ps[2 * (child : ℕ) + 1]'hc21).r = ((s.comps i).rank child : ℕ) :=
    congrArg PreEntry.r (heuristicRelocEntryRightOdd nba s x i hstd child hpos_child)
  have hmem_child : (ps[2 * (child : ℕ) + 1]'hc21) ∈ ps := List.getElem_mem hc21
  have hcrux : b ≤ ((s.comps i).rank child : ℕ) := by
    by_cases hne_rcc : (ps[2 * (child : ℕ) + 1]'hc21).s.Nonempty
    · -- RC(child) survives on its own
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          (ps[2 * (child : ℕ) + 1]'hc21) hmem_child hne_rcc
      have hσlt : ωs.ω ((ps.take (2 * (child : ℕ) + 1)).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps (2 * (child : ℕ) + 1) hc21 hne_rcc
        have hcc : ((ps.take (2 * (child : ℕ) + 1)).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩
          (filter_nonempty_position_lt ps (2 * (child : ℕ) + 1) (2 * (t₀ : ℕ) + 1)
            hc21 hq21 (by omega) hne_rcc)
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
        u (2 * (child : ℕ) + 1) ωs hω_lt D hD_len hrk hD_le hdisj_ps
        hc21 hne_rcc
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (2 * (child : ℕ) + 1) (by omega) hc21))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσlt
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · -- z = u: b ≤ c₁.rank u = c₁.rank z ≤ e'.r ≤ rank child
        have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := RankTuple.rankProfile_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
    · -- RC(child) is empty: the nearest survivor absorbs it
      -- (packaged `last_nonempty_before` idiom)
      obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (2 * (child : ℕ) + 1)
          (by omega) hc21 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (2 * (child : ℕ) + 1)
          (ps[iM]'hiM_len : PreEntry Q)
          (ps[2 * (child : ℕ) + 1]'hc21)
          (List.getElem?_eq_getElem hiM_len)
          (List.getElem?_eq_getElem hc21)
          (by omega)
          hwin_empty
          hxs_get hne_rcc
      -- σ(iM) bounds: u.val ≤ σ(iM) < ψ t₀ (strict step at iM)
      have hσltM : ωs.ω ((ps.take iM).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps iM hiM_len hxs_get
        have hcc : ((ps.take iM).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        have hstep : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (iM + 1)).filter (·.s.Nonempty)).length :=
          filter_nonempty_position_lt ps iM (iM + 1) hiM_len
            (by omega) (by omega) hxs_get
        have hmono2 := hcount_mono (iM + 1) (2 * (t₀ : ℕ) + 1) (by omega) hq21
        have hbcM : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (2 * (t₀ : ℕ) + 1)).filter (·.s.Nonempty)).length := by omega
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩ hbcM
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
        u iM ωs hω_lt D hD_len hrk hD_le hdisj_ps
        hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσltM
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := RankTuple.rankProfile_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
  -- (λ) finish: compare the decomposed k-cuts
  simp only [profileLEk]
  rw [hcut_new, hcut_old]
  exact profileLT_append_boundaries hA1_lt hA0_lt hb_k hchild_k hkc_chain
    hcrux



/-- **Full right-child `rank ≥ k` seam (family).**  Dispatches root /
    `parent<k` / regime-i / regime-ii with the constructed slot-map bundle. -/
lemma heuristicMhpsiF_profileLEk_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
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
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (heuristicMhpsiF nba s x dec σs i hstd p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  have hsp : s.poolSize ≤ s.stepPool := by
    have h := s.stepPool_bound i
    omega
  obtain ⟨a0, ha0, _, _⟩ := heuristicRightChildSurvivorPos nba s x i dec hstd p hneP
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · exact heuristicMhpsiF_profileLEk_ge_root nba s x dec σs i hstd p hneP hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact heuristicMhpsiF_profileLEk_ge_parent nba s x dec σs i hstd hk kdom hdense dlt
        p q hq.symm hqk hneP hge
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
      have hslot_ω : (heuristicMhpsiF nba s x dec σs i hstd p hneP).val
          = ωs.ω (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take J).filter
              (·.s.Nonempty)).length :=
        heuristicMhpsiF_slotEq nba s x dec σs i hstd hm p hneP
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
          p q t₀ child (heuristicMhpsiF nba s x dec σs i hstd p hneP) J kdom h_inj ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm)
          (heuristicMhpsiFOr nba s x dec σs i hstd dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (heuristicMhpsiF_rank_ge nba s x dec σs i hstd hk kdom hdense p hneP hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact heuristicGekRegimeAllGe nba s x dec i hstd k
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
          p q (heuristicMhpsiF nba s x dec σs i hstd p hneP) J ωs hωlt
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toPreSlice hDlen hrk
          (heuristicMhpsiF_bundleDLe nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω
          hJ hJne hJp₁ hJp₂

end LeanNbadet.Determinize.GenericHeuristic
