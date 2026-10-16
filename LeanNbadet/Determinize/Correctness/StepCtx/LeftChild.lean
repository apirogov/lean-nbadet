/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.StepCtx.RightChild

/-!
# The σ left-child step

## Contents
- The left-child `< k` step (`left_child_lt_k_stepσ`): the LC and RC
  survivors are adjacent slots and `c₁.parent u_lc = ψ p`.
- The left-child `≥ k` step (`left_child_ge_k_stepσ`).

Thesis: the left-child seam step (det:1454–1536).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The σ left-child `< k` step (M4.4c C3', the σ mirror of
    `left_child_lt_k_step`).**  Rank `p < k` makes RC(p) nonempty, so the
    LC(p) and RC(p) survivors sit at adjacent pruned positions `σ(2p)` and
    `σ(2p+1)`; the slot map keeps them adjacent (`noSkip`) and strictly
    ordered (mono+C1 at the RC anchor), hence equal slot values differ by
    exactly one and `c₁.parent u_lc = ψ p`.  The rank comparison
    `c₁.rank (ψ p) < c₁.rank u_lc` is value-based: the RC survivor's C1
    singleton has merged value exactly `rank p`, while every member of the
    LC group has rank `> rank p` (members other than the LC survivor have
    rank `≥ k` by C1; the LC survivor itself is fresh or consolidated-green),
    so M1 gives merged value `≥ rank p + 1` and the value-based dense-order
    strictness finishes. -/
lemma left_child_lt_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u_lc : Fin c₁.arity)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  set ps := step nba c x
  set pr := prune ps
  set σK := stepMergeSpec nba c x σs hne
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σK h_inj)
  -- the step entries at 2p / 2p+1
  have hp2 : 2 * (p:ℕ) < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hp21 : 2 * (p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hlc_s : (ps[2 * (p:ℕ)]'hp2).s = leftChild nba c p x :=
    congrArg PreEntry.s (step_entry_leftChild nba c x p hp2)
  have hrc_s : (ps[2 * (p:ℕ)+1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  -- RC(p) is nonempty (rank p < k ≤ domRank)
  have h_rc_entry_nonempty : (rightChild nba c p x).Nonempty :=
    nonempty_of_rank_lt_domRank ps ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
      (rightChild_rank_is_original nba c p x)
      (hp_rank.trans_le hdom)
  have hne_rc : (ps[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
    rw [hrc_s]
    exact h_rc_entry_nonempty
  -- the survivor positions = the counts
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty ps
    (2 * (p:ℕ)) hp2 (by rw [hlc_s]; exact h_lc_nonempty)
  obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty ps
    (2 * (p:ℕ)+1) hp21 hne_rc
  have hset_L : ((prune ps).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hset_R : ((prune ps).slice[aR]'haR).s = rightChild nba c p x :=
    haR_s.trans hrc_s
  -- position adjacency
  have hadj : aR = aL + 1 :=
    lc_rc_survivor_positions_adjacent nba c x p
      h_lc_nonempty h_rc_entry_nonempty aL aR haL haR hset_L hset_R
  -- the RC survivor's exact rank (the anchor for the order step)
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hidx_eq_ar : idx = aR := prune_slice_set_injective ps
    (step_pairwise_disjoint nba c x) idx aR hidx haR
    (by
      have h1 : ((prune ps).slice[idx]'hidx).s = ((prune ps).slice[aR]'haR).s :=
        hs.trans hset_R.symm
      exact h1)
  have hFinEq : (⟨idx, hidx⟩ : Fin pr.slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hidx_eq_ar
  have hgetR : (pr.slice.get ⟨idx, hidx⟩ : PreEntry Q).r = (pr.slice[aR]'haR).r := by
    rw [hFinEq, List.get_eq_getElem]
  have hr2 : (pr.slice.get ⟨idx, hidx⟩).r = (c.rank p : ℕ) := hr
  have hrank_R : (pr.slice[aR]'haR).r = (c.rank p : ℕ) := hgetR.symm.trans hr2
  -- the slot forms (the counts identified with the survivor positions)
  have hcJ : ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      < pr.slice.length := haL_cnt ▸ haL
  have hcR : ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
      < pr.slice.length := haR_cnt ▸ haR
  have huJ : mergeSlotMapω σK ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      = σK.grp ⟨aL, haL⟩ :=
    (dite_eq_left hcJ).trans (congrArg σK.grp (Fin.ext haL_cnt.symm))
  have huR : mergeSlotMapω σK ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
      = σK.grp ⟨aR, haR⟩ :=
    (dite_eq_left hcR).trans (congrArg σK.grp (Fin.ext haR_cnt.symm))
  have hulc_grp : u_lc.val = σK.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  have hurc_grp : (ψ p).val = σK.grp ⟨aR, haR⟩ := (hψ_img p hp_rank).trans huR
  -- u_lc < ψ p (mono + C1 at the anchor's rank p < k)
  have hanchor : (pr.slice[aR]'haR).r < k := by rw [hrank_R]; exact hp_rank
  have haLRa : (aL : ℕ) ≤ aR := by omega
  have hnos : σK.grp ⟨aL, haL⟩ < σK.grp ⟨aR, haR⟩ := by
    have hmono := σK.mono ⟨aL, haL⟩ ⟨aR, haR⟩ haLRa
    by_contra hge
    have heq : σK.grp ⟨aL, haL⟩ = σK.grp ⟨aR, haR⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σK.lt_k_single ⟨aR, haR⟩
      (by have h := hdom; omega : (pr.slice[aR]'haR).r < pr.domRank) ⟨aL, haL⟩ heq
    have hsingle' : (aL : ℕ) = aR := hsingle
    omega
  have hulc_urc : u_lc.val < (ψ p).val := by
    rw [hulc_grp, hurc_grp]
    exact hnos
  -- and the reverse at distance one (noSkip)
  have hbnd : aL + 1 < pr.slice.length := by omega
  have hstep : σK.grp ⟨aL + 1, hbnd⟩ ≤ σK.grp ⟨aL, haL⟩ + 1 :=
    σK.noSkip ⟨aL, haL⟩ hbnd
  have hFinEq2 : (⟨aL + 1, hbnd⟩ : Fin pr.slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hadj.symm
  have hgrpEq : σK.grp ⟨aL + 1, hbnd⟩ = σK.grp ⟨aR, haR⟩ := congrArg σK.grp hFinEq2
  have hle : (ψ p).val ≤ u_lc.val + 1 := by
    rw [hurc_grp, hulc_grp]
    omega
  have hrc_eq : (ψ p).val = u_lc.val + 1 := by omega
  -- merged values: value(ψ p) = rank p (C1 singleton), value(u_lc) ≥ rank p + 1
  have hurcb : (ψ p).val < σK.grpMax + 1 := by
    have h1 := (ψ p).isLt
    have h2 := hArM
    omega
  have hubb : u_lc.val < σK.grpMax + 1 := by
    have h1 := u_lc.isLt
    have h2 := hArM
    omega
  have hme := mergedEntry_of_lt_k σK hdom ⟨aR, haR⟩ hanchor
  have hFinEq3 : (⟨(ψ p).val, hurcb⟩ : Fin (σK.grpMax + 1))
      = ⟨σK.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σK.grp_le_grpMax ⟨aR, haR⟩)⟩ :=
    Fin.ext hurc_grp
  have hval_R : (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r = (c.rank p : ℕ) := by
    calc (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r
        = (mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σK.grp_le_grpMax ⟨aR, haR⟩)⟩).r :=
          congrArg (fun z => (mergedEntry pr.slice σK z : PreEntry Q).r) hFinEq3
      _ = (pr.slice[aR]'haR).r := by
        have h : (mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σK.grp_le_grpMax ⟨aR, haR⟩)⟩).r
            = (pr.slice[aR]'haR).r :=
          congrArg (fun e => (e : PreEntry Q).r) hme
        exact h
      _ = (c.rank p : ℕ) := hrank_R
  -- every member of u_lc's group has rank > rank p
  have hmem : ∀ i : Fin pr.slice.length, σK.grp i = σK.grp ⟨aL, haL⟩ →
      (c.rank p : ℕ) + 1 ≤ (pr.slice[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = aL
    · -- i = aL: the LC survivor — fresh (poolSize + p) or consolidated-green
      have hientry : (pr.slice[i]'i.isLt).r = (pr.slice[aL]'haL).r := by
        have hFe : (⟨aL, haL⟩ : Fin pr.slice.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      by_cases hcons : (pr.slice[aL]'haL).r = poolSize + (p:ℕ)
      · have hsl : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        omega
      · have hdomc : pr.domRank ≤ (pr.slice[aL]'haL).r :=
          consolidated_green_floor ps ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty
            (fun e' he' hs' => (congrArg PreEntry.r
              (pairwise_set_entry_eq ps (step_pairwise_disjoint nba c x)
                ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
                (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm)).symm)
            (pr.slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h1 := hdom
        omega
    · -- i ≠ aL: rank < k would make i a C1 singleton → i = aL — contra
      by_cases hlt : (pr.slice[i]'i.isLt).r < k
      · have hsingle := σK.lt_k_single i (Nat.lt_of_lt_of_le hlt hdom) ⟨aL, haL⟩ hi.symm
        have heq' : aL = (i : ℕ) := hsingle
        omega
      · omega
  have hmem' : ∀ i : Fin pr.slice.length,
      σK.grp i = ((⟨u_lc.val, hubb⟩ : Fin (σK.grpMax + 1)) : ℕ) →
      (c.rank p : ℕ) + 1 ≤ (pr.slice[i]'i.isLt).r := by
    intro i hi
    exact hmem i (hi.trans hulc_grp)
  have hM1 : (c.rank p : ℕ) + 1
      ≤ (mergedEntry pr.slice σK ⟨u_lc.val, hubb⟩).r :=
    mergedEntry_ge_of_members_ge σK ⟨u_lc.val, hubb⟩ ((c.rank p : ℕ) + 1) hmem'
  -- the merged-value order, then the dense-order strictness between the two
  have hval_lt : (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r
      < (mergedEntry pr.slice σK ⟨u_lc.val, hubb⟩).r := by
    rw [hval_R]
    omega
  have hurc_nlen : (ψ p).val < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := hurcb
    have h2 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hulc_nlen : u_lc.val < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := hubb
    have h2 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hurc_mlen : (ψ p).val < (mergeSlice pr.slice σK).length := by omega
  have hulc_mlen : u_lc.val < (mergeSlice pr.slice σK).length := by omega
  have h1mg : ((mergeSlice pr.slice σK)[(ψ p).val]'hurc_mlen).r
      = (mergedEntry pr.slice σK ⟨(ψ p).val, hurcb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σK ⟨(ψ p).val, hurcb⟩ hurc_mlen)
  have h2mg : ((mergeSlice pr.slice σK)[u_lc.val]'hulc_mlen).r
      = (mergedEntry pr.slice σK ⟨u_lc.val, hubb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σK ⟨u_lc.val, hubb⟩ hulc_mlen)
  have hmg_lt : ((mergeSlice pr.slice σK)[(ψ p).val]'hurc_mlen).r
      < ((mergeSlice pr.slice σK)[u_lc.val]'hulc_mlen).r := by
    rw [h1mg, h2mg]
    exact hval_lt
  have hdense_cmp : ((normalize (mergeSlice pr.slice σK))[(ψ p).val]'hurc_nlen).r
      < ((normalize (mergeSlice pr.slice σK))[u_lc.val]'hulc_nlen).r :=
    (normalize_rank_lt_iff (mergeSlice pr.slice σK) (ψ p).val u_lc.val
      hurc_mlen hulc_mlen hmg_inj).mp hmg_lt
  -- the c₁-rank compare
  have hurc_r : (c₁.rank (ψ p) : ℕ)
      = ((normalize (mergeSlice pr.slice σK))[(ψ p).val]'hurc_nlen).r := by
    have h := hc1_rank_nsσ (ψ p)
    rw [List.get_eq_getElem] at h
    exact h
  have hulc_r : (c₁.rank u_lc : ℕ)
      = ((normalize (mergeSlice pr.slice σK))[u_lc.val]'hulc_nlen).r := by
    have h := hc1_rank_nsσ u_lc
    rw [List.get_eq_getElem] at h
    exact h
  have hcmp : (c₁.rank (ψ p) : ℕ) < (c₁.rank u_lc : ℕ) := by
    rw [hurc_r, hulc_r]
    exact hdense_cmp
  -- parent + assemble
  have hmin : ∀ k' : Fin c₁.arity, (u_lc:ℕ) < (k':ℕ) → (k':ℕ) < (ψ p).val →
      (c₁.rank u_lc : ℕ) ≤ (c₁.rank k' : ℕ) := fun k' h1 h2 => by omega
  have h_par_eq : c₁.parent u_lc = some (ψ p) :=
    parent_eq_some c₁ hulc_urc hcmp hmin
  have h_rp_eq : rankProfile c₁ u_lc =
      rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)] :=
    rankProfile_cons_parent c₁ h_par_eq
  have h_app : profileLEk k (rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)])
      (rankProfile c₁ (ψ p)) := by
    rcases Nat.lt_or_ge (c₁.rank u_lc : ℕ) k with hlt_lc | hge_lc
    · exact profileLEk_append_lt hlt_lc
    · exact profileLEk_append_ge hge_lc
  have h_chain : profileLEk k (rankProfile c₁ (ψ p)) (rankProfile c p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank
  rw [h_rp_eq]
  exact profileLEk_trans k h_app h_chain

lemma left_child_lt_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r)
    (σ : MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (σ))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = mergeSlotMapω (σ)
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u_lc : Fin c₁.arity)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (σ)
      (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  have hmg_len : (mergeSlice (prune (step nba c x)).slice σ).length = σ.grpMax + 1 :=
    mergeSlice_length σ
  have hArM : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length :=
    h_arityσ.trans (normalize_length _)
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σ h_inj)
  -- the step entries at 2p / 2p+1
  have hp2 : 2 * (p:ℕ) < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hp21 : 2 * (p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hlc_s : ((step nba c x)[2 * (p:ℕ)]'hp2).s = leftChild nba c p x :=
    congrArg PreEntry.s (step_entry_leftChild nba c x p hp2)
  have hrc_s : ((step nba c x)[2 * (p:ℕ)+1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  -- RC(p) is nonempty (rank p < k ≤ domRank)
  have h_rc_entry_nonempty : (rightChild nba c p x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
      (rightChild_rank_is_original nba c p x)
      (hp_rank.trans_le hdom)
  have hne_rc : ((step nba c x)[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
    rw [hrc_s]
    exact h_rc_entry_nonempty
  -- the survivor positions = the counts
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty (step nba c x)
    (2 * (p:ℕ)) hp2 (by rw [hlc_s]; exact h_lc_nonempty)
  obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty (step nba c x)
    (2 * (p:ℕ)+1) hp21 hne_rc
  have hset_L : ((prune (step nba c x)).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hset_R : ((prune (step nba c x)).slice[aR]'haR).s = rightChild nba c p x :=
    haR_s.trans hrc_s
  -- position adjacency
  have hadj : aR = aL + 1 :=
    lc_rc_survivor_positions_adjacent nba c x p
      h_lc_nonempty h_rc_entry_nonempty aL aR haL haR hset_L hset_R
  -- the RC survivor's exact rank (the anchor for the order step)
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hidx_eq_ar : idx = aR := prune_slice_set_injective (step nba c x)
    (step_pairwise_disjoint nba c x) idx aR hidx haR
    (by
      have h1 : ((prune (step nba c x)).slice[idx]'hidx).s
          = ((prune (step nba c x)).slice[aR]'haR).s :=
        hs.trans hset_R.symm
      exact h1)
  have hFinEq : (⟨idx, hidx⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hidx_eq_ar
  have hgetR : ((prune (step nba c x)).slice.get ⟨idx, hidx⟩ : PreEntry Q).r
      = ((prune (step nba c x)).slice[aR]'haR).r := by
    rw [hFinEq, List.get_eq_getElem]
  have hr2 : ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r = (c.rank p : ℕ) := hr
  have hrank_R : ((prune (step nba c x)).slice[aR]'haR).r = (c.rank p : ℕ) := hgetR.symm.trans hr2
  -- the slot forms (the counts identified with the survivor positions)
  have hcJ : (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := haL_cnt ▸ haL
  have hcR : (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := haR_cnt ▸ haR
  have huJ : mergeSlotMapω σ (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      = σ.grp ⟨aL, haL⟩ :=
    (dite_eq_left hcJ).trans (congrArg σ.grp (Fin.ext haL_cnt.symm))
  have huR : mergeSlotMapω σ (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
      = σ.grp ⟨aR, haR⟩ :=
    (dite_eq_left hcR).trans (congrArg σ.grp (Fin.ext haR_cnt.symm))
  have hulc_grp : u_lc.val = σ.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  have hurc_grp : (ψ p).val = σ.grp ⟨aR, haR⟩ := (hψ_img p hp_rank).trans huR
  -- u_lc < ψ p (mono + C1 at the anchor's rank p < k)
  have hanchor : ((prune (step nba c x)).slice[aR]'haR).r < k := by rw [hrank_R]; exact hp_rank
  have haLRa : (aL : ℕ) ≤ aR := by omega
  have hnos : σ.grp ⟨aL, haL⟩ < σ.grp ⟨aR, haR⟩ := by
    have hmono := σ.mono ⟨aL, haL⟩ ⟨aR, haR⟩ haLRa
    by_contra hge
    have heq : σ.grp ⟨aL, haL⟩ = σ.grp ⟨aR, haR⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σ.lt_k_single ⟨aR, haR⟩
      (by have h := hdom; omega : ((prune (step nba c x)).slice[aR]'haR).r
          < (prune (step nba c x)).domRank) ⟨aL, haL⟩ heq
    have hsingle' : (aL : ℕ) = aR := hsingle
    omega
  have hulc_urc : u_lc.val < (ψ p).val := by
    rw [hulc_grp, hurc_grp]
    exact hnos
  -- and the reverse at distance one (noSkip)
  have hbnd : aL + 1 < (prune (step nba c x)).slice.length := by omega
  have hstep : σ.grp ⟨aL + 1, hbnd⟩ ≤ σ.grp ⟨aL, haL⟩ + 1 :=
    σ.noSkip ⟨aL, haL⟩ hbnd
  have hFinEq2 : (⟨aL + 1, hbnd⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
    Fin.ext hadj.symm
  have hgrpEq : σ.grp ⟨aL + 1, hbnd⟩ = σ.grp ⟨aR, haR⟩ := congrArg σ.grp hFinEq2
  have hle : (ψ p).val ≤ u_lc.val + 1 := by
    rw [hurc_grp, hulc_grp]
    omega
  have hrc_eq : (ψ p).val = u_lc.val + 1 := by omega
  -- merged values: value(ψ p) = rank p (C1 singleton), value(u_lc) ≥ rank p + 1
  have hurcb : (ψ p).val < σ.grpMax + 1 := by
    have h1 := (ψ p).isLt
    have h2 := hArM
    omega
  have hubb : u_lc.val < σ.grpMax + 1 := by
    have h1 := u_lc.isLt
    have h2 := hArM
    omega
  have hme := mergedEntry_of_lt_k σ hdom ⟨aR, haR⟩ hanchor
  have hFinEq3 : (⟨(ψ p).val, hurcb⟩ : Fin (σ.grpMax + 1))
      = ⟨σ.grp ⟨aR, haR⟩, Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨aR, haR⟩)⟩ :=
    Fin.ext hurc_grp
  have hval_R : (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r
      = (c.rank p : ℕ) := by
    calc (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r
        = (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨aR, haR⟩)⟩).r :=
          congrArg (fun z => (mergedEntry (prune (step nba c x)).slice σ z : PreEntry Q).r) hFinEq3
      _ = ((prune (step nba c x)).slice[aR]'haR).r := by
        have h : (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨aR, haR⟩,
            Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨aR, haR⟩)⟩).r
            = ((prune (step nba c x)).slice[aR]'haR).r :=
          congrArg (fun e => (e : PreEntry Q).r) hme
        exact h
      _ = (c.rank p : ℕ) := hrank_R
  -- every member of u_lc's group has rank > rank p
  have hmem : ∀ i : Fin (prune (step nba c x)).slice.length, σ.grp i = σ.grp ⟨aL, haL⟩ →
      (c.rank p : ℕ) + 1 ≤ ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = aL
    · -- i = aL: the LC survivor — fresh (poolSize + p) or consolidated-green
      have hientry : ((prune (step nba c x)).slice[i]'i.isLt).r
          = ((prune (step nba c x)).slice[aL]'haL).r := by
        have hFe : (⟨aL, haL⟩ : Fin (prune (step nba c x)).slice.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      by_cases hcons : ((prune (step nba c x)).slice[aL]'haL).r = poolSize + (p:ℕ)
      · have hsl : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        omega
      · have hdomc : (prune (step nba c x)).domRank ≤ ((prune (step nba c x)).slice[aL]'haL).r :=
          consolidated_green_floor (step nba c x) ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty
            (fun e' he' hs' => (congrArg PreEntry.r
              (pairwise_set_entry_eq (step nba c x) (step_pairwise_disjoint nba c x)
                ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
                (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm)).symm)
            ((prune (step nba c x)).slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h1 := hdom
        omega
    · -- i ≠ aL: rank < k would make i a C1 singleton → i = aL — contra
      by_cases hlt : ((prune (step nba c x)).slice[i]'i.isLt).r < k
      · have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt hdom) ⟨aL, haL⟩ hi.symm
        have heq' : aL = (i : ℕ) := hsingle
        omega
      · omega
  have hmem' : ∀ i : Fin (prune (step nba c x)).slice.length,
      σ.grp i = ((⟨u_lc.val, hubb⟩ : Fin (σ.grpMax + 1)) : ℕ) →
      (c.rank p : ℕ) + 1 ≤ ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro i hi
    exact hmem i (hi.trans hulc_grp)
  have hM1 : (c.rank p : ℕ) + 1
      ≤ (mergedEntry (prune (step nba c x)).slice σ ⟨u_lc.val, hubb⟩).r :=
    mergedEntry_ge_of_members_ge σ ⟨u_lc.val, hubb⟩ ((c.rank p : ℕ) + 1) hmem'
  -- the merged-value order, then the dense-order strictness between the two
  have hval_lt : (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r
      < (mergedEntry (prune (step nba c x)).slice σ ⟨u_lc.val, hubb⟩).r := by
    rw [hval_R]
    omega
  have hurc_nlen : (ψ p).val < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    have h1 := hurcb
    have h2 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
    omega
  have hulc_nlen : u_lc.val < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    have h1 := hubb
    have h2 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
    omega
  have hurc_mlen : (ψ p).val < (mergeSlice (prune (step nba c x)).slice σ).length := by omega
  have hulc_mlen : u_lc.val < (mergeSlice (prune (step nba c x)).slice σ).length := by omega
  have h1mg : ((mergeSlice (prune (step nba c x)).slice σ)[(ψ p).val]'hurc_mlen).r
      = (mergedEntry (prune (step nba c x)).slice σ ⟨(ψ p).val, hurcb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σ ⟨(ψ p).val, hurcb⟩ hurc_mlen)
  have h2mg : ((mergeSlice (prune (step nba c x)).slice σ)[u_lc.val]'hulc_mlen).r
      = (mergedEntry (prune (step nba c x)).slice σ ⟨u_lc.val, hubb⟩).r :=
    congrArg (fun e => (e : PreEntry Q).r)
      (mergeSlice_getElem σ ⟨u_lc.val, hubb⟩ hulc_mlen)
  have hmg_lt : ((mergeSlice (prune (step nba c x)).slice σ)[(ψ p).val]'hurc_mlen).r
      < ((mergeSlice (prune (step nba c x)).slice σ)[u_lc.val]'hulc_mlen).r := by
    rw [h1mg, h2mg]
    exact hval_lt
  have hdense_cmp : ((normalize (mergeSlice (prune (step nba c x)).slice σ))[(ψ p).val]'hurc_nlen).r
      < ((normalize (mergeSlice (prune (step nba c x)).slice σ))[u_lc.val]'hulc_nlen).r :=
    (normalize_rank_lt_iff (mergeSlice (prune (step nba c x)).slice σ) (ψ p).val u_lc.val
      hurc_mlen hulc_mlen hmg_inj).mp hmg_lt
  -- the c₁-rank compare
  have hurc_r : (c₁.rank (ψ p) : ℕ)
      = ((normalize (mergeSlice (prune (step nba c x)).slice σ))[(ψ p).val]'hurc_nlen).r := by
    have h := hc1_rank_nsσ (ψ p)
    rw [List.get_eq_getElem] at h
    exact h
  have hulc_r : (c₁.rank u_lc : ℕ)
      = ((normalize (mergeSlice (prune (step nba c x)).slice σ))[u_lc.val]'hulc_nlen).r := by
    have h := hc1_rank_nsσ u_lc
    rw [List.get_eq_getElem] at h
    exact h
  have hcmp : (c₁.rank (ψ p) : ℕ) < (c₁.rank u_lc : ℕ) := by
    rw [hurc_r, hulc_r]
    exact hdense_cmp
  -- parent + assemble
  have hmin : ∀ k' : Fin c₁.arity, (u_lc:ℕ) < (k':ℕ) → (k':ℕ) < (ψ p).val →
      (c₁.rank u_lc : ℕ) ≤ (c₁.rank k' : ℕ) := fun k' h1 h2 => by omega
  have h_par_eq : c₁.parent u_lc = some (ψ p) :=
    parent_eq_some c₁ hulc_urc hcmp hmin
  have h_rp_eq : rankProfile c₁ u_lc =
      rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)] :=
    rankProfile_cons_parent c₁ h_par_eq
  have h_app : profileLEk k (rankProfile c₁ (ψ p) ++ [(c₁.rank u_lc : ℕ)])
      (rankProfile c₁ (ψ p)) := by
    rcases Nat.lt_or_ge (c₁.rank u_lc : ℕ) k with hlt_lc | hge_lc
    · exact profileLEk_append_lt hlt_lc
    · exact profileLEk_append_ge hge_lc
  have h_chain : profileLEk k (rankProfile c₁ (ψ p)) (rankProfile c p) :=
    cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank
  rw [h_rp_eq]
  exact profileLEk_trans k h_app h_chain

/-- **The σ left-child `≥ k` step (M4.4c C4-σ).**  If RC(p) is nonempty, the
    LC survivor's merged slot sits left of the RC survivor's (grp-monotonicity
    at the survivor counts), so within-component monotonicity gives
    `rp u_lc ⊴ rp u_rc` and the σ right-child `≥ k` step at the RC survivor's
    merged slot `u_rc` finishes.  If RC(p) is empty, the LC survivor absorbs
    the empty RC(p) entry (its pruned rank is then `≤ rank p` while the
    fresh/green dichotomy keeps it `≥ k`), so the floor lives at `u_lc`
    directly and the σ seam master applies at `J = 2p`.  The ρ-coupling
    `q ∈ c₁.sets u_lc` and the slot identification `hslot_lc` stay
    caller-side. -/
lemma left_child_ge_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠
        ((prune (step nba c x)).slice[b]'hb).r)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (hc1_setsσ : ∀ i' : Fin c₁.arity, c₁.sets i' =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (stepMergeSpec nba c x σs hne)))[i'.val]'
          (by rw [← h_arityσ]; exact i'.isLt)).s)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (stepMergeSpec nba c x σs hne).grp
        ⟨(rc_survives_position nba c x k j' hdom hjk').choose,
         (rc_survives_position nba c x k j' hdom hjk').choose_spec.choose⟩)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquietσ : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (p : Fin c.arity) (u_lc : Fin c₁.arity)
    (q : Q) (hq_lc : q ∈ c₁.sets u_lc)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length)
    (hge : k ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  set ps := step nba c x
  set pr := prune ps
  set σK := stepMergeSpec nba c x σs hne
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hp2 : 2 * (p:ℕ) < ps.length := by
    rw [step_length nba c x]; omega
  have hp21 : 2 * (p:ℕ)+1 < ps.length := by
    rw [step_length nba c x]; omega
  have h_ps_2p : (ps[2 * (p:ℕ)]'hp2)
      = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ :=
    step_entry_leftChild nba c x p hp2
  have h_ps_2p1 : (ps[2 * (p:ℕ)+1]'hp21)
      = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ :=
    step_entry_rightChild nba c x p hp21
  have hlc_s : (ps[2 * (p:ℕ)]'hp2).s = leftChild nba c p x := by
    rw [h_ps_2p]
  have hrc_s : (ps[2 * (p:ℕ)+1]'hp21).s = rightChild nba c p x := by
    rw [h_ps_2p1]
  have hne_lc2 : (ps[2 * (p:ℕ)]'hp2).s.Nonempty := by
    rw [hlc_s]; exact h_lc_nonempty
  -- the LC survivor position aL and the slot form of u_lc
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty ps
    (2 * (p:ℕ)) hp2 hne_lc2
  have hset_L : ((prune ps).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hcJ : ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      < pr.slice.length := haL_cnt ▸ haL
  have huJ : mergeSlotMapω σK ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      = σK.grp ⟨aL, haL⟩ :=
    (dite_eq_left hcJ).trans (congrArg σK.grp (Fin.ext haL_cnt.symm))
  have hulc_grp : u_lc.val = σK.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  by_cases hrc_ne : (rightChild nba c p x).Nonempty
  · -- RC(p) nonempty: monotone rp u_lc ⊴ rp u_rc + the σ right-child ≥k step
    have hne_rc : (ps[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
      rw [hrc_s]; exact hrc_ne
    obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (p:ℕ)+1) hp21 hne_rc
    have hset_R : ((prune ps).slice[aR]'haR).s = rightChild nba c p x :=
      haR_s.trans hrc_s
    have hadj : aR = aL + 1 :=
      lc_rc_survivor_positions_adjacent nba c x p
        h_lc_nonempty hrc_ne aL aR haL haR hset_L hset_R
    -- the RC survivor entry's rank ≤ rank p
    obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
      nonempty_entry_survives_prune_rank_le ps
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (rightChild_rank_is_original nba c p x) hrc_ne
    obtain ⟨wR, hwR_mem, hwR_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
    have hwR_s : (pr.slice[wR]'hwR_mem).s = rightChild nba c p x := by
      rw [hwR_eq, h_rc_surv_s]
    have hwR_eq' : wR = aR := prune_slice_set_injective ps
      hdisj_ps wR aR hwR_mem haR (hwR_s.trans hset_R.symm)
    have hwR_eq'' : aR = wR := hwR_eq'.symm
    subst hwR_eq''
    have hpr_le : (pr.slice[aR]'haR).r ≤ (c.rank p : ℕ) := by
      calc (pr.slice[aR]'haR).r = e_rc.r :=
            congrArg (fun e => (e : PreEntry Q).r) hwR_eq
        _ ≤ (c.rank p : ℕ) := h_rc_surv_le
    -- the rank-uniqueness for the green-floor dichotomy
    have h_inj_rc : ∀ e' ∈ ps, e'.s = rightChild nba c p x →
        e'.r = (c.rank p : ℕ) := by
      intro e' he' hs'
      have h : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ = e' :=
        pairwise_set_entry_eq ps hdisj_ps
          ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ e'
          (rightChild_rank_is_original nba c p x) he' hrc_ne hs'.symm
      exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
    -- the ≥k floor at the pruned RC survivor
    have hpr_ge_k : k ≤ (pr.slice[aR]'haR).r := by
      by_cases hcons : (pr.slice[aR]'haR).r = (c.rank p : ℕ)
      · have h := hge
        omega
      · have hdomc : pr.domRank ≤ (pr.slice[aR]'haR).r :=
          consolidated_green_floor ps ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c p x) hrc_ne h_inj_rc
            (pr.slice[aR]'haR) (List.getElem_mem haR) hset_R hcons
        have h := hdom
        omega
    -- u_rc := ⟨grp aR⟩: bounds + the floor bridge
    have hu_rc_bnd : σK.grp ⟨aR, haR⟩ < c₁.arity := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hArM
      have h3 := hmg_len
      omega
    have hGFinR : σK.grp ⟨aR, haR⟩ < σK.grpMax + 1 := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      omega
    have hGrn : σK.grp ⟨aR, haR⟩ < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hmg_len
      have h3 := normalize_length (mergeSlice pr.slice σK)
      omega
    have hGrm : σK.grp ⟨aR, haR⟩ < (mergeSlice pr.slice σK).length := by
      have h1 := σK.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hmg_len
      omega
    have hge₁_rc : k ≤ (c₁.rank (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) : ℕ) := by
      have h1 := hc1_rank_nsσ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
      rw [h1]
      exact merged_normalize_rank_ge_k_of_group_ge σK hdom hquietσ aR haR
        hpr_ge_k hGFinR
    -- the slot form of u_rc at the RC count
    have hcR : ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        < pr.slice.length := haR_cnt ▸ haR
    have huRω : mergeSlotMapω σK ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        = σK.grp ⟨aR, haR⟩ :=
      (dite_eq_left hcR).trans (congrArg σK.grp (Fin.ext haR_cnt.symm))
    have hslot_rc : (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity).val
        = mergeSlotMapω (stepMergeSpec nba c x σs hne)
          (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length :=
      huRω.symm
    -- the surviving rank bound at the RC count (count-form)
    have hw_raw_r_rc : ∀ (hcnt : (((step nba c x).take (2 * (p:ℕ)+1)).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
        ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
            hcnt⟩).r ≤ (c.rank p : ℕ) := by
      intro hcnt
      have hFe : (⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
          hcnt⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
        Fin.ext haR_cnt.symm
      have hget : ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt⟩
          : PreEntry Q).r = ((prune ps).slice[aR]'haR).r := by
        rw [congrArg (prune (step nba c x)).slice.get hFe, List.get_eq_getElem]
      rw [hget]
      exact hpr_le
    -- the ρ-coupling at U_rc
    obtain ⟨q_rc, hq_rc⟩ := id hrc_ne
    have hq_rc_pr : q_rc ∈ ((prune ps).slice[aR]'haR).s := by
      rw [hset_R]; exact hq_rc
    have hq_rc_mg : q_rc ∈ (mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩, hGFinR⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aR, haR⟩, rfl, hq_rc_pr⟩
    have hme : ((mergeSlice pr.slice σK)[σK.grp ⟨aR, haR⟩]'hGrm)
        = mergedEntry pr.slice σK ⟨σK.grp ⟨aR, haR⟩, hGFinR⟩ :=
      mergeSlice_getElem σK ⟨σK.grp ⟨aR, haR⟩, hGFinR⟩ hGrm
    have hnorm : ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨aR, haR⟩]'hGrn).s
        = ((mergeSlice pr.slice σK)[σK.grp ⟨aR, haR⟩]'hGrm).s :=
      normalize_get_s (mergeSlice pr.slice σK) (σK.grp ⟨aR, haR⟩) hGrm
    have hq_rc_mgns : q_rc ∈
        ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨aR, haR⟩]'hGrn).s := by
      rw [hnorm]
      rw [hme]
      exact hq_rc_mg
    have hsets_rc : q_rc ∈ c₁.sets (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) := by
      rw [hc1_setsσ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)]
      change q_rc ∈ ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨aR, haR⟩]'hGrn).s
      exact hq_rc_mgns
    -- monotone: rp u_lc ⊴ rp u_rc
    have h_qt_lc : q ∈ c₁.Qt := by
      rw [RankTuple.Qt, Set.mem_iUnion]; exact ⟨u_lc, hq_lc⟩
    have h_qt_rc : q_rc ∈ c₁.Qt := by
      rw [RankTuple.Qt, Set.mem_iUnion]
      exact ⟨(⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity), hsets_rc⟩
    have h_rp_lc : rankProfileOf c₁ q h_qt_lc = rankProfile c₁ u_lc :=
      rankProfileOf_eq_of_mem c₁ q h_qt_lc u_lc hq_lc
    have h_rp_rc : rankProfileOf c₁ q_rc h_qt_rc
        = rankProfile c₁ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) :=
      rankProfileOf_eq_of_mem c₁ q_rc h_qt_rc
        (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) hsets_rc
    have hmono_step := profile_monotone c₁ k h_qt_rc h_qt_lc
      (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) hsets_rc
      u_lc hq_lc
      (by show (u_lc:ℕ) ≤ (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
          have h1 := hulc_grp
          have h2 := σK.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (by have h3 := hadj; omega : (aL:ℕ) ≤ aR)
          change (u_lc:ℕ) ≤ σK.grp ⟨aR, haR⟩
          rw [hulc_grp]
          exact h2)
    rw [h_rp_lc, h_rp_rc] at hmono_step
    -- the σ right-child ≥k step at u_rc
    have h_gek_rc := right_child_ge_k_stepσ nba c c₁ x k hdom h_inj σs hne
      h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays
      hclassify hquietσ p (⟨σK.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
      hge hge₁_rc hp21 hne_rc hw_raw_r_rc hslot_rc
    exact profileLEk_trans k hmono_step h_gek_rc
  · -- RC(p) empty: the LC survivor absorbs the empty RC(p) entry; the σ seam
    -- master applies to u_lc directly at J = 2p.
    have he_empty : ¬ (ps[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
      rw [h_ps_2p1]; exact hrc_ne
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      prune_absorb_empty_rank_le ps (2 * (p:ℕ)) (2 * (p:ℕ)+1)
        ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (h_ps_2p ▸ List.getElem?_eq_getElem hp2)
        (h_ps_2p1 ▸ List.getElem?_eq_getElem hp21)
        (by omega)
        (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
        (by rw [← h_ps_2p]; exact hne_lc2)
        (by rw [← h_ps_2p1]; exact he_empty)
    obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
    have hws : ((prune ps).slice[w']'hw).s = leftChild nba c p x := by
      rw [hw_eq, he's]
    have hww : w' = aL := prune_slice_set_injective ps
      hdisj_ps w' aL hw haL (hws.trans hset_L.symm)
    have hF : (⟨aL, haL⟩ : Fin ((prune ps).slice.length)) = ⟨w', hw⟩ :=
      Fin.ext hww.symm
    have hw_eq' : ((prune ps).slice[aL]'haL) = e' := by
      rw [← hw_eq]
      exact congrArg ((prune ps).slice.get) hF
    have hpr_le_l : (pr.slice[aL]'haL).r ≤ (c.rank p : ℕ) := by
      calc (pr.slice[aL]'haL).r = e'.r :=
            congrArg (fun e => (e : PreEntry Q).r) hw_eq'
        _ ≤ (c.rank p : ℕ) := he'r
    -- the ≥k floor at the pruned LC survivor (fresh/green dichotomy)
    have h_inj_lc : ∀ e' ∈ ps, e'.s = leftChild nba c p x →
        e'.r = poolSize + (p : ℕ) := by
      intro e' he' hs'
      have h : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ = e' :=
        pairwise_set_entry_eq ps hdisj_ps
          ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
          (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm
      exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
    have hpr_ge_k_l : k ≤ (pr.slice[aL]'haL).r := by
      by_cases hcons : (pr.slice[aL]'haL).r = poolSize + (p : ℕ)
      · have hlt : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        have h := hge
        omega
      · have hdomc : pr.domRank ≤ (pr.slice[aL]'haL).r :=
          consolidated_green_floor ps ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty h_inj_lc
            (pr.slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h := hdom
        omega
    -- the floor bridge to c₁
    have hGFinL : σK.grp ⟨aL, haL⟩ < σK.grpMax + 1 := by
      have h1 := σK.grp_le_grpMax ⟨aL, haL⟩
      omega
    have hge₁_lc : k ≤ (c₁.rank u_lc : ℕ) := by
      have h1 := hc1_rank_nsσ u_lc
      rw [h1]
      -- goal: k ≤ ((normalize mg).get ⟨u_lc.val, by-block⟩).r
      -- u_lc.val = σK.grp ⟨aL, haL⟩ (propositional) — Fin.ext transport
      have hnLC : u_lc.val < (normalize (mergeSlice pr.slice σK)).length := by
        have h1 : u_lc.val < c₁.arity := u_lc.isLt
        have h2 := hArM
        have h3 := normalize_length (mergeSlice pr.slice σK)
        omega
      have hnLG : σK.grp ⟨aL, haL⟩ < (normalize (mergeSlice pr.slice σK)).length := by
        have h1 := σK.grp_le_grpMax ⟨aL, haL⟩; have h2 := hmg_len
        have h3 := normalize_length (mergeSlice pr.slice σK); omega
      have hFe : (⟨u_lc.val, hnLC⟩ : Fin (normalize (mergeSlice pr.slice σK)).length)
          = ⟨σK.grp ⟨aL, haL⟩, hnLG⟩ := Fin.ext hulc_grp
      have hget : ((normalize (mergeSlice pr.slice σK)).get ⟨u_lc.val, hnLC⟩ : PreEntry Q).r
          = ((normalize (mergeSlice pr.slice σK)).get ⟨σK.grp ⟨aL, haL⟩, hnLG⟩ : PreEntry Q).r :=
        congrArg (fun i => ((normalize (mergeSlice pr.slice σK)).get i : PreEntry Q).r) hFe
      -- connect the goal's get (proof by-block) to hget's get (hnLC) — defeq
      rw [show ((normalize (mergeSlice pr.slice σK)).get
          ⟨u_lc.val, (by rw [← h_arityσ]; exact u_lc.isLt)⟩ : PreEntry Q).r
          = ((normalize (mergeSlice pr.slice σK)).get ⟨u_lc.val, hnLC⟩ : PreEntry Q).r from rfl]
      rw [hget, List.get_eq_getElem]
      exact merged_normalize_rank_ge_k_of_group_ge σK hdom hquietσ aL haL
        hpr_ge_k_l hGFinL
    -- the count-form bound at u_lc's count and the σ seam master at J = 2p
    have hw_raw_r_lc : ∀ (hcnt : (((step nba c x).take (2 * (p:ℕ))).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
        ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length,
            hcnt⟩).r ≤ (c.rank p : ℕ) := by
      intro hcnt
      have hFe : (⟨(((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length,
          hcnt⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aL, haL⟩ :=
        Fin.ext haL_cnt.symm
      have hget : ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length, hcnt⟩
          : PreEntry Q).r = ((prune ps).slice[aL]'haL).r := by
        rw [congrArg (prune (step nba c x)).slice.get hFe, List.get_eq_getElem]
      rw [hget]
      exact hpr_le_l
    exact gek_seam_profileLEk_σ nba c c₁ x k p u_lc (2 * (p:ℕ)) hdom h_inj σs hne
      h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays
      hclassify hquietσ hge hge₁_lc hw_raw_r_lc hslot_lc hp2 hne_lc2
      (by omega) (by omega)

lemma left_child_ge_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
      (hb : b < (prune (step nba c x)).slice.length), a ≠ b →
      ((prune (step nba c x)).slice[a]'ha).r ≠
        ((prune (step nba c x)).slice[b]'hb).r)
    (σ : MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (σ))).length)
    (hc1_rank_nsσ : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r)
    (hc1_setsσ : ∀ i' : Fin c₁.arity, c₁.sets i' =
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ)))[i'.val]'
          (by rw [← h_arityσ]; exact i'.isLt)).s)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (σ).grp
        ⟨(rc_survives_position nba c x k j' hdom hjk').choose,
         (rc_survives_position nba c x k j' hdom hjk').choose_spec.choose⟩)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice[z]'hz).r < k →
      (∃ m : Fin c.arity, ((prune (step nba c x)).slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ ((prune (step nba c x)).slice[z]'hz).r)
    (hquietσ : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (p : Fin c.arity) (u_lc : Fin c₁.arity)
    (q : Q) (hq_lc : q ∈ c₁.sets u_lc)
    (h_lc_nonempty : (leftChild nba c p x).Nonempty)
    (hslot_lc : u_lc.val = mergeSlotMapω (σ)
      (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length)
    (hge : k ≤ (c.rank p : ℕ)) :
    profileLEk k (rankProfile c₁ u_lc) (rankProfile c p) := by
  have hmg_len : (mergeSlice (prune (step nba c x)).slice σ).length = σ.grpMax + 1 :=
    mergeSlice_length σ
  have hArM : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length :=
    h_arityσ.trans (normalize_length _)
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hp2 : 2 * (p:ℕ) < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hp21 : 2 * (p:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have h_ps_2p : ((step nba c x)[2 * (p:ℕ)]'hp2)
      = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ :=
    step_entry_leftChild nba c x p hp2
  have h_ps_2p1 : ((step nba c x)[2 * (p:ℕ)+1]'hp21)
      = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ :=
    step_entry_rightChild nba c x p hp21
  have hlc_s : ((step nba c x)[2 * (p:ℕ)]'hp2).s = leftChild nba c p x := by
    rw [h_ps_2p]
  have hrc_s : ((step nba c x)[2 * (p:ℕ)+1]'hp21).s = rightChild nba c p x := by
    rw [h_ps_2p1]
  have hne_lc2 : ((step nba c x)[2 * (p:ℕ)]'hp2).s.Nonempty := by
    rw [hlc_s]; exact h_lc_nonempty
  -- the LC survivor position aL and the slot form of u_lc
  obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty (step nba c x)
    (2 * (p:ℕ)) hp2 hne_lc2
  have hset_L : ((prune (step nba c x)).slice[aL]'haL).s = leftChild nba c p x :=
    haL_s.trans hlc_s
  have hcJ : (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := haL_cnt ▸ haL
  have huJ : mergeSlotMapω σ (((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
      = σ.grp ⟨aL, haL⟩ :=
    (dite_eq_left hcJ).trans (congrArg σ.grp (Fin.ext haL_cnt.symm))
  have hulc_grp : u_lc.val = σ.grp ⟨aL, haL⟩ := hslot_lc.trans huJ
  by_cases hrc_ne : (rightChild nba c p x).Nonempty
  · -- RC(p) nonempty: monotone rp u_lc ⊴ rp u_rc + the σ right-child ≥k step
    have hne_rc : ((step nba c x)[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
      rw [hrc_s]; exact hrc_ne
    obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty (step nba c x)
      (2 * (p:ℕ)+1) hp21 hne_rc
    have hset_R : ((prune (step nba c x)).slice[aR]'haR).s = rightChild nba c p x :=
      haR_s.trans hrc_s
    have hadj : aR = aL + 1 :=
      lc_rc_survivor_positions_adjacent nba c x p
        h_lc_nonempty hrc_ne aL aR haL haR hset_L hset_R
    -- the RC survivor entry's rank ≤ rank p
    obtain ⟨e_rc, h_rc_surv_mem, h_rc_surv_s, h_rc_surv_le⟩ :=
      nonempty_entry_survives_prune_rank_le (step nba c x)
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (rightChild_rank_is_original nba c p x) hrc_ne
    obtain ⟨wR, hwR_mem, hwR_eq⟩ := List.mem_iff_getElem.mp h_rc_surv_mem
    have hwR_s : ((prune (step nba c x)).slice[wR]'hwR_mem).s = rightChild nba c p x := by
      rw [hwR_eq, h_rc_surv_s]
    have hwR_eq' : wR = aR := prune_slice_set_injective (step nba c x)
      hdisj_ps wR aR hwR_mem haR (hwR_s.trans hset_R.symm)
    have hwR_eq'' : aR = wR := hwR_eq'.symm
    subst hwR_eq''
    have hpr_le : ((prune (step nba c x)).slice[aR]'haR).r ≤ (c.rank p : ℕ) := by
      calc ((prune (step nba c x)).slice[aR]'haR).r = e_rc.r :=
            congrArg (fun e => (e : PreEntry Q).r) hwR_eq
        _ ≤ (c.rank p : ℕ) := h_rc_surv_le
    -- the rank-uniqueness for the green-floor dichotomy
    have h_inj_rc : ∀ e' ∈ (step nba c x), e'.s = rightChild nba c p x →
        e'.r = (c.rank p : ℕ) := by
      intro e' he' hs'
      have h : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ = e' :=
        pairwise_set_entry_eq (step nba c x) hdisj_ps
          ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ e'
          (rightChild_rank_is_original nba c p x) he' hrc_ne hs'.symm
      exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
    -- the ≥k floor at the pruned RC survivor
    have hpr_ge_k : k ≤ ((prune (step nba c x)).slice[aR]'haR).r := by
      by_cases hcons : ((prune (step nba c x)).slice[aR]'haR).r = (c.rank p : ℕ)
      · have h := hge
        omega
      · have hdomc : (prune (step nba c x)).domRank ≤ ((prune (step nba c x)).slice[aR]'haR).r :=
          consolidated_green_floor (step nba c x) ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
            (rightChild_rank_is_original nba c p x) hrc_ne h_inj_rc
            ((prune (step nba c x)).slice[aR]'haR) (List.getElem_mem haR) hset_R hcons
        have h := hdom
        omega
    -- u_rc := ⟨grp aR⟩: bounds + the floor bridge
    have hu_rc_bnd : σ.grp ⟨aR, haR⟩ < c₁.arity := by
      have h1 := σ.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hArM
      have h3 := hmg_len
      omega
    have hGFinR : σ.grp ⟨aR, haR⟩ < σ.grpMax + 1 := by
      have h1 := σ.grp_le_grpMax ⟨aR, haR⟩
      omega
    have hGrn : σ.grp ⟨aR, haR⟩ < (normalize (mergeSlice (prune (step nba c x)).slice
        σ)).length := by
      have h1 := σ.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hmg_len
      have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      omega
    have hGrm : σ.grp ⟨aR, haR⟩ < (mergeSlice (prune (step nba c x)).slice σ).length := by
      have h1 := σ.grp_le_grpMax ⟨aR, haR⟩
      have h2 := hmg_len
      omega
    have hge₁_rc : k ≤ (c₁.rank (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) : ℕ) := by
      have h1 := hc1_rank_nsσ (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
      rw [h1]
      exact merged_normalize_rank_ge_k_of_group_ge σ hdom hquietσ aR haR
        hpr_ge_k hGFinR
    -- the slot form of u_rc at the RC count
    have hcR : (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length := haR_cnt ▸ haR
    have huRω : mergeSlotMapω σ (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        = σ.grp ⟨aR, haR⟩ :=
      (dite_eq_left hcR).trans (congrArg σ.grp (Fin.ext haR_cnt.symm))
    have hslot_rc : (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity).val
        = mergeSlotMapω (σ)
          (((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length :=
      huRω.symm
    -- the surviving rank bound at the RC count (count-form)
    have hw_raw_r_rc : ∀ (hcnt : (((step nba c x).take (2 * (p:ℕ)+1)).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
        ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
            hcnt⟩).r ≤ (c.rank p : ℕ) := by
      intro hcnt
      have hFe : (⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
          hcnt⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
        Fin.ext haR_cnt.symm
      have hget : ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length, hcnt⟩
          : PreEntry Q).r = ((prune (step nba c x)).slice[aR]'haR).r := by
        rw [congrArg (prune (step nba c x)).slice.get hFe, List.get_eq_getElem]
      rw [hget]
      exact hpr_le
    -- the ρ-coupling at U_rc
    obtain ⟨q_rc, hq_rc⟩ := id hrc_ne
    have hq_rc_pr : q_rc ∈ ((prune (step nba c x)).slice[aR]'haR).s := by
      rw [hset_R]; exact hq_rc
    have hq_rc_mg : q_rc ∈ (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨aR, haR⟩,
        hGFinR⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aR, haR⟩, rfl, hq_rc_pr⟩
    have hme : ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp ⟨aR, haR⟩]'hGrm)
        = mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨aR, haR⟩, hGFinR⟩ :=
      mergeSlice_getElem σ ⟨σ.grp ⟨aR, haR⟩, hGFinR⟩ hGrm
    have hnorm : ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp ⟨aR, haR⟩]'hGrn).s
        = ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp ⟨aR, haR⟩]'hGrm).s :=
      normalize_get_s (mergeSlice (prune (step nba c x)).slice σ) (σ.grp ⟨aR, haR⟩) hGrm
    have hq_rc_mgns : q_rc ∈
        ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp ⟨aR, haR⟩]'hGrn).s := by
      rw [hnorm]
      rw [hme]
      exact hq_rc_mg
    have hsets_rc : q_rc ∈ c₁.sets (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) := by
      rw [hc1_setsσ (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)]
      change q_rc ∈ ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp ⟨aR,
          haR⟩]'hGrn).s
      exact hq_rc_mgns
    -- monotone: rp u_lc ⊴ rp u_rc
    have h_qt_lc : q ∈ c₁.Qt := by
      rw [RankTuple.Qt, Set.mem_iUnion]; exact ⟨u_lc, hq_lc⟩
    have h_qt_rc : q_rc ∈ c₁.Qt := by
      rw [RankTuple.Qt, Set.mem_iUnion]
      exact ⟨(⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity), hsets_rc⟩
    have h_rp_lc : rankProfileOf c₁ q h_qt_lc = rankProfile c₁ u_lc :=
      rankProfileOf_eq_of_mem c₁ q h_qt_lc u_lc hq_lc
    have h_rp_rc : rankProfileOf c₁ q_rc h_qt_rc
        = rankProfile c₁ (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) :=
      rankProfileOf_eq_of_mem c₁ q_rc h_qt_rc
        (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) hsets_rc
    have hmono_step := profile_monotone c₁ k h_qt_rc h_qt_lc
      (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity) hsets_rc
      u_lc hq_lc
      (by show (u_lc:ℕ) ≤ (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
          have h1 := hulc_grp
          have h2 := σ.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (by have h3 := hadj; omega : (aL:ℕ) ≤ aR)
          change (u_lc:ℕ) ≤ σ.grp ⟨aR, haR⟩
          rw [hulc_grp]
          exact h2)
    rw [h_rp_lc, h_rp_rc] at hmono_step
    -- the σ right-child ≥k step at u_rc
    have h_gek_rc := right_child_ge_k_step nba c c₁ x k hdom h_inj σ
      h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays
      hclassify hquietσ p (⟨σ.grp ⟨aR, haR⟩, hu_rc_bnd⟩ : Fin c₁.arity)
      hge hge₁_rc hp21 hne_rc hw_raw_r_rc hslot_rc
    exact profileLEk_trans k hmono_step h_gek_rc
  · -- RC(p) empty: the LC survivor absorbs the empty RC(p) entry; the σ seam
    -- master applies to u_lc directly at J = 2p.
    have he_empty : ¬ ((step nba c x)[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
      rw [h_ps_2p1]; exact hrc_ne
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      prune_absorb_empty_rank_le (step nba c x) (2 * (p:ℕ)) (2 * (p:ℕ)+1)
        ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
        (h_ps_2p ▸ List.getElem?_eq_getElem hp2)
        (h_ps_2p1 ▸ List.getElem?_eq_getElem hp21)
        (by omega)
        (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
        (by rw [← h_ps_2p]; exact hne_lc2)
        (by rw [← h_ps_2p1]; exact he_empty)
    obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
    have hws : ((prune (step nba c x)).slice[w']'hw).s = leftChild nba c p x := by
      rw [hw_eq, he's]
    have hww : w' = aL := prune_slice_set_injective (step nba c x)
      hdisj_ps w' aL hw haL (hws.trans hset_L.symm)
    have hF : (⟨aL, haL⟩ : Fin ((prune (step nba c x)).slice.length)) = ⟨w', hw⟩ :=
      Fin.ext hww.symm
    have hw_eq' : ((prune (step nba c x)).slice[aL]'haL) = e' := by
      rw [← hw_eq]
      exact congrArg ((prune (step nba c x)).slice.get) hF
    have hpr_le_l : ((prune (step nba c x)).slice[aL]'haL).r ≤ (c.rank p : ℕ) := by
      calc ((prune (step nba c x)).slice[aL]'haL).r = e'.r :=
            congrArg (fun e => (e : PreEntry Q).r) hw_eq'
        _ ≤ (c.rank p : ℕ) := he'r
    -- the ≥k floor at the pruned LC survivor (fresh/green dichotomy)
    have h_inj_lc : ∀ e' ∈ (step nba c x), e'.s = leftChild nba c p x →
        e'.r = poolSize + (p : ℕ) := by
      intro e' he' hs'
      have h : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ = e' :=
        pairwise_set_entry_eq (step nba c x) hdisj_ps
          ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ e'
          (leftChild_rank_is_fresh nba c p x) he' h_lc_nonempty hs'.symm
      exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
    have hpr_ge_k_l : k ≤ ((prune (step nba c x)).slice[aL]'haL).r := by
      by_cases hcons : ((prune (step nba c x)).slice[aL]'haL).r = poolSize + (p : ℕ)
      · have hlt : (c.rank p : ℕ) < poolSize := (c.rank p).isLt
        have h := hge
        omega
      · have hdomc : (prune (step nba c x)).domRank ≤ ((prune (step nba c x)).slice[aL]'haL).r :=
          consolidated_green_floor (step nba c x) ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩
            (leftChild_rank_is_fresh nba c p x) h_lc_nonempty h_inj_lc
            ((prune (step nba c x)).slice[aL]'haL) (List.getElem_mem haL) hset_L hcons
        have h := hdom
        omega
    -- the floor bridge to c₁
    have hGFinL : σ.grp ⟨aL, haL⟩ < σ.grpMax + 1 := by
      have h1 := σ.grp_le_grpMax ⟨aL, haL⟩
      omega
    have hge₁_lc : k ≤ (c₁.rank u_lc : ℕ) := by
      have h1 := hc1_rank_nsσ u_lc
      rw [h1]
      -- goal: k ≤ ((normalize mg).get ⟨u_lc.val, by-block⟩).r
      -- u_lc.val = σ.grp ⟨aL, haL⟩ (propositional) — Fin.ext transport
      have hnLC : u_lc.val < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
        have h1 : u_lc.val < c₁.arity := u_lc.isLt
        have h2 := hArM
        have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
        omega
      have hnLG : σ.grp ⟨aL, haL⟩ < (normalize (mergeSlice (prune (step nba c x)).slice
          σ)).length := by
        have h1 := σ.grp_le_grpMax ⟨aL, haL⟩; have h2 := hmg_len
        have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ); omega
      have hFe : (⟨u_lc.val, hnLC⟩ : Fin (normalize (mergeSlice (prune (step nba c
          x)).slice σ)).length)
          = ⟨σ.grp ⟨aL, haL⟩, hnLG⟩ := Fin.ext hulc_grp
      have hget : ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get ⟨u_lc.val,
          hnLC⟩ : PreEntry Q).r
          = ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get ⟨σ.grp ⟨aL, haL⟩,
              hnLG⟩ : PreEntry Q).r :=
        congrArg (fun i => ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get i :
            PreEntry Q).r) hFe
      -- connect the goal's get (proof by-block) to hget's get (hnLC) — defeq
      rw [show ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get
          ⟨u_lc.val, (by rw [← h_arityσ]; exact u_lc.isLt)⟩ : PreEntry Q).r
          = ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get ⟨u_lc.val, hnLC⟩ :
              PreEntry Q).r from rfl]
      rw [hget, List.get_eq_getElem]
      exact merged_normalize_rank_ge_k_of_group_ge σ hdom hquietσ aL haL
        hpr_ge_k_l hGFinL
    -- the count-form bound at u_lc's count and the σ seam master at J = 2p
    have hw_raw_r_lc : ∀ (hcnt : (((step nba c x).take (2 * (p:ℕ))).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
        ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length,
            hcnt⟩).r ≤ (c.rank p : ℕ) := by
      intro hcnt
      have hFe : (⟨(((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length,
          hcnt⟩ : Fin (prune (step nba c x)).slice.length) = ⟨aL, haL⟩ :=
        Fin.ext haL_cnt.symm
      have hget : ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take (2 * (p:ℕ))).filter (·.s.Nonempty)).length, hcnt⟩
          : PreEntry Q).r = ((prune (step nba c x)).slice[aL]'haL).r := by
        rw [congrArg (prune (step nba c x)).slice.get hFe, List.get_eq_getElem]
      rw [hget]
      exact hpr_le_l
    exact gek_seam_profileLEk_spec nba c c₁ x k p u_lc (2 * (p:ℕ)) hdom h_inj σ
      h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays
      hclassify hquietσ hge hge₁_lc hw_raw_r_lc hslot_lc hp2 hne_lc2
      (by omega) (by omega)

end LeanNbadet.Determinize.Soundness
