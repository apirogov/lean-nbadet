/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.StepCtx.BoundaryFacts

/-!
# The σ right-child step

## Contents
- `survivor_slot_eq_grp_of_rightChildσ`: a slot carrying a rank-`< k`
  rightChild set is the slot-map image of the RC survivor.
- The right-child `≥ k` / `< k` seam steps (`right_child_ge_k_stepσ`,
  `right_child_lt_k_stepσ`).

Thesis: the right-child seam steps (det:1454–1536).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The σ survivor-slot identification by set (the σ
    `psi_eq_survivor_slot`).**  A slot of the merged-normalized slice whose
    entry carries the rightChild set of a rank-`< k` position `p` IS the
    slot-map image of the RC(p) survivor position: the survivor's pruned rank
    is exactly `c.rank p < k`, so its group is a C1 singleton whose merged
    entry is the pruned entry itself (set exact), and the merged-normalized
    slice's entries are pairwise disjoint and nonempty. -/
lemma survivor_slot_eq_grp_of_rightChildσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u : Fin c₁.arity)
    (hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne)))[u.val]'(by rw [← h_arityσ]; exact u.isLt)).s
        = rightChild nba c p x) :
    u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length := by
  set ps := step nba c x with hps_def
  set pr := prune ps with hpr_def
  set σK := stepMergeSpec nba c x σs hne with hσK_def
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  -- the RC(p) step entry is nonempty (rank p < k ≤ domRank)
  have hp21 : 2 * (p : ℕ) + 1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrc_s : (ps[2 * (p : ℕ) + 1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  have hrj : (ps[2 * (p : ℕ) + 1]'hp21).r = (c.rank p : ℕ) :=
    congrArg PreEntry.r (step_entry_rightChild nba c x p hp21)
  have hmem_rc : (ps[2 * (p : ℕ) + 1]'hp21) ∈ ps := List.getElem_mem hp21
  have hne_rc : (ps[2 * (p : ℕ) + 1]'hp21).s.Nonempty := by
    have h := nonempty_of_rank_lt_domRank ps (ps[2 * (p : ℕ) + 1]'hp21) hmem_rc
      (by rw [hrj]; exact hp_rank.trans_le hdom)
    rw [hrc_s] at h ⊢
    exact h
  -- the survivor position of RC(p): its pruned entry carries the set and
  -- the exact rank
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hpos : idx = ((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (step_pairwise_disjoint nba c x)
      (2 * (p : ℕ) + 1) hp21 hne_rc idx hidx (hs.trans hrc_s.symm)
  have hcnt_len : ((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length
      < pr.slice.length := hpos ▸ hidx
  have hFinEq : (⟨idx, hidx⟩ : Fin pr.slice.length)
      = (⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩ :
          Fin pr.slice.length) := Fin.ext hpos
  have hent : (pr.slice.get ⟨idx, hidx⟩ : PreEntry Q)
      = (pr.slice.get ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
          hcnt_len⟩) := by rw [hFinEq]
  have hset_cnt : (pr.slice.get
      ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩).s
      = rightChild nba c p x := by rw [← hent]; exact hs
  have hrank_cnt : (pr.slice.get
      ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩).r
      = (c.rank p : ℕ) := by rw [← hent]; exact hr
  -- the survivor's group is the C1 singleton at the count position
  have hltK : (pr.slice[(⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ : Fin pr.slice.length)]'hcnt_len).r < k := by
    have h1 : (pr.slice[(⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
        hcnt_len⟩ : Fin pr.slice.length)]'hcnt_len).r = (c.rank p : ℕ) := hrank_cnt
    omega
  have hc1 := mergedEntry_of_lt_k σK hdom
    ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩ hltK
  -- the merged-normalized entry at the image slot carries the same set
  have hgrp : σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < (mergeSlice pr.slice σK).length := by
    have h1 := σK.grp_le_grpMax ⟨((ps.take (2 * (p : ℕ) + 1)).filter
      (·.s.Nonempty)).length, hcnt_len⟩
    omega
  have hGFin : σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < σK.grpMax + 1 := by
    have h1 := hmg_len
    omega
  have hs1 := normalize_get_s (mergeSlice pr.slice σK)
    (σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩)
    hgrp
  have hs2 : ((mergeSlice pr.slice σK)[σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter
      (·.s.Nonempty)).length, hcnt_len⟩]'hgrp).s
      = (mergedEntry pr.slice σK ⟨σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter
          (·.s.Nonempty)).length, hcnt_len⟩, hGFin⟩).s :=
    congrArg (fun e => (e : PreEntry Q).s)
      (mergeSlice_getElem σK ⟨σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter
        (·.s.Nonempty)).length, hcnt_len⟩, hGFin⟩ hgrp)
  have hgrpN : σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := hgrp
    have h2 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hset_img : ((normalize (mergeSlice pr.slice σK))[σK.grp
      ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩]'hgrpN).s
      = rightChild nba c p x := by
    rw [hs1, hs2, hc1]
    exact hset_cnt
  -- position uniqueness on the merged-normalized slice
  have hmgn_pair : (normalize (mergeSlice pr.slice σK)).Pairwise
      (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
    normalize_preserves_pairwise_s _ (mergeSlice_pairwise_disjoint σK
      (prune_slice_pairwise_disjoint ps (step_pairwise_disjoint nba c x)))
  have hmgn_ne : ∀ (i : ℕ) (hi : i < (normalize (mergeSlice pr.slice σK)).length),
      ((normalize (mergeSlice pr.slice σK))[i]'hi).s.Nonempty := by
    intro i hi
    have hpr_ne : ∀ e ∈ pr.slice, e.s.Nonempty := prune_keeps_nonempty ps
    have hmg_ne := mergeSlice_keeps_nonempty σK hpr_ne
    have hnorm_ne := normalize_keeps_nonempty (mergeSlice pr.slice σK) hmg_ne
    exact hnorm_ne _ (List.getElem_mem hi)
  have hu_len : u.val < (normalize (mergeSlice pr.slice σK)).length := by
    have h1 := u.isLt
    have h2 : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := h_arityσ
    omega
  have hinj := slice_set_injective (normalize (mergeSlice pr.slice σK))
    hmgn_pair hmgn_ne u.val
    (σK.grp ⟨((ps.take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩)
    hu_len hgrpN (by rw [hu_s]; exact hset_img.symm)
  change u.val = mergeSlotMapω σK _
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  exact hinj

lemma survivor_slot_eq_grp_of_rightChild {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σ : MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (σ))).length)
    (p : Fin c.arity) (hp_rank : (c.rank p : ℕ) < k)
    (u : Fin c₁.arity)
    (hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
      (σ)))[u.val]'(by rw [← h_arityσ]; exact u.isLt)).s
        = rightChild nba c p x) :
    u.val = mergeSlotMapω (σ)
      (((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length := by
  have hmg_len : (mergeSlice (prune (step nba c x)).slice σ).length = σ.grpMax + 1 :=
    mergeSlice_length σ
  have hArM : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length :=
    h_arityσ.trans (normalize_length _)
  -- the RC(p) step entry is nonempty (rank p < k ≤ domRank)
  have hp21 : 2 * (p : ℕ) + 1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hrc_s : ((step nba c x)[2 * (p : ℕ) + 1]'hp21).s = rightChild nba c p x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
  have hrj : ((step nba c x)[2 * (p : ℕ) + 1]'hp21).r = (c.rank p : ℕ) :=
    congrArg PreEntry.r (step_entry_rightChild nba c x p hp21)
  have hmem_rc : ((step nba c x)[2 * (p : ℕ) + 1]'hp21) ∈ (step nba c x) := List.getElem_mem hp21
  have hne_rc : ((step nba c x)[2 * (p : ℕ) + 1]'hp21).s.Nonempty := by
    have h := nonempty_of_rank_lt_domRank (step nba c x) ((step nba c x)[2 * (p : ℕ) +
        1]'hp21) hmem_rc
      (by rw [hrj]; exact hp_rank.trans_le hdom)
    rw [hrc_s] at h ⊢
    exact h
  -- the survivor position of RC(p): its pruned entry carries the set and
  -- the exact rank
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k p hdom hp_rank
  have hpos : idx = (((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count (step nba c x) (step_pairwise_disjoint nba c x)
      (2 * (p : ℕ) + 1) hp21 hne_rc idx hidx (hs.trans hrc_s.symm)
  have hcnt_len : (((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := hpos ▸ hidx
  have hFinEq : (⟨idx, hidx⟩ : Fin (prune (step nba c x)).slice.length)
      = (⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩ :
          Fin (prune (step nba c x)).slice.length) := Fin.ext hpos
  have hent : ((prune (step nba c x)).slice.get ⟨idx, hidx⟩ : PreEntry Q)
      = ((prune (step nba c x)).slice.get ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter
          (·.s.Nonempty)).length,
          hcnt_len⟩) := by rw [hFinEq]
  have hset_cnt : ((prune (step nba c x)).slice.get
      ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩).s
      = rightChild nba c p x := by rw [← hent]; exact hs
  have hrank_cnt : ((prune (step nba c x)).slice.get
      ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩).r
      = (c.rank p : ℕ) := by rw [← hent]; exact hr
  -- the survivor's group is the C1 singleton at the count position
  have hltK : ((prune (step nba c x)).slice[(⟨(((step nba c x).take (2 * (p : ℕ) +
      1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ : Fin (prune (step nba c x)).slice.length)]'hcnt_len).r < k := by
    have h1 : ((prune (step nba c x)).slice[(⟨(((step nba c x).take (2 * (p : ℕ) +
        1)).filter (·.s.Nonempty)).length,
        hcnt_len⟩ : Fin (prune (step nba c x)).slice.length)]'hcnt_len).r = (c.rank p : ℕ)
            := hrank_cnt
    omega
  have hc1 := mergedEntry_of_lt_k σ hdom
    ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩ hltK
  -- the merged-normalized entry at the image slot carries the same set
  have hgrp : σ.grp ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < (mergeSlice (prune (step nba c x)).slice σ).length := by
    have h1 := σ.grp_le_grpMax ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter
      (·.s.Nonempty)).length, hcnt_len⟩
    omega
  have hGFin : σ.grp ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < σ.grpMax + 1 := by
    have h1 := hmg_len
    omega
  have hs1 := normalize_get_s (mergeSlice (prune (step nba c x)).slice σ)
    (σ.grp ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩)
    hgrp
  have hs2 : ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp ⟨(((step nba c x).take (2 *
      (p : ℕ) + 1)).filter
      (·.s.Nonempty)).length, hcnt_len⟩]'hgrp).s
      = (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨(((step nba c x).take (2 * (p :
          ℕ) + 1)).filter
          (·.s.Nonempty)).length, hcnt_len⟩, hGFin⟩).s :=
    congrArg (fun e => (e : PreEntry Q).s)
      (mergeSlice_getElem σ ⟨σ.grp ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter
        (·.s.Nonempty)).length, hcnt_len⟩, hGFin⟩ hgrp)
  have hgrpN : σ.grp ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
      hcnt_len⟩ < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    have h1 := hgrp
    have h2 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
    omega
  have hset_img : ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp
      ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩]'hgrpN).s
      = rightChild nba c p x := by
    rw [hs1, hs2, hc1]
    exact hset_cnt
  -- position uniqueness on the merged-normalized slice
  have hmgn_pair : (normalize (mergeSlice (prune (step nba c x)).slice σ)).Pairwise
      (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
    normalize_preserves_pairwise_s _ (mergeSlice_pairwise_disjoint σ
      (prune_slice_pairwise_disjoint (step nba c x) (step_pairwise_disjoint nba c x)))
  have hmgn_ne : ∀ (i : ℕ) (hi : i < (normalize (mergeSlice (prune (step nba c x)).slice
      σ)).length),
      ((normalize (mergeSlice (prune (step nba c x)).slice σ))[i]'hi).s.Nonempty := by
    intro i hi
    have hpr_ne : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty := prune_keeps_nonempty
        (step nba c x)
    have hmg_ne := mergeSlice_keeps_nonempty σ hpr_ne
    have hnorm_ne := normalize_keeps_nonempty (mergeSlice (prune (step nba c x)).slice σ) hmg_ne
    exact hnorm_ne _ (List.getElem_mem hi)
  have hu_len : u.val < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    have h1 := u.isLt
    have h2 : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := h_arityσ
    omega
  have hinj := slice_set_injective (normalize (mergeSlice (prune (step nba c x)).slice σ))
    hmgn_pair hmgn_ne u.val
    (σ.grp ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length, hcnt_len⟩)
    hu_len hgrpN (by rw [hu_s]; exact hset_img.symm)
  change u.val = mergeSlotMapω σ _
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  exact hinj

/-- **The σ right-child `< k` step (M4.4c C1', the σ mirror of
    `right_child_lt_k_step`).**  Rank `p < k` makes the RC(p) survivor's
    group a C1 singleton, so the slot carrying the rightChild set IS `ψ p`;
    the profile comparison is the cross-component chain. -/
lemma right_child_lt_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne))).length)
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
    (u : Fin c₁.arity)
    (hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne)))[u.val]'(by rw [← h_arityσ]; exact u.isLt)).s
        = rightChild nba c p x) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  have hu_grp := survivor_slot_eq_grp_of_rightChildσ nba c c₁ x k hdom σs hne
    h_arityσ p hp_rank u hu_s
  have hψp_val := hψ_img p hp_rank
  have hψp : ψ p = u := Fin.ext (by rw [hψp_val, hu_grp])
  rw [← hψp]
  exact cross_component_profileLEk_chain c c₁ ψ
    (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank

lemma right_child_lt_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (σ : MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank)
    (h_arityσ : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice
      (σ))).length)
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
    (u : Fin c₁.arity)
    (hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
      (σ)))[u.val]'(by rw [← h_arityσ]; exact u.isLt)).s
        = rightChild nba c p x) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  have hu_grp := survivor_slot_eq_grp_of_rightChild nba c c₁ x k hdom σ
    h_arityσ p hp_rank u hu_s
  have hψp_val := hψ_img p hp_rank
  have hψp : ψ p = u := Fin.ext (by rw [hψp_val, hu_grp])
  rw [← hψp]
  exact cross_component_profileLEk_chain c c₁ ψ
    (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays k p hp_rank

/-- **The σ right-child `≥ k` step (M4.4c C2', the σ mirror of
    `right_child_ge_k_step`).**  The RC(p) survivor slot's step-entry sits at
    `2p+1` (nonempty); the survivor floor `k ≤ c₁.rank u` arrives as a
    hypothesis and the σ seam master finishes. -/
lemma right_child_ge_k_stepσ {poolSize poolSize₁ : ℕ} [Fintype Q]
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
    (p : Fin c.arity) (u : Fin c₁.arity)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hp21 : 2 * (p : ℕ) + 1 < (step nba c x).length)
    (hJne : ((step nba c x)[2 * (p : ℕ) + 1]'hp21).s.Nonempty)
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take (2 * (p : ℕ) + 1)).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
          hcnt⟩).r ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  exact gek_seam_profileLEk_σ nba c c₁ x k p u (2 * (p : ℕ) + 1) hdom h_inj σs hne
    h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays hclassify
    hquietσ hge hge₁ hw_raw_r hslot_ω hp21 hJne (by omega) (by omega)


lemma right_child_ge_k_step {poolSize poolSize₁ : ℕ} [Fintype Q]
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
    (p : Fin c.arity) (u : Fin c₁.arity)
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hp21 : 2 * (p : ℕ) + 1 < (step nba c x).length)
    (hJne : ((step nba c x)[2 * (p : ℕ) + 1]'hp21).s.Nonempty)
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take (2 * (p : ℕ) + 1)).filter
        (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length,
          hcnt⟩).r ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (σ)
      (((step nba c x).take (2 * (p : ℕ) + 1)).filter (·.s.Nonempty)).length) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  exact gek_seam_profileLEk_spec nba c c₁ x k p u (2 * (p : ℕ) + 1) hdom h_inj σ
    h_arityσ hc1_rank_nsσ ψ hψ_valσ hψ_rank hψ_parent h_parent_stays hclassify
    hquietσ hge hge₁ hw_raw_r hslot_ω hp21 hJne (by omega) (by omega)


end LeanNbadet.Determinize.Soundness
