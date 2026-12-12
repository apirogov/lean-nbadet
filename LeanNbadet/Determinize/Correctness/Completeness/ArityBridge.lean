/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E2σ
public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono

/-!
# σ arity bridge

The rank-arity successor lemma shared by completeness and the modular tail
analysis.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Completeness

open Set Cslib Automata Determinize
open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

lemma arity_succ_gt_ofσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi1 : 1 ≤ i)
    (hno : ∀ r, r < k → r ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).red)
    (hk_nred : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).red)
    (hk_lt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    k < (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity := by
  have hk_bound : k < 2 * Fintype.card Q + 1 := by
    have := Component.arity_le_card (pipeSeqσ nba σs hne htotal w i).comp
    omega
  have hdom : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).domRank :=
    le_domRank_of_not_active_below _ hno hk_bound
  have hfrozen := frozen_of_arity_geσ nba (σs) (initialMacroState nba hne) w
    (htrans_of_total nba htotal w) k i hi1 hdom (le_of_lt hk_lt)
  have hfrozen' : k ≤ ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length := by
    simpa only [pipeSeqσ] using hfrozen
  -- k ∈ img(α̂) (the rank-k right child is a step entry)
  obtain ⟨j, hj⟩ := macroStateSeqσ_rank_density nba (σs) (initialMacroState nba hne)
    w (htrans_of_total nba htotal w) i hi1 k hk_lt
  have hk_hat : k ∈ (pruneWalk (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat := by
    have hentry := rightChild_rank_is_original nba ((pipeSeqσ nba σs hne htotal w i).comp) j (w i)
    have hmem :=
        imgAlphaHat_mem_of_mem (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)) _ hentry
    rw [show ((pipeSeqσ nba σs hne htotal w i).comp.rank j : ℕ) = k from hj] at hmem
    exact hmem
  -- k survives (not red)
  have hk_slice : k ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.map
      (·.r) := by
    by_contra hcon
    exact hk_nred
        ((red_iff (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)) k).mpr ⟨hk_hat, hcon⟩)
  -- the filter is strictly shorter (the rank-k entry is dropped)
  have hfilter_lt : ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length
      < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length := by
    by_contra hcon
    push Not at hcon
    have heq : ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.filter
        (fun e : PreEntry Q => e.r < k)).length
        = (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length := by
      have hle := List.length_filter_le (fun e : PreEntry Q => e.r < k)
        ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)
      omega
    rw [List.length_filter_eq_length_iff] at heq
    obtain ⟨e, he, her⟩ := List.mem_map.mp hk_slice
    have h1 := heq e he
    rw [decide_eq_true_iff] at h1
    omega
  -- the merged threshold and the frozen density below `k`
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice).length :=
    htrans_of_total nba htotal w i ((pipeSeqσ nba σs hne htotal w i))
  let σK := pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w i).comp) (w i) hposN
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length)
      (hb : b < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w i)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length),
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice).get
        ⟨l, hl⟩).r = v := by
    intro v hv
    obtain ⟨l, hl, hlr⟩ := all_below_of_count
      (prune_ranks_nodup _ (step_ranks_nodup_gen nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)))
      hfrozen' v hv
    exact ⟨l, hl, by rw [List.get_eq_getElem]; exact hlr⟩
  have hcount : ((mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).filter (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq σK hdom hdist h_all
  -- the surviving rank-`k` entry makes the merged list longer than the filter
  obtain ⟨e_k, he_k, her_k⟩ := k_mem_prunedσ nba σs hne htotal w hi1 hk_lt hk_nred
  obtain ⟨p', hp', hpe'⟩ := List.mem_iff_getElem.mp he_k
  have hslot : (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)[
      p']'hp').r = k := by rw [hpe']; exact her_k
  have hk_merged : k ∈ (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).map (·.r) :=
    List.mem_map.mpr ⟨mergedEntry (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice σK
      ⟨σK.grp ⟨p', hp'⟩, mergeSlotOf_lt_grpMax σK ⟨p', hp'⟩⟩,
      by rw [mergeSlice_eq]; exact List.mem_ofFn.mpr ⟨_, rfl⟩,
      mergedEntry_rank_eq_of_member σK hdom ⟨p', hp'⟩ hslot⟩
  have hlen_lt : ((mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).filter (fun e : PreEntry Q => e.r < k)).length
      < (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).length := by
    by_contra hcon
    push Not at hcon
    have heq : ((mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice σK).filter (fun e : PreEntry Q => e.r < k)).length
        = (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice σK).length :=
      le_antisymm (List.length_filter_le _ _) hcon
    rw [List.length_filter_eq_length_iff] at heq
    obtain ⟨e, he, her⟩ := List.mem_map.mp hk_merged
    have h1 := heq e he
    rw [decide_eq_true_iff] at h1
    omega
  have har : (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity
      = (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).length := by
    rw [pipeSeqσ_comp_succ]
    exact msComponentTransition_arity_eqσ nba σs ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i) hposN
  rw [har]
  omega


end LeanNbadet.Determinize.Completeness
