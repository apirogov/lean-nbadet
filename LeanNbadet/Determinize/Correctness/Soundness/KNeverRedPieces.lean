/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound

/-!
# Soundness step 4: k-never-red helper pieces (det:1518–1532)

The extracted sub-proofs of the k-never-red family: each is an independently
meaningful step of the survivor / merge / landing analysis.  They are public
because `KNeverRed` consumes them across the file boundary.

## Contents
- `k_never_red_grp_gt`, `k_never_red_merged_missing`, `k_never_red_dropσ`,
  `k_never_red_landing`, `k_never_red_rc_rank`, `k_never_red_absorb`,
  `k_never_red_pos_split`, `k_never_red_res3`, `k_never_red_survivor_gt`.
- `exists_max_nonempty_le` (list plumbing, private).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The merged-group floor** (k-never-red Fact 2σ, part 1): under the
    survivor floor `h_gt` and `k ∉ img(α̃)`, every member of the pruned slot
    `n_s`'s C1/merge group carries rank `> k` (a member with rank `< k`
    would be a C1 singleton, hence `n_s` itself, whose survivor rank is
    `> k` by `h_gt`; a member with rank `k` would put `k` back in the
    pruned image). -/
lemma k_never_red_grp_gt
    {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (k : ℕ) (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (hdom_eq : (prune (step nba c x)).domRank = k)
    (h_not_mem : k ∉ (prune (step nba c x)).slice.map (·.r))
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (prune (step nba c x)).slice, e'.s = e_star.s → k < e'.r)
    (n_s : ℕ) (hn_s : n_s < (prune (step nba c x)).slice.length)
    (hs_set : ((prune (step nba c x)).slice[n_s]'hn_s).s = e_star.s) :
    ∀ i' : Fin ((prune (step nba c x)).slice.length),
      (stepMergeSpec nba c x σs hne).grp i' = (stepMergeSpec nba c x σs hne).grp ⟨n_s, hn_s⟩ →
      k < ((prune (step nba c x)).slice[i']'i'.isLt).r := by
  intro i' hig
  by_contra hle
  have hmem' : ((prune (step nba c x)).slice[i']'i'.isLt).r ∈
      (prune (step nba c x)).slice.map (·.r) :=
    List.mem_map.mpr ⟨((prune (step nba c x)).slice[i']'i'.isLt), List.getElem_mem i'.isLt, rfl⟩
  have hne_k : ((prune (step nba c x)).slice[i']'i'.isLt).r ≠ k := by
    intro h
    rw [h] at hmem'
    exact h_not_mem hmem'
  rcases Nat.lt_or_ge ((prune (step nba c x)).slice[i']'i'.isLt).r k with hlt' | hge'
  · -- rank < k: C1 singleton, so i' = n_s, whose rank is > k
    have hsingle :=
        (stepMergeSpec nba c x σs hne).lt_k_single i' (Nat.lt_of_lt_of_eq hlt' hdom_eq.symm)
      ⟨n_s, hn_s⟩ hig.symm
    have hfin : (⟨n_s, hn_s⟩ : Fin ((prune (step nba c x)).slice.length)) = i' := Fin.ext hsingle
    subst hfin
    exact hle (h_gt _ (List.getElem_mem hn_s)
      hs_set)
  · -- rank ≥ k with r ≤ k gives r = k, contradicting k ∉ the image
    omega

/-- **The merged-image misses `k`** (k-never-red Fact 2σ, part 2): a merged
    rank equal to `k` would come from a group member of rank `k`
    (`mergedEntry_rank_mem`), contradicting `k ∉ img(α̃)`. -/
lemma k_never_red_merged_missing
    {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (k : ℕ) (σs : MergeStrategy Q)
    (hne : 0 < (prune (step nba c x)).slice.length)
    (h_not_mem : k ∉ (prune (step nba c x)).slice.map (·.r)) :
    k ∉ (mergeSlice (prune (step nba c x)).slice
      (stepMergeSpec nba c x σs hne)).map (·.r) := by
  intro hmem
  obtain ⟨idx, hidx, hidx_r⟩ := List.mem_iff_getElem.mp hmem
  have hidx_len : (idx : ℕ) <
      (mergeSlice (prune (step nba c x)).slice (stepMergeSpec nba c x σs hne)).length := by
    rw [List.length_map] at hidx
    exact hidx
  have hidx_grp : (idx : ℕ) < (stepMergeSpec nba c x σs hne).grpMax + 1 := by
    rw [← mergeSlice_length]
    exact hidx_len
  have hMent := mergeSlice_getElem (stepMergeSpec nba c x σs hne)
    ⟨(idx : ℕ), hidx_grp⟩ hidx_len
  have hmap_idx :
      ((mergeSlice (prune (step nba c x)).slice (stepMergeSpec nba c x σs hne)).map (·.r))[idx]'hidx
      = ((mergeSlice (prune (step nba c x)).slice (stepMergeSpec nba c x σs hne))[idx]'hidx_len).r
          := by
    simp only [List.getElem_map]
  obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
    (stepMergeSpec nba c x σs hne)
    ⟨(idx : ℕ), hidx_grp⟩
  have hk_mem : ((prune (step nba c x)).slice[i'']'i''.isLt).r
      ∈ (prune (step nba c x)).slice.map (·.r) :=
    List.mem_map.mpr ⟨((prune (step nba c x)).slice[i'']'i''.isLt), List.getElem_mem i''.isLt, rfl⟩
  have hkey : ((prune (step nba c x)).slice[i'']'i''.isLt).r = k := by
    rw [← hi''r, ← congrArg PreEntry.r hMent, ← hmap_idx]
    exact hidx_r
  rw [hkey] at hk_mem
  exact h_not_mem hk_mem

/-- **Fact (2σ): the new rank at `pos_i1` drops below `e_s`'s pruned rank**
    (det:1515–1522's dense-rerank drop): the rank at the run state's new
    slot is the merged dense rank of `n_s`'s group, which is
    `≤ mergedEntry rank − 1 ≤ pr[n_s].r − 1` since `k` is missing from the
    merged image and strictly below the group's inf. -/
lemma k_never_red_dropσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (_haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (_hinit : (acceptingRun nba w _haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (hne : 0 < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.length)
    (n_s : ℕ) (hn_s : n_s < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.length)
    (hu_s_lt : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ) < (normalize (mergeSlice (prune (step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
          (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))).length)
    (hu_s_val : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ)
        = (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne).grp ⟨n_s,
            hn_s⟩)
    (hk_lt_merged : k < (mergedEntry (prune (step nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
        (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
        ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
          mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne) ⟨n_s, hn_s⟩⟩).r)
    (hM_inj : ∀ (a b : ℕ) (ha : a < (mergeSlice (prune (step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
          (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)).length)
        (hb : b < (mergeSlice (prune (step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
          (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)).length),
        a ≠ b → ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne))[a]'ha).r ≠ ((mergeSlice (prune (step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
          (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne))[b]'hb).r)
    (hMk : k ∉ (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)).map (·.r))
    (pos_i1 : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (hfin_eq : (⟨(mergeSlotOf (stepMergeSpec nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hu_s_lt⟩ :
          Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity) = pos_i1) :
    ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ)
      ≤ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_s]'hn_s).r - 1 := by
  -- the rank at pos_i1 = the rank at the merged slot of n_s
  have hib : (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ)
      < (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne))).length := hu_s_lt
  have hrank_pos : ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ)
      = ((msComponentTransition nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).rank
        (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩)) := by
    have hcore := congrArg (fun f : Fin _ => ((msComponentTransition nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
      (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).rank f : ℕ)) hfin_eq
    exact hcore.symm
  -- the rank at the merged slot = the merged dense rank
  have hchain : ((msComponentTransition nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).rank
      (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩))
      = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)))[(mergeSlotOf (stepMergeSpec nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
          ⟨n_s, hn_s⟩ : ℕ)]'hib).r := by
    have hA := macroTransition_rank_eq_r nba (macroStateSeqσ nba σs ms0 w htrans i)
      (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))
      (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩)
    have hB : ((msComponentTransition nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).rank
        (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩))
        = (↑((macroTransition nba (macroStateSeqσ nba σs ms0 w htrans i) (w i) σs
          (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).comp.rank
          (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩)) : ℕ) := rfl
    have hC : ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
        (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).get
        (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩ : Fin
          (transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
            (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).length)).r
        = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne)))[(mergeSlotOf (stepMergeSpec nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
            ⟨n_s, hn_s⟩ : ℕ)]'hib).r := rfl
    have hA2 : (macroTransition nba (macroStateSeqσ nba σs ms0 w htrans i) (w i) σs
        (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).comp.rank
        ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩
        = ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
          (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).get
          (⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ), hib⟩ : Fin
            (transSliceM nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
              (htrans i (macroStateSeqσ nba σs ms0 w htrans i))).length)).r := hA
    exact hB.trans (hA2.trans hC)
  -- the merged dense rank ≤ the merged rank − 1 ≤ e_s's rank − 1
  have hMent := mergeSlice_getElem (stepMergeSpec nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
    ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
      mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩⟩
    (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩).isLt
  have hME_r : ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne))[(mergeSlotOf (stepMergeSpec nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
        ⟨n_s, hn_s⟩ : ℕ)]'(mergeSlotOf (stepMergeSpec nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
        ⟨n_s, hn_s⟩).isLt).r
      = (mergedEntry (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne)
        ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
          mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i) σs hne) ⟨n_s, hn_s⟩⟩).r := congrArg PreEntry.r hMent
  have hmerged_le : (mergedEntry (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice
      (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩⟩).r
      ≤ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_s]'hn_s).r :=
    mergedEntry_rank_le_of_grp' (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩
    ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
      mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩⟩ hu_s_val.symm
  -- the merged dense rank ≤ the merged rank − 1 (k missing, k < rank)
  have hMdrop := normalize_dense_rank_le_of_missing
    (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)) hM_inj
    (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩)
    (mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne) ⟨n_s, hn_s⟩).isLt
    (mergedEntry (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i) σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i) σs hne) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i) σs hne) ⟨n_s, hn_s⟩⟩).r
    hME_r k hk_lt_merged hMk
  rw [hrank_pos, hchain]
  exact hMdrop.trans (Nat.pred_le_pred hmerged_le)

/-- **The landing engine** (k-never-red persistence route): any node `v'`
    strictly right of the new σ-node `pos_i1` with rank below the OLD
    boundary `mᵢ` forces a chain node `z ≤ v'` on the new σ-path whose rank
    is `< k`: the landing (`walkUp_landing`) produces `z`; a `≥ k` rank
    would, via `rankProfile_lt_kcutLast_lt_k`, contradict the boundary
    equality `mᵢ = mᵢ₊₁` and Fact (3). -/
lemma k_never_red_landing
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (_haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (_hinit : (acceptingRun nba w _haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (pos_i1 : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity)
    (h_at_i1 : profileAtσ nba σs w _haccept ms0 _hinit htrans (i + 1)
      = rankProfile (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1)
    (h_fact3 : kcutLast k (profileAtσ nba σs w _haccept ms0 _hinit htrans (i + 1))
      ≤ ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank pos_i1 : ℕ))
    (h_meq : kcutLast k (profileAtσ nba σs w _haccept ms0 _hinit htrans i)
      = kcutLast k (profileAtσ nba σs w _haccept ms0 _hinit htrans (i + 1))) :
    ∀ v' : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity,
      ((pos_i1 : ℕ) < (v' : ℕ)) →
      ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank v' : ℕ)
        < kcutLast k (profileAtσ nba σs w _haccept ms0 _hinit htrans i) →
      ∃ z : Fin (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity,
        ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
          ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1 ∧
        ((z : ℕ) ≤ (v' : ℕ)) ∧
        ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ) < k := by
  intro v' hv'_lt hv'_le
  have harity_pos : 1 ≤ (macroStateSeqσ nba σs ms0 w htrans
      (i + 1)).comp.arity := by
    have := pos_i1.isLt; omega
  have hfuel : (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity - 1 + 1
      = (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity := by omega
  -- the landing: the chain from the new σ-node reaches w ≤ v'
  obtain ⟨z, hz_mem, hz_le, hz_rank⟩ :=
    walkUp_landing (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp v'
      ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity - 1) pos_i1
      hv'_lt (by
        have h3 := h_fact3
        have hme := h_meq
        omega)
      (by have := v'.isLt; omega)
  rw [hfuel] at hz_mem
  have hmem_prof : ((macroStateSeqσ nba σs ms0 w htrans
      (i + 1)).comp.rank z : ℕ) ∈ rankProfile
      (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1 := by
    rw [rankProfile, List.mem_reverse]
    exact hz_mem
  -- the ≥k case contradicts the boundary engine
  have hlt_cut : ((macroStateSeqσ nba σs ms0 w htrans
      (i + 1)).comp.rank z : ℕ)
      < kcutLast k (profileAtσ nba σs w _haccept ms0 _hinit htrans (i + 1)) := by
    rw [← h_meq]
    omega
  refine ⟨z, hmem_prof, hz_le, ?_⟩
  by_contra hge
  push Not at hge
  have hlt_k := rankProfile_lt_kcutLast_lt_k
    (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp pos_i1 k
    ((macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.rank z : ℕ)
    hmem_prof (by rw [← h_at_i1]; exact hlt_cut)
  omega

/-- **The RC-case rank constraint** (k-never-red engine, det:1518–1532): if
    the run's successor entry `e_star` is the right child of `p`, then
    `rank p > k`.  `rank p < k` would give, by the ψ-exact survivor floor
    (`psi_survivor_rank_exact`), a pruned survivor of `e_star`'s set with
    rank `= rank p < k`, contradicting `h_gt`; `rank p = k` forces
    `p = j₀` (rank injectivity) and hence `e_star.s = e_k.s` empty,
    contradicting `hne_star`. -/
lemma k_never_red_rc_rank
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (_hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (hdom_eq : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank = k)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_gt : ∀ e' ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice, e'.s = e_star.s → k < e'.r)
    (e_k : PreEntry Q) (h_empty : ¬ e_k.s.Nonempty)
    (j₀ : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hj₀s : e_k.s = rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp j₀ (w i))
    (hj₀r : e_k.r = ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank j₀ : ℕ))
    (hr_k : e_k.r = k)
    (p : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity) :
    e_star.s = rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i) →
    k < ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank p : ℕ) := by
  intro hq
  by_contra hge
  rcases Nat.lt_or_ge ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank p : ℕ) k
    with hlt | heq
  · -- rank p < k: the ψ-exact survivor of e*'s set has rank < k
    obtain ⟨s, hs_set, hs_rank⟩ := psi_survivor_rank_exact nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) k hdom_eq p hlt
    have hs_set' :
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.get s).s =
        e_star.s := by
      rw [hs_set, hq]
    have h_gt_s := h_gt _ (List.getElem_mem s.isLt) hs_set'
    have hbridge : ((prune (step nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[s.val]'s.isLt).r =
        ((prune (step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.get s).r := rfl
    omega
  · -- rank p = k: p = j₀ by rank injectivity, so e*'s set =
    -- e_k's set, which is empty — contradicting hne_star
    have hrp : ((macroStateSeqσ nba σs ms0 w htrans i).comp.rank p : ℕ) = k :=
      by omega
    have hp_j0 : p = j₀ :=
      (macroStateSeqσ nba σs ms0 w htrans i).comp.rank_injective
        (Fin.ext (by rw [hrp]; exact (hj₀r.symm.trans hr_k).symm))
    rw [hp_j0] at hq
    have h_star_empty : e_star.s = e_k.s := by rw [hq, hj₀s]
    rw [h_star_empty] at hne_star
    exact h_empty hne_star

/-- **The absorber contradiction** (k-never-red positional engine, det:1518–1532):
    if the run's successor entry `e_star` (at slot `nE`) precedes the empty
    rank-`k` entry `e_k` (at slot `nK`) and every entry strictly between is
    empty, then the prune walk emits a survivor of `e_star`'s set with rank
    `≤ k` (`prune_survivor_le_of_empty_between`), contradicting the survivor
    floor `h_gt`. -/
lemma k_never_red_absorb
    {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (k : ℕ)
    (e_star e_k : PreEntry Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (h_gt : ∀ e' ∈ (prune (step nba c x)).slice, e'.s = e_star.s → k < e'.r) :
    ∀ (nE nK : ℕ),
      (hnE : nE < (step nba c x).length) →
      (hnK : nK < (step nba c x).length) →
      (hlt : nE < nK) →
      ((step nba c x)[nE]'hnE = e_star) →
      ((step nba c x)[nK]'hnK = e_k) →
      (∀ m, nE < m → m < nK →
        ∀ hm : m < (step nba c x).length,
          ¬ (((step nba c x)[m]'hm).s.Nonempty)) →
      False := by
  intro nE nK hnE hnK hlt hgetE hgetK hbetween
  obtain ⟨s, hs_mem, hs_set, hs_r⟩ :=
    prune_survivor_le_of_empty_between
      (step nba c x) nE nK
      hnE hnK hlt (by rw [hgetE]; exact hne_star)
      (by rw [hgetK]; exact h_empty) hbetween
  have h_slice : (prune (step nba
      c x)).slice =
      (pruneWalk (step nba c x) none []
        (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s ∈ (prune (step nba
      c x)).slice := by
    rw [h_slice]
    exact List.mem_reverse.mpr hs_mem
  have hs_set' : s.s = e_star.s := by rw [hs_set, hgetE]
  have hgt := h_gt s hs_prune hs_set'
  have hrk : s.r ≤ k := by
    rw [hgetK, hr_k] at hs_r
    exact hs_r
  omega

/-- **The positional split** (k-never-red engine, det:1518–1532,
    absorber-backed): either the rank-`k` position `j₀` is left of `p`, or a
    nonempty entry sits strictly between `e_star`'s slot and `e_k`'s slot
    (else the absorber produces a survivor of `e_star`'s set with rank `≤ k`,
    contradicting the survivor floor `h_gt`). -/
lemma k_never_red_pos_split
    {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol) (k : ℕ)
    (e_star e_k : PreEntry Q) (j₀ p : Fin c.arity) (rho : Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (hj₀s : e_k.s = rightChild nba c j₀ x)
    (hj₀r : e_k.r = ((c.rank j₀ : ℕ)))
    (h_gt : ∀ e' ∈ (prune (step nba c x)).slice, e'.s = e_star.s → k < e'.r)
    (h_rho_star : rho ∈ e_star.s)
    (h_or : rho ∈ leftChild nba c p x ∨ rho ∈ rightChild nba c p x)
    (hp2 : 2 * (p : ℕ) < (step nba c x).length)
    (hp21 : 2 * (p : ℕ) + 1 < (step nba c x).length)
    (h_slot : (step nba c x)[2 * (p : ℕ)]'hp2 = e_star
            ∨ (step nba c x)[2 * (p : ℕ) + 1]'hp21 = e_star) :
    (j₀ : ℕ) < (p : ℕ) ∨ ∃ m, 2 * (p : ℕ) < m ∧ m < 2 * (j₀ : ℕ) + 1 ∧
      ∃ (hm : m < (step nba c x).length),
        ((step nba c x)[m]'hm).s.Nonempty := by
  have hlen_step : (step nba c x).length
      = 2 * c.arity :=
    step_length nba c x
  have hj0lt : 2 * (j₀ : ℕ) + 1 < (step nba c x).length := by
    rw [hlen_step]; have := j₀.isLt; omega
  have hslotK : (step nba c x)[2 * (j₀ : ℕ) + 1]'hj0lt = e_k := by
    cases e_k with
    | mk s r =>
      rw [(List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₀)).2, ← hj₀s, ← hj₀r]
  have hlcrc : ∀ q ∈ leftChild nba
      c p x,
      q ∉ rightChild nba c p x := by
    intro q hq hr
    exact ((Set.mem_sdiff q).mp hr).2 hq.2
  rcases h_or with hLc | hRc
  · -- e* = the LC(p) entry (slot 2p): the disjointness rules
    -- out the RC slot (the run state would be in both children).
    have hslotE : (step nba c x)[2 * (p : ℕ)]'(by
        rw [hlen_step]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exact h
      · exfalso
        have hsetRC : rightChild nba
            c p x = e_star.s := by
          rw [← congrArg PreEntry.s h,
            (List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x p)).2]
        exact hlcrc _ hLc (by rw [hsetRC]; exact h_rho_star)
    by_cases hj0p : j₀ < p
    · exact Or.inl hj0p
    · right
      by_contra hcon
      push Not at hcon
      have hstarE : ((step nba c x)[2 * (p : ℕ)]'(by
          rw [hlen_step]; have := p.isLt; omega)).s.Nonempty := by
        rw [hslotE]; exact hne_star
      have hkemptyE : ¬ ((step nba c x)[2 * (j₀ : ℕ) + 1]'hj0lt).s.Nonempty := by
        rw [hslotK]; exact h_empty
      have hbetweenE : ∀ m, 2 * (p : ℕ) < m → m < 2 * (j₀ : ℕ) + 1 →
          ∀ (hm : m < (step nba c x).length),
            ¬ ((step nba c x)[m]'hm).s.Nonempty := by
        intro m hm1 hm2 hmlen
        exact Set.not_nonempty_iff_eq_empty.mpr (hcon m hm1 hm2 hmlen)
      exact (k_never_red_absorb nba c x k e_star e_k hne_star h_empty hr_k h_gt (2 * (p : ℕ)) (2 *
          (j₀ : ℕ) + 1)
        (by rw [hlen_step]; have := p.isLt; omega) hj0lt (by omega)
        hslotE hslotK
        (by
          intro m hm1 hm2 hmlen
          exact Set.not_nonempty_iff_eq_empty.mpr
            (hcon m hm1 hm2 hmlen))).elim
  · -- e* = the RC(p) entry (slot 2p+1)
    have hslotE : (step nba c x)[2 * (p : ℕ) + 1]'(by
        rw [hlen_step]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exfalso
        have hsetLC : leftChild nba
            c p x = e_star.s := by
          rw [← congrArg PreEntry.s h,
            (List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba c x p)).2]
        exact hlcrc _ (by rw [hsetLC]; exact h_rho_star) hRc
      · exact h
    rcases Nat.lt_trichotomy (j₀ : ℕ) (p : ℕ) with hj0p | hj0p | hj0p
    · exact Or.inl hj0p
    · -- j₀ = p: the slots coincide, so e_k = e* — contra
      -- nonempty/empty.
      exfalso
      have hfin : j₀ = p := Fin.ext hj0p
      subst hfin
      have hke : e_k = e_star := hslotK.symm.trans hslotE
      rw [hke] at h_empty
      exact h_empty hne_star
    · -- j₀ > p: the absorber contradicts h_gt
      right
      by_contra hcon
      push Not at hcon
      exact (k_never_red_absorb nba c x k e_star e_k hne_star h_empty hr_k h_gt (2 * (p : ℕ) + 1) (2
          * (j₀ : ℕ) + 1)
        (by rw [hlen_step]; have := p.isLt; omega) hj0lt (by omega)
        hslotE hslotK
        (by
          intro m hm1 hm2 hmlen
          exact Set.not_nonempty_iff_eq_empty.mpr
            (hcon m (by omega) hm2 hmlen))).elim


/-- **The maximal nonempty slot below a bound** (generic slice fact, the
    k-never-red case-3 descent): if some nonempty position lies strictly
    between `lo` and `k₀` (exclusive) in `L`, then there is a MAXIMAL such
    position.  Proof: descending induction on `k₀`. -/
private lemma exists_max_nonempty_le (L : PreSlice Q)
        (lo k₀ : ℕ)
    (h : ∃ m, lo < m ∧ m ≤ k₀ ∧
      ∃ hm : m < L.length, (L[m]'hm).s.Nonempty) :
    ∃ m, lo < m ∧ m ≤ k₀ ∧
      (∃ hm : m < L.length, (L[m]'hm).s.Nonempty) ∧
      (∀ m', m < m' → m' ≤ k₀ →
        ∀ hm' : m' < L.length, ¬((L[m']'hm').s.Nonempty)) := by
  classical
  revert h
  induction k₀ with
  | zero =>
    intro hex
    obtain ⟨m, hm1, hm2, _, _⟩ := hex
    omega
  | succ k₁ ih =>
    intro hex
    by_cases htop : ∃ hm : k₁ + 1 < L.length, (L[k₁+1]'hm).s.Nonempty
    · refine ⟨k₁+1, ?_, by omega, htop, ?_⟩
      · obtain ⟨mm, hmm1, hmm2, _, _⟩ := hex; omega
      · intro m' hm'1 hm'2 hm'len hcon
        omega
    · obtain ⟨mm, hmm1, hmm2, hmm3⟩ := hex
      have hmm2' : mm ≤ k₁ := by
        rcases Nat.lt_or_ge mm (k₁ + 1) with hlt' | hge'
        · omega
        · have heq'' : mm = k₁ + 1 := by omega
          subst heq''
          exact absurd hmm3 htop
      obtain ⟨m'', hm1'', hm2'', hm3'', hm4''⟩ := ih ⟨mm, hmm1, hmm2', hmm3⟩
      refine ⟨m'', hm1'', by omega, hm3'', ?_⟩
      intro m' hm'1 hm'2 hm'len hcon
      rcases Nat.lt_or_ge m' (k₁ + 1) with hlt' | hge'
      · exact hm4'' m' hm'1 (by omega) hm'len hcon
      · have heq' : m' = k₁ + 1 := by omega
        subst heq'
        exact htop ⟨hm'len, hcon⟩

/-- **The case-3 residual of the k-never-red endgame** (`h_res3`): if the
    rank-`mᵢ` entry `2B+1` is empty, and all entries strictly between a
    `e_star`-slot `lo < 2B+1` and `2B+1` include a nonempty one, then the
    maximal such nonempty entry's survivor is a witness `v''` for the
    (recursive) residual kill `h_res` — re-invoked at the smaller slot. -/
lemma k_never_red_res3
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (B : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hB_slot_lt : 2 * (B : ℕ) + 1 <
        (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length)
    (n_s : ℕ)
    (h_res : ∀ (t : ℕ), (ht : t < (step nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)).length) →
    (htle : t ≤ 2 * (B : ℕ) + 1) →
    (htne : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))[t]'ht).s.Nonempty) →
    ∀ n_v : ℕ, (hnv : n_v < (prune (step nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice.length) →
    (hnslt : n_s < n_v) →
    (hrle : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_v]'hnv).r
      ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) →
    (hset : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_v]'hnv).s =
      ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))[t]'ht).s) →
    False)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s : n_s < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice.length)
    (hn_s_eq :
        ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[n_s]'hn_s) =
        e_s)
    (hB_r : ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))[2 * (B : ℕ) + 1]'hB_slot_lt).r
        = kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i)) :
    ∀ lo : ℕ, lo < 2 * (B : ℕ) + 1 →
  (∃ hlo' : lo < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i)).length,
    ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[lo]'hlo') = e_star) →
  ¬(((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[2 * (B : ℕ) + 1]'hB_slot_lt).s.Nonempty) →
  (∃ m, lo < m ∧ m < 2 * (B : ℕ) + 1 ∧ ∃ hm : m <
    (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i)).length,
    ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))[m]'hm).s.Nonempty) → False := by
  intro lo hlo hlo_star hj_empty hbet
  -- the largest nonempty slot strictly between lo and 2B+1:
  -- descend from 2B; the first nonempty from the top is the max.
  have hdesc : ∀ k₀ : ℕ, k₀ ≤ 2 * (B : ℕ) →
      (∃ m, lo < m ∧ m ≤ k₀ ∧ ∃ hm : m <
          (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i)).length,
        ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))[m]'hm).s.Nonempty) →
      ∃ m, lo < m ∧ m ≤ k₀ ∧
        (∃ hm : m < (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i)).length,
          ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
            (w i))[m]'hm).s.Nonempty) ∧
        (∀ m', m < m' → m' ≤ k₀ → ∀ hm' : m' <
            (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i)).length,
          ¬(((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
              (w i))[m']'hm').s.Nonempty)) :=
    fun k₀ _ hk => exists_max_nonempty_le (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) lo k₀ hk
  obtain ⟨m, hm1, hm2, ⟨hm, hmne⟩, hmaxi⟩ := hdesc (2 * (B : ℕ)) (by omega)
    (by obtain ⟨m₀, hm01, hm02, hm03⟩ := hbet
        exact ⟨m₀, hm01, by omega, hm03⟩)
  -- the absorber: the m-entry's survivor has rank ≤ mᵢ
  obtain ⟨s, hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) m
      (2 * (B : ℕ) + 1) hm hB_slot_lt (by omega) hmne hj_empty
      (by intro m'' hm''1 hm''2 hm''len hcon
          exact hmaxi m'' hm''1 (by omega) hm''len hcon)
  have h_slice : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice =
      (pruneWalk (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) none []
        (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice := by
    rw [h_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hv''_ord : n_s < v'' := by
    have hstep_disj := step_pairwise_disjoint nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
    have hps_star : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[n_s]'hn_s).s = e_star.s :=
      (congrArg PreEntry.s hn_s_eq).trans he_s_s
    obtain ⟨hlo'', hlo_get⟩ := hlo_star
    have hv''_set : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[v'']'hv''_lt).s =
      ((step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))[m]'hm).s := by
      rw [hv''_eq]; exact hs_set
    exact prune_survivor_index_lt
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hstep_disj
      hlo'' hm (by omega) (by rw [hlo_get]; exact hne_star) hmne
      hn_s hv''_lt (by rw [hps_star, hlo_get]) hv''_set
  have hrle'' : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice[v'']'hv''_lt).r
      ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    have h1 := hs_rle
    have h2 := hB_r
    have h3 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice[v'']'hv''_lt).r = s.r := by
      rw [hv''_eq]
    omega
  exact (h_res m hm (by omega) hmne v'' hv''_lt hv''_ord hrle''
  (by rw [hv''_eq]; exact hs_set)).elim


/-- **The survivor floor of the run's successor entry (the `h_gt` fact of
    the k-never-red engine, det:1518–1532):** if `k` is red (so
    `k ∉ img(α̃)`) and step 3's bound `k ≤ kcutLast k (profileAtσ (i + 1))`
    holds, then every pruned survivor of the run's successor entry `e_star`
    carries rank `> k`.  A survivor with rank `< k` would exhibit a rank-`< k`
    MERGED survivor carrying `ρ(i + 1)`, making the successor profile's `k`-cut
    boundary drop below `k` (`kcutLast_lt_of_merged_survivor_rank_ltσ`),
    contradicting step 3; rank `= k` is impossible since `k` is red. -/
lemma k_never_red_survivor_gt
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i : ℕ)
    (h34 : k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (h_not_mem : k ∉ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).slice.map (·.r))
    (e_star : PreEntry Q)
    (h_rho_star : acceptingRun nba w haccept (i + 1) ∈ e_star.s) :
    ∀ e' ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice, e'.s = e_star.s → k < e'.r := by
  have h_ne_k : ∀ e' ∈ (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice,
      e'.s = e_star.s → e'.r ≠ k := by
    intro e' he' hs' hr_eq
    exact h_not_mem (List.mem_map.mpr ⟨e', he', hr_eq⟩)
  intro e' he' hs'
  have hne : e'.r ≠ k := h_ne_k e' he' hs'
  rcases Nat.lt_or_ge e'.r k with hlt | hge
  · -- α̃ < k: the σ death lemma + h_step3_4 at i+1
    exfalso
    have h0 := List.mem_iff_getElem?.mp he'
    obtain ⟨n, hn_get⟩ := h0
    obtain ⟨hn, hn_get⟩ := List.getElem?_eq_some_iff.mp hn_get
    -- hn_get : (prune ...).slice[n]'hn = e'
    -- ρ(i + 1) is in the pruned slot n's set
    have h_rho_pruned : (acceptingRun nba w haccept (i + 1))
        ∈ ((prune (step nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice[n]'hn).s := by
      rw [hn_get, hs']
      exact h_rho_star
    -- the σ death lemma at the merged slot
    have hdeath := kcutLast_lt_of_merged_survivor_rank_ltσ nba σs
      (macroStateSeqσ nba σs ms0 w htrans i) (w i)
      (htrans i (macroStateSeqσ nba σs ms0 w htrans i)) k n hn (by
        have hrlt : ((prune (step nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice[n]'hn).r < k := by
          rw [hn_get]
          exact hlt
        exact hrlt)
    -- ρ(i + 1) is in the transition component's set at the merged slot
    have h_rho_merged := comp_sets_of_pruned_slotσ nba σs
      (macroStateSeqσ nba σs ms0 w htrans i) (w i)
      (htrans i (macroStateSeqσ nba σs ms0 w htrans i)) n hn
      (acceptingRun nba w haccept (i + 1)) h_rho_pruned
    -- pos_{i+1} and its idxOf form
    have h_rc_i1 := run_containmentσ nba σs w haccept ms0 hinit htrans (i + 1)
    rw [Component.Qt, Set.mem_iUnion] at h_rc_i1
    obtain ⟨pos_i1, h_rho_i1⟩ := h_rc_i1
    have h_idx_i1 : (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.idxOf
        (acceptingRun nba w haccept (i + 1)) = some pos_i1 :=
      (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.idxOf_eq_some_of_mem h_rho_i1
    -- pos_i1 IS the merged slot's position (both hold ρ(i + 1))
    have hfin_eq := (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.idxOf_unique
      h_rho_merged h_rho_i1
    -- profileAtσ (i + 1) = the profile at pos_i1
    have h_at_i1 : profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)
        = rankProfile (msComponentTransition nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
            (htrans i (macroStateSeqσ nba σs ms0 w htrans i))) pos_i1 := by
      unfold profileAtσ rankProfileOf
      rw [h_idx_i1]
      rfl
    -- the death lemma transports to pos_i1
    have hdeath2 : kcutLast k (rankProfile (msComponentTransition nba
        (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) σs
        (htrans i (macroStateSeqσ nba σs ms0 w htrans i))) pos_i1) < k :=
      hfin_eq ▸ hdeath
    rw [h_at_i1] at h34
    omega
  · omega


end LeanNbadet.Determinize.Soundness
