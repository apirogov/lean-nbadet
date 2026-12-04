/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.Basic

/-!
# Soundness step 1/2: profile monotonicity and stabilization (det:1454–1506)

## Contents
- The σ contradiction helper `step3_4_r_ge_k_contradictionσ`.
- Rank density/quietness (`macroStateSeqσ_rank_density`,
  `macroStateSeqσ_quiet_of_rank_ge`).
- `step_profile_monoσ` (det:1454–1496) and `step3_4_combinedσ`
  (det:1508–1532).
- The kcut append helper and the cross-step `hmono` family (`hmono_stepσ`).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **σ-general helper for `step3_4_combinedσ`:** if `e_surv.r ≥ k` and
    `hfrozen` holds, then the run-state's position in `c_{j+1}` has rank
    `≥ k`, giving `kcutLast k (profileAtσ (j+1)) ≥ k`, contradicting
    constancy.  Mirror of `step3_4_r_ge_k_contradiction` with the merged
    slot: the surviving `≥ k` entry's group has all members `≥ k` (C1 makes
    every `< domRank` entry a singleton), so the merged rank stays `≥ k`
    (`mergedEntry_ge_of_members_ge`); the merged `< k` count is preserved
    (`merged_frozen_of_pruned`), so the normalize density gives the next
    component's rank `≥ k` at the run's merged slot. -/
private lemma step3_4_r_ge_k_contradictionσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol) (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q) (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ j : ℕ) (hj_i₀ : i₀ ≤ j) (i : ℕ) (_hi_ge : i₀ ≤ i) (hij : i ≤ j)
    (hdom : k ≤ (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans j).comp (w j))).domRank)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice))
    (h_const : ∀ j' ≥ i,
      profileAtσ nba σs w haccept ms0 hinit htrans j' =
      profileAtσ nba σs w haccept ms0 hinit htrans i)
    (h_lt : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) < k)
    (prune_j : PruneResult Q)
    (e_surv : PreEntry Q) (h_surv_mem : e_surv ∈ prune_j.slice)
    (h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s)
    (h_er_ge_k : k ≤ e_surv.r)
    (h_prune_eq : prune_j = prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans j).comp (w j))) :
    False := by
  subst h_prune_eq
  have ht_j := htrans j (macroStateSeqσ nba σs ms0 w htrans j)
  set pr := prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)) with hpr
  set ms_j := macroStateSeqσ nba σs ms0 w htrans j with hms_j
  set ms_j1 := macroStateSeqσ nba σs ms0 w htrans (j + 1) with hms_j1
  -- the merged spec and slice
  have hne : 0 < pr.slice.length := by
    have hlen := normalize_length pr.slice
    omega
  set SPEC := σs.choose pr.slice pr.domRank pr.green hne with hSPEC
  set M := mergeSlice pr.slice SPEC with hM
  -- the surviving entry's slot (canonical Fin form)
  obtain ⟨ifin, hifin_eq⟩ : ∃ i : Fin pr.slice.length, pr.slice[i]'i.isLt = e_surv := by
    obtain ⟨idx, hidx_len, hidx_eq⟩ := List.mem_iff_getElem.mp h_surv_mem
    exact ⟨⟨idx, hidx_len⟩, hidx_eq⟩
  -- the merged slot u = grp ifin
  have hbnd : (mergeSlotOf SPEC ifin : ℕ) < M.length :=
    (mergeSlotOf SPEC ifin).isLt
  rw [hM] at hbnd
  -- every member of the group has rank ≥ k (C1: < domRank entries are singletons)
  have hgrp_all_ge : ∀ i' : Fin pr.slice.length,
      SPEC.grp i' = SPEC.grp ifin → k ≤ (pr.slice[i']'i'.isLt).r := by
    intro i' hig
    by_contra hlt_i
    have hlt_i' : (pr.slice[i']'i'.isLt).r < k := Nat.not_le.mp hlt_i
    have hsingle := SPEC.lt_k_single i' (Nat.lt_of_lt_of_le hlt_i' hdom) ifin hig.symm
    have hii : ifin = i' := Fin.ext hsingle
    subst hii
    rw [hifin_eq] at hlt_i'
    omega
  -- the merged rank at u is ≥ k
  have hmerged_ge : k ≤ (mergedEntry pr.slice SPEC
      ⟨SPEC.grp ifin, mergeSlotOf_lt_grpMax SPEC ifin⟩).r :=
    mergedEntry_ge_of_members_ge SPEC
      ⟨SPEC.grp ifin, mergeSlotOf_lt_grpMax SPEC ifin⟩ k hgrp_all_ge
  -- the merged entry's set contains ρ(j+1)
  have hrho_merged : (acceptingRun nba w haccept) (j + 1)
      ∈ (mergedEntry pr.slice SPEC
        ⟨SPEC.grp ifin, mergeSlotOf_lt_grpMax SPEC ifin⟩).s := by
    rw [mem_mergedEntry_s]
    refine ⟨ifin, rfl, ?_⟩
    rw [hifin_eq]; exact h_rho_in_es
  -- the merged slice keeps ≥ k entries with rank < k
  have hfrozen_j : k ≤ (pr.slice.filter (fun e => e.r < k)).length := hfrozen j hj_i₀
  have hpr_nodup : ((pr.slice).map (·.r)).Nodup := by
    refine prune_ranks_nodup (step nba ms_j.comp (w j)) ?_
    exact step_ranks_nodup_gen nba ms_j.comp (w j)
  have hM_frozen : k ≤ (M.filter (fun e => e.r < k)).length :=
    merged_frozen_of_pruned k pr.domRank SPEC hdom hpr_nodup hfrozen_j
  -- the normalize density at the merged slot
  have hMent : (M[(mergeSlotOf SPEC ifin : ℕ)]'hbnd)
      = mergedEntry pr.slice SPEC
        ⟨SPEC.grp ifin, mergeSlotOf_lt_grpMax SPEC ifin⟩ := by
    have h := mergeSlice_getElem SPEC
      ⟨SPEC.grp ifin, mergeSlotOf_lt_grpMax SPEC ifin⟩ hbnd
    exact h
  have hu_norm : (mergeSlotOf SPEC ifin : ℕ) < (normalize M).length := by
    rw [normalize_length]; exact hbnd
  have hns : ((normalize M)[(mergeSlotOf SPEC ifin : ℕ)]'hu_norm).s
      = (M[(mergeSlotOf SPEC ifin : ℕ)]'hbnd).s := by
    exact normalize_get_s M (mergeSlotOf SPEC ifin) hbnd
  have h_dense_ge : k ≤ ((normalize M)[(mergeSlotOf SPEC ifin : ℕ)]'hu_norm).r := by
    refine normalize_dense_rank_ge_of_frozen M k (mergeSlotOf SPEC ifin) hbnd ?_ hM_frozen
    rw [hMent]; exact hmerged_ge
  -- the next component's rank and sets at the merged slot
  have huar : (mergeSlotOf SPEC ifin : ℕ) < ms_j1.comp.arity := by
    have h1 : ms_j1.comp.arity = (normalize M).length := rfl
    rw [h1]; exact hu_norm
  have h_rank_ge : k ≤ (ms_j1.comp.rank ⟨mergeSlotOf SPEC ifin, huar⟩ : ℕ) := by
    have h1 : (ms_j1.comp.rank ⟨mergeSlotOf SPEC ifin, huar⟩ : ℕ)
        = ((normalize M).get ⟨mergeSlotOf SPEC ifin, huar⟩).r := rfl
    rw [h1, List.get_eq_getElem]
    exact h_dense_ge
  have hrho_sets : (acceptingRun nba w haccept) (j + 1)
      ∈ ms_j1.comp.sets ⟨mergeSlotOf SPEC ifin, huar⟩ := by
    have h1 : ms_j1.comp.sets ⟨mergeSlotOf SPEC ifin, huar⟩
        = (List.get (normalize M) ⟨mergeSlotOf SPEC ifin, huar⟩).s := rfl
    rw [h1]
    have h2 : (List.get (normalize M) ⟨mergeSlotOf SPEC ifin, huar⟩).s
        = (mergedEntry pr.slice SPEC
          ⟨SPEC.grp ifin, mergeSlotOf_lt_grpMax SPEC ifin⟩).s := by
      have hidx : (⟨mergeSlotOf SPEC ifin, huar⟩ : Fin (normalize M).length)
          = ⟨mergeSlotOf SPEC ifin, hu_norm⟩ := Fin.ext rfl
      have hget : List.get (normalize M) ⟨mergeSlotOf SPEC ifin, huar⟩
          = List.get (normalize M) ⟨mergeSlotOf SPEC ifin, hu_norm⟩ :=
        congrArg (List.get (normalize M)) hidx
      have hget3 : (List.get (normalize M) ⟨mergeSlotOf SPEC ifin, hu_norm⟩).s
          = ((normalize M)[(mergeSlotOf SPEC ifin : ℕ)]'hu_norm).s := rfl
      rw [hget, hget3, hns, hMent]
    rw [h2]
    exact hrho_merged
  -- the run's new position is the merged slot
  have h_idxOf : ms_j1.comp.idxOf (acceptingRun nba w haccept (j + 1))
      = some ⟨mergeSlotOf SPEC ifin, huar⟩ := by
    have h_ex : ∃ i', (acceptingRun nba w haccept) (j + 1) ∈ ms_j1.comp.sets i' :=
      ⟨⟨mergeSlotOf SPEC ifin, huar⟩, hrho_sets⟩
    have h_choose : Classical.choose h_ex
        = ⟨mergeSlotOf SPEC ifin, huar⟩ :=
      ms_j1.comp.idxOf_unique (Classical.choose_spec h_ex) hrho_sets
    rw [RankTuple.idxOf, dite_eq_left h_ex, h_choose]
  have h_profile : profileAtσ nba σs w haccept ms0 hinit htrans (j + 1)
      = rankProfile ms_j1.comp ⟨mergeSlotOf SPEC ifin, huar⟩ := by
    have hrc := run_containmentσ nba σs w haccept ms0 hinit htrans (j + 1)
    change rankProfileOf ms_j1.comp (acceptingRun nba w haccept (j + 1)) hrc = _
    exact rankProfileOf_eq_of_mem ms_j1.comp (acceptingRun nba w haccept (j + 1)) hrc
      ⟨mergeSlotOf SPEC ifin, huar⟩ hrho_sets
  have h_kcutLast_ge : k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans (j + 1)) := by
    rw [h_profile]
    exact rankProfile_kcutLast_ge_of_rank_ge ⟨mergeSlotOf SPEC ifin, huar⟩ h_rank_ge
  have h_const_j1 := h_const (j + 1) (by omega : i ≤ j + 1)
  rw [h_const_j1] at h_kcutLast_ge
  exact absurd h_kcutLast_ge (Nat.not_le_of_lt h_lt)

/-- **The σ-general rank density (M4.4c δ-phase S3, the mirror of
    `macroStateSeq_rank_density`):** for `i ≥ 1` the σ-transition component's
    rank names are dense — every `v < arity` is achieved.  The transition
    slice is a `normalize` image, so its dense ranks cover `[0, length)`
    unconditionally (normalize's tie-breaker makes duplicates distinct), and
    `macroTransition_rank_eq_r` identifies the component rank with the
    transition slice's rank. -/
lemma macroStateSeqσ_rank_density (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q) (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi : 1 ≤ i) (v : ℕ)
    (hv : v < (macroStateSeqσ nba σ ms0 w htrans i).comp.arity) :
    ∃ j : Fin (macroStateSeqσ nba σ ms0 w htrans i).comp.arity,
      ((macroStateSeqσ nba σ ms0 w htrans i).comp.rank j : ℕ) = v := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [macroStateSeqσ_succ nba σ ms0 w htrans i'] at hv ⊢
  -- the component's arity is the transition slice's length (rfl)
  have h_arity : (macroTransition nba (macroStateSeqσ nba σ ms0 w htrans i')
      (w i') σ (htrans i' (macroStateSeqσ nba σ ms0 w htrans i'))).comp.arity
      = (transSliceM nba (macroStateSeqσ nba σ ms0 w htrans i').comp
        (w i') σ (htrans i' (macroStateSeqσ nba σ ms0 w htrans i'))).length := rfl
  obtain ⟨i₀, hi₀, hrank⟩ := normalize_rank_surjective_of_eq (rfl) v
    (h_arity ▸ hv)
  refine ⟨⟨i₀, by rw [h_arity]; exact hi₀⟩, ?_⟩
  rw [macroTransition_rank_eq_r nba (macroStateSeqσ nba σ ms0 w htrans i')
    (w i') σ (htrans i' (macroStateSeqσ nba σ ms0 w htrans i'))
    (⟨i₀, by rw [h_arity]; exact hi₀⟩ :
      Fin (macroTransition nba (macroStateSeqσ nba σ ms0 w htrans i')
        (w i') σ (htrans i' (macroStateSeqσ nba σ ms0 w htrans i'))).comp.arity)]
  unfold transSliceM
  exact hrank

/-- **The σ-general quiet-values supplier (the mirror of
    `macroStateSeq_quiet_of_rank_ge`):** at time `i ≥ 1`, if a position of
    the σ-transition component carries rank `≥ k`, then every `v < k` occurs
    as a pruned rank of this step's pruned slice — the σ-side bundle's
    `hquiet`, supplied from the σ-component's own density (S3). -/
lemma macroStateSeqσ_quiet_of_rank_ge (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σ : MergeStrategy Q) (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi1 : 1 ≤ i) (k : ℕ)
    (hdom : k ≤ (prune (step nba (macroStateSeqσ nba σ ms0 w htrans i).comp
      (w i))).domRank)
    (p : Fin (macroStateSeqσ nba σ ms0 w htrans i).comp.arity)
    (hp : k ≤ ((macroStateSeqσ nba σ ms0 w htrans i).comp.rank p : ℕ)) :
    ∀ v : ℕ, v < k → v ∈ (prune (step nba
        (macroStateSeqσ nba σ ms0 w htrans i).comp (w i))).slice.map (·.r) := by
  have hpe := macroStateSeqσ_poolSize_eq_arity nba σ ms0 w htrans i hi1
  have hk_arity : k ≤ (macroStateSeqσ nba σ ms0 w htrans i).comp.arity := by
    have hlt : ((macroStateSeqσ nba σ ms0 w htrans i).comp.rank p : ℕ)
        < (macroStateSeqσ nba σ ms0 w htrans i).poolSize := by
      exact (macroStateSeqσ nba σ ms0 w htrans i).comp.rank p |>.isLt
    omega
  exact pruned_ranks_dense_of_lt_k nba (macroStateSeqσ nba σ ms0 w htrans i).comp
    (w i) k hdom hk_arity (macroStateSeqσ_rank_density nba σ ms0 w htrans i hi1)


/-- **D1σ step-part (the σ mirror of `step_profile_mono`):** the
    σ-general transition only improves the run's profile at level `k`, given
    `k ≤ domRank`.  The σ preamble supplies the merged-normalized bridges
    (`h_arityσ`/`h_c1_rank_nsσ`/`h_c1_setsσ`, definitional through
    `macroTransition`/`transSliceM`/`stepMergeSpec`), the ψσ-package (from the
    hψσ-family, with the per-position below-rank quiet derived from the
    σ-component's own rank density — every `v < c.rank j` is an old rank whose
    right child survives since `v < k ≤ domRank`), the classify, the ≥k-branch
    quiet (`macroStateSeqσ_quiet_of_rank_ge`), and the ρ-coupling (the
    survivor's pruned set rides inside its group's merged set by the union
    form); the dispatch mirrors the identity one over the four σ C-lemmas. -/
lemma step_profile_monoσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ) (hi1 : 0 < i)
    (hdom : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank)
    (p : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity)
    (hp_reduced : (acceptingRun nba w haccept) (i + 1)
        ∈ reducedSucc nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i)) :
    profileLEk k
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
      (rankProfile (macroStateSeqσ nba σs ms0 w htrans i).comp p) := by
  let ρ := acceptingRun nba w haccept
  let ms_i := macroStateSeqσ nba σs ms0 w htrans i
  let c_i := ms_i.comp
  let poolSize := ms_i.poolSize
  have hdom_i : k ≤ (prune (step nba c_i (w i))).domRank := hdom
  have hp_arity : (p : ℕ) < c_i.arity := p.isLt
  -- Pipeline setup
  let ps := step nba c_i (w i)
  let pr := prune ps
  have hne : 0 < (prune (step nba c_i (w i))).slice.length := by
    have h1 := htrans i ms_i
    rw [normalize_length] at h1
    exact h1
  have hps_nodup : (ps.map (·.r)).Nodup := step_ranks_nodup_gen nba c_i (w i)
  have hdisj_ps := step_pairwise_disjoint nba c_i (w i)
  have hpr_nodup : ((pr.slice).map (·.r)).Nodup := prune_ranks_nodup ps hps_nodup
  have h_inj := ranks_injective_of_map_nodup hpr_nodup
  have h_rc_mem : ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c_i p (w i)
  -- the σ machinery
  have h_pos : 0 < (normalize (prune (step nba ms_i.comp (w i))).slice).length :=
    htrans i ms_i
  let c_i1 := macroTransition nba ms_i (w i) σs h_pos
  have hdom_ps : k ≤ (prune ps).domRank := hdom_i
  have h_parent_stays : ∀ j : Fin c_i.arity, (c_i.rank j : ℕ) < k →
      ∀ q : Fin c_i.arity, c_i.parent j = some q → (c_i.rank q : ℕ) < k := by
    intro j hjk q hpar; have := parent_rank_lt c_i hpar; omega
  let ψ : Fin c_i.arity → Fin c_i1.comp.arity :=
    hpsiσ nba c_i (w i) σs h_pos k hdom_ps
  -- the arity bridge (rfl through macroTransition/transSliceM/stepMergeSpec)
  have h_arityσ : c_i1.comp.arity = (normalize (mergeSlice
      (prune (step nba c_i (w i))).slice
      (stepMergeSpec nba c_i (w i) σs hne))).length := by
    rfl
  -- the rank bridge
  have h_c1_rank_nsσ : ∀ (i' : Fin c_i1.comp.arity),
      (c_i1.comp.rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r := by
    intro i'
    have h_key := macroTransition_rank_eq_r nba ms_i (w i) σs h_pos i'
    try simp only [List.get_eq_getElem] at h_key
    convert h_key using 2
    rfl
  -- the sets bridge
  have h_c1_setsσ : ∀ (i' : Fin c_i1.comp.arity), c_i1.comp.sets i' =
      ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne)))[i'.val]'
          (by rw [← h_arityσ]; exact i'.isLt)).s := by
    intro i'
    have hsets : c_i1.comp.sets i' =
        ((transSliceM nba c_i (w i) σs h_pos).get i').s := rfl
    have hu_get : ((transSliceM nba c_i (w i) σs h_pos).get i').s =
        ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne)))[i'.val]'
            (by rw [← h_arityσ]; exact i'.isLt)).s := rfl
    rw [hsets, hu_get]
  -- the per-position below-rank quiet (the density route; i ≥ 1)
  have hquiet_j : ∀ (j : Fin c_i.arity), (c_i.rank j : ℕ) < k →
      ∀ (v : ℕ), v < (c_i.rank j : ℕ) →
      v ∈ (prune (step nba c_i (w i))).slice.map (·.r) := by
    intro j hjk v hv
    have hv_arity : v < c_i.arity := by
      have h1 : (c_i.rank j : ℕ) < ms_i.poolSize := (c_i.rank j).isLt
      have h2 : c_i.arity = ms_i.poolSize :=
        macroStateSeqσ_poolSize_eq_arity nba σs ms0 w htrans i (by omega)
      omega
    obtain ⟨j', hj'⟩ := macroStateSeqσ_rank_density nba σs ms0 w htrans i
      (by omega) v hv_arity
    have hjk' : (c_i.rank j' : ℕ) < k := by rw [hj']; omega
    obtain ⟨idx, hidx, _, hidx_r⟩ := rc_survives_position_exact nba c_i (w i) k j'
      hdom_ps hjk'
    exact List.mem_map.mpr ⟨(prune (step nba c_i (w i))).slice.get ⟨idx, hidx⟩,
      List.get_mem _ ⟨idx, hidx⟩, hidx_r.trans hj'⟩
  -- the ψσ-package
  have h_ψ_rank : ∀ j : Fin c_i.arity, (c_i.rank j : ℕ) < k →
      (c_i1.comp.rank (ψ j) : ℕ) ≤ (c_i.rank j : ℕ) :=
    fun j hjk => hpsiσ_rank nba c_i (w i) σs h_pos k hdom_ps hjk (hquiet_j j hjk)
  have h_ψ_parent : ∀ j : Fin c_i.arity, (c_i.rank j : ℕ) < k →
      c_i1.comp.parent (ψ j) = Option.map ψ (c_i.parent j) :=
    fun j hjk => hpsiσ_parent nba c_i (w i) σs h_pos k hdom_ps hjk
      (hquiet_j j hjk) h_inj
  have h_ψ_valσ : ∀ j' (hjk' : (c_i.rank j' : ℕ) < k),
      (ψ j').val = (stepMergeSpec nba c_i (w i) σs hne).grp
        ⟨(rc_survives_position nba c_i (w i) k j' hdom_ps hjk').choose,
         (rc_survives_position nba c_i (w i) k j' hdom_ps hjk').choose_spec.choose⟩ :=
    fun j' hjk' => hpsiσ_val nba c_i (w i) σs h_pos k hdom_ps hjk'
  have h_ψ_img : ∀ j' : Fin c_i.arity, (c_i.rank j' : ℕ) < k →
      (ψ j').val = mergeSlotMapω (stepMergeSpec nba c_i (w i) σs hne)
        (((step nba c_i (w i)).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length := by
    intro j' hjk'
    have h2j1 : 2 * (j':ℕ)+1 < ps.length := by rw [step_length nba c_i (w i)]; omega
    have hstep_rc : (ps[2 * (j':ℕ)+1]'h2j1).s = rightChild nba c_i j' (w i) :=
      congrArg PreEntry.s (step_entry_rightChild nba c_i (w i) j' h2j1)
    have hne_rc' : (rightChild nba c_i j' (w i)).Nonempty :=
      nonempty_of_rank_lt_domRank ps ⟨rightChild nba c_i j' (w i), (c_i.rank j' : ℕ)⟩
        (rightChild_rank_is_original nba c_i j' (w i))
        (hjk'.trans_le hdom_ps)
    have hne' : (ps[2 * (j':ℕ)+1]'h2j1).s.Nonempty := by rw [hstep_rc]; exact hne_rc'
    obtain ⟨aR', haR', _, haR_cnt'⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (j':ℕ)+1) h2j1 hne'
    unfold mergeSlotMapω
    rw [dite_eq_left (haR_cnt' ▸ haR')]
    exact hpsiσ_val_count nba c_i (w i) σs h_pos k hdom_ps hjk' (haR_cnt' ▸ haR')
  -- the classify
  have h_classify : ∀ (z : ℕ) (hz : z < (prune ps).slice.length),
      (pr.slice[z]'hz).r < k →
      (∃ m : Fin c_i.arity, (pr.slice[z]'hz).r = (c_i.rank m : ℕ))
        ∨ poolSize ≤ (pr.slice[z]'hz).r := by
    intro z hz hr_z
    exact pruned_lt_domRank_origin nba c_i (w i) k hdom_ps _
      (List.mem_map.mpr ⟨pr.slice[z]'hz, List.getElem_mem hz, rfl⟩) hr_z
  -- the merged-set membership transport: a survivor's pruned set rides inside
  -- its group's merged set (the union form), through normalize
  have hset_transport : ∀ (u_raw : ℕ) (hu_mem : u_raw < pr.slice.length)
      (hq : Q) (hq_raw : hq ∈ (pr.slice[u_raw]'hu_mem).s) (g : Fin c_i1.comp.arity)
      (hg : (g : ℕ) = (stepMergeSpec nba c_i (w i) σs hne).grp ⟨u_raw, hu_mem⟩),
      hq ∈ c_i1.comp.sets g := by
    intro u_raw hu_mem hq hq_raw g hg
    have hGFin : g.val < (stepMergeSpec nba c_i (w i) σs hne).grpMax + 1 := by
      have h1 : g.val < c_i1.comp.arity := g.isLt
      have h2 : c_i1.comp.arity = (normalize (mergeSlice
        (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))).length := h_arityσ
      have h3 := normalize_length (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))
      have h4 := mergeSlice_length (stepMergeSpec nba c_i (w i) σs hne)
      omega
    have hmg_len : g.val < (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne)).length := by
      have h1 := hGFin
      have h2 := mergeSlice_length (stepMergeSpec nba c_i (w i) σs hne)
      omega
    have hmgn_len : g.val < (normalize (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))).length := by
      have h1 := hmg_len
      have h2 := normalize_length (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))
      omega
    have hq_mg : hq ∈ (mergedEntry (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne) ⟨g.val, hGFin⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨u_raw, hu_mem⟩, hg.symm, hq_raw⟩
    have hmgE : ((mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))[g.val]'hmg_len).s
        = (mergedEntry (prune (step nba c_i (w i))).slice
            (stepMergeSpec nba c_i (w i) σs hne) ⟨g.val, hGFin⟩).s :=
      congrArg (fun e => (e : PreEntry Q).s)
        (mergeSlice_getElem (stepMergeSpec nba c_i (w i) σs hne) ⟨g.val, hGFin⟩
          hmg_len)
    have hnsE : ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne)))[g.val]'hmgn_len).s
        = ((mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne))[g.val]'hmg_len).s :=
      normalize_get_s (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne)) g.val hmg_len
    rw [h_c1_setsσ g]
    change hq ∈ ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
      (stepMergeSpec nba c_i (w i) σs hne)))[g.val]'hmgn_len).s
    rw [hnsE, hmgE]
    exact hq_mg
  rw [reducedSucc_eq_leftChild_union_rightChild] at hp_reduced
  rw [Set.mem_union] at hp_reduced
  rcases hp_reduced with h_left | h_right
  · -- Left-child case
    have h_lc_mem : ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ ∈ ps :=
      leftChild_rank_is_fresh nba c_i p (w i)
    have h_lc_nonempty : (leftChild nba c_i p (w i)).Nonempty := ⟨ρ (i+1), h_left⟩
    obtain ⟨u_lc_raw, hu_lc_mem, hu_lc_s, hu_lc_r⟩ :=
      pruned_survivor_of_nonempty ps
        ⟨leftChild nba c_i p (w i), poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
    have hp2 : 2 * (p:ℕ) < ps.length := by rw [step_length nba c_i (w i)]; omega
    have hlc_s : (ps[2 * (p:ℕ)]'hp2).s = leftChild nba c_i p (w i) :=
      congrArg PreEntry.s (step_entry_leftChild nba c_i (w i) p hp2)
    have h_lc_ps_nonempty : (ps[2 * (p:ℕ)]'hp2).s.Nonempty := by
      rw [hlc_s]; exact h_lc_nonempty
    obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (p:ℕ)) hp2 h_lc_ps_nonempty
    have hset_L : ((prune ps).slice[aL]'haL).s = leftChild nba c_i p (w i) :=
      haL_s.trans hlc_s
    have haL_eq : aL = u_lc_raw := prune_slice_set_injective ps hdisj_ps aL u_lc_raw
      haL hu_lc_mem (hset_L.trans hu_lc_s.symm)
    have hcntL : ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
        < pr.slice.length := haL_cnt ▸ haL
    have huJ : mergeSlotMapω (stepMergeSpec nba c_i (w i) σs hne)
        ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
        = (stepMergeSpec nba c_i (w i) σs hne).grp ⟨aL, haL⟩ :=
      (dite_eq_left hcntL).trans (congrArg
        (stepMergeSpec nba c_i (w i) σs hne).grp (Fin.ext haL_cnt.symm))
    have hgrp_eqL : (stepMergeSpec nba c_i (w i) σs hne).grp ⟨u_lc_raw, hu_lc_mem⟩
        = (stepMergeSpec nba c_i (w i) σs hne).grp ⟨aL, haL⟩ :=
      congrArg (stepMergeSpec nba c_i (w i) σs hne).grp (Fin.ext haL_eq.symm)
    have hu_lc_bnd : (stepMergeSpec nba c_i (w i) σs hne).grp
        ⟨u_lc_raw, hu_lc_mem⟩ < c_i1.comp.arity := by
      have h1 := (stepMergeSpec nba c_i (w i) σs hne).grp_le_grpMax
        ⟨u_lc_raw, hu_lc_mem⟩
      have h2 := mergeSlice_length (stepMergeSpec nba c_i (w i) σs hne)
      have h3 := h_arityσ
      have h4 := normalize_length (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))
      omega
    let u_lc : Fin c_i1.comp.arity := ⟨(stepMergeSpec nba c_i (w i) σs hne).grp
      ⟨u_lc_raw, hu_lc_mem⟩, hu_lc_bnd⟩
    have hslot_lc : u_lc.val = mergeSlotMapω (stepMergeSpec nba c_i (w i) σs hne)
        ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length :=
      hgrp_eqL.trans huJ.symm
    have h_rho_lc : ρ (i+1) ∈ c_i1.comp.sets u_lc :=
      hset_transport u_lc_raw hu_lc_mem (ρ (i+1)) (by rw [hu_lc_s]; exact h_left)
        u_lc rfl
    have h_at_i1_lc : profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)
        = rankProfile c_i1.comp u_lc := by
      have h_qt : ρ (i+1) ∈ c_i1.comp.Qt := by
        rw [RankTuple.Qt, Set.mem_iUnion]; exact ⟨u_lc, h_rho_lc⟩
      unfold profileAtσ
      exact rankProfileOf_eq_of_mem c_i1.comp (ρ (i+1)) h_qt u_lc h_rho_lc
    rw [h_at_i1_lc]
    by_cases hp_rank : (c_i.rank p : ℕ) < k
    · exact left_child_lt_k_step nba c_i c_i1.comp (w i) k hdom_ps h_inj
        (stepMergeSpec nba c_i (w i) σs hne) hdom_ps
        h_arityσ h_c1_rank_nsσ ψ (fun j => h_ψ_rank j) (fun j => h_ψ_parent j)
        h_parent_stays (fun j' hjk' => h_ψ_img j' hjk') p hp_rank u_lc
        h_lc_nonempty hslot_lc
    · have h_ge : k ≤ (c_i.rank p : ℕ) := Nat.not_lt.mp hp_rank
      have hquietσ := macroStateSeqσ_quiet_of_rank_ge nba σs ms0 w htrans i
        (by omega) k hdom_ps p h_ge
      exact left_child_ge_k_step nba c_i c_i1.comp (w i) k hdom_ps h_inj
        (stepMergeSpec nba c_i (w i) σs hne) hdom_ps
        h_arityσ h_c1_rank_nsσ h_c1_setsσ ψ (fun j' hjk' => h_ψ_valσ j' hjk')
        (fun j => h_ψ_rank j) (fun j => h_ψ_parent j) h_parent_stays h_classify
        hquietσ p u_lc (ρ (i+1)) h_rho_lc h_lc_nonempty hslot_lc h_ge
  · -- Right-child case
    have h_rc_nonempty : (rightChild nba c_i p (w i)).Nonempty := ⟨ρ (i+1), h_right⟩
    obtain ⟨u_raw, hu_raw_mem, hu_raw_s, hu_raw_r⟩ :=
      pruned_survivor_of_nonempty ps
        ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ h_rc_mem h_rc_nonempty
    have hp21 : 2 * (p:ℕ)+1 < ps.length := by rw [step_length nba c_i (w i)]; omega
    have hrc_s : (ps[2 * (p:ℕ)+1]'hp21).s = rightChild nba c_i p (w i) :=
      congrArg PreEntry.s (step_entry_rightChild nba c_i (w i) p hp21)
    have h_rc_ps_nonempty : (ps[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
      rw [hrc_s]; exact h_rc_nonempty
    obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (p:ℕ)+1) hp21 h_rc_ps_nonempty
    have hset_R : ((prune ps).slice[aR]'haR).s = rightChild nba c_i p (w i) :=
      haR_s.trans hrc_s
    have haR_eq : aR = u_raw := prune_slice_set_injective ps hdisj_ps aR u_raw
      haR hu_raw_mem (hset_R.trans hu_raw_s.symm)
    have hcntR : ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        < pr.slice.length := haR_cnt ▸ haR
    have huRω : mergeSlotMapω (stepMergeSpec nba c_i (w i) σs hne)
        ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        = (stepMergeSpec nba c_i (w i) σs hne).grp ⟨aR, haR⟩ :=
      (dite_eq_left hcntR).trans (congrArg
        (stepMergeSpec nba c_i (w i) σs hne).grp (Fin.ext haR_cnt.symm))
    have hgrp_eqR : (stepMergeSpec nba c_i (w i) σs hne).grp ⟨u_raw, hu_raw_mem⟩
        = (stepMergeSpec nba c_i (w i) σs hne).grp ⟨aR, haR⟩ :=
      congrArg (stepMergeSpec nba c_i (w i) σs hne).grp (Fin.ext haR_eq.symm)
    have hu_bnd : (stepMergeSpec nba c_i (w i) σs hne).grp ⟨u_raw, hu_raw_mem⟩
        < c_i1.comp.arity := by
      have h1 := (stepMergeSpec nba c_i (w i) σs hne).grp_le_grpMax
        ⟨u_raw, hu_raw_mem⟩
      have h2 := mergeSlice_length (stepMergeSpec nba c_i (w i) σs hne)
      have h3 := h_arityσ
      have h4 := normalize_length (mergeSlice (prune (step nba c_i (w i))).slice
        (stepMergeSpec nba c_i (w i) σs hne))
      omega
    let u : Fin c_i1.comp.arity := ⟨(stepMergeSpec nba c_i (w i) σs hne).grp
      ⟨u_raw, hu_raw_mem⟩, hu_bnd⟩
    have hslot_u : u.val = mergeSlotMapω (stepMergeSpec nba c_i (w i) σs hne)
        ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length :=
      hgrp_eqR.trans huRω.symm
    have h_rho_u : ρ (i+1) ∈ c_i1.comp.sets u :=
      hset_transport u_raw hu_raw_mem (ρ (i+1)) (by rw [hu_raw_s]; exact h_right)
        u rfl
    have h_at_i1 : profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)
        = rankProfile c_i1.comp u := by
      have h_qt : ρ (i+1) ∈ c_i1.comp.Qt := by
        rw [RankTuple.Qt, Set.mem_iUnion]; exact ⟨u, h_rho_u⟩
      unfold profileAtσ
      exact rankProfileOf_eq_of_mem c_i1.comp (ρ (i+1)) h_qt u h_rho_u
    rw [h_at_i1]
    by_cases hp_rank : (c_i.rank p : ℕ) < k
    · -- the RC <k case: the <k survivor's group is a C1 singleton, so the
      -- merged set at its slot is exactly the rightChild set
      have hr_lt : ((prune ps).slice[u_raw]'hu_raw_mem).r < k := by
        have h1 : ((prune ps).slice[u_raw]'hu_raw_mem).r ≤ (c_i.rank p : ℕ) :=
          hu_raw_r
        omega
      have hGFin : (stepMergeSpec nba c_i (w i) σs hne).grp ⟨u_raw, hu_raw_mem⟩
          < (stepMergeSpec nba c_i (w i) σs hne).grpMax + 1 := by
        have h1 := (stepMergeSpec nba c_i (w i) σs hne).grp_le_grpMax
          ⟨u_raw, hu_raw_mem⟩
        omega
      have hme' : mergedEntry (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne) ⟨u.val, hGFin⟩
          = ((prune ps).slice[u_raw]'hu_raw_mem) :=
        mergedEntry_of_lt_k (stepMergeSpec nba c_i (w i) σs hne) hdom_ps
          ⟨u_raw, hu_raw_mem⟩ hr_lt
      have hmg_len : u.val < (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne)).length := by
        have h1 : u.val < c_i1.comp.arity := u.isLt
        have h2 : c_i1.comp.arity = (normalize (mergeSlice
          (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne))).length := h_arityσ
        have h3 := normalize_length (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne))
        omega
      have hmgn_len : u.val < (normalize (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne))).length := by
        have h1 := hmg_len
        have h2 := normalize_length (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne))
        omega
      have hmgE : ((mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne))[u.val]'hmg_len).s
          = (mergedEntry (prune (step nba c_i (w i))).slice
              (stepMergeSpec nba c_i (w i) σs hne) ⟨u.val, hGFin⟩).s :=
        congrArg (fun e => (e : PreEntry Q).s)
          (mergeSlice_getElem (stepMergeSpec nba c_i (w i) σs hne) ⟨u.val, hGFin⟩
            hmg_len)
      have hnsE : ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne)))[u.val]'hmgn_len).s
          = ((mergeSlice (prune (step nba c_i (w i))).slice
            (stepMergeSpec nba c_i (w i) σs hne))[u.val]'hmg_len).s :=
        normalize_get_s (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne)) u.val hmg_len
      have hu_s : ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne)))[u.val]'
          (by rw [← h_arityσ]; exact u.isLt)).s = rightChild nba c_i p (w i) := by
        change ((normalize (mergeSlice (prune (step nba c_i (w i))).slice
          (stepMergeSpec nba c_i (w i) σs hne)))[u.val]'hmgn_len).s
          = rightChild nba c_i p (w i)
        rw [hnsE, hmgE, hme']
        exact hu_raw_s
      exact right_child_lt_k_step nba c_i c_i1.comp (w i) k hdom_ps
        (stepMergeSpec nba c_i (w i) σs hne) hdom_ps
        h_arityσ ψ (fun j => h_ψ_rank j) (fun j => h_ψ_parent j) h_parent_stays
        (fun j' hjk' => h_ψ_img j' hjk') p hp_rank u hu_s
    · -- the RC ≥k case: the survivor floor + the seam master at J = 2p+1
      have h_ge : k ≤ (c_i.rank p : ℕ) := Nat.not_lt.mp hp_rank
      have hquietσ := macroStateSeqσ_quiet_of_rank_ge nba σs ms0 w htrans i
        (by omega) k hdom_ps p h_ge
      have h_inj_rc : ∀ e' ∈ ps, e'.s = rightChild nba c_i p (w i) →
          e'.r = (c_i.rank p : ℕ) := by
        intro e' he' hs'
        have h : ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ = e' :=
          pairwise_set_entry_eq ps hdisj_ps
            ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩ e'
            (rightChild_rank_is_original nba c_i p (w i)) he' h_rc_nonempty hs'.symm
        exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
      have hpr_ge_k : k ≤ ((prune ps).slice[u_raw]'hu_raw_mem).r := by
        by_cases hcons : ((prune ps).slice[u_raw]'hu_raw_mem).r = (c_i.rank p : ℕ)
        · have h := h_ge
          omega
        · have hdomc : pr.domRank ≤ ((prune ps).slice[u_raw]'hu_raw_mem).r :=
            consolidated_green_floor ps ⟨rightChild nba c_i p (w i), (c_i.rank p : ℕ)⟩
              h_rc_mem h_rc_nonempty h_inj_rc
              ((prune ps).slice[u_raw]'hu_raw_mem) (List.getElem_mem hu_raw_mem)
              hu_raw_s hcons
          have hdom_pr : k ≤ pr.domRank := hdom
          omega
      have hGFinR : (stepMergeSpec nba c_i (w i) σs hne).grp ⟨u_raw, hu_raw_mem⟩
          < (stepMergeSpec nba c_i (w i) σs hne).grpMax + 1 := by
        have h1 := (stepMergeSpec nba c_i (w i) σs hne).grp_le_grpMax
          ⟨u_raw, hu_raw_mem⟩
        omega
      have hge₁ : k ≤ (c_i1.comp.rank u : ℕ) := by
        have hrank := merged_normalize_rank_ge_k_of_group_ge
          (stepMergeSpec nba c_i (w i) σs hne) hdom_ps hquietσ u_raw hu_raw_mem
          hpr_ge_k hGFinR
        have h1 := h_c1_rank_nsσ u
        rw [h1]
        exact hrank
      have hw_raw_r : ∀ (hcnt : (((step nba c_i (w i)).take (2 * (p:ℕ)+1)).filter
          (·.s.Nonempty)).length < (prune (step nba c_i (w i))).slice.length),
          ((prune (step nba c_i (w i))).slice.get
            ⟨(((step nba c_i (w i)).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
              hcnt⟩).r ≤ (c_i.rank p : ℕ) := by
        intro hcnt
        have hFe : (⟨(((step nba c_i (w i)).take (2 * (p:ℕ)+1)).filter
            (·.s.Nonempty)).length, hcnt⟩ :
            Fin (prune (step nba c_i (w i))).slice.length) = ⟨aR, haR⟩ :=
          Fin.ext haR_cnt.symm
        have hget : ((prune (step nba c_i (w i))).slice.get
            ⟨(((step nba c_i (w i)).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
              hcnt⟩ : PreEntry Q).r = ((prune ps).slice[aR]'haR).r := by
          rw [congrArg (prune (step nba c_i (w i))).slice.get hFe,
            List.get_eq_getElem]
        rw [hget]
        have hFe2 : (⟨aR, haR⟩ : Fin ((prune ps).slice.length))
            = ⟨u_raw, hu_raw_mem⟩ := Fin.ext haR_eq
        have hget2 : ((prune ps).slice[aR]'haR).r
            = ((prune ps).slice[u_raw]'hu_raw_mem).r := by
          have hFe2 : (⟨aR, haR⟩ : Fin ((prune ps).slice.length))
              = ⟨u_raw, hu_raw_mem⟩ := Fin.ext haR_eq
          calc ((prune ps).slice[aR]'haR).r
              = ((prune ps).slice.get ⟨aR, haR⟩ : PreEntry Q).r := rfl
            _ = ((prune ps).slice.get ⟨u_raw, hu_raw_mem⟩ : PreEntry Q).r :=
                  congrArg (fun i : Fin ((prune ps).slice.length) =>
                    ((prune ps).slice.get i : PreEntry Q).r) hFe2
            _ = ((prune ps).slice[u_raw]'hu_raw_mem).r := rfl
        rw [hget2]
        exact hu_raw_r
      exact right_child_ge_k_step nba c_i c_i1.comp (w i) k hdom_ps h_inj
        (stepMergeSpec nba c_i (w i) σs hne) hdom_ps
        h_arityσ h_c1_rank_nsσ ψ (fun j' hjk' => h_ψ_valσ j' hjk')
        (fun j => h_ψ_rank j) (fun j => h_ψ_parent j) h_parent_stays h_classify
        hquietσ p u h_ge hge₁ hp21 h_rc_ps_nonempty hw_raw_r hslot_u

/-- **Generic step profile monotonicity (M5 Layer 3):** the `MergeSpec`-generic
    form of `step_profile_monoσ` — for an arbitrary component `c`, letter `x`,
    merge spec `σ`, threshold `k ≤ domRank`, and next state `q` in `p`'s reduced
    successor, the merged component's profile at `q` is `≤_k` the profile at
    `p`.  `hquiet`/`hdensity`/`hne` are the base-sequence facts that the
    identity pipeline discharges from `macroStateSeqσ`; the modular terminal
    regime supplies them from the settled-tuple bridges. -/
lemma step_profile_mono_spec {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    {t : ℕ} (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (hkt : k ≤ t)
    (p : Fin c.arity)
    (q : Q) (hmem : q ∈ reducedSucc nba c p x)
    (hq_qt : q ∈ (hcomp nba c x σ).Qt)
    (hquiet : ∀ v : ℕ, v < k → v ∈ (prune (step nba c x)).slice.map (·.r))
    (hdensity : ∀ (j : Fin c.arity), (c.rank j : ℕ) < k →
      ∀ v : ℕ, v < (c.rank j : ℕ) → v ∈ (prune (step nba c x)).slice.map (·.r))
    (_hne : 0 < (prune (step nba c x)).slice.length) :
    profileLEk k (rankProfileOf (hcomp nba c x σ) q hq_qt) (rankProfile c p) := by
  have hdom_i : k ≤ (prune (step nba c x)).domRank := hdom
  have hp_arity : (p : ℕ) < c.arity := p.isLt
  -- Pipeline setup
  let ps := step nba c x
  let pr := prune ps
  have hps_nodup : (ps.map (·.r)).Nodup := step_ranks_nodup_gen nba c x
  have hdisj_ps := step_pairwise_disjoint nba c x
  have hpr_nodup : ((pr.slice).map (·.r)).Nodup := prune_ranks_nodup ps hps_nodup
  have h_inj := ranks_injective_of_map_nodup hpr_nodup
  have h_rc_mem : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c p x
  -- the σ machinery
  have hdom_ps : k ≤ (prune ps).domRank := hdom_i
  have h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k := by
    intro j hjk q hpar; have := parent_rank_lt c hpar; omega
  let ψ : Fin c.arity → Fin (hcomp nba c x σ).arity :=
    hpsi nba c x σ k hdom_ps
  -- the arity bridge
  have h_arityσ : (hcomp nba c x σ).arity = (normalize (mergeSlice
      (prune (step nba c x)).slice σ)).length :=
    hcomp_arity_eq nba c x σ
  -- the rank bridge
  have h_c1_rank_nsσ : ∀ (i' : Fin (hcomp nba c x σ).arity),
      ((hcomp nba c x σ).rank i' : ℕ) =
      ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get
        ⟨i'.val, (by rw [← h_arityσ]; exact i'.isLt)⟩).r := by
    intro i'
    have h_key := hcomp_rank_eq_r nba c x σ i'
    try simp only [List.get_eq_getElem] at h_key
    convert h_key using 2
    rfl
  -- the sets bridge
  have h_c1_setsσ : ∀ (i' : Fin (hcomp nba c x σ).arity), (hcomp nba c x σ).sets i' =
      ((normalize (mergeSlice (prune (step nba c x)).slice σ))[i'.val]'
        (by rw [← h_arityσ]; exact i'.isLt)).s := by
    intro i'
    rfl
  -- the per-position below-rank quiet (the density hypothesis)
  have hquiet_j : ∀ (j : Fin c.arity), (c.rank j : ℕ) < k →
      ∀ (v : ℕ), v < (c.rank j : ℕ) →
      v ∈ (prune (step nba c x)).slice.map (·.r) := hdensity
  -- the ψ-package
  have h_ψ_rank : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ((hcomp nba c x σ).rank (ψ j) : ℕ) ≤ (c.rank j : ℕ) :=
    fun j hjk => hpsi_rank nba c x σ k hdom_ps hkt hjk (hquiet_j j hjk)
  have h_ψ_parent : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      (hcomp nba c x σ).parent (ψ j) = Option.map ψ (c.parent j) :=
    fun j hjk => hpsi_parent nba c x σ k hdom_ps hkt hjk (hquiet_j j hjk) h_inj
  have h_ψ_valσ : ∀ j' (hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (σ).grp
        ⟨(rc_survives_position nba c x k j' hdom_ps hjk').choose,
         (rc_survives_position nba c x k j' hdom_ps hjk').choose_spec.choose⟩ :=
    fun j' hjk' => hpsi_val nba c x σ k hdom_ps hjk'
  have h_ψ_img : ∀ j' : Fin c.arity, (c.rank j' : ℕ) < k →
      (ψ j').val = mergeSlotMapω (σ)
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length := by
    intro j' hjk'
    have h2j1 : 2 * (j':ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
    have hstep_rc : (ps[2 * (j':ℕ)+1]'h2j1).s = rightChild nba c j' x :=
      congrArg PreEntry.s (step_entry_rightChild nba c x j' h2j1)
    have hne_rc' : (rightChild nba c j' x).Nonempty :=
      nonempty_of_rank_lt_domRank ps ⟨rightChild nba c j' x, (c.rank j' : ℕ)⟩
        (rightChild_rank_is_original nba c j' x)
        (hjk'.trans_le hdom_ps)
    have hne' : (ps[2 * (j':ℕ)+1]'h2j1).s.Nonempty := by rw [hstep_rc]; exact hne_rc'
    obtain ⟨aR', haR', _, haR_cnt'⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (j':ℕ)+1) h2j1 hne'
    unfold mergeSlotMapω
    rw [dite_eq_left (haR_cnt' ▸ haR')]
    exact hpsi_val_count nba c x σ k hdom_ps hjk' (haR_cnt' ▸ haR')
  -- the classify
  have h_classify : ∀ (z : ℕ) (hz : z < (prune ps).slice.length),
      (pr.slice[z]'hz).r < k →
      (∃ m : Fin c.arity, (pr.slice[z]'hz).r = (c.rank m : ℕ))
        ∨ poolSize ≤ (pr.slice[z]'hz).r := by
    intro z hz hr_z
    exact pruned_lt_domRank_origin nba c x k hdom_ps _
      (List.mem_map.mpr ⟨pr.slice[z]'hz, List.getElem_mem hz, rfl⟩) hr_z
  -- the merged-set membership transport: a survivor's pruned set rides inside
  -- its group's merged set (the union form), through normalize
  have hset_transport : ∀ (u_raw : ℕ) (hu_mem : u_raw < pr.slice.length)
      (s : Q) (hs_raw : s ∈ (pr.slice[u_raw]'hu_mem).s)
      (g : Fin (hcomp nba c x σ).arity)
      (hg : (g : ℕ) = (σ).grp ⟨u_raw, hu_mem⟩),
      s ∈ (hcomp nba c x σ).sets g := by
    intro u_raw hu_mem s hs_raw g hg
    have hGFin : g.val < (σ).grpMax + 1 := by
      have h1 : g.val < (hcomp nba c x σ).arity := g.isLt
      have h2 : (hcomp nba c x σ).arity = (normalize (mergeSlice
        (prune (step nba c x)).slice σ)).length := h_arityσ
      have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      have h4 := mergeSlice_length σ
      omega
    have hmg_len : g.val < (mergeSlice (prune (step nba c x)).slice σ).length := by
      have h1 := hGFin
      have h2 := mergeSlice_length σ
      omega
    have hmgn_len : g.val < (normalize (mergeSlice (prune (step nba c x)).slice
        σ)).length := by
      have h1 := hmg_len
      have h2 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      omega
    have hs_mg : s ∈ (mergedEntry (prune (step nba c x)).slice
        σ ⟨g.val, hGFin⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨u_raw, hu_mem⟩, hg.symm, hs_raw⟩
    have hmgE : ((mergeSlice (prune (step nba c x)).slice σ)[g.val]'hmg_len).s
        = (mergedEntry (prune (step nba c x)).slice σ ⟨g.val, hGFin⟩).s :=
      congrArg (fun e => (e : PreEntry Q).s)
        (mergeSlice_getElem σ ⟨g.val, hGFin⟩ hmg_len)
    have hnsE : ((normalize (mergeSlice (prune (step nba c x)).slice
        σ))[g.val]'hmgn_len).s
        = ((mergeSlice (prune (step nba c x)).slice σ)[g.val]'hmg_len).s :=
      normalize_get_s (mergeSlice (prune (step nba c x)).slice σ) g.val hmg_len
    rw [h_c1_setsσ g]
    change s ∈ ((normalize (mergeSlice (prune (step nba c x)).slice
      σ))[g.val]'hmgn_len).s
    rw [hnsE, hmgE]
    exact hs_mg
  rw [reducedSucc_eq_leftChild_union_rightChild] at hmem
  rw [Set.mem_union] at hmem
  rcases hmem with h_left | h_right
  · -- Left-child case
    have h_lc_mem : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ ∈ ps :=
      leftChild_rank_is_fresh nba c p x
    have h_lc_nonempty : (leftChild nba c p x).Nonempty := ⟨q, h_left⟩
    obtain ⟨u_lc_raw, hu_lc_mem, hu_lc_s, hu_lc_r⟩ :=
      pruned_survivor_of_nonempty ps
        ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ h_lc_mem h_lc_nonempty
    have hp2 : 2 * (p:ℕ) < ps.length := by rw [step_length nba c x]; omega
    have hlc_s : (ps[2 * (p:ℕ)]'hp2).s = leftChild nba c p x :=
      congrArg PreEntry.s (step_entry_leftChild nba c x p hp2)
    have h_lc_ps_nonempty : (ps[2 * (p:ℕ)]'hp2).s.Nonempty := by
      rw [hlc_s]; exact h_lc_nonempty
    obtain ⟨aL, haL, haL_s, haL_cnt⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (p:ℕ)) hp2 h_lc_ps_nonempty
    have hset_L : ((prune ps).slice[aL]'haL).s = leftChild nba c p x :=
      haL_s.trans hlc_s
    have haL_eq : aL = u_lc_raw := prune_slice_set_injective ps hdisj_ps aL u_lc_raw
      haL hu_lc_mem (hset_L.trans hu_lc_s.symm)
    have hcntL : ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
        < pr.slice.length := haL_cnt ▸ haL
    have huJ : mergeSlotMapω (σ)
        ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length
        = (σ).grp ⟨aL, haL⟩ :=
      (dite_eq_left hcntL).trans (congrArg (σ).grp (Fin.ext haL_cnt.symm))
    have hgrp_eqL : (σ).grp ⟨u_lc_raw, hu_lc_mem⟩ = (σ).grp ⟨aL, haL⟩ :=
      congrArg (σ).grp (Fin.ext haL_eq.symm)
    have hu_lc_bnd : (σ).grp ⟨u_lc_raw, hu_lc_mem⟩ < (hcomp nba c x σ).arity := by
      have h1 := (σ).grp_le_grpMax ⟨u_lc_raw, hu_lc_mem⟩
      have h2 := mergeSlice_length σ
      have h3 := h_arityσ
      have h4 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      omega
    let u_lc : Fin (hcomp nba c x σ).arity := ⟨(σ).grp ⟨u_lc_raw, hu_lc_mem⟩,
      hu_lc_bnd⟩
    have hslot_lc : u_lc.val = mergeSlotMapω (σ)
        ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length :=
      hgrp_eqL.trans huJ.symm
    have h_rho_lc : q ∈ (hcomp nba c x σ).sets u_lc :=
      hset_transport u_lc_raw hu_lc_mem q (by rw [hu_lc_s]; exact h_left) u_lc rfl
    have h_at_i1_lc : rankProfileOf (hcomp nba c x σ) q hq_qt
        = rankProfile (hcomp nba c x σ) u_lc :=
      rankProfileOf_eq_of_mem (hcomp nba c x σ) q hq_qt u_lc h_rho_lc
    rw [h_at_i1_lc]
    by_cases hp_rank : (c.rank p : ℕ) < k
    · exact left_child_lt_k_step nba c (hcomp nba c x σ) x k hdom_ps h_inj σ hkt
        h_arityσ h_c1_rank_nsσ ψ (fun j => h_ψ_rank j) (fun j => h_ψ_parent j)
        h_parent_stays (fun j' hjk' => h_ψ_img j' hjk') p hp_rank u_lc
        h_lc_nonempty hslot_lc
    · have h_ge : k ≤ (c.rank p : ℕ) := Nat.not_lt.mp hp_rank
      exact left_child_ge_k_step nba c (hcomp nba c x σ) x k hdom_ps h_inj σ hkt
        h_arityσ h_c1_rank_nsσ h_c1_setsσ ψ (fun j' hjk' => h_ψ_valσ j' hjk')
        (fun j => h_ψ_rank j) (fun j => h_ψ_parent j) h_parent_stays h_classify
        hquiet p u_lc q h_rho_lc h_lc_nonempty hslot_lc h_ge
  · -- Right-child case
    have h_rc_nonempty : (rightChild nba c p x).Nonempty := ⟨q, h_right⟩
    obtain ⟨u_raw, hu_raw_mem, hu_raw_s, hu_raw_r⟩ :=
      pruned_survivor_of_nonempty ps
        ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ h_rc_mem h_rc_nonempty
    have hp21 : 2 * (p:ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
    have hrc_s : (ps[2 * (p:ℕ)+1]'hp21).s = rightChild nba c p x :=
      congrArg PreEntry.s (step_entry_rightChild nba c x p hp21)
    have h_rc_ps_nonempty : (ps[2 * (p:ℕ)+1]'hp21).s.Nonempty := by
      rw [hrc_s]; exact h_rc_nonempty
    obtain ⟨aR, haR, haR_s, haR_cnt⟩ := prune_slice_getElem_of_nonempty ps
      (2 * (p:ℕ)+1) hp21 h_rc_ps_nonempty
    have hset_R : ((prune ps).slice[aR]'haR).s = rightChild nba c p x :=
      haR_s.trans hrc_s
    have haR_eq : aR = u_raw := prune_slice_set_injective ps hdisj_ps aR u_raw
      haR hu_raw_mem (hset_R.trans hu_raw_s.symm)
    have hcntR : ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        < pr.slice.length := haR_cnt ▸ haR
    have huRω : mergeSlotMapω (σ)
        ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length
        = (σ).grp ⟨aR, haR⟩ :=
      (dite_eq_left hcntR).trans (congrArg (σ).grp (Fin.ext haR_cnt.symm))
    have hgrp_eqR : (σ).grp ⟨u_raw, hu_raw_mem⟩ = (σ).grp ⟨aR, haR⟩ :=
      congrArg (σ).grp (Fin.ext haR_eq.symm)
    have hu_bnd : (σ).grp ⟨u_raw, hu_raw_mem⟩ < (hcomp nba c x σ).arity := by
      have h1 := (σ).grp_le_grpMax ⟨u_raw, hu_raw_mem⟩
      have h2 := mergeSlice_length σ
      have h3 := h_arityσ
      have h4 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      omega
    let u : Fin (hcomp nba c x σ).arity := ⟨(σ).grp ⟨u_raw, hu_raw_mem⟩, hu_bnd⟩
    have hslot_u : u.val = mergeSlotMapω (σ)
        ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length :=
      hgrp_eqR.trans huRω.symm
    have h_rho_u : q ∈ (hcomp nba c x σ).sets u :=
      hset_transport u_raw hu_raw_mem q (by rw [hu_raw_s]; exact h_right) u rfl
    have h_at_i1 : rankProfileOf (hcomp nba c x σ) q hq_qt
        = rankProfile (hcomp nba c x σ) u :=
      rankProfileOf_eq_of_mem (hcomp nba c x σ) q hq_qt u h_rho_u
    rw [h_at_i1]
    by_cases hp_rank : (c.rank p : ℕ) < k
    · -- the RC <k case: the <k survivor's group is a C1 singleton, so the
      -- merged set at its slot is exactly the rightChild set
      have hr_lt : ((prune ps).slice[u_raw]'hu_raw_mem).r < k := by
        have h1 : ((prune ps).slice[u_raw]'hu_raw_mem).r ≤ (c.rank p : ℕ) :=
          hu_raw_r
        omega
      have hGFin : (σ).grp ⟨u_raw, hu_raw_mem⟩ < (σ).grpMax + 1 := by
        have h1 := (σ).grp_le_grpMax ⟨u_raw, hu_raw_mem⟩
        omega
      have hme' : mergedEntry (prune (step nba c x)).slice σ ⟨u.val, hGFin⟩
          = ((prune ps).slice[u_raw]'hu_raw_mem) :=
        mergedEntry_of_lt_k σ hkt ⟨u_raw, hu_raw_mem⟩ hr_lt
      have hmg_len : u.val < (mergeSlice (prune (step nba c x)).slice σ).length := by
        have h1 : u.val < (hcomp nba c x σ).arity := u.isLt
        have h2 : (hcomp nba c x σ).arity = (normalize (mergeSlice
          (prune (step nba c x)).slice σ)).length := h_arityσ
        have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
        omega
      have hmgn_len : u.val < (normalize (mergeSlice (prune (step nba c x)).slice
          σ)).length := by
        have h1 := hmg_len
        have h2 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
        omega
      have hmgE : ((mergeSlice (prune (step nba c x)).slice σ)[u.val]'hmg_len).s
          = (mergedEntry (prune (step nba c x)).slice σ ⟨u.val, hGFin⟩).s :=
        congrArg (fun e => (e : PreEntry Q).s)
          (mergeSlice_getElem σ ⟨u.val, hGFin⟩ hmg_len)
      have hnsE : ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[u.val]'hmgn_len).s
          = ((mergeSlice (prune (step nba c x)).slice σ)[u.val]'hmg_len).s :=
        normalize_get_s (mergeSlice (prune (step nba c x)).slice σ) u.val hmg_len
      have hu_s : ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[u.val]'(by rw [← h_arityσ]; exact u.isLt)).s
          = rightChild nba c p x := by
        change ((normalize (mergeSlice (prune (step nba c x)).slice
          σ))[u.val]'hmgn_len).s = rightChild nba c p x
        rw [hnsE, hmgE, hme']
        exact hu_raw_s
      exact right_child_lt_k_step nba c (hcomp nba c x σ) x k hdom_ps σ hkt
        h_arityσ ψ (fun j => h_ψ_rank j) (fun j => h_ψ_parent j) h_parent_stays
        (fun j' hjk' => h_ψ_img j' hjk') p hp_rank u hu_s
    · -- the RC ≥k case: the survivor floor + the seam master at J = 2p+1
      have h_ge : k ≤ (c.rank p : ℕ) := Nat.not_lt.mp hp_rank
      have h_inj_rc : ∀ e' ∈ ps, e'.s = rightChild nba c p x →
          e'.r = (c.rank p : ℕ) := by
        intro e' he' hs'
        have h : ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ = e' :=
          pairwise_set_entry_eq ps hdisj_ps
            ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ e'
            (rightChild_rank_is_original nba c p x) he' h_rc_nonempty hs'.symm
        exact (congrArg (fun e => (e : PreEntry Q).r) h).symm
      have hpr_ge_k : k ≤ ((prune ps).slice[u_raw]'hu_raw_mem).r := by
        by_cases hcons : ((prune ps).slice[u_raw]'hu_raw_mem).r = (c.rank p : ℕ)
        · have h := h_ge
          omega
        · have hdomc : pr.domRank ≤ ((prune ps).slice[u_raw]'hu_raw_mem).r :=
            consolidated_green_floor ps ⟨rightChild nba c p x, (c.rank p : ℕ)⟩
              h_rc_mem h_rc_nonempty h_inj_rc
              ((prune ps).slice[u_raw]'hu_raw_mem) (List.getElem_mem hu_raw_mem)
              hu_raw_s hcons
          have hdom_pr : k ≤ pr.domRank := hdom
          omega
      have hGFinR : (σ).grp ⟨u_raw, hu_raw_mem⟩ < (σ).grpMax + 1 := by
        have h1 := (σ).grp_le_grpMax ⟨u_raw, hu_raw_mem⟩
        omega
      have hge₁ : k ≤ ((hcomp nba c x σ).rank u : ℕ) := by
        have hrank := merged_normalize_rank_ge_k_of_group_ge σ hkt hquiet
          u_raw hu_raw_mem hpr_ge_k hGFinR
        have h1 := h_c1_rank_nsσ u
        rw [h1]
        exact hrank
      have hw_raw_r : ∀ (hcnt : (((step nba c x).take (2 * (p:ℕ)+1)).filter
          (·.s.Nonempty)).length < (prune (step nba c x)).slice.length),
          ((prune (step nba c x)).slice.get
            ⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
              hcnt⟩).r ≤ (c.rank p : ℕ) := by
        intro hcnt
        have hFe : (⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter
            (·.s.Nonempty)).length, hcnt⟩ :
            Fin (prune (step nba c x)).slice.length) = ⟨aR, haR⟩ :=
          Fin.ext haR_cnt.symm
        have hget : ((prune (step nba c x)).slice.get
            ⟨(((step nba c x).take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length,
              hcnt⟩ : PreEntry Q).r = ((prune ps).slice[aR]'haR).r := by
          rw [congrArg (prune (step nba c x)).slice.get hFe,
            List.get_eq_getElem]
        rw [hget]
        have hFe2 : (⟨aR, haR⟩ : Fin ((prune ps).slice.length))
            = ⟨u_raw, hu_raw_mem⟩ := Fin.ext haR_eq
        have hget2 : ((prune ps).slice[aR]'haR).r
            = ((prune ps).slice[u_raw]'hu_raw_mem).r := by
          have hFe2 : (⟨aR, haR⟩ : Fin ((prune ps).slice.length))
              = ⟨u_raw, hu_raw_mem⟩ := Fin.ext haR_eq
          calc ((prune ps).slice[aR]'haR).r
              = ((prune ps).slice.get ⟨aR, haR⟩ : PreEntry Q).r := rfl
            _ = ((prune ps).slice.get ⟨u_raw, hu_raw_mem⟩ : PreEntry Q).r :=
                  congrArg (fun i : Fin ((prune ps).slice.length) =>
                    ((prune ps).slice.get i : PreEntry Q).r) hFe2
            _ = ((prune ps).slice[u_raw]'hu_raw_mem).r := rfl
        rw [hget2]
        exact hu_raw_r
      exact right_child_ge_k_step nba c (hcomp nba c x σ) x k hdom_ps h_inj σ hkt
        h_arityσ h_c1_rank_nsσ ψ (fun j' hjk' => h_ψ_valσ j' hjk')
        (fun j => h_ψ_rank j) (fun j => h_ψ_parent j) h_parent_stays h_classify
        hquiet p u h_ge hge₁ hp21 h_rc_ps_nonempty hw_raw_r hslot_u

lemma step3_4_combinedσ
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i₀ : ℕ)
    (hstable : ∀ i ≥ i₀,
      profileEqk k (profileAtσ nba σs w haccept ms0 hinit htrans i)
                  (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (_hmono : ∀ i ≥ i₀,
      profileLEk k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
                   (profileAtσ nba σs w haccept ms0 hinit htrans i))
    (_hi₀_pos : 1 ≤ i₀)
    (hdomrank_ge_k : ∀ i ≥ i₀,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank)
    (hpool_ge_k : ∀ i ≥ i₀,
      k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (hfrozen : ∀ i ≥ i₀, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).slice)) :
    ∀ i ≥ i₀, k ≤ kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
  -- C1: accepting run visits left children infinitely often.
  have h_c1 := accepting_run_visits_leftChild_inf_treeσ nba σs w haccept ms0 hinit htrans
  intro i hi_ge
  by_contra hcontra
  have h_lt : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) < k := by omega
  -- Constancy: profileAt j = profileAt i for all j ≥ i
  -- (stability + kcutLast < k → profile_eq_of_profileEqk_of_kcutLast_lt)
  have h_const : ∀ j ≥ i,
      profileAtσ nba σs w haccept ms0 hinit htrans j =
      profileAtσ nba σs w haccept ms0 hinit htrans i := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hi_ge hj'
      have hstab := hstable j' hj'_i₀
      have h_lt_j' : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans j') < k :=
        ih.symm ▸ h_lt
      have := profile_eq_of_profileEqk_of_kcutLast_lt hstab h_lt_j'
      rw [← this, ih]
  -- C1: get a left-child visit at j ≥ i
  have h_visits_inf : ∃ᶠ j in Filter.atTop, j ≥ i ∧
      ∃ m : Fin (macroStateSeqσ nba σs ms0 w htrans j).comp.arity,
        (acceptingRun nba w haccept) (j + 1) ∈
          leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j) := by
    have := h_c1
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hj_ge, hj_visit⟩ := (Filter.frequently_atTop.mp this) (max N i)
    exact ⟨j, by omega, (by omega : i ≤ j), hj_visit⟩
  obtain ⟨j, hj_ge_i, hj_ge_N, hj_visit⟩ :=
    (Filter.frequently_atTop.mp h_visits_inf) i
  obtain ⟨m, hm⟩ := hj_visit
  let step_j := step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)
  let prune_j := prune step_j
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hi_ge hj_ge_i
  have h_leftChild_nonempty :
      (leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j)).Nonempty :=
    ⟨(acceptingRun nba w haccept) (j + 1), hm⟩
  have h_step_mem : ⟨leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j),
                     (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (m : ℕ)⟩ ∈ step_j :=
    leftChild_rank_is_fresh nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j)
  have h_survives : ∃ e' ∈ prune_j.slice,
      e'.s = leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j) :=
    nonempty_entry_survives_prune step_j
      ⟨leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j),
       (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (m : ℕ)⟩
      h_step_mem h_leftChild_nonempty
  obtain ⟨e_surv, h_surv_mem, h_surv_s⟩ := h_survives
  have h_r_in_slice : e_surv.r ∈ prune_j.slice.map (·.r) := by
    simp only [List.mem_map]
    exact ⟨e_surv, h_surv_mem, rfl⟩
  have h_rho_in_es : (acceptingRun nba w haccept) (j + 1) ∈ e_surv.s := by
    rw [h_surv_s]; exact hm
  have h_tracking := consolidated_rank_tracking step_j e_surv.r h_r_in_slice
  rcases h_tracking with h_in_empty | h_from_nonempty
  · -- Case A: r ∈ ranksAtEmpty
    have h_green : e_surv.r ∈ prune_j.green :=
      (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
    by_cases hrk : e_surv.r < k
    · -- r < k and green → domRank ≤ r < k, contradicting domRank ≥ k
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk := hdomrank_ge_k j hj_i₀
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: dense rank ≥ k → kcutLast ≥ k → contradiction with constancy
      exact step3_4_r_ge_k_contradictionσ nba σs w haccept ms0 hinit htrans k i₀ j hj_i₀ i hi_ge
        hj_ge_i (hdomrank_ge_k j hj_i₀) hfrozen h_const h_lt prune_j e_surv h_surv_mem h_rho_in_es
            (by omega) rfl
  · -- Case B: ∃ non-empty entry with rank r
    by_cases hrk : e_surv.r < k
    · -- r < k: consolidated → ranksAtEmpty → green → domRank ≤ r < k → contradiction
      have hpool := hpool_ge_k j hj_i₀
      have h_lt_orig : e_surv.r ≠ (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (m : ℕ) := by
        omega
      have hunique : ∀ e' ∈ step_j,
          e'.s = leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j) →
          e'.r = (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (m : ℕ) :=
        fun e' he' hs' => step_rank_eq_of_set_eq nba
          (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)
          ⟨leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j),
           (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (m : ℕ)⟩
          e' h_step_mem he' hs' h_leftChild_nonempty
      have h_in_empty := consolidated_lt_original_in_ranksAtEmpty step_j
        ⟨leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp m (w j),
         (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (m : ℕ)⟩
        h_step_mem h_leftChild_nonempty hunique e_surv.r
        ⟨e_surv, h_surv_mem, h_surv_s, rfl⟩ h_lt_orig
      have h_green : e_surv.r ∈ prune_j.green :=
        (green_iff_in_slice_and_ranksAtEmpty step_j e_surv.r).mpr ⟨h_r_in_slice, h_in_empty⟩
      have hdom := domRank_le_of_green step_j e_surv.r h_green
      have hk := hdomrank_ge_k j hj_i₀
      have hk' : k ≤ (prune step_j).domRank := hk
      omega
    · -- r ≥ k: same dense rank argument
      exact step3_4_r_ge_k_contradictionσ nba σs w haccept ms0 hinit htrans k i₀ j hj_i₀ i hi_ge
        hj_ge_i (hdomrank_ge_k j hj_i₀) hfrozen h_const h_lt prune_j e_surv h_surv_mem h_rho_in_es
            (by omega) rfl

/-! ## hmono helper lemmas (kcut append) -/

/-- `kcut k (l ++ [x])` = `l ++ [x]` when `l` has no element `≥ k`
    (`l.dropWhile (· < k) = []`), and = `kcut k l` when `l` has an element
    `≥ k` (the cut is determined by `l` alone, since the `≥k` element already
    occurs in `l` and `takeWhile`/`dropWhile` stop there). -/
lemma kcut_append_singleton {k : ℕ} {l : List ℕ} {x : ℕ} :
    kcut k (l ++ [x]) = if l.dropWhile (· < k) = [] then l ++ [x] else kcut k l := by
  by_cases h_drop : l.dropWhile (· < k) = []
  · rw [ite_eq_left h_drop]
    have h_all := List.dropWhile_eq_nil_iff.mp h_drop
    have h_take_l : l.takeWhile (· < k) = l := List.takeWhile_eq_self_iff.mpr h_all
    have h_take_app : (l ++ [x]).takeWhile (· < k) = l ++ [x].takeWhile (· < k) :=
      List.takeWhile_append_of_pos h_all
    have h_drop_app : (l ++ [x]).dropWhile (· < k) = [x].dropWhile (· < k) :=
      List.dropWhile_append_of_pos h_all
    change kcut k (l ++ [x]) = l ++ [x]
    unfold kcut
    rw [h_take_app, h_drop_app]
    by_cases hxk : decide (x < k) = true
    · have hxd : [x].dropWhile (· < k) = [] := by
        rw [List.dropWhile_cons, ite_eq_left hxk, List.dropWhile_nil]
      have hxt : [x].takeWhile (· < k) = [x] := by
        rw [List.takeWhile_cons, ite_eq_left hxk, List.takeWhile_nil]
      rw [hxd, hxt]; simp
    · have hxd : [x].dropWhile (· < k) = [x] := by
        rw [List.dropWhile_cons, ite_eq_right hxk]
      have hxt : [x].takeWhile (· < k) = [] := by
        rw [List.takeWhile_cons, ite_eq_right hxk]
      rw [hxd, hxt]; simp
  · rw [ite_eq_right h_drop]
    have h_p_eq : l.takeWhile (· < k) ++ l.dropWhile (· < k) = l := by simp
    have h_tw_neg : ¬ (l.takeWhile (· < k)).length = l.length := by
      intro h
      have h_sum : (l.takeWhile (· < k)).length + (l.dropWhile (· < k)).length = l.length := by
        rw [← List.length_append, h_p_eq]
      rw [h] at h_sum
      have h_dw : (l.dropWhile (· < k)).length = 0 := by omega
      exact h_drop (List.length_eq_zero_iff.mp h_dw)
    have h_take_app : (l ++ [x]).takeWhile (· < k) = l.takeWhile (· < k) := by
      rw [List.takeWhile_append, ite_eq_right h_tw_neg]
    have h_drop_app : (l ++ [x]).dropWhile (· < k) = l.dropWhile (· < k) ++ [x] := by
      rw [List.dropWhile_append]
      cases h : l.dropWhile (· < k) with
      | nil => exact absurd h h_drop
      | cons hd tl => simp []
    change kcut k (l ++ [x]) = kcut k l
    unfold kcut
    rw [h_take_app, h_drop_app]
    cases h : l.dropWhile (· < k) with
    | nil => exact absurd h h_drop
    | cons hd tl => simp []





/-! ## hmono: cross-step profile monotonicity (det:1454–1496)

**Step monotonicity (hmono core, det:1468–1477):** The profile of ρ(i+1) in
c_{i+1} is `profileLEk k` the rankProfile of position `p` in c_i, where p
is the position whose child contains ρ(i+1).

This is the pipeline correspondence: step → prune → normalize preserves
the k-cut structure because:
- With `hfrozen`: all entries with rank < k survive prune (at most k exist,
  at least k survive → all survive).
- `normalize` preserves rank ordering (`normalize_rank_lt_iff`).
- Right children have ranks < poolSize, left children ≥ poolSize, so left
  children can't be parents of right children → parent chain among right
  children is self-contained and mirrors c_i's.
- Dense ranks ≤ original ranks (`normalize_dense_rank_le`) → pointwise ≤.
- Left children's dense rank ≥ k (`normalize_dense_rank_ge_of_frozen`).

**This is the hardest part of hmono** — it requires proving the rank-tree
path correspondence between the step output and c_i. The proof outline:
- Right-child case: k-cut in c_{i+1} has same length as c_i's k-cut
  (boundary preserved by hfrozen), each element ≤ (dense ≤ original) →
  `profileLEk_of_pointwise_le`.
- Left-child case: k-cut in c_{i+1} is either same length and pointwise ≤
  (if some ancestor has rank ≥ k), or extended by a rank ≥ k (if all
  ancestors have rank < k) → `profileLEk_append_ge` or
  `profileLEk_of_pointwise_le`.
- In both cases, `profileLEk_trans` with `profile_monotone` (p ≤ pos_i)
  gives the final result. -/
/-- **The rank-`k` step entry is empty (det:1523–1525):** under
    `domRank = k` with `k` red, a nonempty rank-`k` step entry would survive
    the prune with rank `= k` — contradicting `k ∈ red` (red ranks are absent
    from the pruned slice) — or with a consolidated rank `< k`, which is green
    (it lies in `ranksAtEmpty` and the pruned slice), forcing `domRank < k`. -/
lemma rank_k_step_entry_empty (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom_eq : (prune (step nba c x)).domRank = k)
    (hk_red : k ∈ (prune (step nba c x)).red) :
    ∀ e ∈ step nba c x, e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  -- A nonempty entry survives the prune with rank ≤ its own.
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le (step nba c x) e he hne
  have hle : e'.r ≤ k := he'r_le.trans hrk.le
  have h_r_map : e'.r ∈ (prune (step nba c x)).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · -- k survives → contradicts k ∈ red (red ranks are absent from the slice)
    rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ := (red_iff (step nba c x) k).mp hk_red
    exact h2 h_r_map
  · -- Consolidated rank < k: green, forcing domRank < k
    have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ step nba c x, e''.s = e.s → e''.r = e.r := fun e'' he'' hs'' =>
      step_rank_eq_of_set_eq nba c x e e'' he he'' hs'' hne
    have h_rae : e'.r ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty (step nba c x) e he hne h_uniq e'.r
        ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune (step nba c x)).green :=
      (green_iff_in_slice_and_ranksAtEmpty (step nba c x) e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green (step nba c x) e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega

/-- **k is red (or the A = ∅ edge):** from `domRank = k` and
    `k ∉ green`, either `k ∈ red`, or the active-rank list `A = G ++ R` is
    empty (which forces `k = 2|Q|+1`, the `minD` default — the degenerate
    edge case handled separately). -/
lemma red_or_A_empty_of_domRank_eq (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k : ℕ)
    (hdom : (prune ps).domRank = k) (hng : k ∉ (prune ps).green) :
    k ∈ (prune ps).red ∨
      ((prune ps).green = ∅ ∧ (prune ps).red = ∅ ∧
        k = 2 * Fintype.card Q + 1) := by
  rw [prune_domRank'] at hdom
  rw [prune_green, Set.mem_ofPred_eq] at hng
  by_cases hA : pruneA ps = []
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [prune_green, Set.eq_empty_iff_forall_notMem]
      intro n hn
      rw [Set.mem_ofPred_eq] at hn
      exact absurd ((mem_pruneA ps n).mpr (Or.inl hn)) (by rw [hA]; simp)
    · rw [prune_red, Set.eq_empty_iff_forall_notMem]
      intro n hn
      rw [Set.mem_ofPred_eq] at hn
      exact absurd ((mem_pruneA ps n).mpr (Or.inr hn)) (by rw [hA]; simp)
    · rw [hA] at hdom
      exact hdom.symm
  · left
    have hkA : k ∈ pruneA ps := by
      have := minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hA
      rwa [← hdom]
    rcases (mem_pruneA ps k).mp hkA with hg | hr
    · exact absurd hg hng
    · exact hr

/-- **Survivor rank dichotomy (k-red regime):** under `domRank = k`, a
    nonempty step entry's survivor either keeps the entry's own rank, or has
    rank `≥ k` (a lowered rank is consolidated from an empty set's rank, hence
    lies in `ranksAtEmpty` and the pruned slice — green — hence ≥
    `domRank = k`).  Feeds both the death branch and the live case of the
    k-never-red argument. -/
lemma survivor_rank_eq_or_ge (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom_eq : (prune (step nba c x)).domRank = k)
    (e : PreEntry Q) (he : e ∈ step nba c x) (hne : e.s.Nonempty)
    (e' : PreEntry Q) (he'mem : e' ∈ (prune (step nba c x)).slice)
    (hs : e'.s = e.s) :
    e'.r = e.r ∨ k ≤ e'.r := by
  by_cases h : e'.r = e.r
  · exact Or.inl h
  · right
    have h_uniq : ∀ e'' ∈ step nba c x, e''.s = e.s → e''.r = e.r := fun e'' he'' hs'' =>
      step_rank_eq_of_set_eq nba c x e e'' he he'' hs'' hne
    have h_rae : e'.r ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty (step nba c x) e he hne h_uniq e'.r
        ⟨e', he'mem, hs, rfl⟩ h
    have h_r_map : e'.r ∈ (prune (step nba c x)).slice.map (·.r) :=
      List.mem_map.mpr ⟨e', he'mem, rfl⟩
    have h_green : e'.r ∈ (prune (step nba c x)).green :=
      (green_iff_in_slice_and_ranksAtEmpty (step nba c x) e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green (step nba c x) e'.r h_green
    rw [hdom_eq] at h_dom_le
    exact h_dom_le

/-- **The ψ-exactness counting lemma** (k-never-red endgame engine): for a
    position `j` with old rank `< k`, its RC entry survives the prune with
    pruned rank EXACTLY the old rank `r = c.rank j` (consolidation only
    lowers toward absorbed ≥ k ranks — `survivor_rank_eq_or_ge` — and
    absorbed ranks are ≥ k because empty entries carry rank ≥ k
    (`nonempty_of_rank_lt_domRank`)). -/
lemma psi_survivor_rank_exact {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (hdom_eq : (prune (step nba c x)).domRank = k)
    (j : Fin c.arity) (hjk : (c.rank j : ℕ) < k) :
    ∃ s : Fin (prune (step nba c x)).slice.length,
      ((prune (step nba c x)).slice.get s).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get s).r = (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hs, hle⟩ := rc_survives_position nba c x k j
    (by rw [hdom_eq]) hjk
  refine ⟨⟨idx, hidx⟩, hs, ?_⟩
  -- the slice slot as an entry + membership in the pruned slice
  set e' := (prune (step nba c x)).slice.get ⟨idx, hidx⟩ with he'_def
  have he'_mem : e' ∈ (prune (step nba c x)).slice := by
    rw [he'_def]
    exact List.getElem_mem hidx
  -- e' survives the RC entry: same set, nonempty (the RC entry is nonempty
  -- since its rank < k = domRank)
  have h_rc_ne : (rightChild nba c j x).Nonempty := by
    have h_mem : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈
        step nba c x := rightChild_rank_is_original nba c j x
    have h_lt : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q).r
        < (prune (step nba c x)).domRank := by
      change (c.rank j : ℕ) < _
      omega
    exact nonempty_of_rank_lt_domRank (step nba c x)
      (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) h_mem h_lt
  have hdom : k ≤ (prune (step nba c x)).domRank := by rw [hdom_eq]
  -- dichotomy: e'.r = own rank OR ≥ k; combined with ≤ own rank < k → =
  have h_dich := survivor_rank_eq_or_ge nba c x k hdom_eq
    (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q)
    (rightChild_rank_is_original nba c j x) h_rc_ne
    e' he'_mem hs
  have h_lt_own : (c.rank j : ℕ) < k := hjk
  rcases h_dich with h_eq | h_ge
  · exact h_eq
  · omega

/-- **σ-general run-transition entry (mirror of `run_succ_in_step_entry`):**
    the run's position `pos_i` in `c_i`, a claimer `p ≤ pos_i` whose reduced
    successor set contains `ρ (i+1)`, and the LC/RC disjunction with the
    step-entry witness.  Engine-agnostic except for the sequence
    (`macroStateSeqσ`) and the containment (`run_containmentσ`). -/
lemma run_succ_in_step_entryσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) :
    ∃ pos_i p : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
      (macroStateSeqσ nba σs ms0 w htrans i).comp.idxOf
          (acceptingRun nba w haccept i) = some pos_i ∧
      acceptingRun nba w haccept i
        ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets pos_i ∧
      (p : ℕ) ≤ (pos_i : ℕ) ∧
      (acceptingRun nba w haccept (i + 1)
          ∈ leftChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i)
        ∨ acceptingRun nba w haccept (i + 1)
          ∈ rightChild nba (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i)) := by
  have h_rc_i := run_containmentσ nba σs w haccept ms0 hinit htrans i
  have h_tr := acceptingRun_trans nba w haccept i
  -- Step 1: ρ(i) is at position pos_i in c_i.
  have h_pos_i : ∃ pos_i : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
      (macroStateSeqσ nba σs ms0 w htrans i).comp.idxOf
          (acceptingRun nba w haccept i) = some pos_i ∧
      acceptingRun nba w haccept i
        ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets pos_i := by
    rw [RankTuple.Qt, Set.mem_iUnion] at h_rc_i
    obtain ⟨pos_i, hpos_i⟩ := h_rc_i
    refine ⟨pos_i, ?_, hpos_i⟩
    have h : ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
        acceptingRun nba w haccept i
          ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets j :=
      ⟨pos_i, hpos_i⟩
    change (if h : ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
          acceptingRun nba w haccept i
            ∈ (macroStateSeqσ nba σs ms0 w htrans i).comp.sets j
          then some (Classical.choose h) else none) = some pos_i
    rw [dite_eq_left h]
    apply congrArg
    exact (macroStateSeqσ nba σs ms0 w htrans i).comp.idxOf_unique
      (Classical.choose_spec h) hpos_i
  obtain ⟨pos_i, hidx_i, h_rho_in_pos_i⟩ := h_pos_i
  -- Step 2: ρ(i+1) ∈ setImage(sets pos_i, w i).
  have h_img_pos : acceptingRun nba w haccept (i + 1)
      ∈ nba.setImage ((macroStateSeqσ nba σs ms0 w htrans i).comp.sets pos_i) (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨acceptingRun nba w haccept i, h_rho_in_pos_i, h_tr⟩
  -- Step 3: ρ(i+1) ∈ reducedSucc(c_i, p, w i) for some p ≤ pos_i.
  have h_img_qt : acceptingRun nba w haccept (i + 1)
      ∈ nba.setImage (macroStateSeqσ nba σs ms0 w htrans i).comp.Qt (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨acceptingRun nba w haccept i, h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin (macroStateSeqσ nba σs ms0 w htrans i).comp.arity,
      reducedSucc nba (macroStateSeqσ nba σs ms0 w htrans i).comp j (w i))
      = nba.setImage (macroStateSeqσ nba σs ms0 w htrans i).comp.Qt (w i) :=
    reducedSucc_union_eq_image nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos_i : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_i : ℕ) < p := by omega
    have h_subset : (macroStateSeqσ nba σs ms0 w htrans i).comp.sets pos_i
        ⊆ leftUnion (macroStateSeqσ nba σs ms0 w htrans i).comp p := by
      intro q hq
      simp only [leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_i, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage
        ((macroStateSeqσ nba σs ms0 w htrans i).comp.sets pos_i) (w i)
        ⊆ nba.setImage (leftUnion (macroStateSeqσ nba σs ms0 w htrans i).comp p) (w i) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    have h_in_left : acceptingRun nba w haccept (i + 1)
        ∈ nba.setImage (leftUnion (macroStateSeqσ nba σs ms0 w htrans i).comp p) (w i) :=
      h_img_subset h_img_pos
    rw [reducedSucc] at hp_reduced
    exact absurd h_in_left hp_reduced.2
  -- Step 4: reducedSucc = leftChild ∪ rightChild.
  have h_union := reducedSucc_eq_leftChild_union_rightChild nba
    (macroStateSeqσ nba σs ms0 w htrans i).comp p (w i)
  refine ⟨pos_i, p, hidx_i, h_rho_in_pos_i, hp_le, ?_⟩
  rw [h_union] at hp_reduced
  rcases hp_reduced with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **The σ death-lemma (merged-survivor form):** a pruned slot whose rank is
    `< k` lands (via the merge slot map) in a merged-normalized slot whose
    dense rank is `< k`, so the transition component's rank profile at that
    slot has `kcutLast < k`.  The σ mirror of
    `kcutLast_lt_of_survivor_rank_lt`: the merged rank is the group's inf
    (`mergedEntry_rank_le_of_grp'`), so it is `≤` the member's pruned rank;
    normalize's density only lowers it further. -/
lemma kcutLast_lt_of_merged_survivor_rank_ltσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (k : ℕ)
    (n : ℕ) (hn : n < (prune (step nba ms.comp x)).slice.length)
    (hr_lt : ((prune (step nba ms.comp x)).slice[n]'hn).r < k) :
    kcutLast k (rankProfile (msComponentTransition nba ms.comp x σs hpos)
      (⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs
          (by have hlen := normalize_length (prune (step nba ms.comp x)).slice; omega))
          ⟨n, hn⟩ : ℕ),
        by
          have h1 : (msComponentTransition nba ms.comp x σs hpos).arity
              = (normalize (mergeSlice (prune (step nba ms.comp x)).slice
                (stepMergeSpec nba ms.comp x σs
                  (by have hlen := normalize_length (prune (step nba ms.comp x)).slice;
                      omega)))).length := rfl
          have h2 := normalize_length (mergeSlice (prune (step nba ms.comp x)).slice
            (stepMergeSpec nba ms.comp x σs
              (by have hlen := normalize_length (prune (step nba ms.comp x)).slice; omega)))
          have hb := (mergeSlotOf (stepMergeSpec nba ms.comp x σs
            (by have hlen := normalize_length (prune (step nba ms.comp x)).slice; omega))
            ⟨n, hn⟩).isLt
          rw [h1, h2]
          exact hb⟩)) < k := by
  classical
  have hne : 0 < (prune (step nba ms.comp x)).slice.length := by
    have hlen := normalize_length (prune (step nba ms.comp x)).slice
    omega
  -- the merged slot's bounds (explicit terms throughout)
  have hubnd : (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)
      < (mergeSlice (prune (step nba ms.comp x)).slice
          (stepMergeSpec nba ms.comp x σs hne)).length :=
    (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩).isLt
  have hnormbnd : (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)
      < (normalize (mergeSlice (prune (step nba ms.comp x)).slice
          (stepMergeSpec nba ms.comp x σs hne))).length := by
    have h := normalize_length (mergeSlice (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne))
    omega
  have huar : (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)
      < (msComponentTransition nba ms.comp x σs hpos).arity := by
    have h1 : (msComponentTransition nba ms.comp x σs hpos).arity
        = (normalize (mergeSlice (prune (step nba ms.comp x)).slice
            (stepMergeSpec nba ms.comp x σs hne))).length := rfl
    rw [h1]
    exact hnormbnd
  -- the merged rank at u is ≤ the pruned rank at n
  have hmerged_le : (mergedEntry (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩⟩).r
      ≤ ((prune (step nba ms.comp x)).slice[n]'hn).r :=
    mergedEntry_rank_le_of_grp' (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩⟩
      (mergeSlotOf_val (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩).symm
  -- the merged entry is the merged slice's u-slot
  have hMent : ((mergeSlice (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne))[
        (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)]'hubnd)
      = (mergedEntry (prune (step nba ms.comp x)).slice
        (stepMergeSpec nba ms.comp x σs hne)
        ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ),
          mergeSlotOf_lt_grpMax (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩⟩) :=
    mergeSlice_getElem (stepMergeSpec nba ms.comp x σs hne)
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ),
        mergeSlotOf_lt_grpMax (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩⟩ hubnd
  -- the merged ranks are pairwise distinct → the dense rank is ≤ the raw rank
  have hpr_nodup : (((prune (step nba ms.comp x)).slice).map (·.r)).Nodup := by
    refine prune_ranks_nodup (step nba ms.comp x) ?_
    exact step_ranks_nodup_gen nba ms.comp x
  have hM_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup
    (stepMergeSpec nba ms.comp x σs hne)
    (ranks_injective_of_map_nodup hpr_nodup))
  have hdense : ((normalize (mergeSlice (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne)))[
      (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)]'hnormbnd).r
      ≤ ((mergeSlice (prune (step nba ms.comp x)).slice
        (stepMergeSpec nba ms.comp x σs hne))[
        (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)]'hubnd).r :=
    normalize_dense_rank_le _ _ hubnd hM_inj
  -- the transition component's rank at u IS the dense rank, so it is < k
  have hlt : ((msComponentTransition nba ms.comp x σs hpos).rank
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), huar⟩ : ℕ) < k := by
    have h1 := macroTransition_rank_eq_r nba ms x σs hpos
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), huar⟩
    have h2 : ((msComponentTransition nba ms.comp x σs hpos).rank
        ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), huar⟩ : ℕ)
        = ((macroTransition nba ms x σs hpos).comp.rank
          ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), huar⟩ : ℕ) := rfl
    have h3 : ((transSliceM nba ms.comp x σs hpos).get
        ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), huar⟩).r
        = ((normalize (mergeSlice (prune (step nba ms.comp x)).slice
            (stepMergeSpec nba ms.comp x σs hne)))[
          (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)]'hnormbnd).r := rfl
    have hMent_r := congrArg PreEntry.r hMent
    have hrank_eq : ((msComponentTransition nba ms.comp x σs hpos).rank
        ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), huar⟩ : ℕ)
        = ((normalize (mergeSlice (prune (step nba ms.comp x)).slice
            (stepMergeSpec nba ms.comp x σs hne)))[
          (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)]'hnormbnd).r :=
      h2.trans (h1.trans h3)
    rw [hrank_eq]
    omega
  exact rankProfile_kcutLast_lt_of_rank_lt _ hlt

/-- **The merged-slot transport, sets (the k_never_redσ workhorse):** a state
    in a pruned slot's set is in the transition component's set at the
    pruned slot's MERGED slot (the group the pruned slot lands in).
    Mechanism: the component's set at the merged slot IS the group's union. -/
lemma comp_sets_of_pruned_slotσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (ms : MacroStateAt Q) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length)
    (n : ℕ) (hn : n < (prune (step nba ms.comp x)).slice.length)
    (q : Q) (hq : q ∈ ((prune (step nba ms.comp x)).slice[n]'hn).s) :
    q ∈ (msComponentTransition nba ms.comp x σs hpos).sets
      (⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs
          (by have hlen := normalize_length (prune (step nba ms.comp x)).slice; omega)) ⟨n, hn⟩ :
              ℕ),
        by
          have h1 : (msComponentTransition nba ms.comp x σs hpos).arity
              = (normalize (mergeSlice (prune (step nba ms.comp x)).slice
                (stepMergeSpec nba ms.comp x σs
                  (by have hlen := normalize_length (prune (step nba ms.comp x)).slice;
                      omega)))).length := rfl
          rw [h1]
          have h2 := normalize_length (mergeSlice (prune (step nba ms.comp x)).slice
            (stepMergeSpec nba ms.comp x σs
              (by have hlen := normalize_length (prune (step nba ms.comp x)).slice; omega)))
          have hb := (mergeSlotOf (stepMergeSpec nba ms.comp x σs
            (by have hlen := normalize_length (prune (step nba ms.comp x)).slice; omega))
            ⟨n, hn⟩).isLt
          rw [h2]; exact hb⟩) := by
  classical
  have hne : 0 < (prune (step nba ms.comp x)).slice.length := by
    have hlen := normalize_length (prune (step nba ms.comp x)).slice
    omega
  have hubnd : (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)
      < (mergeSlice (prune (step nba ms.comp x)).slice
          (stepMergeSpec nba ms.comp x σs hne)).length :=
    (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩).isLt
  have hnormbnd : (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)
      < (normalize (mergeSlice (prune (step nba ms.comp x)).slice
          (stepMergeSpec nba ms.comp x σs hne))).length := by
    have h := normalize_length (mergeSlice (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne))
    omega
  -- the component's set at the merged slot is the merged-normalized set
  have h1 : (msComponentTransition nba ms.comp x σs hpos).sets
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), hnormbnd⟩
      = (List.get (normalize (mergeSlice (prune (step nba ms.comp x)).slice
          (stepMergeSpec nba ms.comp x σs hne)))
        ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), hnormbnd⟩).s := rfl
  have h2 : (List.get (normalize (mergeSlice (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne)))
      ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ), hnormbnd⟩).s
      = ((mergeSlice (prune (step nba ms.comp x)).slice
        (stepMergeSpec nba ms.comp x σs hne))[
        (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ)]'hubnd).s := by
    have h3 := normalize_get_s (mergeSlice (prune (step nba ms.comp x)).slice
      (stepMergeSpec nba ms.comp x σs hne))
      (mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩) hubnd
    rw [List.get_eq_getElem]
    exact h3
  have hMent := mergeSlice_getElem (stepMergeSpec nba ms.comp x σs hne)
    ⟨(mergeSlotOf (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩ : ℕ),
      mergeSlotOf_lt_grpMax (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩⟩ hubnd
  rw [h1, h2, hMent, mem_mergedEntry_s]
  exact ⟨⟨n, hn⟩, mergeSlotOf_val (stepMergeSpec nba ms.comp x σs hne) ⟨n, hn⟩, hq⟩

/-- **hmonoσ: per-transition profile monotonicity along the σ-general
    sequence (the σ mirror of `hmono_step`).**  Thin wrapper:
    the run-state successor entry feeds `step_profile_monoσ`; the position
    monotonicity `p ≤ pos_i` is `profile_monotone`; transitivity closes. -/
lemma hmono_stepσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ) (hi1 : 0 < i)
    (hdom_i : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank) :
    profileLEk k
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
      (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
  let ρ := acceptingRun nba w haccept
  let ms_i := macroStateSeqσ nba σs ms0 w htrans i
  let c_i := ms_i.comp
  have h_rc_i := run_containmentσ nba σs w haccept ms0 hinit htrans i
  have h_rc_i1 := run_containmentσ nba σs w haccept ms0 hinit htrans (i + 1)
  have h_tr := acceptingRun_trans nba w haccept i
  -- Step 1: ρ(i) is at position pos_i in c_i
  have h_pos_i : ∃ pos_i : Fin c_i.arity,
      c_i.idxOf (ρ i) = some pos_i ∧ ρ i ∈ c_i.sets pos_i := by
    rw [RankTuple.Qt, Set.mem_iUnion] at h_rc_i
    obtain ⟨pos_i, hpos_i⟩ := h_rc_i
    refine ⟨pos_i, ?_, hpos_i⟩
    have h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j := ⟨pos_i, hpos_i⟩
    change (if h : ∃ j : Fin c_i.arity, ρ i ∈ c_i.sets j
          then some (Classical.choose h) else none) = some pos_i
    rw [dite_eq_left h]
    apply congrArg
    exact c_i.idxOf_unique (Classical.choose_spec h) hpos_i
  obtain ⟨pos_i, hidx_i, h_rho_in_pos_i⟩ := h_pos_i
  -- profileAtσ i = rankProfile c_i pos_i
  have h_at_i : profileAtσ nba σs w haccept ms0 hinit htrans i
      = rankProfile c_i pos_i := by
    unfold profileAtσ rankProfileOf
    rw [hidx_i]
  -- Step 2: ρ(i+1) ∈ setImage(c_i.sets pos_i, w i)
  have h_img_pos : ρ (i+1) ∈ nba.setImage (c_i.sets pos_i) (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rho_in_pos_i, h_tr⟩
  -- Step 3: ρ(i+1) ∈ reducedSucc(c_i, p, w i) for some p ≤ pos_i
  have h_img_qt : ρ (i+1) ∈ nba.setImage c_i.Qt (w i) := by
    rw [LTS.mem_setImage]
    exact ⟨ρ i, h_rc_i, h_tr⟩
  have h_eq_union : (⋃ j : Fin c_i.arity, reducedSucc nba c_i j (w i))
      = nba.setImage c_i.Qt (w i) :=
    reducedSucc_union_eq_image nba c_i (w i)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  -- Key: p ≤ pos_i (if p > pos_i, then S_{pos_i} ⊆ leftUnion p,
  -- so setImage(S_{pos_i}) ⊆ setImage(leftUnion p), contradicting reducedSucc)
  have hp_le : (p : ℕ) ≤ (pos_i : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_i : ℕ) < p := by omega
    have h_subset : c_i.sets pos_i ⊆ leftUnion c_i p := by
      intro q hq
      simp only [leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_i, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c_i.sets pos_i) (w i)
        ⊆ nba.setImage (leftUnion c_i p) (w i) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    have h_in_left : ρ (i+1) ∈ nba.setImage (leftUnion c_i p) (w i) :=
      h_img_subset h_img_pos
    rw [reducedSucc] at hp_reduced
    exact absurd h_in_left hp_reduced.2
  -- Step 4: the σ step monotonicity (the pipeline correspondence)
  have h_step_mono : profileLEk k
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
      (rankProfile c_i p) :=
    step_profile_monoσ nba σs w haccept ms0 hinit htrans k i hi1 hdom_i p
      hp_reduced
  -- Step 5: Position monotonicity (p ≤ pos_i → profileLEk)
  have h_pos_mono : profileLEk k (rankProfile c_i p) (rankProfile c_i pos_i) := by
    have h_at_i' : profileAtσ nba σs w haccept ms0 hinit htrans i
        = rankProfile c_i pos_i := h_at_i
    rw [← h_at_i']
    -- Need: profileLEk k (rankProfile c_i p) (profileAtσ i)
    -- profileAtσ i = rankProfileOf c_i (ρ i) h_rc_i = rankProfile c_i pos_i
    obtain ⟨q_p, hq_p_mem⟩ := Component.nonempty c_i p
    have hq_p_qt : q_p ∈ c_i.Qt := by
      rw [RankTuple.Qt, Set.mem_iUnion]; exact ⟨p, hq_p_mem⟩
    have h_at_q_p : rankProfileOf c_i q_p hq_p_qt = rankProfile c_i p :=
      rankProfileOf_eq_of_mem c_i q_p hq_p_qt p hq_p_mem
    have h_at_rho : rankProfileOf c_i (ρ i) h_rc_i = rankProfile c_i pos_i := by
      unfold rankProfileOf; rw [hidx_i]
    rw [show profileAtσ nba σs w haccept ms0 hinit htrans i
        = rankProfileOf c_i (ρ i) h_rc_i from rfl]
    rw [h_at_rho]
    have h_mono := profile_monotone c_i k h_rc_i hq_p_qt
      pos_i h_rho_in_pos_i p hq_p_mem hp_le
    rw [h_at_rho, h_at_q_p] at h_mono
    exact h_mono
  -- Step 6: Transitivity
  rw [← h_at_i] at h_pos_mono
  exact profileLEk_trans k h_step_mono h_pos_mono

end LeanNbadet.Determinize.Soundness
