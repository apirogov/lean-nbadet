/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.StepCtx.Seam

/-!
# σ boundary facts

## Contents
- The σ `< k` prelude at the `MergeSpec` level (`merged_prelude_of_lt_k`).
- The per-parent boundary facts (`boundary_facts_σ_of_survivor_slot`): slot
  order `u < ψ q` and the window floor on `(u, ψ q)`.
- The σ adapter `gek_seam_profileLEk_σ` consumed by `step_profile_mono`.

Thesis: the seam boundary facts (det:1454–1536).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The σ `< k` prelude (M4.4c δ-phase, the MergeSpec-level core).**  A slot
    of the merged-normalized slice with dense rank `< k` has a pruned position
    in its group whose pruned rank is `< k`: the group is nonempty
    (`grp_surj`), a `< k` member would be a C1 singleton forcing the group
    start's rank `< k`, so all members are `≥ k`, hence the merged value is
    `≥ k` (M1) and the dense rank is `≥ k` (S1 at the quiet-values fact) —
    contradiction.  This is the σ instantiation of the seam prelude
    `hpre_lt_k`. -/
lemma merged_prelude_of_lt_k {ps : PreSlice Q} {k K : ℕ}
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (c₁ : Component Q poolSize₁)
    (h_arity : c₁.arity = (normalize (mergeSlice ps σ)).length)
    (hc1_rank : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      ((normalize (mergeSlice ps σ)).get
        ⟨i'.val, (by rw [← h_arity]; exact i'.isLt)⟩).r)
    (j' : Fin c₁.arity) (hj'k : (c₁.rank j' : ℕ) < k) :
    ∃ (l : ℕ) (hl : l < ps.length), σ.grp ⟨l, hl⟩ = (j' : ℕ) ∧
      ((ps[l]'hl).r < k) := by
  classical
  -- j' ≤ grpMax, so grp_surj gives a position in j''s group
  have hj'le : (j':ℕ) ≤ σ.grpMax := by
    have h1 := j'.isLt
    have h2 := normalize_length (mergeSlice ps σ)
    have h3 := mergeSlice_length σ
    have h4 : c₁.arity = (normalize (mergeSlice ps σ)).length := h_arity
    omega
  obtain ⟨l, hl⟩ := σ.grp_surj (j':ℕ) hj'le
  refine ⟨l.val, l.isLt, hl, ?_⟩
  by_contra hge'
  have hge'k : k ≤ (ps[l.val]'l.isLt).r := by omega
  -- every member of the group has rank ≥ k: a <k member is a C1 singleton,
  -- forcing l (same group) to coincide with it
  have hmem : ∀ i : Fin ps.length, σ.grp i = σ.grp ⟨l.val, l.isLt⟩ →
      k ≤ (ps[i]'i.isLt).r := by
    intro i hi
    by_contra hlt
    have hlt' : (ps[i]'i.isLt).r < k := by omega
    have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt' hle)
      ⟨l.val, l.isLt⟩ (hi.symm)
    have hEq : (⟨l.val, l.isLt⟩ : Fin ps.length) = i := Fin.ext hsingle
    subst hEq
    have hlt2 : (ps[l.val]'l.isLt).r < k := hlt'
    omega
  have hM1 := mergedEntry_ge_of_members_ge σ
    ⟨σ.grp l, by
      have h1 := σ.grp_le_grpMax l
      omega⟩ k hmem
  have hS1 := merged_normalize_rank_ge_k σ hle hquiet
    ⟨σ.grp l, by
      have h1 := σ.grp_le_grpMax l
      omega⟩ hM1
  -- c₁.rank j' = the dense rank at grp l ≥ k — contradiction
  have hA : (j':ℕ) < (normalize (mergeSlice ps σ)).length := by
    rw [← h_arity]; exact j'.isLt
  have hG : σ.grp l < (normalize (mergeSlice ps σ)).length := by
    have h1 := σ.grp_le_grpMax l
    have h2 := normalize_length (mergeSlice ps σ)
    have h3 := mergeSlice_length σ
    omega
  have hFinEq : (⟨(j':ℕ), hA⟩ : Fin (normalize (mergeSlice ps σ)).length)
      = (⟨σ.grp l, hG⟩ : Fin (normalize (mergeSlice ps σ)).length) :=
    Fin.ext hl.symm
  have hden : (c₁.rank j' : ℕ)
      = ((normalize (mergeSlice ps σ)).get ⟨σ.grp l, hG⟩).r :=
    (hc1_rank j').trans (congrArg
      (fun x => ((normalize (mergeSlice ps σ)).get x : PreEntry Q).r) hFinEq)
  have hS1' : k ≤ ((normalize (mergeSlice ps σ)).get ⟨σ.grp l, hG⟩).r :=
    hS1
  omega

/-- **The σ boundary slot facts (M4.4c δ-phase, the σ glue for B2).**  For
    every parent `q` of `p` with rank `< k`, the surviving slot `u` (at the
    merged slot of the surviving pruned entry of the step entry at
    `J ∈ [2p, 2p+1]`, nonempty) sits strictly left of `ψ q` and is
    window-minimal: every slot in `(u, ψ q)` has rank `≥ c₁.rank u`.  The
    order step is the mono+C1 right-anchored strictness at the `< k`
    survivor anchor of RC(q); the minimality is the member-window floor (the
    (ε) step-window bound via `prune_slice_rank_ge_between_slots`) lifted by
    M1 and the dense-order mirror. -/
lemma boundary_facts_σ_of_survivor_slot {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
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
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take J).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcnt⟩).r
      ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p:ℕ)+1)
    (q : Fin c.arity) (hpar_p : c.parent p = some q)
    (hq_k : (c.rank q : ℕ) < k) :
    u.val < (ψ q).val ∧
    (∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) := by
  set ps := step nba c x with hps_def
  set pr := prune ps with hpr_def
  set σK := stepMergeSpec nba c x σs hne with hσK_def
  -- lengths
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hc1_arity : c₁.arity = (mergeSlice pr.slice σK).length :=
    h_arityσ.trans (normalize_length _)
  -- the counts
  have hq21 : 2 * (q:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have h_p_lt_q : (p:ℕ) < (q:ℕ) := parent_right_of c hpar_p
  have hcnt_lt : ((ps.take J).filter (·.s.Nonempty)).length
      < ((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps J (2 * (q:ℕ)+1) hJ hq21 (by omega) hJne
  -- the survivor position of ps[J] and its bound
  obtain ⟨w, hw_len, -, hw_cnt⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have hwJlen : ((ps.take J).filter (·.s.Nonempty)).length
      < pr.slice.length := hw_cnt ▸ hw_len
  -- the RC(q) survivor anchor: the pruned entry at count(2q+1) has rank q
  obtain ⟨hcq, hcq_rank⟩ :=
    prune_survivor_rank_at_count nba c x k q hdom hq_k hq21
  have hanchor : ((prune ps).slice.get ⟨((ps.take (2 * (q:ℕ)+1)).filter
      (·.s.Nonempty)).length, hcq⟩).r < k :=
    lt_of_eq_of_lt hcq_rank hq_k
  -- (ψ q).val = grp count(2q+1)  (choose-form → count-form)
  have hrcq_s : (ps[2 * (q:ℕ)+1]'hq21).s = rightChild nba c q x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x q hq21)
  obtain ⟨ψq_idx, hψq_len, hψq_s, -⟩ :=
    rc_survives_position_exact nba c x k q hdom hq_k
  have hne_rcq : (ps[2 * (q:ℕ)+1]'hq21).s.Nonempty := by
    rw [hrcq_s, ← hψq_s]
    exact prune_keeps_nonempty ps _ (List.get_mem _ _)
  have hψq_cnt : (ψ q).val = σK.grp
      ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ := by
    have hψq := hψ_valσ q hq_k
    have hch := rc_survives_position nba c x k q hdom hq_k
    have hchoose_eq : hch.choose =
        ((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps (step_pairwise_disjoint nba c x)
        (2 * (q:ℕ)+1) hq21 hne_rcq hch.choose hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrcq_s.symm)
    have hFinEq : (⟨hch.choose, hch.choose_spec.choose⟩ : Fin pr.slice.length)
        = (⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩
            : Fin pr.slice.length) := Fin.ext hchoose_eq
    rw [hψq, hFinEq]
  -- the slot-map image equations (at the mergeSlotMapω level)
  have hωJ : mergeSlotMapω σK ((ps.take J).filter (·.s.Nonempty)).length
      = σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩ :=
    dite_eq_left hwJlen
  have hωq : mergeSlotMapω σK ((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length
      = σK.grp ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ :=
    dite_eq_left hcq
  -- the anchor's rank bound in the C1-usable (getElem) form
  have hanchor2 : (pr.slice[((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length]'hcq).r
      < pr.domRank := by
    have h1 : (pr.slice.get
        ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩).r < k :=
      hanchor
    have h3 : k ≤ pr.domRank := hdom
    simp only [List.get_eq_getElem] at h1 ⊢
    omega
  -- (δ) position order: u < ψ q (mono+C1 right-anchored strictness)
  have hnos : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      < σK.grp ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ := by
    have hmono := σK.mono ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩
      (Nat.le_of_lt hcnt_lt)
    by_contra hge
    have heq : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
        = σK.grp ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σK.lt_k_single
      ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ hanchor2
      ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩ heq
    have hsingle' : ((ps.take J).filter (·.s.Nonempty)).length
        = ((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length := hsingle
    omega
  have hu_lt : u.val < (ψ q).val := by
    rw [hslot_ω, hωJ, hψq_cnt]
    exact hnos
  refine ⟨hu_lt, ?_⟩
  -- (ζ) minimality via the member-window floor
  intro k' h1 h2
  -- k' ≤ grpMax, so it is some group's label
  have hk'le : (k':ℕ) ≤ σK.grpMax := by
    have h1' := k'.isLt
    have h2' := normalize_length (mergeSlice pr.slice σK)
    have h4 : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := h_arityσ
    omega
  obtain ⟨m', hm'⟩ := σK.grp_surj (k':ℕ) hk'le
  -- the slot facts in grp form (the raw order fact kept for the dense mirror)
  have h1raw : (u:ℕ) < (k':ℕ) := h1
  rw [hslot_ω, hωJ] at h1
  rw [hψq_cnt, ← hm'] at h2
  -- m' ∈ (count J, count(2q+1)) by monotonicity
  have hm'_gt : ((ps.take J).filter (·.s.Nonempty)).length < m'.val := by
    by_contra hle'
    have hmono := σK.mono m' ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle')
    rw [hm'] at hmono
    omega
  have hm'_lt : m'.val < ((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length := by
    by_contra hge2
    have hmono := σK.mono
      ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ m'
      (Nat.le_of_not_lt hge2)
    omega
  -- (ε) the step-window bound (pipeline-independent geometry)
  have hB_win := stepWindow_rank_ge nba c x hpar_p J hJp₁
  -- every member of k''s group lies in the window, so has rank ≥ rank p
  have hmem : ∀ i : Fin pr.slice.length, σK.grp i = (k':ℕ) →
      (c.rank p : ℕ) ≤ (pr.slice[i]'i.isLt).r := by
    intro i hi
    have hi1 : ((ps.take J).filter (·.s.Nonempty)).length < i.val := by
      by_contra hle2
      have hmono := σK.mono i
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle2)
      rw [hi] at hmono
      omega
    have hi2 : i.val < ((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length := by
      by_contra hge3
      have hmono := σK.mono
        ⟨((ps.take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ i
        (Nat.le_of_not_lt hge3)
      rw [hi] at hmono
      omega
    exact prune_slice_rank_ge_between_slots ps (step_pairwise_disjoint nba c x)
      (c.rank p : ℕ) J (2 * (q:ℕ)+1) hJ hq21 (by omega) hne_rcq hB_win
      i.val i.isLt hi1 hi2
  have hk'bound : (k':ℕ) < σK.grpMax + 1 := by omega
  have hubound : u.val < σK.grpMax + 1 := by
    have h1 := u.isLt
    have h2 := hc1_arity
    omega
  have hM1 : (c.rank p : ℕ)
      ≤ (mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σK ⟨k'.val, hk'bound⟩ (c.rank p : ℕ) hmem
  -- the merged value at u's slot is ≤ the survivor's pruned rank ≤ rank p
  have hu_grp : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩
      = u.val := hωJ.symm.trans hslot_ω.symm
  have hvu : (mergedEntry pr.slice σK ⟨u.val, hubound⟩).r
      ≤ (pr.slice.get
          ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩).r :=
    mergedEntry_rank_le_of_grp' σK
      ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩ ⟨u.val, hubound⟩
      hu_grp
  have hwr : (pr.slice.get ⟨((ps.take J).filter (·.s.Nonempty)).length, hwJlen⟩).r
      ≤ (c.rank p : ℕ) := hw_raw_r hwJlen
  -- the dense-order mirror at the merged slice
  have hv : (mergedEntry pr.slice σK ⟨u.val, hubound⟩).r
      ≤ (mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩).r := by omega
  have hAuM : u.val < (mergeSlice pr.slice σK).length := by omega
  have hAk'M : (k':ℕ) < (mergeSlice pr.slice σK).length := by omega
  have hgeU : (mergeSlice pr.slice σK)[u.val]'hAuM
      = mergedEntry pr.slice σK ⟨u.val, hubound⟩ :=
    mergeSlice_getElem σK ⟨u.val, hubound⟩ hAuM
  have hgeK : (mergeSlice pr.slice σK)[(k':ℕ)]'hAk'M
      = mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩ :=
    mergeSlice_getElem σK ⟨k'.val, hk'bound⟩ hAk'M
  have hv' : ((mergeSlice pr.slice σK)[u.val]'hAuM).r
      ≤ ((mergeSlice pr.slice σK)[(k':ℕ)]'hAk'M).r := by
    calc ((mergeSlice pr.slice σK)[u.val]'hAuM).r
        = (mergedEntry pr.slice σK ⟨u.val, hubound⟩).r := by rw [hgeU]
      _ ≤ (mergedEntry pr.slice σK ⟨k'.val, hk'bound⟩).r := hv
      _ = ((mergeSlice pr.slice σK)[(k':ℕ)]'hAk'M).r := by rw [hgeK]
  have hdense := normalize_dense_le_of_le u.val (k':ℕ)
    hAuM hAk'M (Nat.le_of_lt h1raw) hv'
  -- c₁.rank u = dense(u.val), c₁.rank k' = dense(k'.val)
  have hAu : u.val < (normalize (mergeSlice pr.slice σK)).length := by
    have hb := u.isLt
    have h2 := hc1_arity
    have h3 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hAk' : (k':ℕ) < (normalize (mergeSlice pr.slice σK)).length := by
    have hb := k'.isLt
    have h2 := hc1_arity
    have h3 := normalize_length (mergeSlice pr.slice σK)
    omega
  have hru : (c₁.rank u : ℕ) = ((normalize (mergeSlice pr.slice σK)).get
      ⟨u.val, hAu⟩).r := hc1_rank_nsσ u
  have hrk' : (c₁.rank k' : ℕ) = ((normalize (mergeSlice pr.slice σK)).get
      ⟨(k':ℕ), hAk'⟩).r := hc1_rank_nsσ k'
  rw [hru, hrk']
  exact hdense


/-- **The σ adapter for the ≥k seam master (M4.4c δ-phase).**  The ω-form
    `gek_seam_profileLEk` instantiated with the merge slot map and the
    merged-normalized display slice: the σ-count identifications come from
    the choose-form `hψ_valσ` plus `prune_slice_slot_eq_filter_count`, the
    `< k` prelude from `merged_prelude_of_lt_k` (C1 + M1 + S1 at the
    quiet-values fact), and the per-parent boundary facts from
    `boundary_facts_σ_of_survivor_slot`.  This is the form
    `step_profile_monoσ` consumes. -/
lemma boundary_facts_of_survivor_slot {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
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
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take J).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcnt⟩).r
      ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (σ)
      (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p:ℕ)+1)
    (q : Fin c.arity) (hpar_p : c.parent p = some q)
    (hq_k : (c.rank q : ℕ) < k) :
    u.val < (ψ q).val ∧
    (∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) := by
  -- lengths
  have hmg_len : (mergeSlice (prune (step nba c x)).slice σ).length = σ.grpMax + 1 :=
    mergeSlice_length σ
  have hc1_arity : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length :=
    h_arityσ.trans (normalize_length _)
  -- the counts
  have hq21 : 2 * (q:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have h_p_lt_q : (p:ℕ) < (q:ℕ) := parent_right_of c hpar_p
  have hcnt_lt : (((step nba c x).take J).filter (·.s.Nonempty)).length
      < (((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt (step nba c x) J (2 * (q:ℕ)+1) hJ hq21 (by omega) hJne
  -- the survivor position of (step nba c x)[J] and its bound
  obtain ⟨w, hw_len, -, hw_cnt⟩ :=
    prune_slice_getElem_of_nonempty (step nba c x) J hJ hJne
  have hwJlen : (((step nba c x).take J).filter (·.s.Nonempty)).length
      < (prune (step nba c x)).slice.length := hw_cnt ▸ hw_len
  -- the RC(q) survivor anchor: the pruned entry at count(2q+1) has rank q
  obtain ⟨hcq, hcq_rank⟩ :=
    prune_survivor_rank_at_count nba c x k q hdom hq_k hq21
  have hanchor : ((prune (step nba c x)).slice.get ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter
      (·.s.Nonempty)).length, hcq⟩).r < k :=
    lt_of_eq_of_lt hcq_rank hq_k
  -- (ψ q).val = grp count(2q+1)  (choose-form → count-form)
  have hrcq_s : ((step nba c x)[2 * (q:ℕ)+1]'hq21).s = rightChild nba c q x :=
    congrArg PreEntry.s (step_entry_rightChild nba c x q hq21)
  obtain ⟨ψq_idx, hψq_len, hψq_s, -⟩ :=
    rc_survives_position_exact nba c x k q hdom hq_k
  have hne_rcq : ((step nba c x)[2 * (q:ℕ)+1]'hq21).s.Nonempty := by
    rw [hrcq_s, ← hψq_s]
    exact prune_keeps_nonempty (step nba c x) _ (List.get_mem _ _)
  have hψq_cnt : (ψ q).val = σ.grp
      ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ := by
    have hψq := hψ_valσ q hq_k
    have hch := rc_survives_position nba c x k q hdom hq_k
    have hchoose_eq : hch.choose =
        (((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count (step nba c x) (step_pairwise_disjoint nba c x)
        (2 * (q:ℕ)+1) hq21 hne_rcq hch.choose hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrcq_s.symm)
    have hFinEq : (⟨hch.choose, hch.choose_spec.choose⟩ : Fin (prune (step nba c x)).slice.length)
        = (⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩
            : Fin (prune (step nba c x)).slice.length) := Fin.ext hchoose_eq
    rw [hψq, hFinEq]
  -- the slot-map image equations (at the mergeSlotMapω level)
  have hωJ : mergeSlotMapω σ (((step nba c x).take J).filter (·.s.Nonempty)).length
      = σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩ :=
    dite_eq_left hwJlen
  have hωq : mergeSlotMapω σ (((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length
      = σ.grp ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ :=
    dite_eq_left hcq
  -- the anchor's rank bound in the C1-usable (getElem) form
  have hanchor2 : ((prune (step nba c x)).slice[(((step nba c x).take (2 * (q:ℕ)+1)).filter
      (·.s.Nonempty)).length]'hcq).r
      < (prune (step nba c x)).domRank := by
    have h1 : ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩).r < k :=
      hanchor
    have h3 : k ≤ (prune (step nba c x)).domRank := hdom
    simp only [List.get_eq_getElem] at h1 ⊢
    omega
  -- (δ) position order: u < ψ q (mono+C1 right-anchored strictness)
  have hnos : σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩
      < σ.grp ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ := by
    have hmono := σ.mono ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩
      ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩
      (Nat.le_of_lt hcnt_lt)
    by_contra hge
    have heq : σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩
        = σ.grp ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ :=
      Nat.le_antisymm hmono (Nat.not_lt.mp hge)
    have hsingle := σ.lt_k_single
      ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ hanchor2
      ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩ heq
    have hsingle' : (((step nba c x).take J).filter (·.s.Nonempty)).length
        = (((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length := hsingle
    omega
  have hu_lt : u.val < (ψ q).val := by
    rw [hslot_ω, hωJ, hψq_cnt]
    exact hnos
  refine ⟨hu_lt, ?_⟩
  -- (ζ) minimality via the member-window floor
  intro k' h1 h2
  -- k' ≤ grpMax, so it is some group's label
  have hk'le : (k':ℕ) ≤ σ.grpMax := by
    have h1' := k'.isLt
    have h2' := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
    have h4 : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := h_arityσ
    omega
  obtain ⟨m', hm'⟩ := σ.grp_surj (k':ℕ) hk'le
  -- the slot facts in grp form (the raw order fact kept for the dense mirror)
  have h1raw : (u:ℕ) < (k':ℕ) := h1
  rw [hslot_ω, hωJ] at h1
  rw [hψq_cnt, ← hm'] at h2
  -- m' ∈ (count J, count(2q+1)) by monotonicity
  have hm'_gt : (((step nba c x).take J).filter (·.s.Nonempty)).length < m'.val := by
    by_contra hle'
    have hmono := σ.mono m' ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle')
    rw [hm'] at hmono
    omega
  have hm'_lt : m'.val < (((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length := by
    by_contra hge2
    have hmono := σ.mono
      ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ m'
      (Nat.le_of_not_lt hge2)
    omega
  -- (ε) the step-window bound (pipeline-independent geometry)
  have hB_win := stepWindow_rank_ge nba c x hpar_p J hJp₁
  -- every member of k''s group lies in the window, so has rank ≥ rank p
  have hmem : ∀ i : Fin (prune (step nba c x)).slice.length, σ.grp i = (k':ℕ) →
      (c.rank p : ℕ) ≤ ((prune (step nba c x)).slice[i]'i.isLt).r := by
    intro i hi
    have hi1 : (((step nba c x).take J).filter (·.s.Nonempty)).length < i.val := by
      by_contra hle2
      have hmono := σ.mono i
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle2)
      rw [hi] at hmono
      omega
    have hi2 : i.val < (((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length := by
      by_contra hge3
      have hmono := σ.mono
        ⟨(((step nba c x).take (2 * (q:ℕ)+1)).filter (·.s.Nonempty)).length, hcq⟩ i
        (Nat.le_of_not_lt hge3)
      rw [hi] at hmono
      omega
    exact prune_slice_rank_ge_between_slots (step nba c x) (step_pairwise_disjoint nba c x)
      (c.rank p : ℕ) J (2 * (q:ℕ)+1) hJ hq21 (by omega) hne_rcq hB_win
      i.val i.isLt hi1 hi2
  have hk'bound : (k':ℕ) < σ.grpMax + 1 := by omega
  have hubound : u.val < σ.grpMax + 1 := by
    have h1 := u.isLt
    have h2 := hc1_arity
    omega
  have hM1 : (c.rank p : ℕ)
      ≤ (mergedEntry (prune (step nba c x)).slice σ ⟨k'.val, hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σ ⟨k'.val, hk'bound⟩ (c.rank p : ℕ) hmem
  -- the merged value at u's slot is ≤ the survivor's pruned rank ≤ rank p
  have hu_grp : σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩
      = u.val := hωJ.symm.trans hslot_ω.symm
  have hvu : (mergedEntry (prune (step nba c x)).slice σ ⟨u.val, hubound⟩).r
      ≤ ((prune (step nba c x)).slice.get
          ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩).r :=
    mergedEntry_rank_le_of_grp' σ
      ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hwJlen⟩ ⟨u.val, hubound⟩
      hu_grp
  have hwr : ((prune (step nba c x)).slice.get ⟨(((step nba c x).take J).filter
      (·.s.Nonempty)).length, hwJlen⟩).r
      ≤ (c.rank p : ℕ) := hw_raw_r hwJlen
  -- the dense-order mirror at the merged slice
  have hv : (mergedEntry (prune (step nba c x)).slice σ ⟨u.val, hubound⟩).r
      ≤ (mergedEntry (prune (step nba c x)).slice σ ⟨k'.val, hk'bound⟩).r := by omega
  have hAuM : u.val < (mergeSlice (prune (step nba c x)).slice σ).length := by omega
  have hAk'M : (k':ℕ) < (mergeSlice (prune (step nba c x)).slice σ).length := by omega
  have hgeU : (mergeSlice (prune (step nba c x)).slice σ)[u.val]'hAuM
      = mergedEntry (prune (step nba c x)).slice σ ⟨u.val, hubound⟩ :=
    mergeSlice_getElem σ ⟨u.val, hubound⟩ hAuM
  have hgeK : (mergeSlice (prune (step nba c x)).slice σ)[(k':ℕ)]'hAk'M
      = mergedEntry (prune (step nba c x)).slice σ ⟨k'.val, hk'bound⟩ :=
    mergeSlice_getElem σ ⟨k'.val, hk'bound⟩ hAk'M
  have hv' : ((mergeSlice (prune (step nba c x)).slice σ)[u.val]'hAuM).r
      ≤ ((mergeSlice (prune (step nba c x)).slice σ)[(k':ℕ)]'hAk'M).r := by
    calc ((mergeSlice (prune (step nba c x)).slice σ)[u.val]'hAuM).r
        = (mergedEntry (prune (step nba c x)).slice σ ⟨u.val, hubound⟩).r := by rw [hgeU]
      _ ≤ (mergedEntry (prune (step nba c x)).slice σ ⟨k'.val, hk'bound⟩).r := hv
      _ = ((mergeSlice (prune (step nba c x)).slice σ)[(k':ℕ)]'hAk'M).r := by rw [hgeK]
  have hdense := normalize_dense_le_of_le u.val (k':ℕ)
    hAuM hAk'M (Nat.le_of_lt h1raw) hv'
  -- c₁.rank u = dense(u.val), c₁.rank k' = dense(k'.val)
  have hAu : u.val < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    have hb := u.isLt
    have h2 := hc1_arity
    have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
    omega
  have hAk' : (k':ℕ) < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
    have hb := k'.isLt
    have h2 := hc1_arity
    have h3 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
    omega
  have hru : (c₁.rank u : ℕ) = ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get
      ⟨u.val, hAu⟩).r := hc1_rank_nsσ u
  have hrk' : (c₁.rank k' : ℕ) = ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get
      ⟨(k':ℕ), hAk'⟩).r := hc1_rank_nsσ k'
  rw [hru, hrk']
  exact hdense


/-- **The σ adapter for the ≥k seam master (M4.4c δ-phase).**  The ω-form
    `gek_seam_profileLEk` instantiated with the merge slot map and the
    merged-normalized display slice: the σ-count identifications come from
    the choose-form `hψ_valσ` plus `prune_slice_slot_eq_filter_count`, the
    `< k` prelude from `merged_prelude_of_lt_k` (C1 + M1 + S1 at the
    quiet-values fact), and the per-parent boundary facts from
    `boundary_facts_σ_of_survivor_slot`.  This is the form
    `step_profile_monoσ` consumes. -/
lemma gek_seam_profileLEk_σ {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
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
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take J).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcnt⟩).r
      ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (stepMergeSpec nba c x σs hne)
      (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p:ℕ)+1) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  set ps := step nba c x with hps_def
  set pr := prune ps with hpr_def
  set σK := stepMergeSpec nba c x σs hne with hσK_def
  -- the display slice and its length chain (set-form atoms)
  have hAr : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := h_arityσ
  have hmg_len : (mergeSlice pr.slice σK).length = σK.grpMax + 1 :=
    mergeSlice_length σK
  have hArM : c₁.arity = (mergeSlice pr.slice σK).length :=
    hAr.trans (normalize_length _)
  -- the merged ranks are pairwise distinct (for the dense-rank bridge)
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σK h_inj)
  -- the dense-rank bound c₁.rank u ≤ c.rank p: u's slot is the σ(J) group,
  -- whose dense rank is ≤ its merged value ≤ the survivor's pruned rank
  have hcntJ : ((ps.take J).filter (·.s.Nonempty)).length < pr.slice.length := by
    obtain ⟨a, ha, -, hacnt⟩ := prune_slice_getElem_of_nonempty ps J hJ hJne
    rw [hacnt] at ha
    exact ha
  have hu_grp : u.val = σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length,
      hcntJ⟩ := by
    rw [hslot_ω]
    exact dite_eq_left hcntJ
  have hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ) := by
    have hGn : u.val < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := u.isLt
      omega
    have hGn' : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := hGn
      rw [hu_grp] at h1
      exact h1
    have hGM : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < (mergeSlice pr.slice σK).length := by
      have h1 := hGn'
      have h2 := normalize_length (mergeSlice pr.slice σK)
      omega
    have hGFin : σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < σK.grpMax + 1 := by
      have h1 := hmg_len
      omega
    have hFinEq : (⟨u.val, hGn⟩ : Fin (normalize (mergeSlice pr.slice σK)).length)
        = (⟨σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGn'⟩ :
            Fin (normalize (mergeSlice pr.slice σK)).length) := Fin.ext hu_grp
    have hget : ((normalize (mergeSlice pr.slice σK)).get ⟨u.val, hGn⟩ :
        PreEntry Q).r
        = ((normalize (mergeSlice pr.slice σK))[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r := by
      rw [congrArg (normalize (mergeSlice pr.slice σK)).get hFinEq,
        List.get_eq_getElem]
    have hdense : ((normalize (mergeSlice pr.slice σK))[σK.grp
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r
        ≤ ((mergeSlice pr.slice σK)[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r :=
      normalize_dense_rank_le (mergeSlice pr.slice σK)
        (σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩) hGM hmg_inj
    have hgeM : ((mergeSlice pr.slice σK)[σK.grp
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r
        = (mergedEntry pr.slice σK ⟨σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r :=
      congrArg (fun e => (e : PreEntry Q).r)
        (mergeSlice_getElem σK ⟨σK.grp ⟨((ps.take J).filter
          (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩ hGM)
    have hvv : (mergedEntry pr.slice σK ⟨σK.grp
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r
        ≤ (pr.slice.get
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩).r :=
      mergedEntry_rank_le_of_grp' σK
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩
        ⟨σK.grp ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩ rfl
    have hwr : (pr.slice.get
        ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩).r
        ≤ (c.rank p : ℕ) := hw_raw_r hcntJ
    calc (c₁.rank u : ℕ)
        = ((normalize (mergeSlice pr.slice σK)).get ⟨u.val, hGn⟩).r :=
          hc1_rank_nsσ u
      _ = ((normalize (mergeSlice pr.slice σK))[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r := hget
      _ ≤ ((mergeSlice pr.slice σK)[σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r := hdense
      _ = (mergedEntry pr.slice σK ⟨σK.grp
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r := hgeM
      _ ≤ (pr.slice.get
            ⟨((ps.take J).filter (·.s.Nonempty)).length, hcntJ⟩).r := hvv
      _ ≤ (c.rank p : ℕ) := hwr
  -- the slot map and its ω-bound
  have hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length →
      (mergeSlotMap σK hdom).ω m < c₁.arity := by
    intro m hm
    change mergeSlotMapω σK m < c₁.arity
    unfold mergeSlotMapω
    rw [dite_eq_left hm]
    have h1 := σK.grp_le_grpMax ⟨m, hm⟩
    omega
  -- the display-slice bridge pair
  have hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      ((normalize (mergeSlice pr.slice σK)).get
        ⟨(mergeSlotMap σK hdom).ω m, (by
          have h1 := hω_lt m hm
          have h2 : c₁.arity
              = (normalize (mergeSlice pr.slice σK)).length := hAr
          omega)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r := by
    intro m hm
    have hωm : (mergeSlotMap σK hdom).ω m = σK.grp ⟨m, hm⟩ := by
      change mergeSlotMapω σK m = σK.grp ⟨m, hm⟩
      unfold mergeSlotMapω
      rw [dite_eq_left hm]
    have hGb : (mergeSlotMap σK hdom).ω m
        < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := hω_lt m hm
      have h2 : c₁.arity = (normalize (mergeSlice pr.slice σK)).length := hAr
      omega
    have hG : σK.grp ⟨m, hm⟩ < (mergeSlice pr.slice σK).length := by
      have h1 := σK.grp_le_grpMax ⟨m, hm⟩
      have h2 := hmg_len
      omega
    have hGn : σK.grp ⟨m, hm⟩ < (normalize (mergeSlice pr.slice σK)).length := by
      have h1 := normalize_length (mergeSlice pr.slice σK)
      omega
    have hGFin : σK.grp ⟨m, hm⟩ < σK.grpMax + 1 := by
      have h1 := hmg_len
      omega
    have hFinEq : (⟨(mergeSlotMap σK hdom).ω m, hGb⟩ :
        Fin (normalize (mergeSlice pr.slice σK)).length)
        = (⟨σK.grp ⟨m, hm⟩, hGn⟩ :
            Fin (normalize (mergeSlice pr.slice σK)).length) := Fin.ext hωm
    have hget : ((normalize (mergeSlice pr.slice σK)).get
        ⟨(mergeSlotMap σK hdom).ω m, hGb⟩ : PreEntry Q).r
        = ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨m, hm⟩]'hGn).r := by
      rw [congrArg (normalize (mergeSlice pr.slice σK)).get hFinEq,
        List.get_eq_getElem]
    have hdense : ((normalize (mergeSlice pr.slice σK))[σK.grp ⟨m, hm⟩]'hGn).r
        ≤ ((mergeSlice pr.slice σK)[σK.grp ⟨m, hm⟩]'hG).r :=
      normalize_dense_rank_le (mergeSlice pr.slice σK) (σK.grp ⟨m, hm⟩) hG
        hmg_inj
    have hgeM : ((mergeSlice pr.slice σK)[σK.grp ⟨m, hm⟩]'hG).r
        = (mergedEntry pr.slice σK ⟨σK.grp ⟨m, hm⟩, hGFin⟩).r :=
      congrArg (fun e => (e : PreEntry Q).r)
        (mergeSlice_getElem σK ⟨σK.grp ⟨m, hm⟩, hGFin⟩ hG)
    have hvv : (mergedEntry pr.slice σK ⟨σK.grp ⟨m, hm⟩, hGFin⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r :=
      mergedEntry_rank_le_of_grp' σK ⟨m, hm⟩ ⟨σK.grp ⟨m, hm⟩, hGFin⟩ rfl
    exact le_of_eq_of_le hget (Nat.le_trans hdense (le_of_eq_of_le hgeM hvv))
  -- the σ prelude
  have hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (step nba c x)).slice.length),
        (mergeSlotMap σK hdom).ω l = (j' : ℕ) ∧
        ((prune (step nba c x)).slice.get ⟨l, hl⟩).r < k := by
    intro j' hj'k
    obtain ⟨l, hl, hgrp, hrank⟩ :=
      merged_prelude_of_lt_k σK hdom hquietσ c₁ hAr hc1_rank_nsσ j' hj'k
    refine ⟨l, hl, ?_, ?_⟩
    · change mergeSlotMapω σK l = (j':ℕ)
      unfold mergeSlotMapω
      rw [dite_eq_left hl]
      exact hgrp
    · exact hrank
  -- the ψ-image identifications (choose-form → count-form → slot-map form)
  have hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (mergeSlotMap σK hdom).ω
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length := by
    intro j' _hjk'
    have hj21 : 2 * (j':ℕ)+1 < (step nba c x).length := by
      rw [step_length nba c x]; omega
    have hrc_s : ((step nba c x)[2 * (j':ℕ)+1]'hj21).s = rightChild nba c j' x :=
      congrArg PreEntry.s (step_entry_rightChild nba c x j' hj21)
    obtain ⟨idx, hidx, hs, -⟩ := rc_survives_position_exact nba c x k j' hdom _hjk'
    have hne : ((step nba c x)[2 * (j':ℕ)+1]'hj21).s.Nonempty := by
      rw [hrc_s, ← hs]
      exact prune_keeps_nonempty (step nba c x) _ (List.get_mem _ _)
    have hch := rc_survives_position nba c x k j' hdom _hjk'
    have hchoose_eq : hch.choose =
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count (step nba c x)
        (step_pairwise_disjoint nba c x) (2 * (j':ℕ)+1) hj21 hne hch.choose
        hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrc_s.symm)
    have hcntlen : (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length := hchoose_eq ▸ hch.choose_spec.choose
    have hFinEq : (⟨hch.choose, hch.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)
        = (⟨(((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length,
            hcntlen⟩ : Fin (prune (step nba c x)).slice.length) :=
      Fin.ext hchoose_eq
    change (ψ j').val = mergeSlotMapω σK _
    unfold mergeSlotMapω
    rw [hψ_valσ j' _hjk', hFinEq, dite_eq_left hcntlen]
  -- the per-parent boundary facts
  have hu_lt_ψ : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      u.val < (ψ q).val :=
    fun q hpar hq_k =>
      (boundary_facts_σ_of_survivor_slot nba c c₁ x k p u J hdom σs hne
        h_arityσ hc1_rank_nsσ ψ hψ_valσ hw_raw_r hslot_ω hJ hJne hJp₁ hJp₂
        q hpar hq_k).1
  have hmin_window : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      ∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ) :=
    fun q hpar hq_k =>
      (boundary_facts_σ_of_survivor_slot nba c c₁ x k p u J hdom σs hne
        h_arityσ hc1_rank_nsσ ψ hψ_valσ hw_raw_r hslot_ω hJ hJne hJp₁ hJp₂
        q hpar hq_k).2
  exact gek_seam_profileLEk nba c c₁ x k p u J hdom h_inj
    (mergeSlotMap σK hdom) hω_lt
    (normalize (mergeSlice pr.slice σK)) h_arityσ hc1_rank_nsσ hD_le
    ψ hψ_rank hψ_parent h_parent_stays hclassify hge hge₁ hle₁
    hpre_lt_k hslot_ω hψ_img hu_lt_ψ hmin_window hJ hJne hJp₁ hJp₂


lemma gek_seam_profileLEk_spec {poolSize poolSize₁ : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (c₁ : Component Q poolSize₁) (x : Symbol) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity) (J : ℕ)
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
    (hge : k ≤ (c.rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hw_raw_r : ∀ (hcnt : (((step nba c x).take J).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcnt⟩).r
      ≤ (c.rank p : ℕ))
    (hslot_ω : u.val = mergeSlotMapω (σ)
      (((step nba c x).take J).filter (·.s.Nonempty)).length)
    (hJ : J < (step nba c x).length)
    (hJne : ((step nba c x)[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p:ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p:ℕ)+1) :
    profileLEk k (rankProfile c₁ u) (rankProfile c p) := by
  -- the display slice and its length chain (set-form atoms)
  have hAr : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := h_arityσ
  have hmg_len : (mergeSlice (prune (step nba c x)).slice σ).length = σ.grpMax + 1 :=
    mergeSlice_length σ
  have hArM : c₁.arity = (mergeSlice (prune (step nba c x)).slice σ).length :=
    hAr.trans (normalize_length _)
  -- the merged ranks are pairwise distinct (for the dense-rank bridge)
  have hmg_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup σ h_inj)
  -- the dense-rank bound c₁.rank u ≤ c.rank p: u's slot is the σ(J) group,
  -- whose dense rank is ≤ its merged value ≤ the survivor's pruned rank
  have hcntJ : (((step nba c x).take J).filter (·.s.Nonempty)).length < (prune (step nba c
      x)).slice.length := by
    obtain ⟨a, ha, -, hacnt⟩ := prune_slice_getElem_of_nonempty (step nba c x) J hJ hJne
    rw [hacnt] at ha
    exact ha
  have hu_grp : u.val = σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length,
      hcntJ⟩ := by
    rw [hslot_ω]
    exact dite_eq_left hcntJ
  have hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ) := by
    have hGn : u.val < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
      have h1 := u.isLt
      omega
    have hGn' : σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
      have h1 := hGn
      rw [hu_grp] at h1
      exact h1
    have hGM : σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < (mergeSlice (prune (step nba c x)).slice σ).length := by
      have h1 := hGn'
      have h2 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      omega
    have hGFin : σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩
        < σ.grpMax + 1 := by
      have h1 := hmg_len
      omega
    have hFinEq : (⟨u.val, hGn⟩ : Fin (normalize (mergeSlice (prune (step nba c x)).slice
        σ)).length)
        = (⟨σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGn'⟩ :
            Fin (normalize (mergeSlice (prune (step nba c x)).slice σ)).length) := Fin.ext hu_grp
    have hget : ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get ⟨u.val, hGn⟩ :
        PreEntry Q).r
        = ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r := by
      rw [congrArg (normalize (mergeSlice (prune (step nba c x)).slice σ)).get hFinEq,
        List.get_eq_getElem]
    have hdense : ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r
        ≤ ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r :=
      normalize_dense_rank_le (mergeSlice (prune (step nba c x)).slice σ)
        (σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩) hGM hmg_inj
    have hgeM : ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r
        = (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r :=
      congrArg (fun e => (e : PreEntry Q).r)
        (mergeSlice_getElem σ ⟨σ.grp ⟨(((step nba c x).take J).filter
          (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩ hGM)
    have hvv : (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r
        ≤ ((prune (step nba c x)).slice.get
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩).r :=
      mergedEntry_rank_le_of_grp' σ
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩
        ⟨σ.grp ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩ rfl
    have hwr : ((prune (step nba c x)).slice.get
        ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩).r
        ≤ (c.rank p : ℕ) := hw_raw_r hcntJ
    calc (c₁.rank u : ℕ)
        = ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get ⟨u.val, hGn⟩).r :=
          hc1_rank_nsσ u
      _ = ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGn').r := hget
      _ ≤ ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩]'hGM).r := hdense
      _ = (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩, hGFin⟩).r := hgeM
      _ ≤ ((prune (step nba c x)).slice.get
            ⟨(((step nba c x).take J).filter (·.s.Nonempty)).length, hcntJ⟩).r := hvv
      _ ≤ (c.rank p : ℕ) := hwr
  -- the slot map and its ω-bound
  have hω_lt : ∀ m : ℕ, m < (prune (step nba c x)).slice.length →
      (mergeSlotMap σ hdom).ω m < c₁.arity := by
    intro m hm
    change mergeSlotMapω σ m < c₁.arity
    unfold mergeSlotMapω
    rw [dite_eq_left hm]
    have h1 := σ.grp_le_grpMax ⟨m, hm⟩
    omega
  -- the display-slice bridge pair
  have hD_le : ∀ (m : ℕ) (hm : m < (prune (step nba c x)).slice.length),
      ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get
        ⟨(mergeSlotMap σ hdom).ω m, (by
          have h1 := hω_lt m hm
          have h2 : c₁.arity
              = (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := hAr
          omega)⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r := by
    intro m hm
    have hωm : (mergeSlotMap σ hdom).ω m = σ.grp ⟨m, hm⟩ := by
      change mergeSlotMapω σ m = σ.grp ⟨m, hm⟩
      unfold mergeSlotMapω
      rw [dite_eq_left hm]
    have hGb : (mergeSlotMap σ hdom).ω m
        < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
      have h1 := hω_lt m hm
      have h2 : c₁.arity = (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := hAr
      omega
    have hG : σ.grp ⟨m, hm⟩ < (mergeSlice (prune (step nba c x)).slice σ).length := by
      have h1 := σ.grp_le_grpMax ⟨m, hm⟩
      have h2 := hmg_len
      omega
    have hGn : σ.grp ⟨m, hm⟩ < (normalize (mergeSlice (prune (step nba c x)).slice σ)).length := by
      have h1 := normalize_length (mergeSlice (prune (step nba c x)).slice σ)
      omega
    have hGFin : σ.grp ⟨m, hm⟩ < σ.grpMax + 1 := by
      have h1 := hmg_len
      omega
    have hFinEq : (⟨(mergeSlotMap σ hdom).ω m, hGb⟩ :
        Fin (normalize (mergeSlice (prune (step nba c x)).slice σ)).length)
        = (⟨σ.grp ⟨m, hm⟩, hGn⟩ :
            Fin (normalize (mergeSlice (prune (step nba c x)).slice σ)).length) := Fin.ext hωm
    have hget : ((normalize (mergeSlice (prune (step nba c x)).slice σ)).get
        ⟨(mergeSlotMap σ hdom).ω m, hGb⟩ : PreEntry Q).r
        = ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp ⟨m, hm⟩]'hGn).r := by
      rw [congrArg (normalize (mergeSlice (prune (step nba c x)).slice σ)).get hFinEq,
        List.get_eq_getElem]
    have hdense : ((normalize (mergeSlice (prune (step nba c x)).slice σ))[σ.grp ⟨m, hm⟩]'hGn).r
        ≤ ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp ⟨m, hm⟩]'hG).r :=
      normalize_dense_rank_le (mergeSlice (prune (step nba c x)).slice σ) (σ.grp ⟨m, hm⟩) hG
        hmg_inj
    have hgeM : ((mergeSlice (prune (step nba c x)).slice σ)[σ.grp ⟨m, hm⟩]'hG).r
        = (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨m, hm⟩, hGFin⟩).r :=
      congrArg (fun e => (e : PreEntry Q).r)
        (mergeSlice_getElem σ ⟨σ.grp ⟨m, hm⟩, hGFin⟩ hG)
    have hvv : (mergedEntry (prune (step nba c x)).slice σ ⟨σ.grp ⟨m, hm⟩, hGFin⟩).r
        ≤ ((prune (step nba c x)).slice[m]'hm).r :=
      mergedEntry_rank_le_of_grp' σ ⟨m, hm⟩ ⟨σ.grp ⟨m, hm⟩, hGFin⟩ rfl
    exact le_of_eq_of_le hget (Nat.le_trans hdense (le_of_eq_of_le hgeM hvv))
  -- the σ prelude
  have hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (step nba c x)).slice.length),
        (mergeSlotMap σ hdom).ω l = (j' : ℕ) ∧
        ((prune (step nba c x)).slice.get ⟨l, hl⟩).r < k := by
    intro j' hj'k
    obtain ⟨l, hl, hgrp, hrank⟩ :=
      merged_prelude_of_lt_k σ hdom hquietσ c₁ hAr hc1_rank_nsσ j' hj'k
    refine ⟨l, hl, ?_, ?_⟩
    · change mergeSlotMapω σ l = (j':ℕ)
      unfold mergeSlotMapω
      rw [dite_eq_left hl]
      exact hgrp
    · exact hrank
  -- the ψ-image identifications (choose-form → count-form → slot-map form)
  have hψ_img : ∀ j' (_hjk' : (c.rank j' : ℕ) < k),
      (ψ j').val = (mergeSlotMap σ hdom).ω
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length := by
    intro j' _hjk'
    have hj21 : 2 * (j':ℕ)+1 < (step nba c x).length := by
      rw [step_length nba c x]; omega
    have hrc_s : ((step nba c x)[2 * (j':ℕ)+1]'hj21).s = rightChild nba c j' x :=
      congrArg PreEntry.s (step_entry_rightChild nba c x j' hj21)
    obtain ⟨idx, hidx, hs, -⟩ := rc_survives_position_exact nba c x k j' hdom _hjk'
    have hne : ((step nba c x)[2 * (j':ℕ)+1]'hj21).s.Nonempty := by
      rw [hrc_s, ← hs]
      exact prune_keeps_nonempty (step nba c x) _ (List.get_mem _ _)
    have hch := rc_survives_position nba c x k j' hdom _hjk'
    have hchoose_eq : hch.choose =
        (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count (step nba c x)
        (step_pairwise_disjoint nba c x) (2 * (j':ℕ)+1) hj21 hne hch.choose
        hch.choose_spec.choose
        ((hch.choose_spec.choose_spec.1).trans hrc_s.symm)
    have hcntlen : (((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length
        < (prune (step nba c x)).slice.length := hchoose_eq ▸ hch.choose_spec.choose
    have hFinEq : (⟨hch.choose, hch.choose_spec.choose⟩ :
        Fin (prune (step nba c x)).slice.length)
        = (⟨(((step nba c x).take (2 * (j':ℕ)+1)).filter (·.s.Nonempty)).length,
            hcntlen⟩ : Fin (prune (step nba c x)).slice.length) :=
      Fin.ext hchoose_eq
    change (ψ j').val = mergeSlotMapω σ _
    unfold mergeSlotMapω
    rw [hψ_valσ j' _hjk', hFinEq, dite_eq_left hcntlen]
  -- the per-parent boundary facts
  have hu_lt_ψ : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      u.val < (ψ q).val :=
    fun q hpar hq_k =>
      (boundary_facts_of_survivor_slot nba c c₁ x k p u J hdom σ
        h_arityσ hc1_rank_nsσ ψ hψ_valσ hw_raw_r hslot_ω hJ hJne hJp₁ hJp₂
        q hpar hq_k).1
  have hmin_window : ∀ q : Fin c.arity, c.parent p = some q → (c.rank q : ℕ) < k →
      ∀ k' : Fin c₁.arity, (u:ℕ) < (k':ℕ) → (k':ℕ) < (ψ q).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ) :=
    fun q hpar hq_k =>
      (boundary_facts_of_survivor_slot nba c c₁ x k p u J hdom σ
        h_arityσ hc1_rank_nsσ ψ hψ_valσ hw_raw_r hslot_ω hJ hJne hJp₁ hJp₂
        q hpar hq_k).2
  exact gek_seam_profileLEk nba c c₁ x k p u J hdom h_inj
    (mergeSlotMap σ hdom) hω_lt
    (normalize (mergeSlice (prune (step nba c x)).slice σ)) h_arityσ hc1_rank_nsσ hD_le
    ψ hψ_rank hψ_parent h_parent_stays hclassify hge hge₁ hle₁
    hpre_lt_k hslot_ω hψ_img hu_lt_ψ hmin_window hJ hJne hJp₁ hJp₂


end LeanNbadet.Determinize.Soundness
