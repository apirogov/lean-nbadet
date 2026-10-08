/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Preservation

/-!
# Merge and survivor helpers

## Contents
- Merged-rank floors (`mergedEntry_ge_of_members_ge`, `normalize_dense_le_of_le`,
  `merged_normalize_rank_ge_k(_of_group_ge)`).
- The `SlotMap` bundle and `idSlotMap`.
- RC-survivor positions (`rc_survives_position_exact`, `rc_survives_position`)
  and survivor slot/count identifications (`prune_slice_slot_eq_filter_count`,
  `prune_slice_slot_eq_of_shared_mem`).
- Pairwise disjointness and set-injectivity of pruned slices.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical

attribute [local instance] Classical.propDecidable

/-- **Filter-length monotonicity under a pointwise implication** (the
    counting primitive for the dense-order mirror). -/
private lemma filter_length_le_of_imp {α : Type*} (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) (l : List α) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hp : p a = true
    · have hq : q a = true := h a hp
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq, List.length_cons,
        List.length_cons]
      exact Nat.succ_le_succ ih
    · by_cases hq : q a = true
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos hq, List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg hq]
        exact ih

/-- **Filter-length additivity for disjoint predicates** (the counting
    primitive for the dense-order mirror's strict case). -/
private lemma filter_or_length {α : Type*} (p q : α → Bool)
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) (l : List α) :
    (l.filter (fun x => p x || q x)).length
      = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a with
    | true =>
      cases hqa : q a with
      | true => exact absurd ⟨hpa, hqa⟩ (hdisj a)
      | false =>
        have hor : (p a || q a) = true := by simp [hpa]
        have hnq : ¬ (q a = true) := by rw [hqa]; simp
        rw [List.filter_cons, ite_eq_left hor, List.filter_cons, ite_eq_left hpa,
          List.filter_cons, ite_eq_right hnq]
        simp only [List.length_cons]
        rw [ih]
        omega
    | false =>
      cases hqa : q a with
      | true =>
        have hor : (p a || q a) = true := by simp [hqa]
        have hnp : ¬ (p a = true) := by rw [hpa]; simp
        rw [List.filter_cons, ite_eq_left hor, List.filter_cons, ite_eq_right hnp,
          List.filter_cons, ite_eq_left hqa]
        simp only [List.length_cons]
        rw [ih]
        omega
      | false =>
        have hor : ¬ ((p a || q a) = true) := by simp [hpa, hqa]
        have hnp : ¬ (p a = true) := by rw [hpa]; simp
        have hnq : ¬ (q a = true) := by rw [hqa]; simp
        rw [List.filter_cons, ite_eq_right hor, List.filter_cons, ite_eq_right hnp,
          List.filter_cons, ite_eq_right hnq, ih]

/-- **The merged-value bound by the member ranks (M4.4c δ-phase M1, the
    strategy-free core):** if every member of group `j'` has rank `≥ B`, then
    the merged value (the sInf of the member ranks) is `≥ B`. -/
lemma mergedEntry_ge_of_members_ge {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j' : Fin (σ.grpMax + 1)) (B : ℕ)
    (h : ∀ i : Fin ps.length, σ.grp i = (j' : ℕ) → B ≤ (ps[i]'i.isLt).r) :
    B ≤ (mergedEntry ps σ j').r := by
  unfold mergedEntry
  have hmem : ∀ x ∈ {x | ∃ i : Fin ps.length, σ.grp i = (j' : ℕ) ∧
      (ps[i]'i.isLt).r = x}, B ≤ x := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [← hx]; exact h i hi
  have hne : {x | ∃ i : Fin ps.length, σ.grp i = (j' : ℕ) ∧
      (ps[i]'i.isLt).r = x}.Nonempty := by
    obtain ⟨i, hi⟩ := MergeSpec.grp_surj σ (j' : ℕ) (Nat.lt_succ_iff.mp j'.isLt)
    exact ⟨(ps[i]'i.isLt).r, i, hi, rfl⟩
  exact le_csInf hne hmem

/-- **The dense-order mirror (M4.4c δ-phase, the σ-side ζ-minimality core):**
    in any slice, an earlier position with a smaller-or-equal value has a
    smaller-or-equal dense rank (the tie term is position-monotone). -/
lemma normalize_dense_le_of_le {ps : PreSlice Q}
        (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i ≤ j)
    (hv : (ps[i]'hi).r ≤ (ps[j]'hj).r) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≤
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  classical
  -- the below-count grows with the threshold
  have hbelow : (ps.filter (fun e => e.r < (ps[i]'hi).r)).length ≤
      (ps.filter (fun e => e.r < (ps[j]'hj).r)).length := by
    refine filter_length_le_of_imp _ _ (fun e he => ?_) ps
    have h1 : e.r < (ps[i]'hi).r := by simpa using he
    simpa using Nat.lt_of_lt_of_le h1 hv
  -- the tie term is position-monotone (take i ⊆ take j)
  have htake : (ps.take i).Sublist (ps.take j) := by
    have h1 : ps.take i = (ps.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [h1]
    exact List.take_sublist _ _
  by_cases heq : (ps[i]'hi).r = (ps[j]'hj).r
  · -- equal values: the tie term is position-monotone (take i ⊆ take j)
    have htake : ps.take i = (ps.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    have hsub : (ps.take i).Sublist (ps.take j) := by
      rw [htake]; exact List.take_sublist i (ps.take j)
    have htie : ((ps.take i).filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        ((ps.take j).filter (fun e => e.r = (ps[i]'hi).r)).length :=
      List.Sublist.length_le (List.Sublist.filter _ hsub)
    have hD : ((ps.take j).filter (fun e => e.r = (ps[j]'hj).r)).length
        = ((ps.take j).filter (fun e => e.r = (ps[i]'hi).r)).length := by
      rw [heq]
    simp only [normalize, List.getElem_mapIdx]
    omega
  · -- strictly smaller: the below-vj class contains the below-vi class
    -- and all rank-=(vi) entries, in particular the tie entries of i
    have hvlt : (ps[i]'hi).r < (ps[j]'hj).r := Nat.lt_of_le_of_ne hv heq
    have hkey : (ps.filter (fun e => e.r < (ps[i]'hi).r)).length
        + (ps.filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        (ps.filter (fun e => e.r < (ps[j]'hj).r)).length := by
      have hsplit : (ps.filter (fun e => decide (e.r < (ps[i]'hi).r)
            || decide (e.r = (ps[i]'hi).r))).length
          = (ps.filter (fun e => decide (e.r < (ps[i]'hi).r))).length
            + (ps.filter (fun e => decide (e.r = (ps[i]'hi).r))).length :=
        filter_or_length (fun e => decide (e.r < (ps[i]'hi).r))
          (fun e => decide (e.r = (ps[i]'hi).r))
          (fun e h => by
            simp at h
            omega) ps
      have himp : (ps.filter (fun e => decide (e.r < (ps[i]'hi).r)
            || decide (e.r = (ps[i]'hi).r))).length ≤
          (ps.filter (fun e => decide (e.r < (ps[j]'hj).r))).length :=
        filter_length_le_of_imp
          (fun e => decide (e.r < (ps[i]'hi).r) || decide (e.r = (ps[i]'hi).r))
          (fun e => decide (e.r < (ps[j]'hj).r))
          (fun e he => by
            simp only [Bool.or_eq_true, decide_eq_true_iff] at he ⊢
            omega) ps
      omega
    have hB : ((ps.take i).filter (fun e => e.r = (ps[i]'hi).r)).length ≤
        (ps.filter (fun e => e.r = (ps[i]'hi).r)).length :=
      List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist i ps))
    simp only [normalize, List.getElem_mapIdx]
    omega

/-- **The slot map (M4.4c δ-phase, the thesis's position-shift abstraction):**
    a map from pruned positions to component slots that never goes backwards
    and never skips a `< k` entry — everything the seam proofs consume about
    the identity count (ω = id) and the merge slot map (ω = grp). -/
structure SlotMap (ps : PreSlice Q) (k : ℕ) where
  /-- the map itself -/
  ω : ℕ → ℕ
  /-- monotone: never goes backwards -/
  mono : ∀ a b : ℕ, a ≤ b → ω a ≤ ω b
  /-- no-skip: a `< k` entry's slot is not passed over by a later position's
      slot -/
  noskip : ∀ (b : Fin ps.length) (c : ℕ), (b : ℕ) < c → c < ps.length →
    ((ps[b]'b.isLt).r < k) → ω b < ω c
  /-- right-anchored strictness: no earlier slot reaches a `< k` entry's slot
      (monotone + the C1 singleton at the `< k` entry) -/
  noskip_at : ∀ (b : Fin ps.length) (c : Fin ps.length), (b : ℕ) < (c : ℕ) →
    ((ps[c]'c.isLt).r < k) → ω b < ω c

/-- The identity slot map (the Muller–Schupp pipeline): every position maps
    to itself. -/
def idSlotMap (ps : PreSlice Q) (k : ℕ) : SlotMap ps k where
  ω := fun a => a
  mono := fun _ _ h => h
  noskip := by
    intro b c hbc _ _; exact hbc
  noskip_at := by
    intro b c hbc _; exact hbc

/-- **The merge slot map IS a slot map (M4.4c δ-phase, the σ instantiation):**
    `grp` is monotone (`MergeSpec.mono`) and never skips a `< k` entry — the
    entry sits in its C1 singleton group, so any later position's group label
    is strictly larger.  The map is totalized by saturating at `grpMax` for
    out-of-range arguments (never consumed — the seam proofs only apply `ω`
    to in-range positions). -/
noncomputable def mergeSlotMapω {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (a : ℕ) : ℕ :=
  if h : a < ps.length then σ.grp ⟨a, h⟩ else σ.grpMax

/-- The slot of each pruned position after the merge: `mergeSlotMapω` bundled
    with its monotonicity (a `SlotMap`). -/
noncomputable def mergeSlotMap {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) : SlotMap ps k where
  ω := mergeSlotMapω σ
  mono := by
    intro a b hab
    unfold mergeSlotMapω
    by_cases hA : a < ps.length
    · by_cases hB : b < ps.length
      · have hAB : a < ps.length := Nat.lt_of_le_of_lt hab hB
        rw [dite_eq_left hA, dite_eq_left hB]
        exact σ.mono ⟨a, hA⟩ ⟨b, hB⟩ hab
      · rw [dite_eq_left hA, dite_eq_right hB]
        have hle := σ.grp_le_grpMax ⟨a, hA⟩
        omega
    · by_cases hB : b < ps.length
      · rw [dite_eq_right hA, dite_eq_left hB]
        omega
      · rw [dite_eq_right hA, dite_eq_right hB]
  noskip := by
    intro b c hbc hcl hlt
    unfold mergeSlotMapω
    have hB : (b : ℕ) < ps.length := b.isLt
    have hC : (c : ℕ) < ps.length := hcl
    rw [dite_eq_left hB, dite_eq_left hC]
    have hlt' : (ps[b]'b.isLt).r < k := hlt
    -- b's group is a singleton: any position with the same label is b itself
    have hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp b → (i : ℕ) = (b : ℕ) :=
      σ.lt_k_single b (Nat.lt_of_lt_of_le hlt' hle)
    by_contra hge
    have hle : σ.grp ⟨c, hC⟩ ≤ σ.grp b := Nat.not_lt.mp hge
    have hmono : σ.grp b ≤ σ.grp ⟨c, hC⟩ := by
      have hbc' : (b : ℕ) ≤ ((⟨c, hC⟩ : Fin ps.length) : ℕ) :=
        Nat.le_of_lt hbc
      exact σ.mono b ⟨c, hC⟩ hbc'
    have heq : σ.grp ⟨c, hC⟩ = σ.grp b := Nat.le_antisymm hle hmono
    have hcb : (⟨c, hC⟩ : Fin ps.length) = b := Fin.ext (hsingle ⟨c, hC⟩ heq)
    have : (c : ℕ) = (b : ℕ) := congrArg Fin.val hcb
    omega
  noskip_at := by
    intro b c hbc hlt
    unfold mergeSlotMapω
    rw [dite_eq_left b.isLt, dite_eq_left c.isLt]
    have hmonoL : σ.grp ⟨(b : ℕ), b.isLt⟩ ≤ σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      σ.mono ⟨(b : ℕ), b.isLt⟩ ⟨(c : ℕ), c.isLt⟩ (Nat.le_of_lt hbc)
    by_contra hge
    have heq : σ.grp ⟨(b : ℕ), b.isLt⟩ = σ.grp ⟨(c : ℕ), c.isLt⟩ :=
      Nat.le_antisymm hmonoL (Nat.not_lt.mp hge)
    have hEq : (↑b : ℕ) = (↑c : ℕ) :=
      σ.lt_k_single ⟨(c : ℕ), c.isLt⟩ (Nat.lt_of_lt_of_le hlt hle)
        ⟨(b : ℕ), b.isLt⟩ heq
    omega

/-- **The σ seam floor (M4.4c δ-phase S1):** if every value `v < k` occurs
    as a pruned rank (the quiet-values fact) and the merged entry at group
    `j'` has value `≥ k`, then the dense rank of the merged-normalized slice
    at `j'` is `≥ k` — the `< k` positions sit in singleton groups (C1), so
    their values survive the merge as `k` distinct merged values strictly
    below the slot's value; the tie term of the dense reranking only adds
    (`normalize_rank_ge_count`, duplicate-tolerant). -/
lemma merged_normalize_rank_ge_k {ps : PreSlice Q} {k K : ℕ}
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (j' : Fin (σ.grpMax + 1))
    (hval : k ≤ (mergedEntry ps σ j').r) :
    k ≤ ((normalize (mergeSlice ps σ))[(j' : ℕ)]'
      (by rw [normalize_length, mergeSlice_length]; exact j'.isLt)).r := by
  classical
  -- (1) every v < k occurs as a merged rank: its pruned position l has
  -- rank v < k, so l's group is a singleton (C1) whose merged value is v.
  have hquietM : ∀ v : ℕ, v < k → v ∈ (mergeSlice ps σ).map (·.r) := by
    intro v hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp (hquiet v hv)
    obtain ⟨l, hl_len, hl_eq⟩ := List.mem_iff_getElem.mp he'_mem
    have hlt : (ps[l]'hl_len).r < k := by rw [hl_eq]; omega
    have hget := mergeSlice_get_of_lt_k σ hle (⟨l, hl_len⟩ : Fin ps.length) hlt
    refine List.mem_map.mpr ⟨(mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩]'
      (mergeSlotOf σ ⟨l, hl_len⟩).isLt, List.getElem_mem _, ?_⟩
    · rw [hget]
      change (ps[l]'hl_len).r = v
      rw [hl_eq, he'_r]
  -- (2) the value at j' in the merged slice is the merged entry's value.
  have hz : (j' : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]; exact j'.isLt
  have hval' : k ≤ ((mergeSlice ps σ)[(j' : ℕ)]'hz).r := by
    rw [mergeSlice_getElem σ j' hz]; exact hval
  -- (3) the pigeonhole at the merged slice + the ≥-count bound.
  have h_len := filter_below_length_ge_of_quiet (mergeSlice ps σ) k j'.val hz
    hquietM hval'
  have h_ge := normalize_rank_ge_count (mergeSlice ps σ) j'.val hz
  exact Nat.le_trans h_len h_ge

/-- **The group floor lifts (M4.4c δ-phase):** if the position `m` has rank
    `≥ k`, then the merged-normalized rank at its group is `≥ k` — every
    other member has rank `≥ k` (a `< k` member would be a C1 singleton,
    forcing it to be `m`), so M1 gives the merged value `≥ k` and S1 gives
    the dense rank.  This is the per-site glue for the σ survivor floor. -/
lemma merged_normalize_rank_ge_k_of_group_ge {ps : PreSlice Q} {k K : ℕ}
    (σ : MergeSpec ps K) (hle : k ≤ K)
    (hquiet : ∀ v : ℕ, v < k → v ∈ ps.map (·.r))
    (m : ℕ) (hm : m < ps.length)
    (hr_m : k ≤ (ps[m]'hm).r)
    (hG : σ.grp ⟨m, hm⟩ < σ.grpMax + 1) :
    k ≤ ((normalize (mergeSlice ps σ))[σ.grp ⟨m, hm⟩]'(by
      rw [normalize_length, mergeSlice_length]; exact hG)).r := by
  classical
  have hmem : ∀ i : Fin ps.length, σ.grp i = σ.grp ⟨m, hm⟩ →
      k ≤ (ps[i]'i.isLt).r := by
    intro i hi
    by_cases heq : (i : ℕ) = m
    · -- i = m: the assumed floor
      have hientry : (ps[i]'i.isLt).r = (ps[m]'hm).r := by
        have hFe : (⟨m, hm⟩ : Fin ps.length) = i := Fin.ext heq.symm
        subst hFe
        rfl
      rw [hientry]
      exact hr_m
    · -- i ≠ m: rank < k → singleton → i = m — contra
      by_contra hfin
      have hlt : (ps[i]'i.isLt).r < k := by omega
      have hsingle := σ.lt_k_single i (Nat.lt_of_lt_of_le hlt hle) ⟨m, hm⟩ hi.symm
      have heq' : (i : ℕ) = m := hsingle.symm
      omega
  have hM1 := mergedEntry_ge_of_members_ge σ ⟨σ.grp ⟨m, hm⟩, hG⟩ k hmem
  exact merged_normalize_rank_ge_k σ hle hquiet ⟨σ.grp ⟨m, hm⟩, hG⟩ hM1

/-- **Right-child survival position with EXACT rank under `domRank ≥ k`:**
    strengthens `rc_survives_position`: for a position `j` with rank `< k`, the
    surviving right-child entry in the pruned slice has EXACTLY the original
    rank `(c.rank j : ℕ)` — ranks below `domRank` are never consolidated
    (`prune_preserves_low_rank_nonempty`). This is the "no < k red/green"
    exactness of the thesis (det:1482–1490). -/
lemma rc_survives_position_exact {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k) :
    ∃ (idx : ℕ), ∃ (hidx : idx < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r = (c.rank j : ℕ) := by
  set ps := step nba c x
  have h_rc_mem : ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ ∈ ps :=
    rightChild_rank_is_original nba c j x
  have h_rc_ne : (rightChild nba c j x).Nonempty :=
    nonempty_of_rank_lt_domRank ps
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ h_rc_mem
      (hjk.trans_le hdom)
  have hunique : ∀ e' ∈ ps, e'.s = rightChild nba c j x → e'.r = (c.rank j : ℕ) :=
    fun e' he' hs' => step_rank_eq_of_set_eq nba c x
      ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ e' h_rc_mem he' hs' h_rc_ne
  obtain ⟨e₂, he₂_mem, he₂_s, he₂_r⟩ :=
    prune_preserves_low_rank_nonempty ps ⟨rightChild nba c j x, (c.rank j : ℕ)⟩
      h_rc_mem h_rc_ne hunique (hjk.trans_le hdom)
  obtain ⟨idx, h_idx_mem, h_idx_eq⟩ := List.mem_iff_getElem.mp he₂_mem
  have h_get_eq : (prune ps).slice.get ⟨idx, h_idx_mem⟩ = e₂ := by
    rw [List.get_eq_getElem, h_idx_eq]
  refine ⟨idx, h_idx_mem, ?_, ?_⟩
  · rw [h_get_eq]; exact he₂_s
  · rw [h_get_eq]; exact he₂_r

lemma rc_survives_position {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ) (j : Fin c.arity)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (hjk : (c.rank j : ℕ) < k) :
    ∃ (idx : ℕ), ∃ (hidx : idx < (prune (step nba c x)).slice.length),
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).s = rightChild nba c j x ∧
      ((prune (step nba c x)).slice.get ⟨idx, hidx⟩).r ≤ (c.rank j : ℕ) := by
  obtain ⟨idx, hidx, hs, hr⟩ := rc_survives_position_exact nba c x k j hdom hjk
  exact ⟨idx, hidx, hs, le_of_eq hr⟩
lemma prune_slice_pairwise_disjoint (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s) := by
  have aux : ∀ (ps : PreSlice Q) (held : Option (PreEntry Q))
      (trailing : List ℕ) (acc : PruneWalkResult Q),
      ps.Pairwise (fun a b => Disjoint a.s b.s) →
      acc.sliceRev.Pairwise (fun a b => Disjoint a.s b.s) →
      (∀ h, held = some h →
        ∀ a ∈ acc.sliceRev, Disjoint h.s a.s) →
      (∀ e ∈ ps, ∀ h, held = some h → Disjoint e.s h.s) →
      (∀ e ∈ ps, ∀ a ∈ acc.sliceRev, Disjoint e.s a.s) →
      (pruneWalk ps held trailing acc).sliceRev.Pairwise
        (fun a b => Disjoint a.s b.s) := by
    intro ps
    induction ps with
    | nil =>
      intro held trailing acc hps hacc hheld hps_held hps_acc
      simp only [pruneWalk]
      cases held with
      | none => exact hacc
      | some h =>
        apply List.Pairwise.cons
        · intro b hb; exact hheld h rfl b hb
        · exact hacc
    | cons e rest ih =>
      intro held trailing acc hps hacc hheld hps_held hps_acc
      cases hps with
      | cons hps_hd hps_tl =>
        by_cases he : e.s.Nonempty
        · cases held with
          | none =>
            simp only [pruneWalk, he]
            exact ih (some e) []
              { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
              hps_tl hacc
              (fun h heq a ha => by
                injection heq with heq; subst heq; exact hps_acc e (by simp) a ha)
              (fun e' he' h heq => by
                injection heq with heq; subst heq; exact Disjoint.symm (hps_hd e' he'))
              (fun e' he' a ha => hps_acc e' (List.mem_cons_of_mem _ he') a ha)
          | some h =>
            simp only [pruneWalk, he]
            have he_h : Disjoint e.s h.s := hps_held e (by simp) h rfl
            have hnew_pw : (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev).Pairwise
                (fun a b => Disjoint a.s b.s) :=
              List.Pairwise.cons (fun b hb => hheld h rfl b hb) hacc
            have hnew_held : ∀ h', some e = some h' →
              ∀ a ∈ (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev),
              Disjoint h'.s a.s := by
              intro h' heq a ha; injection heq with heq; subst heq
              rw [List.mem_cons] at ha; rcases ha with rfl | ha_old
              · exact he_h
              · exact hps_acc e (by simp) a ha_old
            have hnew_ps_held : ∀ e' ∈ rest, ∀ h', some e = some h' →
              Disjoint e'.s h'.s := by
              intro e' he' h' heq; injection heq with heq; subst heq
              exact Disjoint.symm (hps_hd e' he')
            have hnew_ps_acc : ∀ e' ∈ rest, ∀ a ∈
              (⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev),
              Disjoint e'.s a.s := by
              intro e' he' a ha; rw [List.mem_cons] at ha
              rcases ha with rfl | ha_old
              · exact hps_held e' (List.mem_cons_of_mem _ he') h rfl
              · exact hps_acc e' (List.mem_cons_of_mem _ he') a ha_old
            exact ih (some e) []
              { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                          imgAlphaHat := e.r :: acc.imgAlphaHat }
              hps_tl hnew_pw hnew_held hnew_ps_held hnew_ps_acc
        · simp only [pruneWalk, he]
          exact ih held (e.r :: trailing)
            { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                        imgAlphaHat := e.r :: acc.imgAlphaHat }
            hps_tl hacc hheld
            (fun e' he' h hh => hps_held e' (List.mem_cons_of_mem _ he') h hh)
            (fun e' he' a ha => hps_acc e' (List.mem_cons_of_mem _ he') a ha)
  have hps_pw : ps.Pairwise (fun a b => Disjoint a.s b.s) := hps
  have hacc : ([] : PreSlice Q).Pairwise (fun a b => Disjoint a.s b.s) :=
    List.Pairwise.nil
  have hheld : ∀ h, (none : Option (PreEntry Q)) = some h →
    ∀ a ∈ ([] : PreSlice Q), Disjoint h.s a.s := by simp
  have hps_held : ∀ e ∈ ps, ∀ h, (none : Option (PreEntry Q)) = some h →
    Disjoint e.s h.s := by simp
  have hps_acc : ∀ e ∈ ps, ∀ a ∈ ([] : PreSlice Q), Disjoint e.s a.s := by simp
  have haux_result := aux ps none [] ⟨[], [], []⟩ hps_pw hacc hheld hps_held hps_acc
  change (prune ps).slice.Pairwise (fun a b => Disjoint a.s b.s)
  rw [show (prune ps).slice = (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse from rfl]
  have pw_rev : ∀ (l : PreSlice Q), l.Pairwise (fun a b => Disjoint a.s b.s) →
      l.reverse.Pairwise (fun a b => Disjoint a.s b.s) := by
    intro l h
    induction l with
    | nil => exact List.Pairwise.nil
    | cons hd tl ih =>
      cases h with
      | cons hhd htl =>
        rw [List.reverse_cons]
        have hcross : ∀ a ∈ tl.reverse, Disjoint a.s hd.s :=
          fun a ha => Disjoint.symm (hhd a (List.mem_reverse.mp ha))
        have pw_snoc : ∀ (l₁ : PreSlice Q) (x : PreEntry Q),
            l₁.Pairwise (fun a b => Disjoint a.s b.s) →
            (∀ a ∈ l₁, Disjoint a.s x.s) →
            (l₁ ++ [x]).Pairwise (fun a b => Disjoint a.s b.s) := by
          intro l₁ x hl₁ hcx
          induction l₁ with
          | nil => exact List.Pairwise.cons (fun b hb => by simp at hb) List.Pairwise.nil
          | cons y ys ihy =>
            cases hl₁ with
            | cons hyl hyt =>
              apply List.Pairwise.cons
              · intro b hb
                have : b ∈ ys ++ [x] := hb
                rw [List.mem_append] at this
                rcases this with hb_ys | hb_sing
                · exact hyl b hb_ys
                · rw [List.mem_cons] at hb_sing
                  rcases hb_sing with rfl | hnil
                  · exact hcx y (by simp)
                  · exact absurd hnil (by simp)
              · exact ihy hyt (fun a ha => hcx a (List.mem_cons_of_mem _ ha))
        exact pw_snoc tl.reverse hd (ih htl) hcross
  exact pw_rev _ haux_result

/-- Two pairwise-disjoint pruned slots sharing an element coincide (a
    shared element is impossible for distinct slots). -/
lemma prune_slice_slot_eq_of_shared_mem {l : List (PreEntry Q)}
    (hdisj : l.Pairwise (fun a b => Disjoint a.s b.s))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    {q : Q} (hqi : q ∈ (l[i]'hi).s) (hqj : q ∈ (l[j]'hj).s) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hdisj i j hi hj hlt) hqi hqj
  · exact Set.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt) hqj hqi

/-- **Position uniqueness by set (pruned slice):** if the input's sets are
    pairwise disjoint, then a set occurs at most once in the pruned slice
    (all slice entries are non-empty, so equal sets would contradict
    disjointness). -/
lemma prune_slice_set_injective (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (a b : ℕ) (ha : a < (prune ps).slice.length) (hb : b < (prune ps).slice.length)
    (h : ((prune ps).slice[a]'ha).s = ((prune ps).slice[b]'hb).s) : a = b := by
  have hpr := prune_slice_pairwise_disjoint ps hps
  have hne := prune_keeps_nonempty ps
  have h' : (List.get (prune ps).slice ⟨a, ha⟩).s = (List.get (prune ps).slice ⟨b, hb⟩).s := by
    rw [List.get_eq_getElem, List.get_eq_getElem]; exact h
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with hab | hab
  · have h_pair := List.pairwise_iff_get.mp hpr ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [← h', Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem ha)).ne_empty
  · have h_pair := List.pairwise_iff_get.mp hpr ⟨b, hb⟩ ⟨a, ha⟩ hab
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [h', Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem hb)).ne_empty


end classical

end LeanNbadet.Determinize
