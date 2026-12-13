/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline
public import Cslib.Computability.Automata.NA.Basic

/-!
# The general merge (det:1092–1255): `MergeSpec`, `mergedEntry`/`mergeSlice`,
the slot map, the identity spec (M1.4) and the max-collapse strategy (M5.2).

## Contents
- `MergeSpec`, `mergedEntry`, `mergeSlice` (det:1092–1255) and the slot map;
- the identity/Muller–Schupp, max-collapse (M5.2) and Safra
  (det:1273–1281) strategies.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-! ## `merge` (det:1092–1255) -/

/-- The `merge` operation: identity for the basic Muller–Schupp construction
    (`thm:muller-schupp`, det:453).  The general form is `mergeSlice` below,
    parametrized by a `MergeSpec`; the identity `merge` stays as the
    Muller–Schupp fallback. -/
def merge (ps : PreSlice Q) : PreSlice Q := ps

/-! ### The general merge (det:1139–1155) -/

/-- **The general merge grouping (det:1139–1151).** A `MergeSpec` for a
    pre-slice `ps` and the transition's dominating rank `k` partitions the
    positions into contiguous intervals, represented by a monotone group
    label `grp : Fin ps.length → ℕ` (position `i` belongs to group `grp i`;
    contiguity = monotone labels + no skipped labels).

    Constraints (det:1145–1150):
    * (C1) an entry with rank `< k` is alone in its group (`lt_k_single`);
    * (C2) an entry with rank `= k` is the RIGHTMOST member of its group
      (`eq_k_right`) — it may absorb sets to its left, never be merged
      rightward.
    The identity (Muller–Schupp) spec is `grp = id`. -/
structure MergeSpec (ps : PreSlice Q) (k : ℕ) where
  /-- the pre-slice is nonempty (the pruned slice always is) -/
  ps_ne : 0 < ps.length
  /-- the group label of each position -/
  grp : Fin ps.length → ℕ
  /-- labels are monotone (contiguous intervals) -/
  mono : ∀ (i j : Fin ps.length), (i : ℕ) ≤ j → grp i ≤ grp j
  /-- the first group is 0 -/
  start0 : grp ⟨0, ps_ne⟩ = 0
  /-- no label is skipped (each next label increments by ≤ 1) -/
  noSkip : ∀ (i : Fin ps.length) (h : (i : ℕ) + 1 < ps.length),
      grp ⟨(i : ℕ) + 1, h⟩ ≤ grp i + 1
  /-- (C1) rank `< k` ⟹ singleton group (det:1145–1147) -/
  lt_k_single : ∀ (l : Fin ps.length), (ps[l]'l.isLt).r < k →
      ∀ i : Fin ps.length, grp i = grp l → (i : ℕ) = (l : ℕ)
  /-- (C2) rank `= k` ⟹ rightmost member of its group (det:1147–1150) -/
  eq_k_right : ∀ (l : Fin ps.length), (ps[l]'l.isLt).r = k →
      ∀ i : Fin ps.length, (l : ℕ) < i → grp i ≠ grp l

/-- A discrete-intermediate-value walk: a label function on `Fin n` that
    starts at `0` and increments by at most one takes every value up to its
    last value.  Shared by the abstract `MergeSpec` and the executable
    `EMergeSpec`. -/
lemma grp_surj_of {n : ℕ} (hne : 0 < n) (grp : Fin n → ℕ)
    (start0 : grp ⟨0, hne⟩ = 0)
    (noSkip : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
      grp ⟨(i : ℕ) + 1, h⟩ ≤ grp i + 1) :
    ∀ j ≤ grp ⟨n - 1, by omega⟩, ∃ i : Fin n, grp i = j := by
  have hLidx : (n - 1 : ℕ) < n := by omega
  set L : Fin n := ⟨n - 1, hLidx⟩ with hL
  intro j hj
  induction j with
  | zero => exact ⟨⟨0, hne⟩, start0⟩
  | succ j' ih =>
    obtain ⟨i, hi⟩ := ih (Nat.le_trans (Nat.le_succ j') hj)
    by_cases hnext : ∃ i' : Fin n, grp i' = j' + 1
    · exact hnext
    · exfalso
      -- 0 has label 0 < j'+1; L has label ≥ j'+1.  Let p be the largest
      -- position with label < j'+1; then p < L and noSkip forces
      -- grp (p+1) = j'+1 — contradicting hnext.
      set S : Finset (Fin n) :=
        Finset.univ.filter (fun q : Fin n => grp q < j' + 1) with hS
      have h0_mem : (⟨0, hne⟩ : Fin n) ∈ S := by
        rw [hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [start0]; omega
      have hS_ne : S.Nonempty := ⟨⟨0, hne⟩, h0_mem⟩
      set p := S.max' hS_ne with hp
      have hp_mem : p ∈ S := Finset.max'_mem _ _
      have hp_lt : grp p < j' + 1 := (Finset.mem_filter.mp hp_mem).2
      have hp_max : ∀ q : Fin n, (p : ℕ) < q → j' + 1 ≤ grp q := by
        intro q hq
        by_contra hcon
        have hq_mem : q ∈ S := by
          rw [hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hle : q ≤ p := S.le_max' q hq_mem
        have : (q : ℕ) ≤ (p : ℕ) := Fin.le_def.mp hle
        omega
      have hgm : grp ⟨n - 1, by omega⟩ = grp L := rfl
      have hp_le_L : (p : ℕ) ≤ n - 1 := by omega
      have hp_lt_L : (p : ℕ) < n - 1 := by
        by_contra hge
        have hpe : (p : ℕ) = n - 1 := by omega
        have hgpL : j' + 1 ≤ grp p := by
          have hpeL : p = L := Fin.ext (by omega)
          rw [hpeL, ← hgm]
          exact hj
        omega
      have hp1_lt : (p : ℕ) + 1 < n := by omega
      have hstep := noSkip p hp1_lt
      have hp1_ge : j' + 1 ≤ grp ⟨(p : ℕ) + 1, hp1_lt⟩ :=
        hp_max ⟨(p : ℕ) + 1, hp1_lt⟩ (Nat.lt_succ_self (p : ℕ))
      exact absurd ⟨⟨(p : ℕ) + 1, hp1_lt⟩, by omega⟩ hnext

/-- The highest group label (`grp` of the last position); the merged slice
    has `grpMax + 1` entries. -/
def MergeSpec.grpMax {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) : ℕ :=
  σ.grp ⟨ps.length - 1, by have := σ.ps_ne; omega⟩

/-- Every label `≤ grpMax` is taken (groups are nonempty): `start0` plus
    `noSkip` (a discrete intermediate-value walk, `grp_surj_of`). -/
lemma MergeSpec.grp_surj {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    ∀ j ≤ σ.grpMax, ∃ i : Fin ps.length, σ.grp i = j :=
  grp_surj_of σ.ps_ne σ.grp σ.start0 σ.noSkip

/-- The number of merged groups is at most the number of input entries. -/
lemma MergeSpec.grpMax_succ_le_length {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    σ.grpMax + 1 ≤ ps.length := by
  have hle : ∀ (n : ℕ) (h : n < ps.length), σ.grp ⟨n, h⟩ ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h
      have h0' : σ.grp ⟨0, h⟩ = 0 := σ.start0
      omega
    | succ m ih =>
      intro h
      have hm : m < ps.length := by omega
      have hskip' : σ.grp ⟨m + 1, h⟩ ≤ σ.grp ⟨m, hm⟩ + 1 := σ.noSkip ⟨m, hm⟩ h
      have hprev := ih hm
      omega
  have hL : (ps.length - 1 : ℕ) < ps.length := by have := σ.ps_ne; omega
  have hgm : σ.grpMax = σ.grp ⟨ps.length - 1, hL⟩ := rfl
  have hleL := hle (ps.length - 1) hL
  omega

/-- **One merged group (det:1151–1155):** the union of the member sets and
    the MINIMUM of the member ranks (`sInf` = the minimum; groups are
    nonempty by `grp_surj`). -/
noncomputable def mergedEntry (ps : PreSlice Q) (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) : PreEntry Q :=
  ⟨⋃ i : Fin ps.length,
    if σ.grp i = (j : ℕ) then (ps[i]'i.isLt).s else (∅ : Set Q),
   sInf {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x}⟩

/-- **`mergeSlice` (det:1151–1155):** the grouped pre-slice. -/
noncomputable def mergeSlice (ps : PreSlice Q) (σ : MergeSpec ps k) : PreSlice Q :=
  List.ofFn (mergedEntry ps σ)

lemma mergeSlice_eq (ps : PreSlice Q) (σ : MergeSpec ps k) :
    mergeSlice ps σ = List.ofFn (mergedEntry ps σ) := rfl

lemma mergeSlice_length {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    (mergeSlice ps σ).length = σ.grpMax + 1 := List.length_ofFn

/-- The merged slice's `j`-th entry is the group entry.  Takes the bound
    proof explicitly so `rw` can match the `getElem` form. -/
lemma mergeSlice_getElem {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) (hj : (j : ℕ) < (mergeSlice ps σ).length) :
    (mergeSlice ps σ)[(j : ℕ)]'hj = mergedEntry ps σ j := by
  have hjo : (j : ℕ) < (List.ofFn (mergedEntry ps σ)).length := hj
  exact List.getElem_ofFn hjo

/-- A singleton pre-slice is fixed by every merge spec: the single position is
    the whole first group, so its set and rank survive unchanged. -/
lemma mergeSliceSingleton (e : PreEntry Q) {K : ℕ} (σ : MergeSpec [e] K) :
    mergeSlice [e] σ = [e] := by
  have hgm : σ.grpMax = 0 := by
    unfold MergeSpec.grpMax
    simpa using σ.start0
  have hlen : (mergeSlice [e] σ).length = 1 := by
    rw [mergeSlice_length, hgm]
  have hget : (mergeSlice [e] σ)[0]'(by omega) =
      mergedEntry [e] σ ⟨0, by omega⟩ :=
    mergeSlice_getElem (ps := [e]) σ ⟨0, by omega⟩ (by simp [hlen])
  have hme : mergedEntry [e] σ ⟨0, by omega⟩ = e := by
    cases e with
    | mk s r =>
      rw [PreEntry.mk.injEq]
      constructor
      · simp only [mergedEntry]
        ext q
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hg : σ.grp i = 0
          · rw [ite_eq_left hg] at hi
            simpa using hi
          · rw [ite_eq_right hg] at hi
            exact absurd hi (by simp)
        · intro hq
          refine ⟨⟨0, by simp⟩, ?_⟩
          rw [ite_eq_left (by simpa using σ.start0)]
          simpa using hq
      · simp only [mergedEntry, List.length_singleton]
        have hset : {x : ℕ | ∃ i : Fin 1,
            σ.grp i = (0 : ℕ) ∧
              ([({ s := s, r := r } : PreEntry Q)][i]'i.isLt).r = x} = {r} := by
          ext x
          constructor
          · rintro ⟨i, _hi, rfl⟩
            have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by simp)
            subst hi0
            rfl
          · rintro rfl
            exact ⟨⟨0, by simp⟩, by simpa using σ.start0, rfl⟩
        rw [hset, csInf_singleton]
  refine List.ext_getElem ?_ ?_
  · simp [hlen]
  · intro j hj1 hj2
    have hj : j = 0 := by omega
    subst hj
    rw [hget, hme]
    simp

/-- **`mergeSlice` respects a slice equality** (the spec is transported along). -/
lemma mergeSlice_transport {ps ps' : PreSlice Q} {k : ℕ} (h : ps = ps')
    (σ : MergeSpec ps k) :
    mergeSlice ps σ = mergeSlice ps' (h ▸ σ) := by
  cases h
  rfl

/-- `mergeSlice` depends only on the group-label function. -/
lemma mergeSlice_congr_grp {k₁ k₂ : ℕ} {ps : PreSlice Q}
    (σ₁ : MergeSpec ps k₁) (σ₂ : MergeSpec ps k₂)
    (h : ∀ i : Fin ps.length, σ₁.grp i = σ₂.grp i) :
    mergeSlice ps σ₁ = mergeSlice ps σ₂ := by
  have hmax : σ₁.grpMax = σ₂.grpMax := h _
  rw [mergeSlice_eq, mergeSlice_eq]
  apply List.ext_getElem
  · simp only [List.length_ofFn, hmax]
  · intro j hj1 hj2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    unfold mergedEntry
    congr 1
    · ext q
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        by_cases hc : σ₁.grp i = j
        · rw [ite_eq_left hc] at hi
          rw [ite_eq_left (by rw [← h i]; exact hc)]
          exact hi
        · rw [ite_eq_right hc] at hi
          exact absurd hi (by simp)
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        by_cases hc : σ₂.grp i = j
        · rw [ite_eq_left hc] at hi
          rw [ite_eq_left (by rw [h i]; exact hc)]
          exact hi
        · rw [ite_eq_right hc] at hi
          exact absurd hi (by simp)
    · congr 1
      ext x
      constructor
      · rintro ⟨i, hi, hx⟩
        exact ⟨i, by rw [← h i]; exact hi, hx⟩
      · rintro ⟨i, hi, hx⟩
        exact ⟨i, by rw [h i]; exact hi, hx⟩


/-- Membership in a merged group's set. -/
lemma mem_mergedEntry_s {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) (q : Q) :
    q ∈ (mergedEntry ps σ j).s ↔
      ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ q ∈ (ps[i]'i.isLt).s := by
  simp only [mergedEntry, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hmem : σ.grp i = (j : ℕ)
    · refine ⟨i, hmem, ?_⟩
      rw [ite_eq_left hmem] at hi
      exact hi
    · rw [ite_eq_right hmem] at hi
      exact absurd hi (by simp)
  · rintro ⟨i, hmem, hq⟩
    exact ⟨i, by rw [ite_eq_left hmem]; exact hq⟩

/-- The merged rank of a group is one of the group's ranks (the minimum;
    groups are nonempty by `grp_surj`). -/
lemma mergedEntry_rank_mem {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (σ.grpMax + 1)) :
    ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (mergedEntry ps σ j).r = (ps[i]'i.isLt).r := by
  have hne : ({x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x} :
      Set ℕ).Nonempty := by
    obtain ⟨i, hi⟩ := σ.grp_surj _ (Nat.lt_succ_iff.mp j.isLt)
    exact ⟨(ps[i]'i.isLt).r, i, hi, rfl⟩
  have hm : sInf {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x}
      ∈ {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x} :=
    Nat.sInf_mem hne
  obtain ⟨i, hi, hr⟩ : ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧
      (ps[i]'i.isLt).r = sInf {x | ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x} :=
          hm
  exact ⟨i, hi, hr.symm⟩

/-- `mergeSlice` keeps entries nonempty. -/
lemma mergeSlice_keeps_nonempty {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hne : ∀ e ∈ ps, e.s.Nonempty) :
    ∀ e ∈ mergeSlice ps σ, e.s.Nonempty := by
  intro e he
  rw [mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  obtain ⟨i, hi, _⟩ := mergedEntry_rank_mem σ j
  obtain ⟨q, hq⟩ := hne _ (List.getElem_mem i.isLt)
  refine ⟨q, ?_⟩
  rw [mem_mergedEntry_s]
  exact ⟨i, hi, hq⟩

/-- `grp j ≤ grpMax`: every label is bounded by the last position's label. -/
lemma MergeSpec.grp_le_grpMax {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : σ.grp j ≤ σ.grpMax := by
  have hps := σ.ps_ne
  have hL : (ps.length - 1 : ℕ) < ps.length := by omega
  have hle : (j : ℕ) ≤ ps.length - 1 := by omega
  exact σ.mono j ⟨ps.length - 1, hL⟩ hle

/-- `mergeSlice` preserves the union of the entries' sets (each group's set
    is the union of its members' sets; the groups partition the positions —
    matches the signature used by `run_containment`). -/
lemma mergeSlice_union {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (q : Q) (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ mergeSlice ps σ, (e : PreEntry Q).s := by
  simp only [Set.mem_iUnion] at hq ⊢
  obtain ⟨e, he_mem, hq_e⟩ := hq
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
  subst hi_eq
  refine ⟨mergedEntry ps σ ⟨σ.grp ⟨i, hi⟩,
    by have h := σ.grp_le_grpMax ⟨i, hi⟩; omega⟩,
    List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
  rw [mem_mergedEntry_s]
  exact ⟨⟨i, hi⟩, rfl, hq_e⟩

/-- `mergeSlice` keeps the entries' sets pairwise disjoint (unions of
    disjoint contiguous groups). -/
lemma mergeSlice_pairwise_disjoint {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hd : ps.Pairwise (fun x y => Disjoint x.s y.s)) :
    (mergeSlice ps σ).Pairwise (fun x y => Disjoint x.s y.s) := by
  rw [mergeSlice_eq, List.pairwise_ofFn]
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro q hq hq'
  obtain ⟨im, him⟩ := mem_mergedEntry_s σ i q |>.mp hq
  obtain ⟨jm, hjm⟩ := mem_mergedEntry_s σ j q |>.mp hq'
  have hne_pos : (im : ℕ) ≠ (jm : ℕ) := by
    rintro hcon
    have him_eq : im = jm := Fin.ext hcon
    subst him_eq
    have : (j : ℕ) = (i : ℕ) := hjm.1.symm.trans him.1
    omega
  -- the pruned entries at distinct positions are disjoint
  have hdisj : Disjoint (ps[im]'im.isLt).s (ps[jm]'jm.isLt).s := by
    rcases Nat.lt_or_gt_of_ne hne_pos with hlt | hgt
    · exact List.pairwise_iff_get.mp hd ⟨im.val, im.isLt⟩ ⟨jm.val, jm.isLt⟩ hlt
    · exact Disjoint.symm
        (List.pairwise_iff_get.mp hd ⟨jm.val, jm.isLt⟩ ⟨im.val, im.isLt⟩ hgt)
  exact Set.disjoint_left.mp hdisj him.2 hjm.2

/-- (C1 consequence, det:1145–1147) a `< k` entry is alone in its group, so
    its merged entry is EXACTLY the original entry (same set, same rank). -/
lemma mergedEntry_of_lt_k {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) (l : Fin ps.length) (hlt : (ps[l]'l.isLt).r < k) :
    mergedEntry ps σ ⟨σ.grp l, by
      have hps := σ.ps_ne
      have hL : (ps.length - 1 : ℕ) < ps.length := by omega
      have hle : (l : ℕ) ≤ ps.length - 1 := by omega
      have hmono := σ.mono l ⟨ps.length - 1, hL⟩ hle
      have hgm : σ.grpMax = σ.grp ⟨ps.length - 1, hL⟩ := rfl
      omega⟩ = (ps[l]'l.isLt) := by
  have hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp l → (i : ℕ) = (l : ℕ) :=
    σ.lt_k_single l (Nat.lt_of_lt_of_le hlt hle)
  have hunion : ⋃ i : Fin ps.length,
      (if σ.grp i = σ.grp l then (ps[i]'i.isLt).s else (∅ : Set Q))
        = (ps[l]'l.isLt).s := by
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases him : σ.grp i = σ.grp l
      · simp only [him, ite_true] at hi
        have : i = l := Fin.ext (hsingle i him)
        subst this
        exact hi
      · simp only [him, ite_false] at hi
        exact absurd hi (by simp)
    · intro hq
      refine ⟨l, ?_⟩
      simp only [ite_true]
      exact hq
  have hset : {x | ∃ i : Fin ps.length, σ.grp i = σ.grp l ∧ (ps[i]'i.isLt).r = x}
      = {(ps[l]'l.isLt).r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = l := Fin.ext (hsingle i hi)
      subst this
      rfl
    · rintro rfl
      exact ⟨l, rfl, rfl⟩
  rw [mergedEntry, hunion, hset, csInf_singleton]


/-! ## The slot map (M4.1–M4.3: the position shift under merge) -/

/-- **The slot map (M4.1):** each pruned-slice position lands in its group's
    merged slot — the position shift of det:1482–1490. -/
noncomputable def mergeSlotOf {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : Fin (mergeSlice ps σ).length :=
  ⟨σ.grp j, by
    have hle := σ.grp_le_grpMax j
    have hlen := mergeSlice_length (ps := ps) (k := k) σ
    omega⟩

lemma mergeSlotOf_val {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : (mergeSlotOf σ j : ℕ) = σ.grp j := rfl

/-- The slot map is monotone (group labels are). -/
lemma mergeSlotOf_le {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j j' : Fin ps.length) (hjj : (j : ℕ) ≤ (j' : ℕ)) :
    (mergeSlotOf σ j : ℕ) ≤ (mergeSlotOf σ j') :=
  σ.mono j j' hjj

/-- The slot map lands in the mergedEntry index space (the transport bridge:
    the merged slice's length is `grpMax + 1` but not whnf-reducible). -/
lemma mergeSlotOf_lt_grpMax {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin ps.length) : (mergeSlotOf σ j : ℕ) < σ.grpMax + 1 := by
  have hlen := mergeSlice_length (ps := ps) (k := k) σ
  have hb := (mergeSlotOf σ j).isLt
  omega

/-- **M4.2 (`< k` invariance):** a `< k` position's merged slot IS the
    position itself — C1 forces its group to be the singleton `{l}`. -/
lemma mergeSlice_get_of_lt_k {ps : PreSlice Q} {k K : ℕ} (σ : MergeSpec ps K)
    (hle : k ≤ K) (l : Fin ps.length) (hlt : (ps[l]'l.isLt).r < k) :
    (mergeSlice ps σ)[mergeSlotOf σ l] = (ps[l]'l.isLt) := by
  have hbound : (mergeSlotOf σ l : ℕ) < (mergeSlice ps σ).length :=
    (mergeSlotOf σ l).isLt
  have hget := mergeSlice_getElem σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩ hbound
  exact hget.trans (mergedEntry_of_lt_k σ hle l hlt)

/-- **M4.2 (injectivity on `< k`):** distinct `< k` positions land in distinct
    slots (their merged entries are the positions themselves, whose sets are
    pairwise disjoint and nonempty). -/
lemma mergeSlotOf_inj_of_lt_k {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hpw : ps.Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s))
    (hne : ∀ e ∈ ps, e.s.Nonempty)
    (j j' : Fin ps.length) (hj : (ps[j]'j.isLt).r < k)
    (hj' : (ps[j']'j'.isLt).r < k)
    (hij : (mergeSlotOf σ j : ℕ) = (mergeSlotOf σ j')) :
    (j : ℕ) = (j' : ℕ) := by
  by_contra hne_idx
  have hget := mergeSlice_get_of_lt_k σ le_rfl j hj
  have hget' := mergeSlice_get_of_lt_k σ le_rfl j' hj'
  have hentreq : (ps[j]'j.isLt) = (ps[j']'j'.isLt) := by
    have hcongr : (mergeSlice ps σ).get (mergeSlotOf σ j)
        = (mergeSlice ps σ).get (mergeSlotOf σ j') :=
      congrArg ((mergeSlice ps σ).get) (Fin.ext hij)
    have hg1 : (mergeSlice ps σ).get (mergeSlotOf σ j)
        = (mergeSlice ps σ)[mergeSlotOf σ j] := rfl
    have hg2 : (mergeSlice ps σ).get (mergeSlotOf σ j')
        = (mergeSlice ps σ)[mergeSlotOf σ j'] := rfl
    rw [← hget, ← hget', ← hg1, ← hg2, hcongr]
  have hs : (ps[j]'j.isLt).s = (ps[j']'j'.isLt).s := by rw [hentreq]
  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
  · have hp := (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hpw
      ⟨(j : ℕ), j.isLt⟩ ⟨(j' : ℕ), j'.isLt⟩ hlt
    have hg1 : (List.get ps ⟨(j : ℕ), j.isLt⟩).s = (ps[j]'j.isLt).s := rfl
    have hg2 : (List.get ps ⟨(j' : ℕ), j'.isLt⟩).s = (ps[j']'j'.isLt).s := rfl
    rw [hg1, hg2] at hp
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp hp
    rw [hs, Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem j'.isLt)).ne_empty
  · have hp := (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hpw
      ⟨(j' : ℕ), j'.isLt⟩ ⟨(j : ℕ), j.isLt⟩ hgt
    have hg1 : (List.get ps ⟨(j : ℕ), j.isLt⟩).s = (ps[j]'j.isLt).s := rfl
    have hg2 : (List.get ps ⟨(j' : ℕ), j'.isLt⟩).s = (ps[j']'j'.isLt).s := rfl
    rw [hg1, hg2] at hp
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp hp
    rw [hs, Set.inter_self] at h_inter
    exact absurd h_inter (hne _ (List.getElem_mem j'.isLt)).ne_empty



/-- The merged rank of a group is at most each member's rank (the sInf
    lower bound) — the σ-general replacement for the identity pipeline's
    dense-rank machinery: under a coarsening merge the component's ranks are
    group infs, so rank density ("every `v < arity` is achieved") fails, but
    this monotone bound survives. -/
lemma mergedEntry_rank_le_of_grp' {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (i : Fin ps.length) (j : Fin (σ.grpMax + 1)) (hij : σ.grp i = (j : ℕ)) :
    (mergedEntry ps σ j).r ≤ (ps[i]'i.isLt).r :=
  Nat.sInf_le ⟨i, hij, rfl⟩

/-- **The σ-general rank bridge (replaces the identity pipeline's rank
    density):** a group's merged rank is `< k` iff some member's rank is
    `< k`.  Combined with `mergedEntry_rank_le_of_grp'` this says the merged
    rank sits between the group's minimum member rank and each member rank —
    exactly what the k-cut argument needs without dense rank names. -/
lemma mergedEntry_rank_lt_iff_exists_lt {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k) (j : Fin (σ.grpMax + 1)) :
    (mergedEntry ps σ j).r < k ↔
      ∃ i : Fin ps.length, σ.grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r < k := by
  constructor
  · intro hlt
    obtain ⟨i, hi, hr⟩ := mergedEntry_rank_mem σ j
    exact ⟨i, hi, by rw [← hr]; exact hlt⟩
  · rintro ⟨i, hi, hlt⟩
    exact lt_of_le_of_lt (mergedEntry_rank_le_of_grp' σ i j hi) hlt


/-- **The merged ranks are pairwise distinct:** distinct groups' infs are
    ranks of disjoint positions, and the pruned ranks are pairwise distinct.
    This is the σ-general substitute for `prune_ranks_nodup` — the normalize
    machinery downstream (`normalize_rank_lt_iff`, `normalize_rank_injective`,
    the dense-rank facts) consumes it as the `h_inj` hypothesis. -/
lemma mergedEntry_rank_ne_of_ne {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i j : Fin (σ.grpMax + 1)) (hij : (i : ℕ) ≠ (j : ℕ)) :
    (mergedEntry ps σ i).r ≠ (mergedEntry ps σ j).r := by
  obtain ⟨m, hm, hr⟩ := mergedEntry_rank_mem σ i
  obtain ⟨m', hm', hr'⟩ := mergedEntry_rank_mem σ j
  intro hcon
  have hgrp : m ≠ m' := by
    intro heq
    apply hij
    rw [← hm, ← hm', heq]
  have h1 : (ps[m]'m.isLt).r = (mergedEntry ps σ i).r := hr.symm
  have h2 : (ps[m']'m'.isLt).r = (mergedEntry ps σ j).r := hr'.symm
  exact h m m' m.isLt m'.isLt (fun he => hgrp (Fin.eq_of_val_eq he))
    (h1.trans (hcon.trans h2.symm))

lemma mergeSlice_ranks_nodup {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    ((mergeSlice ps σ).map (·.r)).Nodup := by
  rw [mergeSlice_eq, List.map_ofFn, List.nodup_ofFn]
  intro i j hij
  by_contra hne
  exact absurd hij (mergedEntry_rank_ne_of_ne σ h i j (fun he => hne (Fin.ext he)))

/-- The merged rank of a `< k` position's group is the position's own rank
    (the C1 singleton's inf). -/
lemma mergedEntry_rank_eq_of_lt_k {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (l : Fin ps.length) (hlt : (ps[l]'l.isLt).r < k) :
    (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r = (ps[l]'l.isLt).r := by
  rw [mergedEntry_of_lt_k σ le_rfl l hlt]

/-- The merged rank of a group equals a member's rank when that rank is `≤ K`
    (the group's inf is the member's rank, since all lower members would have
    to be singleton groups with the same rank). -/
lemma mergedEntry_rank_eq_of_member {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {v : ℕ} (hvK : v ≤ K) (l : Fin ps.length) (hl : (ps[l]'l.isLt).r = v) :
    (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).r = v := by
  refine le_antisymm (Nat.sInf_le ⟨l, rfl, hl⟩) ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, hr⟩ := mergedEntry_rank_mem σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩
  have hsingle := σ.lt_k_single i (by rw [← hr]; exact lt_of_lt_of_le hcon hvK) l hi.symm
  have heq : (ps[i]'i.isLt).r = v := by
    have hfi : (⟨i, i.isLt⟩ : Fin ps.length) = ⟨l, l.isLt⟩ := Fin.ext hsingle.symm
    have he : ps.get ⟨i, i.isLt⟩ = ps.get ⟨l, l.isLt⟩ :=
      congrArg (fun f => ps.get f) hfi
    change (ps.get ⟨i, i.isLt⟩).r = v
    rw [he]
    exact hl
  omega

/-! ### the identity spec (M1.4) -/

/-- The identity (Muller–Schupp) merge spec: every position is its own group
    (the finest admissible grouping — det:1260–1262). -/
def identityMergeSpec (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length) :
    MergeSpec ps k where
  ps_ne := hne
  grp := fun i => (i : ℕ)
  mono := fun _ _ h => h
  start0 := rfl
  noSkip := fun _ _ => le_rfl
  lt_k_single := fun _ _ _ h => h
  eq_k_right := fun l _ i hi hcon => by
    have : (i : ℕ) = (l : ℕ) := hcon
    omega

lemma identityMergeSpec_grpMax {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length) :
    (identityMergeSpec ps k hne).grpMax = ps.length - 1 := by rfl

/-- **The singleton-spec arity (the σ doubling route's merge side):** if the
    spec's group map is injective (every group a singleton — forced at
    `A = ∅`, where `domRank` is the default `2|Q|+1` and every entry's rank
    is below it), the merged slice has exactly `ps.length` entries: `grp i ≤ i`
    (from `start0` + `noSkip` by induction) bounds `grpMax + 1 ≤ ps.length`,
    and the injectivity gives `ps.length` distinct labels in `[0, grpMax]`,
    i.e. `ps.length ≤ grpMax + 1`. -/
lemma MergeSpec.grpMax_eq_of_injective {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (hinj : ∀ i j : Fin ps.length, σ.grp i = σ.grp j → i = j) :
    σ.grpMax + 1 = ps.length := by
  classical
  -- grp i ≤ i for every i (start0 + noSkip induction; the index-Fin's proof
  -- components are canonically rebound by defeq so omega sees one atom)
  have hle : ∀ (n : ℕ) (h : n < ps.length), σ.grp ⟨n, h⟩ ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h
      have h0' : σ.grp ⟨0, h⟩ = 0 := σ.start0
      omega
    | succ m ih =>
      intro h
      have hm : m < ps.length := by omega
      have hskip' : σ.grp ⟨m + 1, h⟩ ≤ σ.grp ⟨m, hm⟩ + 1 := σ.noSkip ⟨m, hm⟩ h
      have hprev := ih hm
      omega
  -- upper bound: grpMax + 1 ≤ ps.length
  have hL : (ps.length - 1 : ℕ) < ps.length := by have := σ.ps_ne; omega
  have hup : σ.grpMax + 1 ≤ ps.length := by
    have hgm : σ.grpMax = σ.grp ⟨ps.length - 1, hL⟩ := rfl
    have hleL := hle (ps.length - 1) hL
    omega
  -- lower bound: the labels give an injection Fin ps.length → Fin (grpMax+1)
  have hinjF : Function.Injective
      (fun (i : Fin ps.length) =>
        (⟨σ.grp i, Nat.lt_succ_of_le (σ.grp_le_grpMax i)⟩ :
          Fin (σ.grpMax + 1))) := by
    intro i j hij
    have hval := congrArg Fin.val hij
    exact hinj i j hval
  have hcard := Fintype.card_le_of_injective (β := Fin (σ.grpMax + 1)) _ hinjF
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- The identity spec's merged slice IS the original slice (M1.4 — the
    regression gate for the seam integration). -/
lemma mergeSlice_identity {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length) :
    mergeSlice ps (identityMergeSpec ps k hne) = ps := by
  have hlen : (mergeSlice ps (identityMergeSpec ps k hne)).length = ps.length := by
    rw [mergeSlice_length, identityMergeSpec_grpMax]; omega
  refine List.ext_get hlen (fun j hj₁ hj₂ => ?_)
  simp only [List.get_eq_getElem] at hj₁ hj₂ ⊢
  have hjlt : (j : ℕ) < ps.length := hj₂
  rw [mergeSlice_getElem (identityMergeSpec ps k hne) ⟨j, by
    rw [identityMergeSpec_grpMax]; omega⟩ hj₁]
  simp only [mergedEntry]
  have hset : {x | ∃ i : Fin ps.length,
      (identityMergeSpec ps k hne).grp i = (j : ℕ) ∧ (ps[i]'i.isLt).r = x}
      = {(ps[j]'hjlt).r} := by
    ext x
    simp only [identityMergeSpec, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = ⟨j, hjlt⟩ := Fin.ext hi
      subst this
      rfl
    · rintro rfl
      exact ⟨⟨j, hjlt⟩, rfl, rfl⟩
  have hunion : ⋃ i : Fin ps.length,
      (if (identityMergeSpec ps k hne).grp i = (j : ℕ) then (ps[i]'i.isLt).s
      else (∅ : Set Q)) = (ps[j]'hjlt).s := by
    ext q
    simp only [identityMergeSpec, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases him : (i : ℕ) = j
      · simp only [him, ite_true] at hi
        have : i = ⟨j, hjlt⟩ := Fin.ext him
        subst this
        exact hi
      · simp only [him, ite_false] at hi
        exact absurd hi (by simp)
    · intro hq
      refine ⟨⟨j, hjlt⟩, ?_⟩
      simp only [ite_true]
      exact hq
  rw [hunion, hset, csInf_singleton]

/-- **The admissibility of a group interval `[a, b)`** (the C1/C2 constraints
    of det:1145–1150, for the group as a whole): a `< k` member forces the
    singleton; a `= k` member must be the interval's last. -/
def GroupAdmissible (ps : PreSlice Q) (k : ℕ) (a b : ℕ) : Prop :=
  (∀ l : Fin ps.length, a ≤ (l : ℕ) → (l : ℕ) < b → (ps[l]'l.isLt).r < k → b = a + 1) ∧
  (∀ l : Fin ps.length, a ≤ (l : ℕ) → (l : ℕ) < b → (ps[l]'l.isLt).r = k → (l : ℕ) + 1 = b)

/-- The singletons are admissible. -/
lemma GroupAdmissible_singleton (ps : PreSlice Q) (k : ℕ) (a : ℕ)
    (_ha : a < ps.length) :
    GroupAdmissible ps k a (a + 1) := by
  refine ⟨?_, ?_⟩
  · intro l _ h2 _
    omega
  · intro l _ h2 _
    omega

section MaxCollapse

open Classical in
/-- The end of the greedy maximal group starting at `a` (det:1264–1268
    "maximal collapse"): the largest `b ≤ ps.length` such that `[a, b)` is
    admissible. -/
noncomputable def groupEnd (ps : PreSlice Q) (k : ℕ) (a : ℕ) : ℕ :=
  Nat.findGreatest (fun b => a ≤ b ∧ GroupAdmissible ps k a b) ps.length

open Classical in
lemma groupEnd_le (ps : PreSlice Q) (k : ℕ) (a : ℕ) :
    groupEnd ps k a ≤ ps.length := by
  have h := (Nat.findGreatest_eq_iff (P := fun b => a ≤ b ∧ GroupAdmissible ps k a b)
    (k := ps.length) (m := groupEnd ps k a)).mp rfl
  exact h.1

open Classical in
/-- The characterizing spec of the greedy end: it is admissible (when
    nondegenerate) and maximal. -/
lemma groupEnd_spec (ps : PreSlice Q) (k : ℕ) (a : ℕ) :
    (groupEnd ps k a ≠ 0 → a ≤ groupEnd ps k a ∧ GroupAdmissible ps k a (groupEnd ps k a))
    ∧ ∀ n, groupEnd ps k a < n → n ≤ ps.length → ¬(a ≤ n ∧ GroupAdmissible ps k a n) := by
  have h := (Nat.findGreatest_eq_iff (P := fun b => a ≤ b ∧ GroupAdmissible ps k a b)
    (k := ps.length) (m := groupEnd ps k a)).mp rfl
  exact ⟨h.2.1, h.2.2⟩

open Classical in
/-- The greedy end is at least `a + 1` (the singleton group starting at `a`
    is admissible) whenever `a` is a valid position. -/
lemma groupEnd_ge_succ (ps : PreSlice Q) (k : ℕ) (a : ℕ) (ha : a < ps.length) :
    a + 1 ≤ groupEnd ps k a := by
  have hpos : 0 < groupEnd ps k a := by
    change 0 < Nat.findGreatest (fun b => a ≤ b ∧ GroupAdmissible ps k a b) ps.length
    rw [Nat.findGreatest_pos]
    exact ⟨a + 1, by omega, by omega, ⟨by omega, GroupAdmissible_singleton ps k a ha⟩⟩
  obtain ⟨h1, h2⟩ := groupEnd_spec ps k a
  obtain ⟨ha', _⟩ := h1 (Nat.ne_of_gt hpos)
  by_contra hcon
  have hmax := h2 (a + 1) (by omega) (by omega)
  exact hmax ⟨Nat.le_succ a, GroupAdmissible_singleton ps k a ha⟩

end MaxCollapse


/-- The greedy ends-sequence: `e₀ = 0`, `e_{j+1} = groupEnd eⱼ` — the
    maximal-collapse interval boundaries (det:1264–1268). -/
noncomputable def maxEnds (ps : PreSlice Q) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => groupEnd ps k (maxEnds ps k j)

lemma maxEnds_le {ps : PreSlice Q} {k : ℕ} (j : ℕ) :
    maxEnds ps k j ≤ ps.length := by
  induction j with
  | zero => simp only [maxEnds]; omega
  | succ j ih =>
    change groupEnd ps k (maxEnds ps k j) ≤ ps.length
    exact groupEnd_le ps k _

/-- Once the sequence reaches `ps.length` it stays there. -/
lemma maxEnds_eq_len {ps : PreSlice Q} {k : ℕ} {j : ℕ}
    (h : maxEnds ps k j = ps.length) : maxEnds ps k (j + 1) = ps.length := by
  change groupEnd ps k (maxEnds ps k j) = ps.length
  rw [h]
  by_cases h0 : ps.length = 0
  · have := groupEnd_le ps k ps.length
    omega
  · obtain ⟨h1, h2⟩ := groupEnd_spec ps k ps.length
    have hne0 : groupEnd ps k ps.length ≠ 0 := by
      intro hcon
      have hcontra := h2 ps.length (by rw [hcon]; exact Nat.pos_of_ne_zero h0)
        (Nat.le_refl _)
        ⟨Nat.le_refl _, by
          constructor <;> intro l _ h3 _ <;> omega⟩
      exact hcontra
    obtain ⟨hge, _⟩ := h1 hne0
    have hle := groupEnd_le ps k ps.length
    omega

/-- The ends grow strictly until reaching `ps.length`. -/
lemma maxEnds_ge {ps : PreSlice Q} {k : ℕ} (_hne : 0 < ps.length) (j : ℕ) :
    min j ps.length ≤ maxEnds ps k j := by
  induction j with
  | zero => simp only [maxEnds]; exact min_le_left _ _
  | succ j ih =>
    rcases Nat.lt_or_ge (maxEnds ps k j) ps.length with hlt | hge
    · have h1 := groupEnd_ge_succ ps k (maxEnds ps k j) hlt
      have hj : j < ps.length := by
        rcases Nat.lt_or_ge j ps.length with hjlt | hjge
        · exact hjlt
        · rw [min_eq_right hjge] at ih
          omega
      have hjle : j ≤ maxEnds ps k j := by
        rw [min_eq_left (Nat.le_of_lt hj)] at ih
        exact ih
      have h1' : maxEnds ps k j + 1 ≤ maxEnds ps k (j + 1) := h1
      rw [min_eq_left (show j + 1 ≤ ps.length from hj)]
      omega
    · have hflat := maxEnds_eq_len (Nat.le_antisymm (maxEnds_le j) hge)
      rw [hflat]
      exact min_le_right _ _

lemma maxEnds_len_of_ge {ps : PreSlice Q} {k : ℕ} {j : ℕ}
    (h : ps.length ≤ j) : maxEnds ps k j = ps.length := by
  rcases Nat.eq_zero_or_pos ps.length with h0 | hpos
  · rw [h0]
    have hle : maxEnds ps k j ≤ ps.length := maxEnds_le j
    omega
  · have hge : min j ps.length ≤ maxEnds ps k j := maxEnds_ge hpos j
    rw [min_eq_right h] at hge
    exact Nat.le_antisymm (maxEnds_le j) hge

/-- Witness for the greedy label's `Nat.find`: the interval past the last
    end contains every position. -/
lemma maxEnds_find_witness {ps : PreSlice Q} {k : ℕ} (_hne : 0 < ps.length)
    (i : Fin ps.length) : ∃ n, (i : ℕ) < maxEnds ps k (n + 1) :=
  ⟨ps.length, by rw [maxEnds_len_of_ge (Nat.le_succ ps.length)]; exact i.isLt⟩

/-- The greedy group label: the LEAST interval index `j` whose end `e_{j+1}`
    exceeds `i` — equivalently, the index of the interval containing `i`. -/
noncomputable def maxGrp (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length)
    (i : Fin ps.length) : ℕ :=
  @Nat.find (fun n => (i : ℕ) < maxEnds ps k (n + 1)) _ (maxEnds_find_witness hne i)

lemma maxGrp_spec_lt {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := by
  rw [maxGrp]
  exact Nat.find_spec (maxEnds_find_witness hne i)

lemma maxGrp_spec_ge {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) : maxEnds ps k (maxGrp ps k hne i) ≤ (i : ℕ) := by
  by_cases h0 : maxGrp ps k hne i = 0
  · rw [h0]
    have hz : maxEnds ps k 0 = 0 := rfl
    omega
  · have hpos : 0 < maxGrp ps k hne i := by omega
    have h1le : 1 ≤ maxGrp ps k hne i := by omega
    have hmgrfl : maxGrp ps k hne i = Nat.find (maxEnds_find_witness hne i) := rfl
    have hmin := @Nat.find_min (fun n => (i : ℕ) < maxEnds ps k (n + 1)) _
      (maxEnds_find_witness hne i) (maxGrp ps k hne i - 1) (by omega)
    rw [Nat.sub_add_cancel h1le] at hmin
    have hlt : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
    omega

lemma maxEnds_mono {ps : PreSlice Q} {k : ℕ} (_hne : 0 < ps.length) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → maxEnds ps k a ≤ maxEnds ps k b := by
  intro b hab
  induction b with
  | zero =>
    rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge (maxEnds ps k b) ps.length with hlt | hge
    · have h1 : maxEnds ps k b + 1 ≤ maxEnds ps k (b + 1) :=
        groupEnd_ge_succ ps k (maxEnds ps k b) hlt
      have hle : maxEnds ps k b ≤ ps.length := maxEnds_le b
      rcases Nat.lt_or_ge a (b + 1) with hlt2 | heq
      · have hle2 : maxEnds ps k a ≤ maxEnds ps k b := ih (by omega)
        omega
      · rw [Nat.le_antisymm hab heq]
    · have hflat := maxEnds_eq_len (Nat.le_antisymm (maxEnds_le b) hge)
      have hle : maxEnds ps k b ≤ ps.length := maxEnds_le b
      rcases Nat.lt_or_ge a (b + 1) with hlt2 | heq
      · have hle2 : maxEnds ps k a ≤ maxEnds ps k b := ih (by omega)
        omega
      · rw [Nat.le_antisymm hab heq]

lemma maxGrp_le_of {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) (h : (i : ℕ) + 1 < ps.length) (m : ℕ)
    (hm : (i : ℕ) + 1 < maxEnds ps k (m + 1)) :
    maxGrp ps k hne ⟨(i : ℕ) + 1, h⟩ ≤ m := by
  rw [maxGrp, Nat.find_le_iff]
  exact ⟨m, Nat.le_refl _, hm⟩

/-- The defining characterization: `maxGrp i = j` iff `i` lies in the j-th
    interval `[e_j, e_{j+1})`. -/
lemma maxGrp_charac {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) (j : ℕ) :
    maxGrp ps k hne i = j ↔ maxEnds ps k j ≤ (i : ℕ) ∧ (i : ℕ) < maxEnds ps k (j + 1) := by
  constructor
  · intro h
    subst h
    refine ⟨?_, maxGrp_spec_lt hne i⟩
    by_cases h0 : maxGrp ps k hne i = 0
    · rw [h0]
      have hz : maxEnds ps k 0 = 0 := rfl
      omega
    · have hpos : 0 < maxGrp ps k hne i := by omega
      have h1le : 1 ≤ maxGrp ps k hne i := by omega
      have hmgrfl : maxGrp ps k hne i = Nat.find (maxEnds_find_witness hne i) := rfl
      have hmin := @Nat.find_min (fun n => (i : ℕ) < maxEnds ps k (n + 1)) _
        (maxEnds_find_witness hne i) (maxGrp ps k hne i - 1) (by omega)
      rw [Nat.sub_add_cancel h1le] at hmin
      have hlt : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
      omega
  · rintro ⟨h1, h2⟩
    rw [maxGrp, Nat.find_eq_iff]
    refine ⟨h2, ?_⟩
    intro m hm
    have hme : maxEnds ps k (m + 1) ≤ maxEnds ps k j :=
      maxEnds_mono hne (m + 1) j (by omega)
    have hlt : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
    omega

lemma maxGrp_zero {ps : PreSlice Q} {k : ℕ} (hne : 0 < ps.length)
    (i : Fin ps.length) (hi : (i : ℕ) = 0) : maxGrp ps k hne i = 0 := by
  have hifin : i = ⟨0, hne⟩ := Fin.ext hi
  rw [hifin]
  rw [maxGrp, Nat.find_eq_iff]
  refine ⟨?_, ?_⟩
  · change (0 : ℕ) < groupEnd ps k 0
    have hge := groupEnd_ge_succ ps k 0 hne
    omega
  · intro m hm
    omega

/-- **The maximal-collapse `MergeSpec` (det:1264–1268):** the greedy coarsest
    admissible grouping — each interval extends as far as C1/C2 allow. -/
noncomputable def maxCollapseSpec (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length) :
    MergeSpec ps k where
  ps_ne := hne
  grp := fun i => maxGrp ps k hne i
  mono := fun i j hij => by
    by_contra hcon
    have h1 : maxEnds ps k (maxGrp ps k hne i) ≤ (i : ℕ) := maxGrp_spec_ge hne i
    have h2 : (j : ℕ) < maxEnds ps k (maxGrp ps k hne j + 1) := maxGrp_spec_lt hne j
    have hme : maxEnds ps k (maxGrp ps k hne j + 1)
        ≤ maxEnds ps k (maxGrp ps k hne i) :=
      maxEnds_mono hne (maxGrp ps k hne j + 1) (maxGrp ps k hne i) (by omega)
    omega
  start0 := maxGrp_zero hne _ rfl
  noSkip := fun i h => by
    show maxGrp ps k hne ⟨(i : ℕ) + 1, h⟩ ≤ maxGrp ps k hne i + 1
    by_cases hlt : (i : ℕ) + 1 < maxEnds ps k (maxGrp ps k hne i + 1)
    · exact Nat.le_trans (maxGrp_le_of hne i h _ hlt) (Nat.le_succ _)
    · have hspec : (i : ℕ) < maxEnds ps k (maxGrp ps k hne i + 1) := maxGrp_spec_lt hne i
      have hcap : maxEnds ps k (maxGrp ps k hne i + 1) ≤ ps.length :=
        maxEnds_le (maxGrp ps k hne i + 1)
      have hi1 : maxEnds ps k (maxGrp ps k hne i + 1) = (i : ℕ) + 1 := by omega
      have hpos : maxEnds ps k (maxGrp ps k hne i + 1) < ps.length := by
        rw [hi1]
        have him := i.isLt
        omega
      have hg : maxEnds ps k (maxGrp ps k hne i + 1) + 1
          ≤ maxEnds ps k (maxGrp ps k hne i + 2) :=
        groupEnd_ge_succ ps k (maxEnds ps k (maxGrp ps k hne i + 1)) hpos
      have hg' : maxEnds ps k (maxGrp ps k hne i + 1 + 1)
          ≥ maxEnds ps k (maxGrp ps k hne i + 1) + 1 := hg
      exact maxGrp_le_of hne i h _ (by omega)
  lt_k_single := fun l hlt i hi => by
    have hne0 : maxEnds ps k (maxGrp ps k hne l + 1) ≠ 0 := by
      have hlt2 : (l : ℕ) < maxEnds ps k (maxGrp ps k hne l + 1) := maxGrp_spec_lt hne l
      omega
    obtain ⟨h1, _⟩ := groupEnd_spec ps k (maxEnds ps k (maxGrp ps k hne l))
    obtain ⟨hge, hadm⟩ := h1 hne0
    obtain ⟨hc1, _⟩ := hadm
    have hsingle : maxEnds ps k (maxGrp ps k hne l + 1)
        = maxEnds ps k (maxGrp ps k hne l) + 1 :=
      hc1 l (maxGrp_spec_ge hne l) (maxGrp_spec_lt hne l) hlt
    obtain ⟨hi1, hi2⟩ := (maxGrp_charac hne i (maxGrp ps k hne l)).mp hi
    have hl_mem : maxEnds ps k (maxGrp ps k hne l) ≤ (l : ℕ) := maxGrp_spec_ge hne l
    have hl_lt : (l : ℕ) < maxEnds ps k (maxGrp ps k hne l + 1) := maxGrp_spec_lt hne l
    have hiA : (i : ℕ) ≤ maxEnds ps k (maxGrp ps k hne l) := by omega
    have hlA : (l : ℕ) ≤ maxEnds ps k (maxGrp ps k hne l) := by omega
    omega
  eq_k_right := fun l hlk i hi => by
    by_contra hcon
    have hne0 : maxEnds ps k (maxGrp ps k hne l + 1) ≠ 0 := by
      have hlt2 : (l : ℕ) < maxEnds ps k (maxGrp ps k hne l + 1) := maxGrp_spec_lt hne l
      omega
    obtain ⟨h1, _⟩ := groupEnd_spec ps k (maxEnds ps k (maxGrp ps k hne l))
    obtain ⟨hge, hadm⟩ := h1 hne0
    obtain ⟨_, hc2⟩ := hadm
    have hlast : (l : ℕ) + 1 = maxEnds ps k (maxGrp ps k hne l + 1) :=
      hc2 l (maxGrp_spec_ge hne l) (maxGrp_spec_lt hne l) hlk
    obtain ⟨hi1, hi2⟩ := (maxGrp_charac hne i (maxGrp ps k hne l)).mp hcon
    have hl_mem : maxEnds ps k (maxGrp ps k hne l) ≤ (l : ℕ) := maxGrp_spec_ge hne l
    omega

/-- The local forced-boundary predicate of the maximal-collapse grouping: the
    boundary after `j` is forced by a C1/C2 violation.  This is the abstract
    mirror of the executable `bannedAt`. -/
def maxBanned (ps : PreSlice Q) (k j : ℕ) : Bool :=
  if hj : j + 1 < ps.length then
    decide ((ps[j]'(Nat.lt_of_succ_lt hj)).r < k
      ∨ (ps[j + 1]'hj).r < k
      ∨ (ps[j]'(Nat.lt_of_succ_lt hj)).r = k)
  else false

lemma maxBanned_true {ps : PreSlice Q} {k j : ℕ} (hj : j + 1 < ps.length) :
    maxBanned ps k j = true ↔
      (ps[j]'(Nat.lt_of_succ_lt hj)).r < k
        ∨ (ps[j + 1]'hj).r < k
        ∨ (ps[j]'(Nat.lt_of_succ_lt hj)).r = k := by
  simp only [maxBanned, dite_eq_left hj, decide_eq_true_iff]

lemma maxBanned_false {ps : PreSlice Q} {k j : ℕ} (hj : j + 1 < ps.length) :
    maxBanned ps k j = false ↔
      k ≤ (ps[j]'(Nat.lt_of_succ_lt hj)).r
        ∧ k ≤ (ps[j + 1]'hj).r
        ∧ (ps[j]'(Nat.lt_of_succ_lt hj)).r ≠ k := by
  rw [← Bool.not_eq_true, maxBanned_true hj]
  constructor
  · intro h
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩ (h4 | h5 | h6) <;> omega

/-- A forced boundary blocks every admissible group that would contain both
    `i` and `i + 1`. -/
lemma not_groupAdmissible_of_maxBanned {ps : PreSlice Q} {k a b i : ℕ}
    (hai : a ≤ i) (hib : i + 1 < b) (hj : i + 1 < ps.length)
    (hban : maxBanned ps k i = true) :
    ¬ GroupAdmissible ps k a b := by
  intro hGA
  obtain ⟨hc1, hc2⟩ := hGA
  have hi_lt : i < ps.length := by omega
  rcases (maxBanned_true hj).mp hban with hlt_i | hlt_i1 | heq_i
  · have h := hc1 ⟨i, hi_lt⟩ (by simpa using hai)
      (by simpa using Nat.lt_of_succ_lt hib) (by simpa using hlt_i)
    omega
  · have h := hc1 ⟨i + 1, hj⟩ (by simpa using Nat.le_trans hai (Nat.le_succ i))
      (by simpa using hib) (by simpa using hlt_i1)
    omega
  · have h := hc2 ⟨i, hi_lt⟩ (by simpa using hai)
      (by simpa using Nat.lt_of_succ_lt hib) (by simpa using heq_i)
    have h' : (i : ℕ) + 1 = b := by simpa using h
    omega

/-- Extending an admissible group `[a, b)` by one position is admissible iff
    the boundary after `b - 1` is not forced. -/
lemma groupAdmissible_extend {ps : PreSlice Q} {k a b : ℕ}
    (hab : a < b) (hb : b < ps.length) (hGA : GroupAdmissible ps k a b) :
    GroupAdmissible ps k a (b + 1) ↔ maxBanned ps k (b - 1) = false := by
  have hbm1 : b - 1 < ps.length := by omega
  have hj : b - 1 + 1 < ps.length := by omega
  constructor
  · intro hGA'
    obtain ⟨hc1', hc2'⟩ := hGA'
    rw [maxBanned_false hj]
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      have h := hc1' ⟨b - 1, hbm1⟩ (by simpa using show a ≤ b - 1 by omega)
        (by simp)
        (by simpa using Nat.lt_of_not_le hlt)
      omega
    · by_contra hlt
      have hlt' : (ps[b]'hb).r < k := by
        have h1 : (ps[b - 1 + 1]'(by omega)).r < k := Nat.lt_of_not_le hlt
        simpa only [show b - 1 + 1 = b by omega] using h1
      have h := hc1' ⟨b, hb⟩ (by simpa using show a ≤ b by omega)
        (by simp) (by simpa using hlt')
      omega
    · intro heq
      have h := hc2' ⟨b - 1, hbm1⟩ (by simpa using show a ≤ b - 1 by omega)
        (by simp) (by simpa using heq)
      have h' : b - 1 + 1 = b + 1 := by simpa using h
      omega
  · intro hban
    rw [maxBanned_false hj] at hban
    obtain ⟨hge_bm1, hge_b, hne_bm1⟩ := hban
    obtain ⟨hc1, hc2⟩ := hGA
    constructor
    · intro l hal hlb hrl
      by_cases hlb' : (l : ℕ) < b
      · have hcl := hc1 l hal hlb' hrl
        have hl : (l : ℕ) = b - 1 := by omega
        have hfin : l = (⟨b - 1, hbm1⟩ : Fin ps.length) := Fin.ext hl
        subst hfin
        have hrl' : (ps[b - 1]'hbm1).r < k := by simpa using hrl
        exact absurd hge_bm1 (not_le.mpr hrl')
      · have hl : (l : ℕ) = b := by have := l.isLt; omega
        have hfin : l = (⟨b, hb⟩ : Fin ps.length) := Fin.ext hl
        subst hfin
        have hrl' : (ps[b]'hb).r < k := by simpa using hrl
        have hge_b' : k ≤ (ps[b]'hb).r := by
          simpa only [show b - 1 + 1 = b by omega] using hge_b
        exact absurd hge_b' (not_le.mpr hrl')
    · intro l hal hlb hrl
      by_cases hlb' : (l : ℕ) < b
      · have hcl := hc2 l hal hlb' hrl
        have hl : (l : ℕ) = b - 1 := by omega
        have hfin : l = (⟨b - 1, hbm1⟩ : Fin ps.length) := Fin.ext hl
        subst hfin
        have hrl' : (ps[b - 1]'hbm1).r = k := by simpa using hrl
        exact absurd hrl' hne_bm1
      · have hl : (l : ℕ) = b := by have := l.isLt; omega
        omega

/-- The greedy label increments exactly at forced boundaries. -/
lemma maxGrp_succ_eq (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length)
    (i : Fin ps.length) (hi : (i : ℕ) + 1 < ps.length) :
    maxGrp ps k hne ⟨(i : ℕ) + 1, hi⟩
      = maxGrp ps k hne i + (if maxBanned ps k (i : ℕ) then 1 else 0) := by
  set a := maxGrp ps k hne i with ha
  have hmono : a ≤ maxGrp ps k hne ⟨(i : ℕ) + 1, hi⟩ :=
    (maxCollapseSpec ps k hne).mono i ⟨(i : ℕ) + 1, hi⟩ (by simp)
  have hskip : maxGrp ps k hne ⟨(i : ℕ) + 1, hi⟩ ≤ a + 1 :=
    (maxCollapseSpec ps k hne).noSkip i hi
  by_cases hban : maxBanned ps k (i : ℕ) = true
  · rw [ite_eq_left hban]
    by_contra hne'
    have heq : maxGrp ps k hne ⟨(i : ℕ) + 1, hi⟩ = a := by omega
    obtain ⟨hae, hie'⟩ := (maxGrp_charac hne i a).mp rfl
    have he'l : (i : ℕ) + 1 < maxEnds ps k (a + 1) := by
      have h2 := ((maxGrp_charac hne ⟨(i : ℕ) + 1, hi⟩ a).mp heq).2
      simpa using h2
    have he'ne : maxEnds ps k (a + 1) ≠ 0 := by omega
    obtain ⟨_, hGA⟩ := (groupEnd_spec ps k (maxEnds ps k a)).1 he'ne
    exact not_groupAdmissible_of_maxBanned (hai := hae) (hib := he'l) (hj := hi) hban hGA
  · rw [ite_eq_right hban]
    by_contra hne'
    have heq : maxGrp ps k hne ⟨(i : ℕ) + 1, hi⟩ = a + 1 := by omega
    obtain ⟨hae, hie'⟩ := (maxGrp_charac hne i a).mp rfl
    have he'e : maxEnds ps k (a + 1) = (i : ℕ) + 1 := by
      obtain ⟨h1, _⟩ := (maxGrp_charac hne ⟨(i : ℕ) + 1, hi⟩ (a + 1)).mp heq
      have h1' : maxEnds ps k (a + 1) ≤ (i : ℕ) + 1 := by simpa using h1
      omega
    have hb' : maxEnds ps k (a + 1) < ps.length := by omega
    have he'ne : maxEnds ps k (a + 1) ≠ 0 := by omega
    obtain ⟨_, hGA⟩ := (groupEnd_spec ps k (maxEnds ps k a)).1 he'ne
    have hext : GroupAdmissible ps k (maxEnds ps k a) (maxEnds ps k (a + 1) + 1) :=
      (groupAdmissible_extend (hab := by omega) hb' hGA).mpr (by
        rw [he'e]
        simpa using hban)
    obtain ⟨_, hmax⟩ := groupEnd_spec ps k (maxEnds ps k a)
    have hgt' : groupEnd ps k (maxEnds ps k a) < maxEnds ps k (a + 1) + 1 := by
      change maxEnds ps k (a + 1) < maxEnds ps k (a + 1) + 1
      omega
    have hlen : maxEnds ps k (a + 1) + 1 ≤ ps.length := by omega
    exact hmax (maxEnds ps k (a + 1) + 1) hgt' hlen ⟨by omega, hext⟩

/-- The greedy label is the count of forced boundaries before the position. -/
lemma maxGrp_eq_count (ps : PreSlice Q) (k : ℕ) (hne : 0 < ps.length)
    (i : Fin ps.length) :
    maxGrp ps k hne i
      = ((List.range (i : ℕ)).filter (maxBanned ps k)).length := by
  suffices h : ∀ n (hn : n < ps.length),
      maxGrp ps k hne ⟨n, hn⟩ = ((List.range n).filter (maxBanned ps k)).length by
    exact h (i : ℕ) i.isLt
  intro n
  induction n with
  | zero =>
    intro hn
    rw [maxGrp_zero hne ⟨0, hn⟩ rfl]
    simp
  | succ n ih =>
    intro hn
    have hn' : n < ps.length := by omega
    have hs := maxGrp_succ_eq ps k hne ⟨n, hn'⟩ hn
    rw [ih hn'] at hs
    rw [hs, List.range_succ, List.filter_append, List.length_append]
    by_cases hb : maxBanned ps k n = true <;> simp [hb]

/-- **A merge strategy (det:1128–1133):** `merge` is nondeterministic; a
    strategy fixes one admissible grouping per transition.  The choice may
    depend on the pruned slice, the transition's dominating rank `k`, and
    the green set `G` (the Safra-style subtree collapse needs `G`,
    det:1273–1281). -/
structure MergeStrategy (Q : Type*) where
  /-- Choose a merge spec for a nonempty pruned slice, given the dominating
      rank `k` and the green set `G`. -/
  choose : (ps : PreSlice Q) → (k : ℕ) → (G : Set ℕ) → 0 < ps.length →
    MergeSpec ps k

/-- The identity (Muller–Schupp) strategy: singleton groups (det:1260–1262). -/
def identityMergeStrategy (Q : Type*) : MergeStrategy Q where
  choose ps _ _ hne := identityMergeSpec ps _ hne

/-- The maximal-collapse strategy (det:1264–1268): the greedy coarsest
    admissible grouping. -/
noncomputable def maxCollapseStrategy (Q : Type*) : MergeStrategy Q where
  choose ps k _ hne := maxCollapseSpec ps k hne

section Safra

open Classical in
/-- The start of the subtree interval of a slice position: one past the
    nearest position to the LEFT with rank `≤` its rank (`0` when none) —
    the thesis's `lsibling(l) + 1`, the left boundary of `l`'s subtree
    (det:513–515). -/
noncomputable def safraStart (ps : PreSlice Q) (l : Fin ps.length) : ℕ :=
  let js : List ℕ :=
    (((List.range (l : ℕ)).attach).filter
      (fun j => (ps[j.1]'(by have h := List.mem_range.mp j.2; omega)).r
        ≤ (ps[l]'l.isLt).r)).map (·.1)
  if js = [] then 0 else js.foldr max 0 + 1

open Classical in
/-- A green rank usable by the Safra grouping: in `G` and at least `k`.
    At the real call sites `G` is `prune`'s green set and `k` its dominating
    rank, so this guard is vacuous there (`domRank_le_of_green`); it makes
    the constraint proofs available for arbitrary `(k, G)` inputs. -/
def safraGreen (k : ℕ) (G : Set ℕ) (r : ℕ) : Prop := r ∈ G ∧ k ≤ r

open Classical in
/-- The Safra subtree coverage: position `i` lies in the subtree interval
    of a green rank (det:1273–1281). -/
noncomputable def safraCovered (ps : PreSlice Q) (k : ℕ) (G : Set ℕ) (i : ℕ) : Prop :=
  ∃ l : Fin ps.length, safraGreen k G (ps[l]'l.isLt).r
    ∧ safraStart ps l ≤ i ∧ i ≤ (l : ℕ)

open Classical in
/-- A boundary `(b-1 | b)` is cut when no green subtree spans it — the
    interval boundaries of the Safra grouping. -/
noncomputable def safraCut (ps : PreSlice Q) (k : ℕ) (G : Set ℕ) (b : ℕ) : Prop :=
  ¬ ∃ l : Fin ps.length, safraGreen k G (ps[l]'l.isLt).r
    ∧ safraStart ps l ≤ b - 1 ∧ b ≤ (l : ℕ)

open Classical in
/-- The Safra group label, by the boundary-increment recursion:
    `grp i = #{cut boundaries in [1, i]}`. -/
noncomputable def safraGrpFun (ps : PreSlice Q) (k : ℕ) (G : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => safraGrpFun ps k G n + (if safraCut ps k G (n + 1) then 1 else 0)

open Classical in
/-- The Safra group label of a slice position. -/
noncomputable def safraGrp (ps : PreSlice Q) (k : ℕ) (G : Set ℕ)
    (i : Fin ps.length) : ℕ :=
  safraGrpFun ps k G (i : ℕ)


open Classical in
@[simp] lemma safraGrpFun_succ (ps : PreSlice Q) (k : ℕ) (G : Set ℕ) (n : ℕ) :
    safraGrpFun ps k G (n + 1)
      = safraGrpFun ps k G n + (if safraCut ps k G (n + 1) then 1 else 0) := rfl

open Classical in
/-- `foldr max` bounds each member. -/
private lemma le_foldr_max {js : List ℕ} {j : ℕ} (hj : j ∈ js) :
    j ≤ js.foldr max 0 := by
  induction js with
  | nil => exact absurd hj (by simp)
  | cons a t ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

open Classical in
/-- **The subtree minimality:** a position `i` at or after the subtree start
    of `l` and strictly left of `l` has rank strictly larger than `l`'s. -/
lemma safraStart_le_rank_lt {ps : PreSlice Q} {l : Fin ps.length} {i : ℕ}
    (hi : safraStart ps l ≤ i) (hil : i < (l : ℕ)) :
    (ps[l]'l.isLt).r < (ps[i]'(by omega)).r := by
  by_contra hcon
  push Not at hcon
  have hmem : (⟨i, List.mem_range.mpr hil⟩ : {x // x ∈ List.range (l : ℕ)})
      ∈ ((List.range (l : ℕ)).attach).filter
      (fun j => (ps[j.1]'(by have h := List.mem_range.mp j.2; omega)).r
        ≤ (ps[l]'l.isLt).r) := by
    rw [List.mem_filter]
    exact ⟨List.mem_attach _ _, by simpa using hcon⟩
  have hmap : i ∈ ((((List.range (l : ℕ)).attach).filter
      (fun j => (ps[j.1]'(by have h := List.mem_range.mp j.2; omega)).r
        ≤ (ps[l]'l.isLt).r)).map (·.1)) :=
    List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hstart : safraStart ps l
      = ((((List.range (l : ℕ)).attach).filter
          (fun j => (ps[j.1]'(by have h := List.mem_range.mp j.2; omega)).r
            ≤ (ps[l]'l.isLt).r)).map (·.1)).foldr max 0 + 1 := by
    dsimp only [safraStart]
    rw [ite_eq_right (List.ne_nil_of_mem hmap)]
  rw [hstart] at hi
  have := le_foldr_max hmap
  omega


open Classical in
/-- If the boundary at `b` is not cut, the position `b` itself has rank
    `> k` (it is covered strictly inside a green subtree, unless it *is*
    the green position). -/
lemma k_le_rank_of_not_cut_self {ps : PreSlice Q} {k : ℕ} {G : Set ℕ} {b : ℕ}
    (hb : b < ps.length) (h : ¬ safraCut ps k G b) :
    k ≤ (ps[b]'hb).r := by
  have he : ∃ l : Fin ps.length, safraGreen k G (ps[l]'l.isLt).r
      ∧ safraStart ps l ≤ b - 1 ∧ b ≤ (l : ℕ) := Classical.not_not.mp (by
    simpa only [safraCut] using h)
  obtain ⟨l, hg, hs, hl⟩ := he
  rcases Nat.lt_or_ge b (l : ℕ) with hlt | hge
  · have hgt := safraStart_le_rank_lt (ps := ps) (l := l) (i := b) (by omega) hlt
    have hkg : k ≤ (ps[l]'l.isLt).r := hg.2
    have hbridge : ((ps[b]'(by omega)).r) = ((ps[b]'hb).r) := rfl
    omega
  · have hlb : (l : ℕ) = b := by omega
    have hfin : l = ⟨b, hb⟩ := Fin.ext hlb
    subst hfin
    exact hg.2

open Classical in
/-- If the boundary just right of `b` is not cut, the position `b` has rank
    `> k` (it sits strictly inside a green subtree). -/
lemma k_lt_rank_of_not_cut_succ {ps : PreSlice Q} {k : ℕ} {G : Set ℕ} {b : ℕ}
    (hb : b < ps.length) (h : ¬ safraCut ps k G (b + 1)) :
    k < (ps[b]'hb).r := by
  have he : ∃ l : Fin ps.length, safraGreen k G (ps[l]'l.isLt).r
      ∧ safraStart ps l ≤ (b + 1) - 1 ∧ b + 1 ≤ (l : ℕ) := Classical.not_not.mp (by
    simpa only [safraCut] using h)
  obtain ⟨l, hg, hs, hl⟩ := he
  have hlt : b < (l : ℕ) := by omega
  have hgt := safraStart_le_rank_lt (ps := ps) (l := l) (i := b) (by omega) hlt
  have hkg : k ≤ (ps[l]'l.isLt).r := hg.2
  have hbridge : ((ps[b]'(by omega)).r) = ((ps[b]'hb).r) := rfl
  omega

open Classical in
/-- The group label is monotone in the position. -/
lemma safraGrpFun_mono (ps : PreSlice Q) (k : ℕ) (G : Set ℕ) :
    ∀ n m : ℕ, n ≤ m → safraGrpFun ps k G n ≤ safraGrpFun ps k G m := by
  intro n m h
  induction m with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · have hnm : n ≤ m := by omega
      have hstep : safraGrpFun ps k G m ≤ safraGrpFun ps k G (m + 1) := by
        rw [safraGrpFun_succ]
        split <;> omega
      omega
    · have hnm1 : n = m + 1 := by omega
      subst hnm1
      rfl

open Classical in
/-- **Equal group labels expose no cut boundary in between** (the key
    counting fact of the increment recursion). -/
lemma safraGrpFun_no_cut (ps : PreSlice Q) (k : ℕ) (G : Set ℕ) {b : ℕ} :
    ∀ n : ℕ, b ≤ n → safraGrpFun ps k G b = safraGrpFun ps k G n →
      ∀ m : ℕ, b < m → m ≤ n → ¬ safraCut ps k G m := by
  intro n
  induction n with
  | zero => intro _ _ m hbm hmn; omega
  | succ n ih =>
    intro hbn hb m hbm hmn
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have hmn' : m ≤ n := by omega
      have hgn : safraGrpFun ps k G b = safraGrpFun ps k G n := by
        have h1 : safraGrpFun ps k G b ≤ safraGrpFun ps k G n :=
          safraGrpFun_mono ps k G b n (by omega)
        have h2 : safraGrpFun ps k G n ≤ safraGrpFun ps k G b := by
          rw [hb]
          exact safraGrpFun_mono ps k G n (n + 1) (Nat.le_succ n)
        exact le_antisymm h1 h2
      exact ih (by omega) hgn m hbm hmn'
    · have hm : m = n + 1 := by omega
      subst hm
      rcases Nat.lt_or_ge b (n + 1) with hblt | hbge
      · have hgn : safraGrpFun ps k G b = safraGrpFun ps k G n := by
          have h1 : safraGrpFun ps k G b ≤ safraGrpFun ps k G n :=
            safraGrpFun_mono ps k G b n (by omega)
          have h2 : safraGrpFun ps k G n ≤ safraGrpFun ps k G b := by
            rw [hb]
            exact safraGrpFun_mono ps k G n (n + 1) (Nat.le_succ n)
          exact le_antisymm h1 h2
        by_contra hc
        rw [safraGrpFun_succ, hgn, ite_eq_left hc] at hb
        omega
      · omega

open Classical in
/-- **The Safra emulation merge spec (det:1273–1281):** groups are the
    intervals spanned by green ranks' complete subtrees; positions outside
    every green subtree are singletons.  Equivalently, the boundaries are
    the positions not spanned by a green subtree (`safraCut`). -/
noncomputable def safraSpec (ps : PreSlice Q) (k : ℕ) (G : Set ℕ)
    (hne : 0 < ps.length) : MergeSpec ps k where
  ps_ne := hne
  grp := safraGrp ps k G
  mono := fun i j hij => by
    change safraGrpFun ps k G (i : ℕ) ≤ safraGrpFun ps k G (j : ℕ)
    exact safraGrpFun_mono ps k G (i : ℕ) (j : ℕ) hij
  start0 := rfl
  noSkip := fun i _ => by
    change safraGrpFun ps k G ((i : ℕ) + 1) ≤ safraGrpFun ps k G (i : ℕ) + 1
    rw [safraGrpFun_succ]
    split <;> omega
  lt_k_single := fun l hlk i hig => by
    by_cases hil : (i : ℕ) = (l : ℕ)
    · exact hil
    rcases Nat.lt_or_ge (i : ℕ) (l : ℕ) with hlt | hge
    · -- i < l: the boundary at l is not cut (equal labels), so `l` has rank ≥ k
      have hnc : ¬ safraCut ps k G (l : ℕ) :=
        safraGrpFun_no_cut (ps := ps) (k := k) (G := G) (b := (i : ℕ)) (l : ℕ)
          (by omega) (by simpa only [safraGrp] using hig) (l : ℕ)
          (by omega) (by omega)
      have hkr := k_le_rank_of_not_cut_self (ps := ps) (k := k) (G := G) l.isLt hnc
      have hlk' : (ps[(l : ℕ)]'l.isLt).r < k := hlk
      omega
    · -- l < i: the boundary at l+1 is not cut, so `l` has rank > k
      have hnc : ¬ safraCut ps k G ((l : ℕ) + 1) :=
        safraGrpFun_no_cut (ps := ps) (k := k) (G := G) (b := (l : ℕ)) (i : ℕ)
          (by omega) (by simpa only [safraGrp] using hig.symm) ((l : ℕ) + 1)
          (by omega) (by omega)
      have hkr := k_lt_rank_of_not_cut_succ (ps := ps) (k := k) (G := G) l.isLt hnc
      have hlk' : (ps[(l : ℕ)]'l.isLt).r < k := hlk
      omega
  eq_k_right := fun l hlk i hli hig => by
    have hnc : ¬ safraCut ps k G ((l : ℕ) + 1) :=
      safraGrpFun_no_cut (ps := ps) (k := k) (G := G) (b := (l : ℕ)) (i : ℕ)
        (by omega) (by simpa only [safraGrp] using hig.symm) ((l : ℕ) + 1)
        (by omega) (by omega)
    have hkr := k_lt_rank_of_not_cut_succ (ps := ps) (k := k) (G := G) l.isLt hnc
    have hlk' : (ps[(l : ℕ)]'l.isLt).r = k := hlk
    omega

open Classical in
/-- The Safra strategy (`prp:emulate-safra`, det:1289–1294), pluggable into
    the σ-general suite. -/
noncomputable def safraStrategy (Q : Type*) : MergeStrategy Q where
  choose ps k G hne := safraSpec ps k G hne

end Safra

end LeanNbadet.Determinize
