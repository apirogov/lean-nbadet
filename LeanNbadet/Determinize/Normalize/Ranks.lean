/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Normalize.Defs
public import LeanNbadet.Determinize.MergeTheory

/-!
# Dense-rank arithmetic of `normalize`

## Contents
- The rank arithmetic (`normalize_rank_lt_length`, `normalize_dense_rank_le`,
  `normalize_dense_rank_ge_of_frozen`, `normalize_dense_rank_eq_of_lt_k`).
- Merged-slice bridges (`mergeSlice_dense_rank_eq_of_lt_k`,
  `mergeSlice_trans_lt_k_get`).
- Order, injectivity and surjectivity (`normalize_order_respecting`,
  `normalize_rank_injective`, `normalize_rank_surjective`) and the rank
  (in)equality characterizations.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Helper: the `< r`-filter and `= r`-filter on a list are disjoint (per
    element: `<` and `=` are mutually exclusive on `ℕ`), so their lengths sum to
    at most the list length. -/
private lemma filter_lt_add_filter_eq_le (l : List (PreEntry Q)) (r : ℕ) :
    (l.filter (fun e => e.r < r)).length + (l.filter (fun e => e.r = r)).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hlt : hd.r < r
    · have heq : ¬ hd.r = r := by omega
      have h1 : (hd :: tl).filter (fun e => e.r < r) = hd :: tl.filter (fun e => e.r < r) := by
        simp [  hlt]
      have h2 : (hd :: tl).filter (fun e => e.r = r) = tl.filter (fun e => e.r = r) := by
        simp [  heq]
      rw [h1, h2, List.length_cons, List.length_cons]
      omega
    · by_cases heq : hd.r = r
      · have h1 : (hd :: tl).filter (fun e => e.r < r) = tl.filter (fun e => e.r < r) := by
          simp [  hlt]
        have h2 : (hd :: tl).filter (fun e => e.r = r) = hd :: tl.filter (fun e => e.r = r) := by
          simp [  heq]
        rw [h1, h2, List.length_cons, List.length_cons]
        omega
      · have h1 : (hd :: tl).filter (fun e => e.r < r) = tl.filter (fun e => e.r < r) := by
          simp [  hlt]
        have h2 : (hd :: tl).filter (fun e => e.r = r) = tl.filter (fun e => e.r = r) := by
          simp [  heq]
        rw [h1, h2, List.length_cons]
        omega

/-- `normalize` reranks into `Fin ps.length`: the new rank of position `i` is
    `< ps.length`. The new rank counts `#{j : .r_j < .r_i} + #{j < i : .r_j = .r_i}`,
    a set not containing position `i` itself (since `.r_i < .r_i` is false and
    `i < i` is false), so its size is `< ps.length`. Concretely: split
    `ps.filter (= r)` into `(take i)` and `(drop i)` parts via `List.filter_append`;
    the `(drop i)` part contains position `i` (length `≥ 1`); together with the
    `(< r)`-vs-`(= r)` disjointness helper, `new_rank + 1 ≤ ps.length`. -/
lemma normalize_rank_lt_length (ps : PreSlice Q) (i : ℕ) (h : i < ps.length) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).r < ps.length := by
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  have hi' : i < (normalize ps).length := hlen.symm ▸ h
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'h).r
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  have h_filter_app : ps.filter (fun e' => e'.r = r) =
      (ps.take i).filter (fun e' => e'.r = r) ++ (ps.drop i).filter (fun e' => e'.r = r) := by
    rw [← List.filter_append, List.take_append_drop]
  have h_i_in_drop : ps[i]'h ∈ (ps.drop i).filter (fun e' => e'.r = r) := by
    have h_drop_len : (ps.drop i).length = ps.length - i := by exact List.length_drop
    have h_drop_pos : 0 < (ps.drop i).length := by rw [h_drop_len]; omega
    have h0 : (ps.drop i)[0]'h_drop_pos = ps[i]'h := by
      simp only [List.getElem_drop, add_zero]
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true_iff.mpr rfl⟩
    rw [← h0]
    exact List.getElem_mem h_drop_pos
  have h_drop_ne : (ps.drop i).filter (fun e' => e'.r = r) ≠ [] := List.ne_nil_of_mem h_i_in_drop
  have h_drop_len : 1 ≤ ((ps.drop i).filter (fun e' => e'.r = r)).length := by
    by_contra hgt; rw [not_le] at hgt
    have hzero : ((ps.drop i).filter (fun e' => e'.r = r)).length = 0 := by omega
    rw [← List.eq_nil_iff_length_eq_zero] at hzero
    exact h_drop_ne hzero
  have h_partition := filter_lt_add_filter_eq_le ps r
  rw [h_filter_app, List.length_append] at h_partition
  omega

/-- Helper: position `i` is in `(ps.drop i).filter(= r)` when `ps[i].r = r`
    (so the latter's length is `≥ 1`). -/
private lemma drop_filter_pos (ps : PreSlice Q) (r : ℕ) (i : ℕ)
    (h : i < ps.length) (hir : (ps[i]'h).r = r) :
    1 ≤ ((ps.drop i).filter (fun e' => e'.r = r)).length := by
  have h_drop_len : (ps.drop i).length = ps.length - i := by exact List.length_drop
  have h_drop_pos : 0 < (ps.drop i).length := by rw [h_drop_len]; omega
  have h0 : (ps.drop i)[0]'h_drop_pos = ps[i]'h := by
    simp only [List.getElem_drop, add_zero]
  have h_in_filter : ps[i]'h ∈ (ps.drop i).filter (fun e' => e'.r = r) := by
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true_iff.mpr hir⟩
    rw [← h0]; exact List.getElem_mem h_drop_pos
  have h_ne : (ps.drop i).filter (fun e' => e'.r = r) ≠ [] := List.ne_nil_of_mem h_in_filter
  by_contra hgt; rw [not_le] at hgt
  have hzero : ((ps.drop i).filter (fun e' => e'.r = r)).length = 0 := by omega
  rw [← List.eq_nil_iff_length_eq_zero] at hzero
  exact h_ne hzero

/-- Helper: for `rj < rk`, the `(< rj)`-filter and `(= rj)`-filter lengths sum to
    at most the `(< rk)`-filter length (every `< rj` and `= rj` element is `< rk`;
    trichotomy on each element's rank vs `rj`, `rk`). -/
private lemma filter_lt_add_filter_eq_le_of_lt (l : List (PreEntry Q)) (rj rk : ℕ) (h : rj < rk) :
    (l.filter (fun e => e.r < rj)).length + (l.filter (fun e => e.r = rj)).length ≤
      (l.filter (fun e => e.r < rk)).length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.r < rj
    · have h2 : (hd :: tl).filter (fun e => e.r < rj) = hd :: tl.filter (fun e => e.r < rj) := by
        simp [  h1]
      have h_in : hd.r < rk := by omega
      have h3 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
        simp [  h_in]
      have hne : ¬ hd.r = rj := by omega
      have h4 : (hd :: tl).filter (fun e => e.r = rj) = tl.filter (fun e => e.r = rj) := by
        simp [  hne]
      rw [h2, h3, h4, List.length_cons, List.length_cons]; omega
    · by_cases h2 : hd.r = rj
      · have h_in : hd.r < rk := by omega
        have h3 : (hd :: tl).filter (fun e => e.r < rj) = tl.filter (fun e => e.r < rj) := by
          simp [  h1]
        have h4 : (hd :: tl).filter (fun e => e.r = rj) = hd :: tl.filter (fun e => e.r = rj) := by
          simp [  h2]
        have h5 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
          simp [  h_in]
        rw [h3, h4, h5, List.length_cons, List.length_cons]; omega
      · have h3 : (hd :: tl).filter (fun e => e.r < rj) = tl.filter (fun e => e.r < rj) := by
          simp [  h1]
        have h4 : (hd :: tl).filter (fun e => e.r = rj) = tl.filter (fun e => e.r = rj) := by
          simp [  h2]
        by_cases h5 : hd.r < rk
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) :=
            by
            simp [  h5]
          rw [h3, h4, h6, List.length_cons]; omega
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6]; omega

open Classical in
open Classical in
/-- **`normalize` respects the rank preorder (det:436):** if `ps[j].r < ps[k].r`
    then the new rank of `j` is strictly less than the new rank of `k`.

    Key: `new_rank(j) = #{< rj} + #{< j, = rj}`. The `= rj` filter splits at `j`
    into `(take j)` (counted in `new_rank(j)`) and `(drop j)` (containing
    position `j` itself, length `≥ 1`); so `#{< j, = rj} + 1 ≤ #{= rj}`, hence
    `new_rank(j) + 1 ≤ #{< rj} + #{= rj} ≤ #{< rk}` (helper, since `rj < rk`), and
    `#{< rk} ≤ new_rank(k)`. So `new_rank(j) < new_rank(k)`. -/
lemma normalize_order_respecting (ps : PreSlice Q) (j k : ℕ)
    (hj : j < ps.length) (hk : k < ps.length)
    (h : (ps[j]'hj).r < (ps[k]'hk).r) :
    ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r <
      ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r := by
  have hj' : j < (normalize ps).length := (normalize_length ps) ▸ hj
  have hk' : k < (normalize ps).length := (normalize_length ps) ▸ hk
  simp only [normalize, List.getElem_mapIdx]
  set rj := (ps[j]'hj).r
  set rk := (ps[k]'hk).r
  -- #{= rj} = #{< j, = rj} + (drop j).filter(= rj).length  ≥  #{< j, = rj} + 1
  have h_split : ps.filter (fun e' => e'.r = rj) =
      (ps.take j).filter (fun e' => e'.r = rj) ++ (ps.drop j).filter (fun e' => e'.r = rj) := by
    rw [← List.filter_append, List.take_append_drop]
  have h_drop_pos : 1 ≤ ((ps.drop j).filter (fun e' => e'.r = rj)).length :=
    drop_filter_pos ps rj j hj rfl
  -- From h_split: #{= rj} = #{< j, = rj} + (drop j).filter(= rj).length ≥ #{< j, = rj} + 1
  have h_eq_split_len : (ps.filter (fun e' => e'.r = rj)).length =
      ((ps.take j).filter (fun e' => e'.r = rj)).length +
      ((ps.drop j).filter (fun e' => e'.r = rj)).length := by
    rw [h_split, List.length_append]
  have h_eq_ge : ((ps.take j).filter (fun e' => e'.r = rj)).length + 1 ≤
      (ps.filter (fun e' => e'.r = rj)).length := by
    rw [h_eq_split_len]; omega
  -- new_rank(j) + 1 = #{< rj} + #{< j, = rj} + 1 ≤ #{< rj} + #{= rj} ≤ #{< rk}
  have h_part := filter_lt_add_filter_eq_le_of_lt ps rj rk h
  -- new_rank(k) = #{< rk} + #{< k, = rk} ≥ #{< rk}
  omega

/-- Helper: for `i < j` with `ps[i].r = r`, the `(= r)`-filter count of
    `ps.take i` is strictly less than that of `ps.take j` (position `i`
    contributes to the latter but not the former). Proved via the single step
    `take (i+1) = take i ++ [ps[i]]` (filter length `+1`) and `take (i+1) <+ take j`. -/
private lemma take_filter_eq_strict (ps : PreSlice Q) (r : ℕ) (i j : ℕ)
    (hij : i < j) (hj : j ≤ ps.length) (hir : (ps[i]'(by omega : i < ps.length)).r = r) :
    ((ps.take i).filter (fun e' => e'.r = r)).length <
      ((ps.take j).filter (fun e' => e'.r = r)).length := by
  have hi : i < ps.length := by omega
  have h_take_succ : ps.take (i + 1) = ps.take i ++ [ps[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h_filter_cons : [ps[i]'hi].filter (fun e' => e'.r = r) = [ps[i]'hi] := by
    simp [  hir]
  have h_len_succ : ((ps.take (i + 1)).filter (fun e' => e'.r = r)).length =
      ((ps.take i).filter (fun e' => e'.r = r)).length + 1 := by
    rw [h_take_succ, List.filter_append, h_filter_cons, List.length_append, List.length_singleton]
  have h_take_le : i + 1 ≤ j := by omega
  have h_eq_take : ps.take (i + 1) = (ps.take j).take (i + 1) := by
    rw [List.take_take, min_eq_left h_take_le]
  have h_sub : List.Sublist (ps.take (i + 1)) (ps.take j) := by
    rw [h_eq_take]; exact List.take_sublist (i + 1) (ps.take j)
  have h_len_le : ((ps.take (i + 1)).filter (fun e' => e'.r = r)).length ≤
      ((ps.take j).filter (fun e' => e'.r = r)).length :=
    (h_sub.filter _).length_le
  omega

/-- Helper: for `i < j`, `new_rank(i) ≠ new_rank(j)` (the `i < j` case of
    `normalize_rank_injective`). -/
private lemma normalize_rank_injective_lt (ps : PreSlice Q) (i j : ℕ)
    (hi : i < ps.length) (hj : j < ps.length) (hlt : i < j) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≠
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  intro h_eq
  by_cases h_lt : (ps[i]'hi).r < (ps[j]'hj).r
  · have := normalize_order_respecting ps i j hi hj h_lt; omega
  · by_cases h_gt : (ps[j]'hj).r < (ps[i]'hi).r
    · have := normalize_order_respecting ps j i hj hi h_gt; omega
    · have h_eq_r : (ps[i]'hi).r = (ps[j]'hj).r := by omega
      have h_strict := take_filter_eq_strict ps (ps[i]'hi).r i j hlt (by omega) rfl
      have hi' : i < (normalize ps).length := (normalize_length ps) ▸ hi
      have hj' : j < (normalize ps).length := (normalize_length ps) ▸ hj
      simp only [normalize, List.getElem_mapIdx] at h_eq
      set ri := (ps[i]'hi).r
      set rj := (ps[j]'hj).r
      have h_rj_eq : rj = ri := h_eq_r.symm
      have h_a_eq : (ps.filter (fun e' => e'.r < ri)).length =
          (ps.filter (fun e' => e'.r < rj)).length := by rw [h_rj_eq]
      have h_bj_eq : ((ps.take j).filter (fun e' => e'.r = rj)).length =
          ((ps.take j).filter (fun e' => e'.r = ri)).length := by rw [h_rj_eq]
      omega

/-- **`normalize` reranks injectively (det:435):** distinct positions get
    distinct new ranks. Case-split on `i < j` vs `j < i`, applying the `_lt`
    helper (the `j < i` case swaps roles and uses `h_eq.symm`). -/
lemma normalize_rank_injective (ps : PreSlice Q) (i j : ℕ)
    (hi : i < ps.length) (hj : j < ps.length) (hij : i ≠ j) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≠
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
  by_cases h : i < j
  · exact normalize_rank_injective_lt ps i j hi hj h
  · have hlt : j < i := by omega
    have := normalize_rank_injective_lt ps j i hj hi hlt
    intro h_eq; exact this h_eq.symm

end LeanNbadet.Determinize
