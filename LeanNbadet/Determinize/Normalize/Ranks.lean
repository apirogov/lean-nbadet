/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Normalize.Defs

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

/-- A position-injective rank assignment has no repeated rank values. -/
private lemma map_rank_nodup_of_rank_injective (ps : PreSlice Q)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r) :
    (ps.map (·.r)).Nodup := by
  have hlen : (ps.map (·.r)).length = ps.length := by simp
  rw [List.nodup_iff_injective_getElem]
  intro i j h_eq
  have h_i_lt : ↑i < ps.length := by rw [← hlen]; exact i.is_lt
  have h_j_lt : ↑j < ps.length := by rw [← hlen]; exact j.is_lt
  have h_ranks : (ps[↑i]'h_i_lt).r = (ps[↑j]'h_j_lt).r := by
    have h1 : (ps.map (·.r))[↑i]'(i.is_lt) = (ps[↑i]'h_i_lt).r := by simp
    have h2 : (ps.map (·.r))[↑j]'(j.is_lt) = (ps[↑j]'h_j_lt).r := by simp
    rw [← h1, ← h2]; exact h_eq
  by_contra h_ne
  have h_val_ne : (↑i : ℕ) ≠ ↑j := fun h => h_ne (Fin.eq_of_val_eq h)
  exact absurd h_ranks (h_inj ↑i ↑j h_i_lt h_j_lt h_val_ne)

/-- The position-tie count in `normalize` vanishes for injective ranks: no
    entry strictly before position `i` shares `ps[i]`'s rank. -/
private lemma normalize_tie_count_eq_zero (ps : PreSlice Q) (i : ℕ) (h : i < ps.length)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r) :
    ((ps.take i).filter (fun e' => e'.r = (ps[i]'h).r)).length = 0 := by
  set r := (ps[i]'h).r
  by_contra hne
  have h_pos : 0 < ((ps.take i).filter (fun e' => e'.r = r)).length :=
    Nat.pos_of_ne_zero hne
  have h_filter_nonempty : (ps.take i).filter (fun e' => e'.r = r) ≠ [] := by
    by_contra h_nil
    have : ((ps.take i).filter (fun e' => e'.r = r)).length = 0 := by
      rw [h_nil]; simp
    omega
  cases h_filter : (ps.take i).filter (fun e' => e'.r = r) with
  | nil => exact absurd h_filter h_filter_nonempty
  | cons e' _ =>
    have he'_filter_mem : e' ∈ (ps.take i).filter (fun e' => e'.r = r) := by
      rw [h_filter]; exact .head _
    have he'_mem : e' ∈ ps.take i := (List.mem_filter.mp he'_filter_mem).1
    have he'_r : e'.r = r := by
      have h_decide := (List.mem_filter.mp he'_filter_mem).2
      exact decide_eq_true_iff.mp h_decide
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_mem
    have hj_lt_ps : j < ps.length := by
      have : j < (ps.take i).length := hj_lt
      rw [List.length_take] at this
      omega
    have h_j_r : (ps[j]'hj_lt_ps).r = r := by
      have h_take_eq : (ps.take i)[j]'hj_lt = ps[j]'hj_lt_ps := by
        simp [List.getElem_take]
      rw [← h_take_eq, hj_eq]; exact he'_r
    have h_j_lt_i : j < i := by
      have h_take_len : (ps.take i).length = min i ps.length := List.length_take
      have : j < min i ps.length := h_take_len ▸ hj_lt
      omega
    have h_j_ne_i : j ≠ i := by omega
    exact h_inj j i hj_lt_ps h h_j_ne_i (by rw [h_j_r])

/-- The number of entries with rank below `ps[i]`'s rank is at most that rank
    (pigeonhole; injective ranks). -/
private lemma normalize_below_count_le (ps : PreSlice Q) (i : ℕ) (h : i < ps.length)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r) :
    (ps.filter (fun e' => e'.r < (ps[i]'h).r)).length ≤ (ps[i]'h).r := by
  set r := (ps[i]'h).r
  have h_rank_nodup : (ps.map (·.r)).Nodup := map_rank_nodup_of_rank_injective ps h_inj
  have h_filter_sublist : (ps.filter (fun e' => e'.r < r)).Sublist ps := List.filter_sublist
  have h_filter_rank_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
    h_rank_nodup.sublist (List.Sublist.map (·.r) h_filter_sublist)
  have h_card : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset.card =
      ((ps.filter (fun e' => e'.r < r)).map (·.r)).length :=
    List.toFinset_card_of_nodup h_filter_rank_nodup
  have h_sub : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset ⊆ Finset.range r := by
    intro r' hr'
    rw [List.mem_toFinset] at hr'
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hr'
    rw [Finset.mem_range, ← he_r]
    exact decide_eq_true_iff.mp (List.mem_filter.mp he_mem).2
  have h_cardle := Finset.card_le_card h_sub
  rw [h_card, Finset.card_range] at h_cardle
  rw [List.length_map] at h_cardle
  exact h_cardle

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

/-- **Dense rank ≤ original rank (hmono building block):** `normalize` maps
    original rank `r` to dense rank `r'` with `r' ≤ r`, **when the pre-slice's
    ranks are injective**. The dense rank is `#{<r} + #{<i, =r}`. With injectivity,
    `#{<r} ≤ r` (at most `r` distinct values in `{0, ..., r-1}`), and `#{<i, =r} ≤ 1`
    (at most one entry with rank `= r` before position `i`). So `r' ≤ r + 1`... actually
    `r' = #{<r} + #{<i, =r} ≤ r + 1`. But with the tie-break, position `i` itself has
    rank `r`, so `#{<i, =r}` counts entries before `i` with rank `r`, which is 0 (by
    injectivity, no other entry has rank `r`). So `r' = #{<r} ≤ r`.
    This is the key fact for `normalize` monotonicity: dense ranks are
    lex-smaller than original ranks, making profiles lex-smaller. -/
lemma normalize_dense_rank_le (ps : PreSlice Q) (i : ℕ) (h : i < ps.length)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).r ≤ (ps[i]'h).r := by
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'h).r
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  have h_b_eq_zero : b = 0 := normalize_tie_count_eq_zero ps i h h_inj
  rw [h_b_eq_zero]
  have h_a_le : a ≤ r := normalize_below_count_le ps i h h_inj
  omega

/-- Dense rank lower bound: if `ps[i].r ≥ k` and there are `≥ k` entries with
    `.r < k`, then the dense rank of `ps[i]` after `normalize` is `≥ k`.
    Key for tree-model `step3_4_combined`: fresh entries (`.r ≥ k`) get
    dense rank `≥ k` from `hfrozen`. -/
lemma normalize_dense_rank_ge_of_frozen (ps : PreSlice Q) (k : ℕ) (i : ℕ) (h : i < ps.length)
    (hk : k ≤ (ps[i]'h).r)
    (hfrozen : k ≤ (ps.filter (fun e => e.r < k)).length) :
    k ≤ ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).r := by
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'h).r
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  -- a ≥ (ps.filter (·.r < k)).length (since k ≤ r → .r < k → .r < r)
  have h_a_ge : (ps.filter (fun e' => e'.r < k)).length ≤ a := by
    unfold a
    have hsub : List.Sublist
        (ps.filter (fun e' => decide (e'.r < k)))
        (ps.filter (fun e' => decide (e'.r < r))) :=
      List.monotone_filter_right ps (fun e hp => by
        have : e.r < k := decide_eq_true_iff.mp hp
        exact decide_eq_true_iff.mpr (Nat.lt_of_lt_of_le this hk))
    exact hsub.length_le
  omega

/-- **Dense rank = pruned rank below k** (k-never-red engine): in a pruned
    slice with pairwise-distinct ranks, if ≥ k entries have rank < k
    (hfrozen) and every component rank value below k is present in the
    slice (the `rank_lt_k_in_slice` value-survival), then for any slot with
    pruned rank r < k, `normalize` assigns dense rank EXACTLY r — the
    rerank is the identity on the <k block.  (Proof: the #smaller-count is
    exactly r: all of 0..r-1 present by surjectivity, distinctness bars
    anything else below r; the tie term is 0.) -/
lemma normalize_dense_rank_eq_of_lt_k (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length)
    (h_val : ∀ v : ℕ, v < (ps[i]'hi).r → v ∈ ps.map (·.r)) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r = (ps[i]'hi).r := by
  simp only [normalize, List.getElem_mapIdx]
  set r := (ps[i]'hi).r with hr_def
  -- the two counting terms
  set a := (ps.filter (fun e' => e'.r < r)).length with ha_def
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length with hb_def
  -- tie term b = 0 (distinct ranks; only slot i has rank r, and it is not in take i)
  have h_b_eq_zero : b = 0 := normalize_tie_count_eq_zero ps i hi h_inj
  -- the below-count a = r exactly: (≤) nodup-bounded; (≥) all values 0..r-1 present
  have h_a_le : a ≤ r := normalize_below_count_le ps i hi h_inj
  -- a ≥ r: every value v < r is present (h_val via r < k) → range r ⊆ toFinset
  have h_a_ge : r ≤ a := by
    have h_rank_nodup : (ps.map (·.r)).Nodup := map_rank_nodup_of_rank_injective ps h_inj
    have h_filter_sublist : (ps.filter (fun e' => e'.r < r)).Sublist ps := List.filter_sublist
    have h_filter_rank_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
      h_rank_nodup.sublist (List.Sublist.map (·.r) h_filter_sublist)
    have h_card : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset.card =
        ((ps.filter (fun e' => e'.r < r)).map (·.r)).length :=
      List.toFinset_card_of_nodup h_filter_rank_nodup
    have h_sup : Finset.range r ⊆ ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      have h_v_in : v ∈ ps.map (·.r) := h_val v (by omega)
      obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp h_v_in
      have h_e_filter : e ∈ ps.filter (fun e' => e'.r < r) := by
        rw [List.mem_filter]
        constructor
        · exact he_mem
        · rw [he_r]
          exact decide_eq_true_iff.mpr (by omega)
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨e, h_e_filter, he_r⟩
    have h_cardge := Finset.card_le_card h_sup
    rw [h_card, Finset.card_range] at h_cardge
    rw [List.length_map] at h_cardge
    exact h_cardge
  -- conclude: dense rank of slot i = a + b = r + 0 = r
  omega
/-- A `Nodup` list of naturals all `< r`, with `k < r` not in the list, has
    length `≤ r - 1` (pigeonhole: `{0, …, r-1} \ {k}` has `r-1` elements). -/
lemma List.length_le_of_nodup_bounded_missing (l : List ℕ) (h_nodup : l.Nodup)
    (h_bound : ∀ x ∈ l, x < r) (hk_lt : k < r) (hk_notin : k ∉ l) :
    l.length ≤ r - 1 := by
  classical
  have h_toFinset_card : l.toFinset.card = l.length := List.toFinset_card_of_nodup h_nodup
  have h_subset : l.toFinset ⊆ (Finset.range r).erase k := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_range]
    have hx_mem : x ∈ l := List.mem_toFinset.mp hx
    have hx_ne_k : x ≠ k := by intro h; subst h; exact hk_notin hx_mem
    have hx_lt : x < r := h_bound x hx_mem
    exact ⟨hx_ne_k, hx_lt⟩
  have h_card : ((Finset.range r).erase k).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hk_lt), Finset.card_range]
  calc l.length = l.toFinset.card := h_toFinset_card.symm
    _ ≤ ((Finset.range r).erase k).card := Finset.card_le_card h_subset
    _ = r - 1 := h_card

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
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6, List.length_cons]; omega
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6]; omega

open Classical in
/-- **The σ-general count-equality (M4.4b's bridge):** a `< k` position's
    dense rank is the same in the merged-normalized and the plain normalize
    outputs.  All `< k` groups are C1-singletons (so each `< k` rank is its
    group's inf) and every `≥ k` group-inf stays `≥ k`, so the ranks counted
    below a `< k` rank coincide.  Consequently the `< k` rank-values — hence
    the k-cuts — are identical between the identity and σ pipelines. -/
lemma mergeSlice_dense_rank_eq_of_lt_k {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length)
    (h_val : ∀ v : ℕ, v < (ps[i]'hi).r → v ∈ ps.map (·.r))
    (hik : (ps[i]'hi).r < k) :
    ((normalize (mergeSlice ps σ))[(σ.grp ⟨i, hi⟩ : ℕ)]'
      (by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨i, hi⟩))).r
      = ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r := by
  have hbm : (σ.grp ⟨i, hi⟩ : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]
    exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨i, hi⟩)
  -- the merged slice's rank-injectivity in the ℕ-getElem form
  have h_inj_m : ∀ (a b : ℕ) (ha : a < (mergeSlice ps σ).length)
      (hb : b < (mergeSlice ps σ).length), a ≠ b →
      ((mergeSlice ps σ)[a]'ha).r ≠ ((mergeSlice ps σ)[b]'hb).r := by
    intro a b ha hb hab hcon
    have hbg : (mergeSlice ps σ).length = σ.grpMax + 1 := mergeSlice_length σ
    have hA : a < σ.grpMax + 1 := by rw [hbg] at ha; exact ha
    have hB : b < σ.grpMax + 1 := by rw [hbg] at hb; exact hb
    have hfin := mergedEntry_rank_ne_of_ne σ h_inj ⟨a, hA⟩ ⟨b, hB⟩ hab
    rw [mergeSlice_getElem σ ⟨a, hA⟩ ha, mergeSlice_getElem σ ⟨b, hB⟩ hb] at hcon
    exact hfin hcon
  -- every value below the slot's rank is a merged rank (it is a <k pruned
  -- rank — below r < k — hence its own singleton group's inf)
  have h_val_m : ∀ v : ℕ, v < (ps[i]'hi).r → v ∈ (mergeSlice ps σ).map (·.r) := by
    intro v hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp (h_val v hv)
    obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp he_mem
    have hmv : (ps[(⟨m, hm⟩ : Fin ps.length)]'hm).r = v := by
      rw [← hm_eq] at he_r; exact he_r
    have hinf := mergedEntry_rank_eq_of_lt_k σ ⟨m, hm⟩
      (by rw [hmv]; omega)
    refine List.mem_map.mpr ⟨mergedEntry ps σ ⟨σ.grp ⟨m, hm⟩,
      mergeSlotOf_lt_grpMax σ ⟨m, hm⟩⟩, ?_, ?_⟩
    · rw [mergeSlice_eq]; exact List.mem_ofFn.mpr ⟨_, rfl⟩
    · exact hinf.trans hmv
  -- the group of i is the singleton {i}, so its merged rank is (ps[i]).r < k
  have hget_eq_entry : (mergeSlice ps σ)[(σ.grp ⟨i, hi⟩ : ℕ)]'hbm
      = mergedEntry ps σ ⟨σ.grp ⟨i, hi⟩, mergeSlotOf_lt_grpMax σ ⟨i, hi⟩⟩ :=
    mergeSlice_getElem σ ⟨σ.grp ⟨i, hi⟩, mergeSlotOf_lt_grpMax σ ⟨i, hi⟩⟩ hbm
  have hmg_r : ((mergeSlice ps σ)[(σ.grp ⟨i, hi⟩ : ℕ)]'hbm).r = (ps[i]'hi).r := by
    rw [hget_eq_entry, mergedEntry_rank_eq_of_lt_k σ ⟨i, hi⟩ hik]
    rfl
  have h_val_m' : ∀ v : ℕ,
      v < ((mergeSlice ps σ)[(σ.grp ⟨i, hi⟩ : ℕ)]'hbm).r →
      v ∈ (mergeSlice ps σ).map (·.r) := by
    rw [hmg_r]; exact h_val_m
  have hmerged := normalize_dense_rank_eq_of_lt_k (mergeSlice ps σ) h_inj_m
    (σ.grp ⟨i, hi⟩) hbm h_val_m'
  have hplain := normalize_dense_rank_eq_of_lt_k ps h_inj i hi h_val
  rw [hmerged, hmg_r, hplain]

open Classical in
/-- **The per-step `< k` transport (M4.4b):** a `< k` position's entry
    survives the merge-normalize pipeline with its set preserved exactly and
    its dense rank unchanged — the form the engine's position-map transport
    composes with (the σ-component's `< k` region coincides with the identity
    pipeline's). -/
lemma mergeSlice_trans_lt_k_get {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (p : ℕ) (hp : p < ps.length) (hpk : (ps[p]'hp).r < k)
    (h_val : ∀ v : ℕ, v < (ps[p]'hp).r → v ∈ ps.map (·.r)) :
    ((normalize (mergeSlice ps σ))[(σ.grp ⟨p, hp⟩ : ℕ)]'
      (by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨p, hp⟩))).s
      = (ps[p]'hp).s
    ∧ ((normalize (mergeSlice ps σ))[(σ.grp ⟨p, hp⟩ : ℕ)]'
      (by
        rw [normalize_length, mergeSlice_length]
        exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨p, hp⟩))).r
      = ((normalize ps)[p]'(by rw [normalize_length ps]; exact hp)).r := by
  have hbmg : (σ.grp ⟨p, hp⟩ : ℕ) < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]
    exact Nat.lt_succ_of_le (σ.grp_le_grpMax ⟨p, hp⟩)
  have hbm : (σ.grp ⟨p, hp⟩ : ℕ) < (normalize (mergeSlice ps σ)).length := by
    rw [normalize_length]; exact hbmg
  refine ⟨?_, ?_⟩
  · -- the set part: normalize keeps .s positionwise, the merged slot's set is
    -- the <k position's set (C1 singleton)
    have h1 := normalize_get_s (mergeSlice ps σ) (σ.grp ⟨p, hp⟩) hbmg
    have h2 := mergeSlice_getElem σ ⟨σ.grp ⟨p, hp⟩, by
      rw [mergeSlice_length] at hbmg; exact hbmg⟩ hbmg
    have h3 := mergedEntry_of_lt_k σ le_rfl ⟨p, hp⟩ hpk
    exact h1.trans ((congrArg (fun e => (e : PreEntry Q).s) h2).trans
      (congrArg (fun e => (e : PreEntry Q).s) h3))
  · -- the rank part: the count-equality
    exact mergeSlice_dense_rank_eq_of_lt_k σ h_inj p hp h_val hpk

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

/-- **Dense rank = count of smaller pruned ranks** (k-never-red count
    identity): with pairwise-distinct pruned ranks, `normalize` assigns
    slot `i` the dense rank `#{j : pruned[j].r < pruned[i].r}` — the
    #smaller term of the definition, the #earlier-equal tie term being 0
    by distinctness.  This is the counting engine for the boundary drop:
    dense ranks are COUNTS, so a missing value below r (e.g. the red rank
    k < r) directly decreases the count below r. -/
lemma normalize_dense_rank_eq_count (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r =
      (ps.filter (fun e' => e'.r < (ps[i]'hi).r)).length := by
  simp only [normalize, List.getElem_mapIdx]
  -- the tie term is 0 by rank distinctness (only slot i has rank ps[i].r,
  -- and slot i is not in ps.take i)
  have h_b_eq_zero : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
      (List.take i ps)).length = 0 := by
    by_contra hne
    have h_pos : 0 < (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
        (List.take i ps)).length := by omega
    have h_filter_nonempty : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
        (List.take i ps)) ≠ [] := by
      by_contra h_nil
      have : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
          (List.take i ps)).length = 0 := by
        rw [h_nil]; simp
      omega
    cases h_filter : (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
        (List.take i ps)) with
    | nil => exact absurd h_filter h_filter_nonempty
    | cons e' _ =>
      have he'_filter_mem : e' ∈ (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r))
          (List.take i ps)) := by
        rw [h_filter]; exact .head _
      have he'_mem : e' ∈ List.take i ps := (List.mem_filter.mp he'_filter_mem).1
      have he'_r : e'.r = (ps[i]'hi).r := by
        have h_decide := (List.mem_filter.mp he'_filter_mem).2
        exact decide_eq_true_iff.mp h_decide
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_mem
      have hj_lt_ps : j < ps.length := by
        have : j < (List.take i ps).length := hj_lt
        rw [List.length_take] at this
        omega
      have h_j_r : (ps[j]'hj_lt_ps).r = (ps[i]'hi).r := by
        have h_take_eq : (List.take i ps)[j]'hj_lt = ps[j]'hj_lt_ps := by
          simp [List.getElem_take]
        rw [← h_take_eq, hj_eq]; exact he'_r
      have h_j_lt_i : j < i := by
        have : j < (List.take i ps).length := hj_lt
        rw [List.length_take] at this
        omega
      exact h_inj j i hj_lt_ps hi (by omega) h_j_r
  rw [h_b_eq_zero]
  omega

/-- **The dense rerank drops when a smaller rank is missing** (k-never-red
    engine, det:1528–1532): if the pruned slice's ranks are distinct, slot `i`
    carries pruned rank `r`, and some `k < r` is missing from the pruned ranks
    (the rank-k entry was pruned away), then the dense rerank at `i` is at most
    `r - 1`: the ranks below `r` occupy at most `r - 1` values since `k` is
    skipped. -/
lemma normalize_dense_rank_le_of_missing (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (i : ℕ) (hi : i < ps.length) (r : ℕ) (hr : (ps[i]'hi).r = r)
    (k : ℕ) (hklt : k < r) (hkmiss : k ∉ ps.map (·.r)) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r ≤ r - 1 := by
  rw [normalize_dense_rank_eq_count ps h_inj i hi, hr]
  -- the filter's rank-image is a nodup subset of [0, r) \ {k}
  have h_ps_nodup : (ps.map (·.r)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro j j' h_eq
    have h_j_lt : ↑j < ps.length := by
      have : (ps.map (·.r)).length = ps.length := by simp
      omega
    have h_j'_lt : ↑j' < ps.length := by
      have : (ps.map (·.r)).length = ps.length := by simp
      omega
    have h_ranks : (ps[↑j]'h_j_lt).r = (ps[↑j']'h_j'_lt).r := by
      have h1 : (ps.map (·.r))[↑j]'(j.is_lt) = (ps[↑j]'h_j_lt).r := by simp
      have h2 : (ps.map (·.r))[↑j']'(j'.is_lt) = (ps[↑j']'h_j'_lt).r := by simp
      rw [← h1, ← h2]; exact h_eq
    have hjeq : (↑j : ℕ) = (↑j' : ℕ) := by
      by_contra h_ne
      exact h_inj ↑j ↑j' h_j_lt h_j'_lt h_ne h_ranks
    exact Fin.ext hjeq
  have hfil_sub : (ps.filter (fun e' => e'.r < r)).Sublist ps := List.filter_sublist
  have hfil_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
    h_ps_nodup.sublist (List.Sublist.map (·.r) hfil_sub)
  have hsub : ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset
      ⊆ (Finset.range r).erase k := by
    intro v hv
    have hv' : v ∈ (ps.filter (fun e' => e'.r < r)).map (·.r) :=
      List.mem_toFinset.mp hv
    obtain ⟨e', he'_mem, he'_r⟩ := List.mem_map.mp hv'
    obtain ⟨he'_ps, he'_lt⟩ := List.mem_filter.mp he'_mem
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hvk
      exact hkmiss (List.mem_map.mpr ⟨e', he'_ps, hvk ▸ he'_r⟩)
    · have hlt : e'.r < r := by simpa using he'_lt
      have hrv : e'.r = v := he'_r
      simp only [Finset.mem_range]
      omega
  have hlen_eq : (ps.filter (fun e' => e'.r < r)).length
      = ((ps.filter (fun e' => e'.r < r)).map (·.r)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hfil_nodup]
    simp
  have hcard_le := Finset.card_le_card hsub
  have herase : ((Finset.range r).erase k).card = r - 1 := by
    rw [Finset.card_erase_of_mem]
    · simp
    · simp only [Finset.mem_range]; exact hklt
  omega

/-- **Normalize ranks are surjective onto `[0, length)`** (counting kill
    asset): with pairwise-distinct ranks (the pruned slice invariant), the
    dense rerank is injective (normalize_rank_injective) and bounded
    (normalize_rank_lt_length), so the `length` values land injectively in
    `Fin length` — hence every value below `length` is achieved.  This makes
    `poolSize = arity` components' ranks a BIJECTION onto `[0, arity)`. -/
lemma normalize_rank_surjective (ps : PreSlice Q)
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r < ps.length) :
    ∃ i : ℕ, ∃ _hi : i < ps.length,
      ((normalize ps)[i]'(by rw [normalize_length ps]; exact _hi)).r = r := by
  -- the finset of new ranks has card = length (injective image), ⊆ Fin length
  -- (bounded), so it is all of Fin length — hence r is in it.
  set S : Finset ℕ := (Finset.univ (α := Fin ps.length)).image
    (fun i => ((normalize ps)[i.val]'(by rw [normalize_length ps]; exact i.isLt)).r)
  have h_card : S.card = ps.length := by
    rw [Finset.card_image_of_injOn]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      by_contra hne
      by_cases hab' : a.val = b.val
      · exact hne (Fin.ext hab')
      · exact normalize_rank_injective ps a.val b.val a.isLt b.isLt hab' hab
  have h_sub : ∀ x ∈ S, x < ps.length := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, hix⟩
    have h1 : ((normalize ps)[i.val]'(by rw [normalize_length ps]; exact i.isLt)).r
        < ps.length := normalize_rank_lt_length ps i.val i.isLt
    rw [hix] at h1
    exact h1
  -- S ⊆ Finset.range ps.length, both have card ps.length → equal
  have h_range : S ⊆ Finset.range ps.length := by
    intro x hx
    rw [Finset.mem_range]
    exact h_sub x hx
  have h_range_card : (Finset.range ps.length).card = ps.length := by simp
  have h_eq : S = Finset.range ps.length :=
    Finset.eq_of_subset_of_card_le h_range (by rw [h_range_card, h_card])
  have h_mem : r ∈ S := by
    rw [h_eq, Finset.mem_range]
    exact hr
  rcases Finset.mem_image.mp h_mem with ⟨i, _, hir⟩
  exact ⟨i.val, i.isLt, hir⟩

/-- Dense-rank surjectivity for any slice that IS a `normalize` image (the
    σ-general form; normalize's tie-breaker makes the output ranks distinct
    unconditionally, so no injectivity hypothesis is needed). -/
lemma normalize_rank_surjective_of_eq {ps qn : PreSlice Q}
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hqn : qn = normalize ps) (r : ℕ) (hr : r < qn.length) :
    ∃ i : ℕ, ∃ hi : i < qn.length, (qn[i]'hi).r = r := by
  subst hqn
  have hr' : r < ps.length := by rw [← normalize_length ps]; exact hr
  obtain ⟨i, hi, hir⟩ := normalize_rank_surjective ps r hr'
  exact ⟨i, by rw [normalize_length]; exact hi, hir⟩

/-- **Order isomorphism (hmono building block):** with injective ranks,
    `(ps[j]).r < (ps[k]).r ↔ ((normalize ps)[j]).r < ((normalize ps)[k]).r`.
    Forward: `normalize_order_respecting`. Backward: contrapositive of forward
    (swapped j,k) + injectivity (to rule out equality).
    This gives a full order isomorphism, preserving the rank tree parent structure. -/
lemma normalize_rank_lt_iff (ps : PreSlice Q) (j k : ℕ)
    (hj : j < ps.length) (hk : k < ps.length)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    (ps[j]'hj).r < (ps[k]'hk).r ↔
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r <
        ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r := by
  refine ⟨fun h => normalize_order_respecting ps j k hj hk h, fun h => ?_⟩
  by_cases h_jk : j = k
  · subst h_jk; omega
  have h_r_ne : (ps[j]'hj).r ≠ (ps[k]'hk).r := h_inj j k hj hk h_jk
  have h_fwd_swap : (ps[k]'hk).r < (ps[j]'hj).r →
      ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r <
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r :=
    normalize_order_respecting ps k j hk hj
  have h_ge_imp : (ps[k]'hk).r ≤ (ps[j]'hj).r →
      ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r ≤
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by
    intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Nat.le_of_lt (h_fwd_swap hlt)
    · exact absurd heq h_r_ne.symm
  by_contra h_not
  have h_ge : (ps[k]'hk).r ≤ (ps[j]'hj).r := by omega
  have h_norm_ge := h_ge_imp h_ge
  omega

/-- **The dense-rank ordering of the merged-normalized slice mirrors the
    merged rank-value ordering** (the `normalize_rank_lt_iff` instance with
    the merged ranks' distinctness): a slot's dense rank is smaller than
    another's iff its MERGED rank is smaller — the value bridge the σ-parent
    argument consumes (a slot with a smaller dense rank than a `< k` slot has
    a `< k` merged rank, so its group contains a `< k` member). -/
lemma normalize_mergeSlice_rank_lt_iff {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (g₁ g₂ : Fin (σ.grpMax + 1)) :
    (mergedEntry ps σ g₁).r < (mergedEntry ps σ g₂).r ↔
      ((normalize (mergeSlice ps σ))[(g₁ : ℕ)]'
        (by rw [normalize_length, mergeSlice_length]; exact g₁.isLt)).r
      < ((normalize (mergeSlice ps σ))[(g₂ : ℕ)]'
        (by rw [normalize_length, mergeSlice_length]; exact g₂.isLt)).r := by
  have h_inj_m : ∀ (a b : ℕ) (ha : a < (mergeSlice ps σ).length)
      (hb : b < (mergeSlice ps σ).length), a ≠ b →
      ((mergeSlice ps σ)[a]'ha).r ≠ ((mergeSlice ps σ)[b]'hb).r := by
    intro a b ha hb hab hcon
    have hA : a < σ.grpMax + 1 := by rw [mergeSlice_length] at ha; exact ha
    have hB : b < σ.grpMax + 1 := by rw [mergeSlice_length] at hb; exact hb
    have hfin := mergedEntry_rank_ne_of_ne σ h_inj ⟨a, hA⟩ ⟨b, hB⟩ hab
    rw [mergeSlice_getElem σ ⟨a, hA⟩ ha, mergeSlice_getElem σ ⟨b, hB⟩ hb] at hcon
    exact hfin hcon
  have hiff := normalize_rank_lt_iff (mergeSlice ps σ) (g₁ : ℕ) (g₂ : ℕ)
    (by rw [mergeSlice_length]; exact g₁.isLt)
    (by rw [mergeSlice_length]; exact g₂.isLt) h_inj_m
  have hkey : ((mergeSlice ps σ)[(g₁ : ℕ)]'
      (by rw [mergeSlice_length]; exact g₁.isLt)).r
      < ((mergeSlice ps σ)[(g₂ : ℕ)]'
      (by rw [mergeSlice_length]; exact g₂.isLt)).r
      ↔ (mergedEntry ps σ g₁).r < (mergedEntry ps σ g₂).r := by
    rw [mergeSlice_getElem σ g₁ (by rw [mergeSlice_length]; exact g₁.isLt),
      mergeSlice_getElem σ g₂ (by rw [mergeSlice_length]; exact g₂.isLt)]
  constructor
  · intro h
    exact hiff.mp (hkey.mpr h)
  · intro h
    exact hkey.mp (hiff.mpr h)

/-- **Order isomorphism (≤ version):** with injective ranks,
    `(ps[j]).r ≤ (ps[k]).r ↔ ((normalize ps)[j]).r ≤ ((normalize ps)[k]).r`.
    Contrapositive of `normalize_rank_lt_iff` (with j,k swapped). -/
lemma normalize_rank_le_iff (ps : PreSlice Q) (j k : ℕ)
    (hj : j < ps.length) (hk : k < ps.length)
    (h_inj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    (ps[j]'hj).r ≤ (ps[k]'hk).r ↔
      ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r ≤
        ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r := by
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · by_contra hnot
    have hnorm_lt : ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r <
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r := by omega
    have hps_lt : (ps[k]'hk).r < (ps[j]'hj).r :=
      (normalize_rank_lt_iff ps k j hk hj h_inj).mpr hnorm_lt
    omega
  · by_contra hnot
    have hps_lt : (ps[k]'hk).r < (ps[j]'hj).r := by omega
    have hnorm_lt : ((normalize ps)[k]'(by rw [normalize_length ps]; exact hk)).r <
        ((normalize ps)[j]'(by rw [normalize_length ps]; exact hj)).r :=
      (normalize_rank_lt_iff ps k j hk hj h_inj).mp hps_lt
    omega

end LeanNbadet.Determinize
