import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MergeTheory
import Cslib.Computability.Automata.NA.Basic

/-!
# Tree-preserving `normalize` (det:434–443) and its dense-rank theory,
including the σ-seam bridges (`mergeSlice_trans_lt_k_get` and the
merged-normalized rank/count lemmas).

Extracted from `Pipeline.lean` (the WP-R split).  No statement changes —
pure moves; see PLAN.md § WP-R for the module map.
-/

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-! ## Tree-preserving `normalize` (det:434–443)

Flat `mergeSort`-then-renumber REORDERS the tuple, which det:434–443 does NOT
permit (`t' := tilde{t}` is fixed; only `α'` is reranked to a compact
order-respecting bijection). Sorting would also flatten the rank tree
(`parent = none` → singleton profiles), which breaks the `hmono` argument.
`normalize` therefore KEEPS the post-prune slot order and only reranks to a
dense, order-respecting bijection (ties broken by position), preserving the
rank tree. This is the variant used by `macroTransition`. -/

/-- **Tree-preserving `normalize`** (det:434–443): keep the tuple order
    (`t' := tilde{t}`, NOT reordered) and rerank to a compact order-respecting
    bijection `α'`, ties broken by position. The new rank of position `i` is
    `(# entries with rank < ps[i].r) + (# entries at positions < i with rank = ps[i].r)`
    — the 0-indexed dense rank with position tie-break, a bijection `0..n-1`
    respecting the post-prune rank preorder. This PRESERVES the rank tree (parent
    `↑(i) = nearest j>i with rank j < rank i` stays non-trivial → multi-element
    rank-profiles), unlike a sort-and-renumber variant. -/
def normalize (ps : PreSlice Q) : PreSlice Q :=
  ps.mapIdx fun (i : ℕ) (e : PreEntry Q) =>
    ⟨e.s, (ps.filter (fun e' => e'.r < e.r)).length
        + ((ps.take i).filter (fun e' => e'.r = e.r)).length⟩
/-- General `.s`-preservation for `mapIdx`-based reranking: for ANY rank function
    `f`, `(l.mapIdx (fun i e => ⟨e.s, f i e⟩)).map (·.s) = l.map (·.s)`. -/
private lemma mapIdx_preserves_s (l : List (PreEntry Q)) (f : ℕ → PreEntry Q → ℕ) :
    (l.mapIdx (fun (i : ℕ) (e : PreEntry Q) => (⟨e.s, f i e⟩ : PreEntry Q))).map (·.s) = l.map (·.s) := by
  induction l generalizing f with
  | nil => rfl
  | cons a as ih =>
    have h_tail : (as.mapIdx (fun (i : ℕ) (e : PreEntry Q) =>
        (⟨e.s, f (i + 1) e⟩ : PreEntry Q))).map (·.s) = as.map (·.s) :=
      ih (fun (i : ℕ) (e : PreEntry Q) => f (i + 1) e)
    simp only [List.mapIdx_cons, List.map_cons, h_tail]

lemma normalize_length (ps : PreSlice Q) : (normalize ps).length = ps.length := by
  simp only [normalize, List.length_mapIdx]

/-- `normalize` keeps each position's `.s` (only reranks): position `i` of
    `normalize ps` has the same `.s` as position `i` of `ps`. -/
lemma normalize_get_s (ps : PreSlice Q) (i : ℕ) (h : i < ps.length) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact h)).s = (ps[i]'h).s := by
  simp only [normalize, List.getElem_mapIdx]

/-- `normalize` preserves non-emptiness of sets (corollary of `normalize_get_s`). -/
lemma normalize_keeps_nonempty (ps : PreSlice Q)
    (h : ∀ e ∈ ps, e.s.Nonempty) :
    ∀ e ∈ normalize ps, e.s.Nonempty := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have h' : i < ps.length := (normalize_length ps) ▸ hi
  rw [normalize_get_s ps i h']
  exact h _ (List.getElem_mem h')

/-- `normalize` preserves the union of sets (membership direction; matches the
    signature used by `run_containment`). -/
lemma normalize_preserves_union (ps : PreSlice Q) (q : Q)
    (hq : q ∈ ⋃ e ∈ ps, (e : PreEntry Q).s) :
    q ∈ ⋃ e ∈ normalize ps, (e : PreEntry Q).s := by
  simp only [Set.mem_iUnion] at hq ⊢
  obtain ⟨e, he_mem, he_q⟩ := hq
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp he_mem
  have hi'' : i < (normalize ps).length := by rw [normalize_length ps]; exact hi
  refine ⟨(normalize ps)[i]'hi'', List.getElem_mem hi'', ?_⟩
  rw [normalize_get_s ps i hi, hi_eq]; exact he_q

/-- `normalize` preserves pairwise-disjointness of `.s` (order unchanged →
    `Pairwise` on `.s` transfers directly). -/
lemma normalize_preserves_pairwise_s (ps : PreSlice Q)
    (h : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    (normalize ps).Pairwise (fun a b => Disjoint a.s b.s) := by
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < ps.length := hlen ▸ hi
  have hj' : j < ps.length := hlen ▸ hj
  rw [normalize_get_s ps i hi', normalize_get_s ps j hj']
  exact (List.pairwise_iff_getElem.mp h) i j hi' hj' hij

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
  have h_b_eq_zero : b = 0 := by
    by_contra hne
    -- b > 0 means ∃ entry in ps.take i with .r = r.
    -- But by injectivity, only ps[i] has rank r, and ps[i] ∉ ps.take i.
    -- Contradiction.
    have h_pos : 0 < b := by omega
    -- Get an element from the filter (b = length of filter > 0 → filter ≠ [])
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
  rw [h_b_eq_zero]
  have h_a_le : a ≤ r := by
    -- Pigeonhole: with injective ranks, at most r entries have rank < r.
    -- (ps.map (·.r)).Nodup from h_inj; filter is a sublist → nodup;
    -- toFinset ⊆ range r → card ≤ r; nodup → card = length.
    have hlen : (ps.map (·.r)).length = ps.length := by simp
    have h_rank_nodup : (ps.map (·.r)).Nodup := by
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
  have h_b_eq_zero : b = 0 := by
    by_contra hne
    have h_pos : 0 < b := by omega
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
        have : j < (ps.take i).length := hj_lt
        rw [List.length_take] at this
        omega
      exact h_inj j i hj_lt_ps hi (by omega) h_j_r
  -- the below-count a = r exactly: (≤) nodup-bounded; (≥) all values 0..r-1 present
  -- a ≤ r: pigeonhole (mirror of normalize_dense_rank_le's proof, :808-840)
  have h_a_le : a ≤ r := by
    have hlen : (ps.map (·.r)).length = ps.length := by simp
    have h_rank_nodup : (ps.map (·.r)).Nodup := by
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
  -- a ≥ r: every value v < r is present (h_val via r < k) → range r ⊆ toFinset
  have h_a_ge : r ≤ a := by
    have hlen : (ps.map (·.r)).length = ps.length := by simp
    have h_rank_nodup : (ps.map (·.r)).Nodup := by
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

/-- **Gap-closing (strict dense-rank decrease when a rank is missing).**
    If the pre-slice has pairwise-distinct ranks (each `< ps.length`), entry `i`
    has rank `r`, and a rank `k < r` is NOT present in the slice, then the dense
    rank assigned by `normalize` to entry `i` is strictly `< r` (the gap at `k`
    is closed). Key lemma for the k-never-red argument (det:1529–1531). -/
-- (B5 in PLAN.md: the shift fact — no length-bound hypothesis needed; the
-- counting `List.length_le_of_nodup_bounded_missing` only uses distinctness
-- and the missing value, so this applies to pruned slices whose values may
-- exceed the slice length, e.g. fresh left-child ranks.)
lemma normalize_dense_rank_strictly_lt_of_missing (ps : PreSlice Q)
    (h_inj : ∀ (j k : ℕ) (hj : j < ps.length) (hk : k < ps.length), j ≠ k →
      (ps[j]'hj).r ≠ (ps[k]'hk).r)
    (i : ℕ) (hi : i < ps.length) (r : ℕ) (hir : (ps[i]'hi).r = r)
    (k : ℕ) (hk_lt : k < r) (hk_missing : k ∉ ps.map (·.r)) :
    ((normalize ps)[i]'(by rw [normalize_length ps]; exact hi)).r < r := by
  simp only [normalize, List.getElem_mapIdx]
  -- The simp produces a goal with `ps[i].r`; rewrite it to `r` via `hir`.
  conv_lhs => rw [show (ps[i]'hi).r = r from hir]
  set a := (ps.filter (fun e' => e'.r < r)).length
  set b := ((ps.take i).filter (fun e' => e'.r = r)).length
  -- Distinct ranks → only ps[i] has rank r, and ps[i] ∉ ps.take i → b = 0.
  have h_b_zero : b = 0 := by
    unfold b
    by_contra hpos
    have h_pos : 0 < b := by omega
    have h_filter_ne : (ps.take i).filter (fun e' => e'.r = r) ≠ [] := by
      by_contra hnil
      have : ((ps.take i).filter (fun e' => e'.r = r)).length = 0 := by rw [hnil]; simp
      omega
    obtain ⟨e', he'_mem⟩ := List.exists_mem_of_ne_nil _ h_filter_ne
    have he'_filter : e' ∈ (ps.take i).filter (fun e' => e'.r = r) := he'_mem
    obtain ⟨he'_in_take, he'_r⟩ := List.mem_filter.mp he'_filter
    have he'_r' : e'.r = r := decide_eq_true_iff.mp he'_r
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp he'_in_take
    have hj_lt_ps : j < ps.length := by
      have : j < (ps.take i).length := hj_lt
      rw [List.length_take] at this; omega
    have h_j_r : (ps[j]'hj_lt_ps).r = r := by
      have h_take_eq : (ps.take i)[j]'hj_lt = ps[j]'hj_lt_ps := by simp [List.getElem_take]
      rw [← h_take_eq, hj_eq]; exact he'_r'
    have h_j_ne_i : j ≠ i := by
      have h_take_le : (ps.take i).length ≤ i := List.length_take_le i ps
      have h_j_lt_i : j < i := by
        have : j < (ps.take i).length := hj_lt
        rw [List.length_take] at this; omega
      omega
    have hcon := h_inj j i hj_lt_ps hi h_j_ne_i
    rw [h_j_r, hir] at hcon; exact hcon rfl
  -- dense rank = a + 0 = a = #{e' : e'.r < r}. Bound a ≤ r - 1.
  have h_a_le : a ≤ r - 1 := by
    -- The ranks < r present in ps are distinct (h_inj) values in {0,...,r-1},
    -- with k (< r) absent (hk_missing). So at most r-1 of them.
    have hlen : (ps.map (·.r)).length = ps.length := by simp
    have h_rank_nodup : (ps.map (·.r)).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro j k' h_eq
      have h_i_lt : (↑j : ℕ) < ps.length := by rw [← hlen]; exact j.is_lt
      have h_j_lt : (↑k' : ℕ) < ps.length := by rw [← hlen]; exact k'.is_lt
      have h_ranks : (ps[↑j]'h_i_lt).r = (ps[↑k']'h_j_lt).r := by
        have h1 : (ps.map (·.r))[↑j]'(j.is_lt) = (ps[↑j]'h_i_lt).r := by simp
        have h2 : (ps.map (·.r))[↑k']'(k'.is_lt) = (ps[↑k']'h_j_lt).r := by simp
        rw [← h1, ← h2]; exact h_eq
      by_contra h_ne
      have h_val_ne : (↑j : ℕ) ≠ (↑k' : ℕ) := fun h => h_ne (Fin.eq_of_val_eq h)
      exact absurd h_ranks (h_inj ↑j ↑k' h_i_lt h_j_lt h_val_ne)
    have h_filter_ranks_nodup : ((ps.filter (fun e' => e'.r < r)).map (·.r)).Nodup :=
      h_rank_nodup.sublist (List.Sublist.map (·.r) (List.filter_sublist : (ps.filter _).Sublist ps))
    have h_all_lt : ∀ x ∈ (ps.filter (fun e' => e'.r < r)).map (·.r), x < r := by
      intro x hx
      obtain ⟨e, he_filter, he_x⟩ := List.mem_map.mp hx
      rw [← he_x]
      exact decide_eq_true_iff.mp (List.mem_filter.mp he_filter).2
    have h_k_notin : k ∉ (ps.filter (fun e' => e'.r < r)).map (·.r) := by
      intro hx
      obtain ⟨e, he_filter, he_x⟩ := List.mem_map.mp hx
      have he_mem : e ∈ ps := (List.mem_filter.mp he_filter).1
      exact hk_missing (by simp only [List.mem_map]; exact ⟨e, he_mem, he_x⟩)
    unfold a
    -- (ps.filter ...).length = ((ps.filter ...).map .r).length (map preserves length)
    have h_map_len : ((ps.filter (fun e' => e'.r < r)).map (·.r)).length =
        (ps.filter (fun e' => e'.r < r)).length := by simp [List.length_map]
    rw [← h_map_len]
    exact List.length_le_of_nodup_bounded_missing _ h_filter_ranks_nodup h_all_lt hk_lt h_k_notin
  -- dense rank = a + b, with b = 0 and a ≤ r - 1 and 0 < r (from hk_lt).
  have hr_pos : 0 < r := by omega
  have h_b0 : b = 0 := h_b_zero
  have h_a' : a ≤ r - 1 := h_a_le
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
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = hd :: tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6, List.length_cons]; omega
        · have h6 : (hd :: tl).filter (fun e => e.r < rk) = tl.filter (fun e => e.r < rk) := by
            simp [  h5]
          rw [h3, h4, h6]; omega

open Classical in
/-- **The frozen-count pigeonhole:** if every value `v < k` occurs as a rank
    and the ranks are pairwise distinct, then at least `k` entries have rank
    `< k` — the `hfrozen` hypothesis-form the dense-rank lemmas consume. -/
lemma filter_lt_length_ge_of_dense {ps : PreSlice Q} (k : ℕ)
    (h_nodup : (ps.map (·.r)).Nodup)
    (h_val : ∀ v : ℕ, v < k → v ∈ ps.map (·.r)) :
    k ≤ (ps.filter (fun e => e.r < k)).length := by
  have hsub : (ps.filter (fun e => e.r < k)).Sublist ps := List.filter_sublist
  have hnodup : ((ps.filter (fun e => e.r < k)).map (·.r)).Nodup :=
    h_nodup.sublist (List.Sublist.map (·.r) hsub)
  have hcard : ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      = ((ps.filter (fun e => e.r < k)).map (·.r)).length :=
    List.toFinset_card_of_nodup hnodup
  have hrange : Finset.range k ⊆
      ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp (h_val v (by omega))
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨e, List.mem_filter.mpr ⟨he_mem, ?_⟩, he_r⟩
    rw [he_r]
    exact decide_eq_true_iff.mpr (by omega)
  have hle := Finset.card_le_card hrange
  rw [hcard, Finset.card_range] at hle
  rw [List.length_map] at hle
  exact hle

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
    engine, det:1528-1532): if the pruned slice's ranks are distinct, slot `i`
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
    · simp; exact hklt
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

/-- **pruneWalk rank floor (≥k seam foundation):** if `B` bounds the held
    entry's rank, every trailing rank, and every rank in the remaining list,
    then every entry the walk emits (beyond what was already in `acc`) has
    rank `≥ B`. This is the mechanism behind "consolidation can only absorb
    ranks from the window" (det:1476–1478). -/
lemma pruneWalk_floor (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (B : ℕ)
    (hB_held : ∀ e, held = some e → B ≤ e.r)
    (hB_tr : ∀ x ∈ tr, B ≤ x)
    (hB_l : ∀ e ∈ l, B ≤ e.r) :
    ∀ x ∈ (pruneWalk l held tr acc).sliceRev, x ∈ acc.sliceRev ∨ B ≤ x.r := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact Or.inl hx
    | some e =>
      simp only [pruneWalk, List.mem_cons] at hx
      rcases hx with hxE | hx_acc
      · right
        subst hxE
        refine List.minD_ge (e.r :: tr) e.r (hB_held e rfl) ?_
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_tr
        · exact hB_held e rfl
        · exact hB_tr y hy_tr
      · exact Or.inl hx_acc
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        -- Hold e; acc.sliceRev unchanged.
        have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        have h_key := ih (some e) []
          {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => by injection hf with h; subst h; exact hB_e) (by simp)
          (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
        rw [hstep] at hx
        exact h_key x hx
      | some h =>
        -- Emit h with consolidated rank, then hold e.
        have hB_h : B ≤ h.r := hB_held h rfl
        have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        have h_key := ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => by injection hf with h'; subst h'; exact hB_e) (by simp)
          (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
        rw [hstep] at hx
        rcases h_key x hx with hmem | hge
        · have hmem' : x ∈ ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev := hmem
          simp only [List.mem_cons] at hmem'
          rcases hmem' with hxE | hx_acc
          · right
            subst hxE
            refine List.minD_ge (h.r :: tr) h.r hB_h ?_
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy_tr
            · exact hB_h
            · exact hB_tr y hy_tr
          · exact Or.inl hx_acc
        · exact Or.inr hge
    · -- Empty: record rank, keep holding.
      have hB_e : B ≤ e.r := hB_l e (List.mem_cons_self ..)
      have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      have h_key := ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
        hB_held
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy_tr
          · exact hB_e
          · exact hB_tr y hy_tr)
        (fun f hf => hB_l f (List.mem_cons_of_mem e hf))
      rw [hstep] at hx
      exact h_key x hx

/-- **pruneWalk splits along list concatenation:** processing `a ++ b` from a
    given state is processing `b` from some intermediate state. This is the
    walking-state decomposition used to scope `pruneWalk_floor` to a window. -/
lemma pruneWalk_append (a b : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∃ held' : Option (PreEntry Q), ∃ tr' : List ℕ, ∃ acc' : PruneWalkResult Q,
      pruneWalk (a ++ b) held tr acc = pruneWalk b held' tr' acc' := by
  induction a generalizing held tr acc with
  | nil => exact ⟨held, tr, acc, rfl⟩
  | cons e rest ih =>
    rw [List.cons_append]
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (e :: (rest ++ b)) none tr acc =
            pruneWalk (rest ++ b) (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        obtain ⟨held', tr', acc', hEq⟩ :=
          ih (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
        exact ⟨held', tr', acc', hstep.trans hEq⟩
      | some h =>
        have hstep : pruneWalk (e :: (rest ++ b)) (some h) tr acc =
            pruneWalk (rest ++ b) (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        obtain ⟨held', tr', acc', hEq⟩ := ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
        exact ⟨held', tr', acc', hstep.trans hEq⟩
    · have hstep : pruneWalk (e :: (rest ++ b)) held tr acc =
          pruneWalk (rest ++ b) held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      obtain ⟨held', tr', acc', hEq⟩ := ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
      exact ⟨held', tr', acc', hstep.trans hEq⟩

/-- **pruneWalk snoc split:** if the list ends with a nonempty entry `e`
    (before the tail `b`), then processing `as ++ [e] ++ b` from
    `(held, tr, acc)` equals processing `b` from `(some e, [], acc')` — the
    held is exactly `e` and the trailing buffer is reset. This scopes
    `pruneWalk_floor` to a window (split at the nonempty boundary entries). -/
lemma pruneWalk_snoc_split (as : PreSlice Q) (e : PreEntry Q) (b : PreSlice Q)
    (held : Option (PreEntry Q)) (tr : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : e.s.Nonempty) :
    ∃ acc' : PruneWalkResult Q,
      pruneWalk (as ++ [e] ++ b) held tr acc = pruneWalk b (some e) [] acc' := by
  induction as generalizing held tr acc with
  | nil =>
    rw [List.nil_append, List.cons_append]
    simp only [pruneWalk, if_pos hne]
    cases held with
    | none => exact ⟨{acc with imgAlphaHat := e.r :: acc.imgAlphaHat}, rfl⟩
    | some f =>
      exact ⟨{acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat}, rfl⟩
  | cons g rest ih =>
    rw [List.cons_append]
    by_cases hgne : g.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) none tr acc =
            pruneWalk (rest ++ [e] ++ b) (some g) []
              {acc with imgAlphaHat := g.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hgne]
        obtain ⟨acc', hEq⟩ := ih (some g) []
          {acc with imgAlphaHat := g.r :: acc.imgAlphaHat}
        exact ⟨acc', hstep.trans hEq⟩
      | some f =>
        have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) (some f) tr acc =
            pruneWalk (rest ++ [e] ++ b) (some g) []
              {acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := g.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hgne]
        obtain ⟨acc', hEq⟩ := ih (some g) []
          {acc with sliceRev := ⟨f.s, List.minD f.r (f.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := g.r :: acc.imgAlphaHat}
        exact ⟨acc', hstep.trans hEq⟩
    · have hstep : pruneWalk (g :: (rest ++ [e] ++ b)) held tr acc =
          pruneWalk (rest ++ [e] ++ b) held (g.r :: tr)
            {acc with ranksAtEmpty := g.r :: acc.ranksAtEmpty,
                      imgAlphaHat := g.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hgne]
      obtain ⟨acc', hEq⟩ := ih held (g.r :: tr)
        {acc with ranksAtEmpty := g.r :: acc.ranksAtEmpty,
                  imgAlphaHat := g.r :: acc.imgAlphaHat}
      exact ⟨acc', hstep.trans hEq⟩

/-- **pruneWalk set-origin invariant:** every entry the walk emits (beyond
    what was already in `acc`) carries the SET of some entry of the superlist
    `l₀` (given the same for the initial `acc` and held). Used to identify
    pruned-slice sets with step-slice sets, and to discharge the `acc`
    disjunct of `pruneWalk_floor` by set-disjointness. -/
lemma pruneWalk_set_origin (l₀ l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hl_sub : ∀ f ∈ l, f ∈ l₀)
    (hheld : ∀ f, held = some f → ∃ g ∈ l₀, g.s = f.s)
    (hacc : ∀ x ∈ acc.sliceRev, ∃ g ∈ l₀, g.s = x.s) :
    ∀ x ∈ (pruneWalk l held tr acc).sliceRev, ∃ g ∈ l₀, g.s = x.s := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    simp only [pruneWalk] at hx
    cases held with
    | none => exact hacc x hx
    | some f =>
      simp only [List.mem_cons] at hx
      rcases hx with hxE | hx_acc
      · subst hxE
        obtain ⟨g, hg_mem, hg_s⟩ := hheld f rfl
        exact ⟨g, hg_mem, hg_s⟩
      · exact hacc x hx_acc
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) []
              {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        have hheld' : ∀ f, some e = some f → ∃ g ∈ l₀, g.s = f.s := by
          intro f hf
          injection hf with h; subst h
          exact ⟨e, hl_sub e (List.mem_cons_self ..), rfl⟩
        rw [hstep] at hx
        exact ih (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => hl_sub f (List.mem_cons_of_mem e hf)) hheld' hacc x hx
      | some h =>
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        obtain ⟨g0, hg0_mem, hg0_s⟩ := hheld h rfl
        have hheld' : ∀ f, some e = some f → ∃ g ∈ l₀, g.s = f.s := by
          intro f hf
          injection hf with h'; subst h'
          exact ⟨e, hl_sub e (List.mem_cons_self ..), rfl⟩
        have hacc' : ∀ y ∈ (⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev : PreSlice Q),
            ∃ g ∈ l₀, g.s = y.s := by
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with hyE | hy_acc
          · subst hyE
            exact ⟨g0, hg0_mem, hg0_s⟩
          · exact hacc y hy_acc
        rw [hstep] at hx
        exact ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => hl_sub f (List.mem_cons_of_mem e hf)) hheld' hacc' x hx
    · have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      rw [hstep] at hx
      exact ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat}
          (fun f hf => hl_sub f (List.mem_cons_of_mem e hf)) hheld hacc x hx


/-- **Position monotonicity:** the pruned-slice position formula
    `#(nonempty in ps.take i)` is monotone nondecreasing in `i`. Used (with
    `prune_slice_getElem_of_nonempty` + set injectivity) to translate between
    pruned-slice slots and step-slice indices. -/
lemma filter_nonempty_position_mono (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hij : i ≤ j) :
    ((ps.take i).filter (·.s.Nonempty)).length ≤
      ((ps.take j).filter (·.s.Nonempty)).length := by
  have hsub : (ps.take i).Sublist (ps.take j) := by
    have h1 : ps.take i = (ps.take j).take i := by
      rw [List.take_take]; congr 1; omega
    exact h1 ▸ List.take_sublist i (ps.take j)
  have hfil : ((ps.take i).filter (·.s.Nonempty)).Sublist
      ((ps.take j).filter (·.s.Nonempty)) :=
    List.Sublist.filter (p := fun e => e.s.Nonempty) hsub
  exact hfil.length_le

/-- One `pruneWalk` step over a nonempty head with a held entry: the held
    entry is emitted with its consolidated rank and the head becomes held. -/
lemma pruneWalk_cons_held_eq (f : PreEntry Q) (rest : PreSlice Q)
    (h : PreEntry Q) (T : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : f.s.Nonempty) :
    pruneWalk (f :: rest) (some h) T acc =
      pruneWalk rest (some f) []
        {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: T)⟩ :: acc.sliceRev,
                  imgAlphaHat := f.r :: acc.imgAlphaHat} := by
  simp only [pruneWalk, if_pos hne]

/-- **pruneWalk preserves the accumulator:** entries already in `acc.sliceRev`
    are carried through to the output (the walk only ever prepends to
    `sliceRev`). -/
lemma pruneWalk_preserve (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ x ∈ acc.sliceRev, x ∈ (pruneWalk l held tr acc).sliceRev := by
  induction l generalizing held tr acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact hx
    | some h =>
      have hout : (pruneWalk [] (some h) tr acc).sliceRev =
          ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev := rfl
      rw [hout]
      exact List.mem_cons_of_mem _ hx
  | cons e rest ih =>
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (e :: rest) none tr acc =
            pruneWalk rest (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        rw [hstep]
        exact ih (some e) [] {acc with imgAlphaHat := e.r :: acc.imgAlphaHat} x hx
      | some h =>
        have hstep : pruneWalk (e :: rest) (some h) tr acc =
            pruneWalk rest (some e) []
              {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                        imgAlphaHat := e.r :: acc.imgAlphaHat} := by
          simp only [pruneWalk, if_pos hne]
        rw [hstep]
        exact ih (some e) []
          {acc with sliceRev := ⟨h.s, List.minD h.r (h.r :: tr)⟩ :: acc.sliceRev,
                    imgAlphaHat := e.r :: acc.imgAlphaHat} x (List.mem_cons_of_mem _ hx)
    · have hstep : pruneWalk (e :: rest) held tr acc =
          pruneWalk rest held (e.r :: tr)
            {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                      imgAlphaHat := e.r :: acc.imgAlphaHat} := by
        simp only [pruneWalk, if_neg hne]
      rw [hstep]
      exact ih held (e.r :: tr)
        {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                  imgAlphaHat := e.r :: acc.imgAlphaHat} x hx

/-- **pruneWalk over an all-empty chunk:** walking empties preserves the held
    entry, accumulates their ranks into the trailing buffer, and leaves the
    accumulated `sliceRev` intact. -/
lemma pruneWalk_empties (em : PreSlice Q) (b : PreSlice Q) (h : PreEntry Q)
    (T : List ℕ) (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h_em : ∀ g ∈ em, ¬ g.s.Nonempty) :
    ∃ T' : List ℕ, ∃ acc' : PruneWalkResult Q,
      pruneWalk (em ++ b) (some h) T acc = pruneWalk b (some h) T' acc' ∧
      (∀ x ∈ T', x ∈ T ∨ ∃ g ∈ em, g.r = x) ∧
      (∀ x ∈ acc.sliceRev, x ∈ acc'.sliceRev) := by
  induction em generalizing T acc with
  | nil => exact ⟨T, acc, rfl, fun x hx => Or.inl hx, fun x hx => hx⟩
  | cons e rest ih =>
    rw [List.cons_append]
    have hstep : pruneWalk (e :: (rest ++ b)) (some h) T acc =
        pruneWalk (rest ++ b) (some h) (e.r :: T)
          {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                    imgAlphaHat := e.r :: acc.imgAlphaHat} := by
      simp only [pruneWalk, if_neg (h_em e (List.mem_cons_self ..))]
    obtain ⟨T', acc'', hEq, hInv, hPres⟩ := ih (e.r :: T)
      {acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                imgAlphaHat := e.r :: acc.imgAlphaHat}
      (fun g hg => h_em g (List.mem_cons_of_mem e hg))
    refine ⟨T', acc'', hstep.trans hEq, ?_, ?_⟩
    · intro x hx
      rcases hInv x hx with hmem | horg
      · rcases List.mem_cons.mp hmem with rfl | hm
        · exact Or.inr ⟨e, List.mem_cons_self .., rfl⟩
        · exact Or.inl hm
      · obtain ⟨g, hg_mem, hg_r⟩ := horg
        exact Or.inr ⟨g, List.mem_cons_of_mem e hg_mem, hg_r⟩
    · intro x hx
      exact hPres x hx

/-- **First nonempty entry after an index** (used to locate the emission
    point of a held entry): if `ps[N]` is nonempty and `i₀ < N`, then there is
    a first nonempty index `j` in `(i₀, N]`. -/
lemma exists_first_nonempty_after (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (d i₀ N : ℕ) (hEq : i₀ + d = N) (hi₀N : i₀ < N) (hN : N < ps.length)
    (hneN : ((ps[N]'hN).s.Nonempty)) :
    ∃ j, i₀ < j ∧ j ≤ N ∧ (∃ hj : j < ps.length, ((ps[j]'hj).s.Nonempty)) ∧
      (∀ k, i₀ < k → k < j → ∀ hk : k < ps.length,
        ¬ ((ps[k]'hk).s.Nonempty)) := by
  revert hN hneN
  induction d generalizing i₀ with
  | zero =>
    intro hN hneN
    omega
  | succ d ih =>
    intro hN hneN
    have hlen_next : i₀ + 1 < ps.length := by omega
    by_cases hnext : ((ps[i₀ + 1]'hlen_next).s.Nonempty)
    · refine ⟨i₀ + 1, by omega, by omega, ⟨hlen_next, hnext⟩, ?_⟩
      intro k hk₁ hk₂ hk
      exact absurd hk₂ (by omega)
    · have hEq' : (i₀ + 1) + d = N := by omega
      have hnextN : ((ps[N]'hN).s.Nonempty) := hneN
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · have hNe : i₀ + 1 = N := by omega
        have hcontra : ((ps[i₀ + 1]'hlen_next).s.Nonempty) := by
          have hEqEntry : ((ps[(i₀ + 1 : ℕ)]'hlen_next) : PreEntry Q) =
              ((ps[N]'hN) : PreEntry Q) :=
            congrArg (fun i => ps.get (i : Fin ps.length)) (Fin.ext hNe)
          rw [hEqEntry]
          exact hneN
        exact absurd hcontra hnext
      · have hlt : i₀ + 1 < N := by omega
        have hind := ih (i₀ + 1) hEq' hlt hN hnextN
        obtain ⟨j, hj₁, hj₂, hj₃, hj₄⟩ := hind
        obtain ⟨hj, hne_j⟩ := hj₃
        refine ⟨j, by omega, hj₂, ⟨hj, hne_j⟩, ?_⟩
        intro k hk₁ hk₂ hk
        have hle : i₀ + 1 ≤ k := by omega
        rcases Nat.eq_or_lt_of_le hle with hke | hkg
        · subst hke; exact hnext
        · exact hj₄ k hkg hk₂ hk

lemma pruneWalk_held_survives_rank_le_trailing (ps : PreSlice Q)
    (h : PreEntry Q) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (_hne : h.s.Nonempty) (r₀ : ℕ) (hr₀ : r₀ ∈ trailing) :
    ∃ e' ∈ (pruneWalk ps (some h) trailing acc).sliceRev,
      e'.s = h.s ∧ e'.r ≤ r₀ := by
  -- Membership preservation: entries already in acc.sliceRev stay in the result.
  have h_preserve : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q) (x : PreEntry Q),
      x ∈ ac.sliceRev → x ∈ (pruneWalk l held tr ac).sliceRev := by
    intro l held tr ac x hx
    induction l generalizing held tr ac with
    | nil =>
      cases held with
      | none => simp only [pruneWalk]; exact hx
      | some e => simp only [pruneWalk]; exact List.mem_cons_of_mem _ hx
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · simp only [↓if_pos hhd]
        cases held with
        | none => exact ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
        | some e =>
          exact ih (some hd) []
            { ac with sliceRev := ⟨e.s, (e.r :: tr).minD e.r⟩ :: ac.sliceRev,
                       imgAlphaHat := hd.r :: ac.imgAlphaHat }
            (by simp only [List.mem_cons]; exact Or.inr hx)
      · simp only [↓if_neg hhd]
        exact ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                     imgAlphaHat := hd.r :: ac.imgAlphaHat } hx
  -- The consolidated rank `min(h.r :: trailing)` is `≤ r₀` whenever `r₀ ∈ trailing`.
  have hminD_le : ∀ (tr : List ℕ), r₀ ∈ tr → (h.r :: tr).minD h.r ≤ r₀ := by
    intro tr hr
    show List.foldl (fun a b => if a ≤ b then a else b) h.r tr ≤ r₀
    exact List.foldl_min_le_of_mem _ _ _ hr
  induction ps generalizing trailing acc with
  | nil =>
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: trailing).minD h.r⟩, List.mem_cons_self, rfl, hminD_le _ hr₀⟩
  | cons hd tl ih =>
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · -- hd non-empty: emit h with consolidated rank, hold hd.
      simp only [↓if_pos hhd]
      refine ⟨⟨h.s, (h.r :: trailing).minD h.r⟩,
        h_preserve tl (some hd) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
          ⟨h.s, (h.r :: trailing).minD h.r⟩ List.mem_cons_self,
        rfl, hminD_le _ hr₀⟩
    · -- hd empty: trailing grows, recurse.
      simp only [↓if_neg hhd]
      exact ih (hd.r :: trailing)
        { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }
        (List.mem_cons_of_mem _ hr₀)


/-- **The absorber corollary** (k-never-red positional engine): a nonempty
    entry `h` followed by a block of empties (one of which has rank `r₀`)
    emits a survivor of `h`'s set with pruned rank `≤ r₀` — the held entry
    consolidates `min(h.r :: trailing)` over the whole empty block. -/
lemma pruneWalk_survivor_of_held_before_empties (h : PreEntry Q)
    (empties rest : PreSlice Q) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : h.s.Nonempty) (r₀ : ℕ)
    (h_empty : ∀ e ∈ empties, ¬ e.s.Nonempty)
    (hr₀ : r₀ ∈ empties.map (·.r)) :
    ∃ s ∈ (pruneWalk (h :: empties ++ rest) none [] acc).sliceRev,
      s.s = h.s ∧ s.r ≤ r₀ := by
  have hstep1 : ∀ (L : PreSlice Q) (ac : PruneWalkResult Q),
      pruneWalk (h :: L) none [] ac =
        pruneWalk L (some h) [] { ac with imgAlphaHat := h.r :: ac.imgAlphaHat } := by
    intro L ac
    rw [pruneWalk]
    rw [if_pos hne]
  rw [List.cons_append, hstep1 (empties ++ rest) acc,
    pruneWalk_empties_fold h empties rest []
      { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
  have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
    simpa using List.mem_reverse.mpr hr₀
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    pruneWalk_held_survives_rank_le_trailing rest h
      ((empties.map (·.r)).reverse ++ [])
      { { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } with ranksAtEmpty := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).ranksAtEmpty, imgAlphaHat := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).imgAlphaHat }
      hne r₀ hmem_r0
  exact ⟨e', he'mem, he's, he'r⟩

/-- **The general-prefix absorber**: a nonempty entry `h` preceded by an
    arbitrary prefix `l₁` and followed by a block of empties (one of which has
    rank `r₀`) emits a survivor of `h`'s set with pruned rank `≤ r₀`, from any
    incoming walk state. Both held-cases reset `tr` to `[]` when `h` is
    processed (it is nonempty), so the fold plus the held-survivor lemma fire. -/
lemma pruneWalk_survivor_before_empties_gen (l₁ : PreSlice Q) (h : PreEntry Q)
    (empties rest : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : h.s.Nonempty) (r₀ : ℕ)
    (h_empty : ∀ e ∈ empties, ¬ e.s.Nonempty)
    (hr₀ : r₀ ∈ empties.map (·.r)) :
    ∃ s ∈ (pruneWalk (l₁ ++ h :: empties ++ rest) held tr acc).sliceRev,
      s.s = h.s ∧ s.r ≤ r₀ := by
  induction l₁ generalizing held tr acc with
  | nil =>
    rw [List.nil_append]
    cases held with
    | none =>
      rw [List.cons_append]
      have hstep : pruneWalk (h :: (empties ++ rest)) none tr acc =
          pruneWalk (empties ++ rest) (some h) []
            { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } := by
        rw [pruneWalk.eq_3]
        rw [if_pos hne]
      rw [hstep, pruneWalk_empties_fold h empties rest []
        { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
      have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
        simpa using List.mem_reverse.mpr hr₀
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        pruneWalk_held_survives_rank_le_trailing rest h
          ((empties.map (·.r)).reverse ++ [])
          { { acc with imgAlphaHat := h.r :: acc.imgAlphaHat } with ranksAtEmpty := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).ranksAtEmpty, imgAlphaHat := (empties.map (·.r)).reverse ++ ({ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }).imgAlphaHat }
          hne r₀ hmem_r0
      exact ⟨e', he'mem, he's, he'r⟩
    | some g =>
      rw [List.cons_append]
      have hstep : pruneWalk (h :: (empties ++ rest)) (some g) tr acc =
          pruneWalk (empties ++ rest) (some h) []
            { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                       imgAlphaHat := h.r :: acc.imgAlphaHat } := by
        rw [pruneWalk.eq_4]
        rw [if_pos hne]
      rw [hstep, pruneWalk_empties_fold h empties rest []
        { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                   imgAlphaHat := h.r :: acc.imgAlphaHat } h_empty]
      have hmem_r0 : r₀ ∈ (empties.map (·.r)).reverse ++ [] := by
        simpa using List.mem_reverse.mpr hr₀
      set accg : PruneWalkResult Q := { acc with
        sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
        imgAlphaHat := h.r :: acc.imgAlphaHat } with haccg
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        pruneWalk_held_survives_rank_le_trailing rest h
          ((empties.map (·.r)).reverse ++ [])
          { accg with ranksAtEmpty := (empties.map (·.r)).reverse ++ accg.ranksAtEmpty, imgAlphaHat := (empties.map (·.r)).reverse ++ accg.imgAlphaHat }
          hne r₀ hmem_r0
      exact ⟨e', he'mem, he's, he'r⟩
  | cons hd tl ih =>
    simp only [List.cons_append]
    by_cases hhd : hd.s.Nonempty
    · cases held with
      | none =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) none tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some hd) []
              { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_3]
          rw [if_pos hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some hd) []
          { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
      | some g =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) (some g) tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some hd) []
              { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_4]
          rw [if_pos hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some hd) []
          { acc with sliceRev := ⟨g.s, List.minD g.r (g.r :: tr)⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
    · cases held with
      | none =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) none tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) none (hd.r :: tr)
              { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_3]
          rw [if_neg hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih none (hd.r :: tr)
          { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩
      | some g =>
        have hstep : pruneWalk (hd :: ((tl ++ h :: empties) ++ rest)) (some g) tr acc =
            pruneWalk ((tl ++ h :: empties) ++ rest) (some g) (hd.r :: tr)
              { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                         imgAlphaHat := hd.r :: acc.imgAlphaHat } := by
          rw [pruneWalk.eq_4]
          rw [if_neg hhd]
        rw [hstep]
        obtain ⟨s, hs, hset, hr⟩ := ih (some g) (hd.r :: tr)
          { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
        exact ⟨s, hs, hset, hr⟩

/-- **The rank-k absorber at indices** (k-never-red positional engine): if a
    nonempty entry sits at index `p`, an empty entry sits at index `j > p`, and
    every entry strictly between them is empty, then the prune emits a survivor
    of the index-`p` entry's set with pruned rank `≤` the index-`j` entry's rank
    — the held `p`-entry absorbs the `j`-entry's rank into its trailing block. -/
lemma prune_survivor_le_of_empty_between (L : PreSlice Q) (p j : ℕ)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hp : p < L.length) (hj : j < L.length) (hpj : p < j)
    (h_star : (L[p]'hp).s.Nonempty)
    (h_k_empty : ¬ (L[j]'hj).s.Nonempty)
    (h_between : ∀ m, p < m → m < j → ∀ (hm : m < L.length),
      ¬ (L[m]'hm).s.Nonempty) :
    ∃ s ∈ (pruneWalk L none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev,
      s.s = (L[p]'hp).s ∧ s.r ≤ (L[j]'hj).r := by
  have hp1 : p + 1 ≤ j := by omega
  -- every entry of the between-block is empty
  have h_take_empty : ∀ f ∈ (L.drop (p + 1)).take (j - p - 1), ¬ f.s.Nonempty := by
    intro f hf
    obtain ⟨i, hi_len, hfi⟩ := List.mem_iff_getElem.mp hf
    have hlen : i < j - p - 1 := by
      rw [List.length_take] at hi_len
      omega
    have h1 : ((L.drop (p + 1)).take (j - p - 1))[i]'hi_len
        = (L.drop (p + 1))[i]'(by rw [List.length_drop]; omega) := by
      rw [List.getElem_take]
    have h2 : (L.drop (p + 1))[i]'(by rw [List.length_drop]; omega)
        = (L[p + 1 + i]'(by omega : p + 1 + i < L.length)) := by
      rw [List.getElem_drop]
    rw [← hfi, h1, h2]
    exact h_between (p + 1 + i) (by omega) (by omega) (by omega)
  -- the full decomposition: L = take p ++ L[p] :: (take-block ++ [L[j]] ++ drop (j+1))
  have h2 : L.drop p = (L[p]'hp) :: L.drop (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hd_drop' : p + 1 + (j - p - 1) = j := by omega
  have h3 : (L.drop (p + 1)).take (j - p - 1) ++ L.drop j = L.drop (p + 1) := by
    refine Eq.trans ?_ (List.take_append_drop (j - p - 1) (L.drop (p + 1)))
    rw [List.drop_drop, hd_drop']
  have h4 : L.drop j = (L[j]'hj) :: L.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have h2 : L.drop p = (L[p]'hp) :: L.drop (p + 1) :=
    List.drop_eq_getElem_cons hp
  have hd_drop' : p + 1 + (j - p - 1) = j := by omega
  have h3 : (L.drop (p + 1)).take (j - p - 1) ++ L.drop j = L.drop (p + 1) := by
    refine Eq.trans ?_ (List.take_append_drop (j - p - 1) (L.drop (p + 1)))
    rw [List.drop_drop, hd_drop']
  have h4 : L.drop j = (L[j]'hj) :: L.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  have hL : L = (L.take p ++ (L[p]'hp :: ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]))) ++ L.drop (j + 1) := by
    calc L = L.take p ++ L.drop p := (List.take_append_drop p L).symm
    _ = L.take p ++ ((L[p]'hp) :: L.drop (p + 1)) := by rw [h2]
    _ = L.take p ++ ((L[p]'hp) :: ((L.drop (p + 1)).take (j - p - 1) ++ L.drop j)) := by rw [h3]
    _ = L.take p ++ ((L[p]'hp) :: ((L.drop (p + 1)).take (j - p - 1) ++ ((L[j]'hj) :: L.drop (j + 1)))) := by rw [h4]
    _ = (L.take p ++ (L[p]'hp :: ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]))) ++ L.drop (j + 1) := by
          rw [List.append_assoc, List.cons_append, List.append_assoc, List.singleton_append]
  -- apply the general absorber
  obtain ⟨s, hs_mem, hs_set, hs_r⟩ :=
    pruneWalk_survivor_before_empties_gen (L.take p) (L[p]'hp)
      ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj]) (L.drop (j + 1)) none [] (⟨[], [], []⟩ : PruneWalkResult Q)
      h_star (L[j]'hj).r
      (by
        intro e he
        rcases List.mem_append.mp he with hm | hm
        · exact h_take_empty e hm
        · rcases List.mem_singleton.mp hm with rfl
          exact h_k_empty)
      (by
        have hmap : List.map (fun x => x.r) ((L.drop (p + 1)).take (j - p - 1) ++ [L[j]'hj])
            = List.map (fun x => x.r) ((L.drop (p + 1)).take (j - p - 1)) ++ (L[j]'hj).r :: [] := by
          rw [List.map_append, List.map_cons, List.map_nil]
        rw [hmap]
        exact List.mem_append.mpr (Or.inr (by simp)))
  refine ⟨s, ?_, hs_set, hs_r⟩
  rw [hL]
  exact hs_mem

/-- **Surviving rank absorbs an immediately-following empty entry's rank:**
    If `e` (non-empty) is immediately followed by `e₀` (empty) in the pre-slice,
    then `e`'s surviving entry has consolidated rank `≤ e₀.r` (because `e₀.r`
    enters `e`'s trailing when `e₀` is processed while `e` is held).

    Key for Case 2 (left child with empty right child): the left child `e` is
    immediately followed by the empty right child `e₀` (rank `p`), so the left
    child's consolidated rank is `≤ p`. -/
lemma pruneWalk_survives_rank_le_of_next_empty (l₁ l₂ : PreSlice Q)
    (e e₀ : PreEntry Q) (held : Option (PreEntry Q)) (tr : List ℕ)
    (acc : PruneWalkResult Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : e.s.Nonempty) (hempty : ¬ e₀.s.Nonempty) :
    ∃ e' ∈ (pruneWalk (l₁ ++ e :: e₀ :: l₂) held tr acc).sliceRev,
      e'.s = e.s ∧ e'.r ≤ e₀.r := by
  induction l₁ generalizing held tr acc with
  | nil =>
    simp only [List.nil_append, pruneWalk, ↓if_pos hne]
    cases held with
    | none =>
      simp only [ ↓if_neg hempty]
      refine pruneWalk_held_survives_rank_le_trailing _ _ _ _ hne e₀.r
        (List.mem_cons_self)
    | some h =>
      simp only [ ↓if_neg hempty]
      refine pruneWalk_held_survives_rank_le_trailing _ _ _ _ hne e₀.r
        (List.mem_cons_self)
  | cons hd l₁' ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · simp only [↓if_pos hhd]
      cases held with
      | none =>
        exact ih (some hd) [] { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat }
      | some h =>
        exact ih (some hd) []
          { acc with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
    · simp only [↓if_neg hhd]
      exact ih held (hd.r :: tr)
        { acc with ranksAtEmpty := hd.r :: acc.ranksAtEmpty,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }

lemma step_ranks_nodup {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (hnorm : ∀ i : Fin c.arity, (c.rank i : ℕ) = (i : ℕ))
    (_hpool : c.arity ≤ poolSize) :
    ((step nba c x).map (·.r)).Nodup := by
  rw [step, List.map_flatMap, List.nodup_flatMap]
  constructor
  · -- Each position's rank-pair `[poolSize + n, rank n]` is nodup.
    intro n hn
    have hn_lt : n < c.arity := List.mem_range.mp hn
    have hrank : (c.rank ⟨n, hn_lt⟩ : ℕ) = n := hnorm ⟨n, hn_lt⟩
    rw [dif_pos hn_lt]
    -- Reduce map+projections and eliminate the `let` via defeq `show`.
    show List.Nodup [poolSize + n, (c.rank ⟨n, hn_lt⟩ : ℕ)]
    -- `poolSize + n ≥ poolSize ≥ arity > n = rank n`, so the pair is nodup.
    have hne : poolSize + n ≠ (c.rank ⟨n, hn_lt⟩ : ℕ) := by
      have h := hnorm ⟨n, hn_lt⟩
      omega
    exact List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton _⟩
  · -- Distinct positions give disjoint rank-pairs.
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range hi, List.getElem_range hj]
    have hi_lt : i < c.arity := by rw [List.length_range] at hi; exact hi
    have hj_lt : j < c.arity := by rw [List.length_range] at hj; exact hj
    have hri : (c.rank ⟨i, hi_lt⟩ : ℕ) = i := hnorm ⟨i, hi_lt⟩
    have hrj : (c.rank ⟨j, hj_lt⟩ : ℕ) = j := hnorm ⟨j, hj_lt⟩
    simp only [Function.onFun, dif_pos hi_lt, dif_pos hj_lt]
    -- Reduce map+projections and eliminate the `let` via defeq `show`.
    show List.Disjoint [poolSize + i, (c.rank ⟨i, hi_lt⟩ : ℕ)]
           [poolSize + j, (c.rank ⟨j, hj_lt⟩ : ℕ)]
    rw [hri, hrj]
    -- goal: `List.Disjoint [poolSize + i, i] [poolSize + j, j]`
    intro v hv1 hv2
    simp only [List.mem_cons,  List.not_mem_nil, or_false] at hv1 hv2
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega

/-- **Step ranks are distinct (general version):** the step output of ANY
    component has distinct ranks: left children get `poolSize + n` (distinct,
    `≥ poolSize`), right children get `c.rank n` (injective, `< poolSize`).
    Unlike `step_ranks_nodup`, this does not need `rank = id`. -/
lemma step_ranks_nodup_gen {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    ((step nba c x).map (·.r)).Nodup := by
  rw [step, List.map_flatMap, List.nodup_flatMap]
  constructor
  · -- Each position's rank-pair `[poolSize + n, c.rank n]` is nodup.
    intro n hn
    have hn_lt : n < c.arity := List.mem_range.mp hn
    rw [dif_pos hn_lt]
    show List.Nodup [poolSize + n, (c.rank ⟨n, hn_lt⟩ : ℕ)]
    have hne : poolSize + n ≠ (c.rank ⟨n, hn_lt⟩ : ℕ) := by
      have := (c.rank ⟨n, hn_lt⟩).isLt
      omega
    exact List.nodup_cons.mpr ⟨by simpa using hne, List.nodup_singleton _⟩
  · -- Distinct positions give disjoint rank-pairs.
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range hi, List.getElem_range hj]
    have hi_lt : i < c.arity := by rw [List.length_range] at hi; exact hi
    have hj_lt : j < c.arity := by rw [List.length_range] at hj; exact hj
    simp only [Function.onFun, dif_pos hi_lt, dif_pos hj_lt]
    show List.Disjoint [poolSize + i, (c.rank ⟨i, hi_lt⟩ : ℕ)]
           [poolSize + j, (c.rank ⟨j, hj_lt⟩ : ℕ)]
    have hres_ne : (c.rank ⟨i, hi_lt⟩ : ℕ) ≠ (c.rank ⟨j, hj_lt⟩ : ℕ) := by
      intro hcon
      have hfin : c.rank ⟨i, hi_lt⟩ = c.rank ⟨j, hj_lt⟩ := Fin.eq_of_val_eq hcon
      have hind := c.rank_injective hfin
      exact (Nat.ne_of_lt hij) (congrArg Fin.val hind)
    intro v hv1 hv2
    simp only [List.mem_cons,  List.not_mem_nil, or_false] at hv1 hv2
    have hlt_i := (c.rank ⟨i, hi_lt⟩).isLt
    have hlt_j := (c.rank ⟨j, hj_lt⟩).isLt
    rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;> omega

lemma pruneWalk_ranks_nodup (ps : PreSlice Q)
    (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++ (trailing ++
          ps.map (·.r)))).Nodup) :
    ((pruneWalk ps held trailing acc).sliceRev.map (·.r)).Nodup := by
  -- Auxiliary: `minD` of a non-empty list is one of its elements.
  have hminD_mem : ∀ (x : ℕ) (xs : List ℕ), (x :: xs).minD x ∈ x :: xs := by
    intro x xs
    by_cases hm : (x :: xs).minD x = x
    · rw [hm]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.minD_cons_neq_mem xs rfl hm)
  induction ps generalizing held trailing acc with
  | nil =>
    cases held with
    | none =>
      -- pruneWalk [] none trailing acc = acc.
      simp only [Option.toList_none, List.map_nil, List.nil_append, List.append_nil ] at h
      -- h : (acc.sliceRev.map (·.r) ++ trailing).Nodup
      exact h.of_append_left
    | some e =>
      -- pruneWalk [] (some e) trailing acc emits ⟨e.s, minD⟩.
      simp only [Option.toList_some, List.map_cons, List.map_nil, 
                 List.append_nil, List.singleton_append] at h
      -- h : (acc.sliceRev.map (·.r) ++ e.r :: trailing).Nodup
      have hA : (acc.sliceRev.map (·.r)).Nodup := h.of_append_left
      have hdisj := List.disjoint_of_nodup_append h
      have hmem := hminD_mem e.r trailing
      -- Goal is defeq to ((e.r :: trailing).minD e.r :: acc.sliceRev.map (·.r)).Nodup.
      exact List.nodup_cons.mpr ⟨fun hin => hdisj hin hmem, hA⟩
  | cons e rest ih =>
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [pruneWalk, ↓if_pos hne]
        apply ih
        simp only [Option.toList_none, List.map_nil, List.nil_append, List.map_cons ] at h
        -- h : (acc.sliceRev.map (·.r) ++ trailing ++ e.r :: rest.map).Nodup
        show (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup
        exact h.sublist (List.Sublist.append_left
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)) _)
      | some hd =>
        simp only [pruneWalk, ↓if_pos hne]
        apply ih
        simp only [Option.toList_some, List.map_cons, List.map_nil, 
                    List.singleton_append, List.map_cons ] at h
        -- h : (acc.sliceRev.map (·.r) ++ hd.r :: trailing ++ e.r :: rest.map).Nodup
        show ((⟨hd.s, (hd.r :: trailing).minD hd.r⟩ :: acc.sliceRev).map (·.r) ++
              e.r :: rest.map (·.r)).Nodup
        rw [List.map_cons, List.cons_append]
        -- goal : ((hd.r :: trailing).minD hd.r ::
        --         (acc.sliceRev.map (·.r) ++ e.r :: rest.map)).Nodup
        rw [List.nodup_append] at h
        obtain ⟨hA, hBC, hdisj⟩ := h
        rw [List.nodup_cons] at hBC
        obtain ⟨hhd_notin, hBC'⟩ := hBC
        rw [List.nodup_append] at hBC'
        obtain ⟨hT, hX, hdisjTX⟩ := hBC'
        have hmem := hminD_mem hd.r trailing
        -- The tail (acc.sliceRev.map ++ e.r :: rest.map) is nodup (sublist of h's tail).
        have htail : (acc.sliceRev.map (·.r) ++ e.r :: rest.map (·.r)).Nodup := by
          rw [List.nodup_append]
          refine ⟨hA, hX, fun a ha b hb =>
            hdisj a ha b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))⟩
        refine List.nodup_cons.mpr ⟨?_, htail⟩
        intro hin
        rcases List.mem_append.mp hin with hinA | hinX
        · -- m ∈ acc.sliceRev.map, but m ∈ hd.r :: trailing ⊆ hd.r :: (trailing ++ ...)
          have hm_in : (hd.r :: trailing).minD hd.r ∈
              hd.r :: (trailing ++ e.r :: rest.map (·.r)) := by
            rcases List.mem_cons.mp hmem with heq | hmT
            · rw [heq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hmT)
          exact (hdisj _ hinA _ hm_in) rfl
        · -- m ∈ e.r :: rest.map; but m ∈ hd.r :: trailing, disjoint from rest
          rcases List.mem_cons.mp hmem with heq | hmT
          · rw [heq] at hinX; exact hhd_notin (List.mem_append_right _ hinX)
          · exact (hdisjTX _ hmT _ hinX) rfl
    · -- Empty entry: accumulate into trailing.
      simp only [pruneWalk, ↓if_neg hne]
      apply ih
      simp only [List.map_cons] at h
      -- h : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --      (trailing ++ e.r :: rest.map))).Nodup  (right-nested)
      -- goal : (acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++
      --         ((e.r :: trailing) ++ rest.map))).Nodup  — a permutation.
      refine (List.Perm.nodup_iff ?_).mpr h
      repeat' apply List.Perm.append_left
      exact List.perm_middle.symm


/-- **Generic rank-injectivity from `Nodup` (the shared `h_inj` form):** a
    slice whose rank-map is `Nodup` carries pairwise-distinct ranks at
    distinct slots — the hypothesis form the normalize machinery consumes.
    (Previously re-derived inline at five call sites.) -/
lemma ranks_injective_of_map_nodup {ps : PreSlice Q}
    (h : (ps.map (·.r)).Nodup) :
    ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r := by
  intro a b ha hb hab hcon
  have hpw : (ps.map (·.r)).Pairwise (· ≠ ·) := h
  have hmap_len : (ps.map (·.r)).length = ps.length := by simp
  have hget_a : (ps.map (·.r))[a]'(by rw [hmap_len]; exact ha) = (ps[a]'ha).r := by
    simp only [List.getElem_map]
  have hget_b : (ps.map (·.r))[b]'(by rw [hmap_len]; exact hb) = (ps[b]'hb).r := by
    simp only [List.getElem_map]
  by_contra hne
  have hlt : a < b ∨ b < a := by omega
  rcases hlt with hlt | hgt
  · have := List.pairwise_iff_getElem.mp hpw a b (by rw [hmap_len]; exact ha)
      (by rw [hmap_len]; exact hb) hlt
    rw [hget_a, hget_b] at this
    exact absurd hcon this
  · have := List.pairwise_iff_getElem.mp hpw b a (by rw [hmap_len]; exact hb)
      (by rw [hmap_len]; exact ha) hgt
    rw [hget_b, hget_a] at this
    exact absurd hcon.symm this

/-- **`prune` produces distinct ranks:** If the input pre-slice has distinct
    ranks, then the pruned slice has distinct ranks. This is the key invariant
    making the surviving slice a valid ranked slice, and it feeds
    `sorted_nodup_pos_le_rank` for cross-component monotonicity. -/
lemma prune_ranks_nodup (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : (ps.map (·.r)).Nodup) :
    ((prune ps).slice.map (·.r)).Nodup := by
  show (((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse).map (·.r)).Nodup
  rw [List.map_reverse, List.nodup_reverse]
  apply pruneWalk_ranks_nodup
  simpa using h


/-- **Pointwise rank distinctness** (the `h_dist` form of `prune_ranks_nodup`):
    two distinct slots of the pruned slice carry distinct ranks. -/
lemma prune_slice_rank_ne {poolSize : ℕ} (nba : NA.Buchi Q Symbol) [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (a b : ℕ) (ha : a < (prune (step nba c x)).slice.length)
    (hb : b < (prune (step nba c x)).slice.length) (hab : a ≠ b) :
    ((prune (step nba c x)).slice[a]'ha).r ≠ ((prune (step nba c x)).slice[b]'hb).r :=
  ranks_injective_of_map_nodup
    (prune_ranks_nodup _ (step_ranks_nodup_gen nba c x)) a b ha hb hab


lemma reducedSucc_eq_leftChild_union_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (i : Fin c.arity) (x : Symbol) :
    reducedSucc nba c i x = leftChild nba c i x ∪ rightChild nba c i x := by
  rw [leftChild, rightChild]
  exact (Set.inter_union_sdiff _ _).symm


/-- **B2:** If an accepting state `q'` is in the image of `Q_t` under `x`,
    then it lies in some left child (`reducedSucc ∩ accept`).

    *Proof:* `reducedSucc_union_eq_image` gives `∃ k, q' ∈ reducedSucc(c, k, x)`.
    Since `q' ∈ accept`, `q' ∈ reducedSucc(c, k, x) ∩ accept = leftChild`. -/
lemma accepting_successor_in_some_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (q' : Q) (hq' : q' ∈ nba.accept)
    (himg : q' ∈ nba.setImage c.Q_t x) :
    ∃ k : Fin c.arity, q' ∈ leftChild nba c k x := by
  rw [← reducedSucc_union_eq_image nba c x] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨k, hk⟩ := himg
  exact ⟨k, ⟨hk, hq'⟩⟩
/-- **B2:** If an accepting state `q'` is in the image of `Q_t` under `x`,
    then it lies in some left child (`reducedSucc ∩ accept`).

    *Proof:* `reducedSucc_union_eq_image` gives `∃ k, q' ∈ reducedSucc(c, k, x)`.
    Since `q' ∈ accept`, `q' ∈ reducedSucc(c, k, x) ∩ accept = leftChild`. -/

lemma green_iff_in_slice_and_ranksAtEmpty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) :
    r ∈ (prune ps).green ↔
      r ∈ (prune ps).slice.map (·.r) ∧
      r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := by
  simp only [prune]
  constructor
  · intro h
    simp only [Set.mem_setOf_eq] at h
    rw [List.mem_filter] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simpa using h1, by simpa using h2⟩
  · intro ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq]
    rw [List.mem_filter]
    exact ⟨h1, by simp; exact h2⟩

/-- **M4.2 frozen-count bridge (C1 singletons survive the merge):** if the
    pruned slice has `≥ k` entries with rank `< k`, so does the merged slice
    (for any admissible spec with `k ≤ K`).  Mechanism: each `< k` pruned
    entry IS its group's merged entry (`mergeSlice_get_of_lt_k`), so its rank
    occurs in the merged `< k` filter; the merged ranks are pairwise distinct
    (`mergeSlice_ranks_nodup`), so the occurrence set only grows and the
    `toFinset`-card counting transfers the bound. -/
lemma merged_frozen_of_pruned {ps : PreSlice Q} [Fintype Q]
    [_dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (k K : ℕ) (σ : MergeSpec ps K) (hkK : k ≤ K)
    (hr_nodup : (ps.map (·.r)).Nodup)
    (hf : k ≤ (ps.filter (fun e => e.r < k)).length) :
    k ≤ ((mergeSlice ps σ).filter (fun e => e.r < k)).length := by
  classical
  -- every pruned <k entry's rank occurs in the merged <k filter
  have hsub : ∀ v ∈ (ps.filter (fun e => e.r < k)).map (·.r),
      v ∈ ((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r) := by
    intro v hv
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hv
    have he_lt : e.r < k := decide_eq_true_iff.mp (List.mem_filter.mp he_mem).2
    obtain ⟨l, hl_len, hl_get⟩ := List.mem_iff_getElem.mp
      (List.mem_filter.mp he_mem).1
    have hlt : (ps[l]'hl_len).r < k := by
      rw [hl_get]; exact he_lt
    have hget : (mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩] = ps[l]'hl_len :=
      mergeSlice_get_of_lt_k σ hkK ⟨l, hl_len⟩ hlt
    have hbnd : (mergeSlotOf σ ⟨l, hl_len⟩ : ℕ) < (mergeSlice ps σ).length :=
      (mergeSlotOf σ ⟨l, hl_len⟩).isLt
    have hent : ((mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩]
        : PreEntry Q) ∈ (mergeSlice ps σ).filter (fun e => e.r < k) := by
      refine List.mem_filter.mpr ⟨List.getElem_mem hbnd, ?_⟩
      rw [hget, hl_get]
      exact decide_eq_true_iff.mpr he_lt
    exact List.mem_map.mpr
      ⟨(mergeSlice ps σ)[mergeSlotOf σ ⟨l, hl_len⟩], hent, by
        rw [hget, hl_get]; exact he_r⟩
  -- both rank lists are Nodup
  have hA_nodup : ((ps.filter (fun e => e.r < k)).map (·.r)).Nodup :=
    hr_nodup.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      List.filter_sublist)
  have hB_nodup : (((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r)).Nodup :=
    (mergeSlice_ranks_nodup σ (ranks_injective_of_map_nodup hr_nodup)).sublist
      (List.Sublist.map (fun x : PreEntry Q => x.r) List.filter_sublist)
  -- the counting
  have hcard : ((ps.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      ≤ (((mergeSlice ps σ).filter (fun e => e.r < k)).map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro v hv
    rw [List.mem_toFinset]
    exact hsub v (List.mem_toFinset.mp hv)
  rw [List.toFinset_card_of_nodup hA_nodup, List.toFinset_card_of_nodup hB_nodup,
    List.length_map, List.length_map] at hcard
  exact hf.trans hcard

/-- **Dominating rank is at most any green rank:** If `r` is green
    (i.e. `r ∈ G`), then `domRank = minD (2|Q|+1) (G ++ R) ≤ r`, since `r ∈ G → r ∈ G ++ R`
    and the minimum is at most every element. -/

lemma step_pairwise_disjoint (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) :
    (step nba c x).Pairwise (fun e₁ e₂ => Disjoint e₁.s e₂.s) := by
  have h_intra : ∀ (k : Fin c.arity),
      [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
       (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)].Pairwise
        (fun a b => Disjoint a.s b.s) := by
    intro k
    apply List.Pairwise.cons
    · intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rw [leftChild, rightChild]
        exact Set.disjoint_left.mpr (fun x hxA hxB => hxB.2 hxA.2)
      · simp at hb
    · apply List.Pairwise.cons
      · intro b hb; simp at hb
      · exact List.Pairwise.nil
  have h_inter : ∀ (k l : Fin c.arity), k ≠ l →
      ∀ a ∈ [(⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ : PreEntry Q),
             (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)],
      ∀ b ∈ [(⟨leftChild nba c l x, poolSize + (l : ℕ)⟩ : PreEntry Q),
             (⟨rightChild nba c l x, (c.rank l : ℕ)⟩ : PreEntry Q)],
      Disjoint a.s b.s := by
    intro k l hkl a ha b hb
    have hdisj : Disjoint (reducedSucc nba c k x) (reducedSucc nba c l x) :=
      reducedSucc_disjoint nba c k l x hkl
    rw [List.mem_cons] at ha hb
    cases ha with
    | inl ha => cases hb with
      | inl hb =>
        rw [ha, hb]
        exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
      | inr hb =>
        rw [ha]
        rw [List.mem_cons] at hb
        cases hb with
        | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
        | inr hb => simp at hb
    | inr ha =>
      rw [List.mem_cons] at ha
      cases ha with
      | inl ha => cases hb with
        | inl hb =>
          rw [ha, hb]
          exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
        | inr hb =>
          rw [ha]
          rw [List.mem_cons] at hb
          cases hb with
          | inl hb => rw [hb]; exact hdisj.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
          | inr hb => simp at hb
      | inr ha => simp at ha
  have pw_append : ∀ (l₁ l₂ : PreSlice Q),
      l₁.Pairwise (fun a b => Disjoint a.s b.s) →
      l₂.Pairwise (fun a b => Disjoint a.s b.s) →
      (∀ a ∈ l₁, ∀ b ∈ l₂, Disjoint a.s b.s) →
      (l₁ ++ l₂).Pairwise (fun a b => Disjoint a.s b.s) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _ h₂ _; exact h₂
    | cons hd tl ih =>
      intro l₂ h₁ h₂ hcross
      cases h₁ with
      | cons hhd htl =>
        apply List.Pairwise.cons
        · intro b hb
          rcases List.mem_append.mp hb with htl | hl₂
          · exact hhd b htl
          · exact hcross hd (by simp) b hl₂
        · exact ih l₂ htl h₂ (fun a ha b hb => hcross a (List.mem_cons_of_mem _ ha) b hb)
  have hrange : ∀ (n : ℕ),
      ((List.range n).flatMap (fun m =>
        if hm : m < c.arity then
          let k : Fin c.arity := ⟨m, hm⟩
          [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
           (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
        else [])).Pairwise (fun a b => Disjoint a.s b.s) := by
    intro n
    induction n with
    | zero => simp [List.range_zero, List.flatMap_nil]
    | succ n ih =>
      simp only [List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hn : n < c.arity
      · rw [show (if h : n < c.arity then
            [(⟨leftChild nba c ⟨n,h⟩ x, poolSize + n⟩ : PreEntry Q),
             (⟨rightChild nba c ⟨n,h⟩ x, (c.rank ⟨n,h⟩ : ℕ)⟩ : PreEntry Q)]
          else []) =
          [(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
           (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)]
          from dif_pos hn]
        have hfn : ([(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                    (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)]).Pairwise
            (fun a b => Disjoint a.s b.s) := h_intra ⟨n, hn⟩
        have hrest : ((List.range n).flatMap (fun m =>
          if hm : m < c.arity then
            let k : Fin c.arity := ⟨m, hm⟩
            [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
             (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
          else [])).Pairwise (fun a b => Disjoint a.s b.s) := ih
        have hcross : ∀ a ∈ (List.range n).flatMap (fun m =>
            if hm : m < c.arity then
              let k : Fin c.arity := ⟨m, hm⟩
              [(⟨leftChild nba c k x, poolSize + m⟩ : PreEntry Q),
               (⟨rightChild nba c k x, (c.rank k : ℕ)⟩ : PreEntry Q)]
            else []),
          ∀ b ∈ [(⟨leftChild nba c ⟨n,hn⟩ x, poolSize + n⟩ : PreEntry Q),
                 (⟨rightChild nba c ⟨n,hn⟩ x, (c.rank ⟨n,hn⟩ : ℕ)⟩ : PreEntry Q)],
          Disjoint a.s b.s := by
          intro a ha b hb
          rw [List.mem_flatMap] at ha
          obtain ⟨m, hm_range, ha⟩ := ha
          have hm_lt_n : m < n := by simpa using hm_range
          have hm_arity : m < c.arity := by omega
          rw [dif_pos hm_arity] at ha
          have hnm : (⟨n, hn⟩ : Fin c.arity) ≠ (⟨m, hm_arity⟩ : Fin c.arity) := by
            intro heq; simp at heq; omega
          exact Disjoint.symm (h_inter ⟨n, hn⟩ ⟨m, hm_arity⟩ hnm b hb a ha)
        exact pw_append _ _ hrest hfn hcross
      · rw [dif_neg hn, List.append_nil]; exact ih
  exact hrange c.arity

/-- **Step entries with equal nonempty sets have equal ranks:** the step tuple
    is pairwise disjoint, so two entries sharing a nonempty set coincide.
    (Extracted from `prune_survivor_rank_ge`; used by the k-never-red
    consolidated-rank argument.) -/
lemma step_rank_eq_of_set_eq (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol)
    (e₀ e' : PreEntry Q) (he₀ : e₀ ∈ step nba c x) (he' : e' ∈ step nba c x)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := step_pairwise_disjoint nba c x
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (step nba c x) ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (step nba c x) ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')


lemma step_covers_reducedSucc {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    (⋃ k : Fin c.arity, reducedSucc nba c k x) ⊆
    (⋃ e ∈ step nba c x, (e : PreEntry Q).s) := by
  intro q' hq'
  simp only [Set.mem_iUnion] at hq' ⊢
  obtain ⟨k, hk⟩ := hq'
  rw [reducedSucc_eq_leftChild_union_rightChild] at hk
  rw [Set.mem_union] at hk
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  rcases hk with h_left | h_right
  · refine ⟨⟨leftChild nba c k x, poolSize + (k : ℕ)⟩, ?_, h_left⟩
    simp only [step, List.mem_flatMap]
    refine ⟨k, hk_mem, ?_⟩
    simp
  · refine ⟨⟨rightChild nba c k x, c.rank k⟩, ?_, h_right⟩
    simp only [step, List.mem_flatMap]
    refine ⟨k, hk_mem, ?_⟩
    simp

/-- Length of a flatMap over a range with constant block length 2. -/
lemma flatMap_range_two_length {β : Type*} (f : ℕ → List β) (N : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) :
    ((List.range N).flatMap f).length = 2 * N := by
  rw [List.length_flatMap]
  rw [List.map_congr_left fun n hn => hlen n (List.mem_range.mp hn)]
  rw [show (List.range N).map (fun _ => 2) = (List.range N).map (Function.const _ 2) from rfl,
      List.map_const, List.length_range]
  simp only [List.sum_replicate]
  show N * 2 = 2 * N
  omega

/-- Indexing into a flatMap of constant-2 blocks: index `2*m+1` lands on the
    second element of block `m` (getElem? form, avoids dependent proofs). -/
lemma flatMap_range_two_getElem?_snd {β : Type*} (f : ℕ → List β) (N m : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) (hm : m < N) :
    ((List.range N).flatMap f)[2*m+1]? = (f m)[1]? := by
  have hlm : ((List.range m).flatMap f).length = 2 * m :=
    flatMap_range_two_length f m (fun n hn => hlen n (by omega))
  have h1 : List.range N = (List.range (m+1)) ++ (List.range (N-(m+1))).map (m+1 + ·) := by
    have h := @List.range_add (m+1) (N-(m+1))
    rw [show m+1+(N-(m+1)) = N from by omega] at h
    exact h
  have h2 : List.range (m+1) = List.range m ++ [m] := List.range_succ
  rw [h1, h2, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  calc (((List.range m).flatMap f ++ f m) ++ ((List.range (N-(m+1))).map (m+1 + ·)).flatMap f)[2*m+1]?
      = ((List.range m).flatMap f ++ f m)[2*m+1]? :=
        List.getElem?_append_left (by rw [List.length_append, hlm, hlen m hm]; omega)
    _ = (f m)[2*m+1 - ((List.range m).flatMap f).length]? :=
        List.getElem?_append_right (by rw [hlm]; omega)
    _ = (f m)[1]? := by rw [hlm, show 2*m+1-2*m = 1 from by omega]

/-- Indexing into a flatMap of constant-2 blocks: index `2*m` lands on the
    first element of block `m` (getElem? form). -/
lemma flatMap_range_two_getElem?_fst {β : Type*} (f : ℕ → List β) (N m : ℕ)
    (hlen : ∀ n, n < N → (f n).length = 2) (hm : m < N) :
    ((List.range N).flatMap f)[2*m]? = (f m)[0]? := by
  have hlm : ((List.range m).flatMap f).length = 2 * m :=
    flatMap_range_two_length f m (fun n hn => hlen n (by omega))
  have h1 : List.range N = (List.range (m+1)) ++ (List.range (N-(m+1))).map (m+1 + ·) := by
    have h := @List.range_add (m+1) (N-(m+1))
    rw [show m+1+(N-(m+1)) = N from by omega] at h
    exact h
  have h2 : List.range (m+1) = List.range m ++ [m] := List.range_succ
  rw [h1, h2, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  calc (((List.range m).flatMap f ++ f m) ++ ((List.range (N-(m+1))).map (m+1 + ·)).flatMap f)[2*m]?
      = ((List.range m).flatMap f ++ f m)[2*m]? :=
        List.getElem?_append_left (by rw [List.length_append, hlm, hlen m hm]; omega)
    _ = (f m)[2*m - ((List.range m).flatMap f).length]? :=
        List.getElem?_append_right (by rw [hlm])
    _ = (f m)[0]? := by rw [hlm, show 2*m-2*m = 0 from by omega]

/-- **B3:** The left child of position `k` in `step nba c x` has rank
    `poolSize + k.val`, which is strictly greater than all ranks in `c`
    (since `c.rank : Fin arity → Fin poolSize`, all ranks are `< poolSize`).

    Stated as a membership fact: the entry
    `⟨leftChild nba c k x, poolSize + k.val⟩` appears in `step nba c x`. -/
lemma leftChild_rank_is_fresh {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (k : Fin c.arity) (x : Symbol) :
    ⟨leftChild nba c k x, poolSize + (k : ℕ)⟩ ∈ step nba c x := by
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  simp only [step, List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- **Right-child rank is the original rank (hmono Gap 3 building block):**
    The right child of position `k` appears in the step output with rank
    `(c.rank k : ℕ)` — the SAME rank as position `k` in the original component.
    (No `hnorm` hypothesis needed — this is by `step`'s definition.)

    This is the key fact for the step monotonicity "right-child" case: the
    right child inherits the original rank, so its rank-tree path matches
    `c`'s path to position `k` (since left children have higher ranks
    `≥ poolSize > c.rank k` and don't affect the parent relations among
    right children). -/
lemma rightChild_rank_is_original {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (k : Fin c.arity) (x : Symbol) :
    ⟨rightChild nba c k x, (c.rank k : ℕ)⟩ ∈ step nba c x := by
  have hk_val : (k : ℕ) < c.arity := k.2
  have hk_mem : (k : ℕ) ∈ List.range c.arity := List.mem_range.mpr hk_val
  simp only [step, List.mem_flatMap]
  refine ⟨k, hk_mem, ?_⟩
  simp

/-- `step nba c x` has length `2 * c.arity` (each position produces a left-child
    and a right-child entry). -/
lemma step_length {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    (step nba c x).length = 2 * c.arity := by
  unfold step
  rw [List.length_flatMap]
  have heq : ∀ (n : ℕ), n < c.arity →
      ((if hn : n < c.arity then
        let j : Fin c.arity := ⟨n, hn⟩
        [⟨leftChild nba c j x, poolSize + n⟩,
         ⟨rightChild nba c j x, (c.rank j : ℕ)⟩] else ([] : PreSlice Q)).length) = 2 := by
    intro n hn
    rw [dif_pos hn]
    simp only [List.length_cons, List.length_nil]
  rw [List.map_congr_left fun n hn => heq n (List.mem_range.mp hn)]
  rw [show (List.range c.arity).map (fun _ => 2) =
        (List.range c.arity).map (Function.const _ 2) from rfl,
      List.map_const, List.length_range]
  simp only [List.sum_replicate]
  -- Goal: c.arity • 2 = 2 * c.arity, where • is Nat multiplication (via smul).
  show c.arity * 2 = 2 * c.arity
  omega

/-- **Step rank < poolSize ⟹ right child (hmono Gap 3 building block):**
    Any entry in `step nba c x` whose rank is `< poolSize` must be a right child
    (with rank `(c.rank p : ℕ)` for some position `p`). Left children have ranks
    `poolSize + p ≥ poolSize`, so they cannot have rank `< poolSize`.

    This is the key structural fact for step monotonicity: for `k ≤ poolSize`,
    the k-cut of a profile in the step output only involves right children's
    ranks (= `c`'s original ranks), since left children's ranks `≥ poolSize ≥ k`
    are at or beyond the k-cut boundary. -/
lemma step_rank_lt_poolSize_is_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) (hr : e.r < poolSize) :
    ∃ p : Fin c.arity, e.s = rightChild nba c p x ∧ e.r = (c.rank p : ℕ) := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  rw [dif_pos hn_val] at hn_in
  simp at hn_in
  rcases hn_in with heq1 | heq2
  · exfalso
    have : e.r = poolSize + n := by rw [heq1]
    omega
  · refine ⟨⟨n, hn_val⟩, ?_, ?_⟩
    · rw [heq2]
    · rw [heq2]

-- Bookkeeping fact **B3** (PLAN.md): the shape disjunction for step entries.
-- Unlike `step_rank_lt_poolSize_is_rightChild` this makes NO assumption on
-- the rank, so it applies in the small-arity regime where a fresh left-child
-- rank can sit below the dominating rank.
/-- **Step-entry shape (B3):** every entry of `step nba c x` is either a
    left-child entry (fresh rank `poolSize + p ≥ poolSize`) or a right-child
    entry (original rank `(c.rank p : ℕ) < poolSize`). -/
lemma step_entry_shape {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) :
    (∃ p : Fin c.arity, e = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩)
    ∨ (∃ p : Fin c.arity, e = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩) := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_val : n < c.arity := List.mem_range.mp hn_mem
  rw [dif_pos hn_val] at hn_in
  simp at hn_in
  rcases hn_in with heq1 | heq2
  · exact Or.inl ⟨⟨n, hn_val⟩, heq1⟩
  · exact Or.inr ⟨⟨n, hn_val⟩, heq2⟩

/-- The `2*m+1`-th entry of `step nba c x` is position `m`'s right-child entry
    `⟨rightChild nba c m x, (c.rank m : ℕ)⟩` (getElem? form; position-level
    companion of `rightChild_rank_is_original`). -/
lemma step_getElem?_rightChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (m : Fin c.arity) :
    (step nba c x)[2*(m:ℕ)+1]? = some ⟨rightChild nba c m x, (c.rank m : ℕ)⟩ := by
  have hlen2 : ∀ n, n < c.arity →
      (if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)).length = 2 := by
    intro n hn; rw [dif_pos hn]; rfl
  have hun : step nba c x = (List.range c.arity).flatMap (fun n =>
      if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)) := rfl
  rw [hun, flatMap_range_two_getElem?_snd _ c.arity m hlen2 m.2]
  show ((if hm2 : (m:ℕ) < c.arity then
      let i : Fin c.arity := ⟨(m:ℕ), hm2⟩
      ([⟨leftChild nba c i x, poolSize + (m:ℕ)⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
      else ([] : PreSlice Q)))[1]? = some ⟨rightChild nba c m x, (c.rank m : ℕ)⟩
  rw [dif_pos m.2]; rfl

lemma step_getElem?_leftChild {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (m : Fin c.arity) :
    (step nba c x)[2*(m:ℕ)]? = some ⟨leftChild nba c m x, poolSize + (m : ℕ)⟩ := by
  have hlen2 : ∀ n, n < c.arity →
      (if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)).length = 2 := by
    intro n hn; rw [dif_pos hn]; rfl
  have hun : step nba c x = (List.range c.arity).flatMap (fun n =>
      if hn : n < c.arity then
        let i : Fin c.arity := ⟨n, hn⟩
        ([⟨leftChild nba c i x, poolSize + n⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
        else ([] : PreSlice Q)) := rfl
  rw [hun, flatMap_range_two_getElem?_fst _ c.arity m hlen2 m.2]
  show ((if hm2 : (m:ℕ) < c.arity then
      let i : Fin c.arity := ⟨(m:ℕ), hm2⟩
      ([⟨leftChild nba c i x, poolSize + (m:ℕ)⟩, ⟨rightChild nba c i x, (c.rank i : ℕ)⟩] : PreSlice Q)
      else ([] : PreSlice Q)))[0]? = some ⟨leftChild nba c m x, poolSize + (m : ℕ)⟩
  rw [dif_pos m.2]; rfl

/-- **The `2m`-th step entry IS position `m`'s left-child entry (M4.4c, was 7
    inline unpack dances in `step_profile_mono`).** -/
lemma step_entry_leftChild {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (j : Fin c.arity)
    (hj : 2*(j:ℕ) < (step nba c x).length) :
    ((step nba c x)[2*(j:ℕ)]'hj) = ⟨leftChild nba c j x, poolSize + (j : ℕ)⟩ := by
  obtain ⟨_hbound, hget⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_leftChild nba c x j)
  exact hget

/-- **The `2m+1`-th step entry IS position `m`'s right-child entry (M4.4c, was
    7 inline unpack dances in `step_profile_mono`).** -/
lemma step_entry_rightChild {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (j : Fin c.arity)
    (hj : 2*(j:ℕ)+1 < (step nba c x).length) :
    ((step nba c x)[2*(j:ℕ)+1]'hj) = ⟨rightChild nba c j x, (c.rank j : ℕ)⟩ := by
  obtain ⟨_hbound, hget⟩ := List.getElem?_eq_some_iff.mp
    (step_getElem?_rightChild nba c x j)
  exact hget

/-- **The rank of the step entry at an even index `j = 2m` is `poolSize + m`
    (the LC(m) entry's rank; M4.4c, was two inline window-bound dances in
    `step_profile_mono`).** -/
lemma step_getElem_rank_leftChild {poolSize : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (j : ℕ) (hj : j < (step nba c x).length) (hmod : j % 2 = 0)
    (hm : j / 2 < c.arity) :
    ((step nba c x)[j]'hj).r = poolSize + j / 2 := by
  have hj2 : j = 2 * (j / 2) := by omega
  have h1 : (step nba c x)[j]? =
      some ⟨leftChild nba c (⟨j / 2, hm⟩ : Fin c.arity) x, poolSize + j / 2⟩ := by
    conv_lhs => rw [hj2]
    exact step_getElem?_leftChild nba c x ⟨j / 2, hm⟩
  obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
  have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
      ((step nba c x)[j]'h' : PreEntry Q) := rfl
  rw [hEq, hget']

/-- **The rank of the step entry at an odd index `j = 2m+1` is `c.rank m`
    (the RC(m) entry's rank; M4.4c, was two inline window-bound dances in
    `step_profile_mono`).** -/
lemma step_getElem_rank_rightChild {poolSize : ℕ} [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (j : ℕ) (hj : j < (step nba c x).length) (hmod : j % 2 = 1)
    (hm : j / 2 < c.arity) :
    ((step nba c x)[j]'hj).r = (c.rank ⟨j / 2, hm⟩ : ℕ) := by
  have hj2 : j = 2 * (j / 2) + 1 := by omega
  have h1 : (step nba c x)[j]? =
      some ⟨rightChild nba c (⟨j / 2, hm⟩ : Fin c.arity) x,
        (c.rank ⟨j / 2, hm⟩ : ℕ)⟩ := by
    conv_lhs => rw [hj2]
    exact step_getElem?_rightChild nba c x ⟨j / 2, hm⟩
  obtain ⟨h', hget'⟩ := List.getElem?_eq_some_iff.mp h1
  have hEq : ((step nba c x)[j]'hj : PreEntry Q) =
      ((step nba c x)[j]'h' : PreEntry Q) := rfl
  rw [hEq, hget']

/-- **The nonempty-filter count is monotone in the take-bound (M4.4c, was 3
    inline copies inside `step_profile_mono`).** -/
lemma filter_count_mono (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (j₁ j₂ : ℕ) (hle : j₁ ≤ j₂) (_hlen₂ : j₂ < ps.length) :
    ((ps.take j₁).filter (·.s.Nonempty)).length
      ≤ ((ps.take j₂).filter (·.s.Nonempty)).length := by
  have htake : ps.take j₁ = (ps.take j₂).take j₁ := by
    rw [List.take_take, Nat.min_eq_left hle]
  calc ((ps.take j₁).filter (·.s.Nonempty)).length
      = (((ps.take j₂).take j₁).filter (·.s.Nonempty)).length := by rw [htake]
    _ ≤ ((ps.take j₂).filter (·.s.Nonempty)).length :=
      List.Sublist.length_le (List.Sublist.filter _
        (List.take_sublist j₁ (ps.take j₂)))

