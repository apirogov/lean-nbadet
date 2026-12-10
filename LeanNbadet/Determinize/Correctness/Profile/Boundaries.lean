/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Profile.Measure

/-!
# Profile theory: boundary, append and transitivity laws

## Contents
- `kcut` size and membership under `Pairwise (<)`.
- `List.Lex` append helpers and the append laws for `profileLT`
  (`profileLT_append_left`, `profileLT_append_last`,
  `profileLT_append_boundaries`).
- Transitivity (`profileLT_trans`, `profileLEk_trans`) and the coarser
  orderings (`profileLEk_of_profileLT`, `profileLEk_of_pointwise_le`).
- `profile_stabilizes` (det:1498–1506).
- Append/boundary forms consumed by the seam proofs (`kcut_append_ge_cons`,
  `kcut_append_boundary`, ...).
-/

@[expose] public section
/-! ## Boundary and append laws -/

namespace LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

lemma kcut_length_le_of_pairwise_lt {k : ℕ} {p : List ℕ}
    (h : List.Pairwise (· < ·) p) : (kcut k p).length ≤ k + 1 := by
  have h_tw_sub : (p.takeWhile (fun x => decide (x < k))).Sublist p :=
    List.takeWhile_sublist (fun x => decide (x < k))
  have h_tw_pw : List.Pairwise (· < ·) (p.takeWhile (fun x => decide (x < k))) :=
    h.sublist h_tw_sub
  have h_tw_nodup : (p.takeWhile (fun x => decide (x < k))).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    have hpw : List.Pairwise (fun x y => x < y) (p.takeWhile (fun x => decide (x < k))) := h_tw_pw
    exact hpw.imp (fun hxy => Nat.ne_of_lt hxy)
  have h_tw_all_lt : ∀ z ∈ p.takeWhile (fun a => decide (a < k)), z < k := by
    intro z hz
    have := List.mem_takeWhile_imp hz
    exact decide_eq_true_iff.mp this
  have h_tw_le_k : (p.takeWhile (fun x => decide (x < k))).length ≤ k := by
    have h_finset_sub : (p.takeWhile (fun x => decide (x < k))).toFinset ⊆ Finset.range k := by
      intro z hz
      rw [List.mem_toFinset] at hz
      exact Finset.mem_range.mpr (h_tw_all_lt z hz)
    have h_card := Finset.card_le_card h_finset_sub
    rw [Finset.card_range] at h_card
    have h_card_eq : (p.takeWhile (fun x => decide (x < k))).toFinset.card =
        (p.takeWhile (fun x => decide (x < k))).length :=
      List.toFinset_card_of_nodup h_tw_nodup
    omega
  by_cases hdw : p.dropWhile (fun a => decide (a < k)) = []
  · unfold kcut; rw [hdw, List.append_nil]; omega
  · obtain ⟨h, tl, hdeq⟩ := List.exists_cons_of_ne_nil hdw
    unfold kcut; rw [hdeq, List.length_append]
    have : (p.takeWhile (fun a => decide (a < k))).length ≤ k := h_tw_le_k
    simp; omega

/-- All elements of `kcut k p` are in `p`. -/
lemma kcut_elements_mem {k : ℕ} {p : List ℕ} : ∀ r ∈ kcut k p, r ∈ p :=
  kcut_subset_self k p
/-- Same-length lex extension: if `Lex R a b` and `a.length = b.length`, then
    `Lex R (a ++ s₁) (b ++ s₂)` for any suffixes. The first differing element
    is within the original lists, so appending preserves the lex comparison. -/
lemma List.Lex.append_both {α : Type*} {R : α → α → Prop} {a b : List α}
    (hlex : List.Lex R a b) (hlen : a.length = b.length)
    (s₁ s₂ : List α) : List.Lex R (a ++ s₁) (b ++ s₂) := by
  induction a generalizing b s₁ s₂ with
  | nil =>
    cases b with
    | nil => cases hlex  -- Lex R [] [] is impossible (nil requires non-empty rhs)
    | cons hb tb => simp at hlen
  | cons ha ta ilt =>
    cases b with
    | nil => simp at hlen
    | cons hb tb =>
      cases hlex with
      | rel h => exact List.Lex.rel h
      | cons h =>
        apply List.Lex.cons
        have hlen' : ta.length = tb.length := by simp at hlen; omega
        exact ilt h hlen' _ _



/-- If `x < y`, then `List.Lex (· < ·) (l ++ [x]) (l ++ [y])`: the common prefix
    `l` is traversed, then `x < y` gives the lex-decrease. -/
lemma lex_append_last (l : List ℕ) {x y : ℕ} (h : x < y) :
    List.Lex (· < ·) (l ++ [x]) (l ++ [y]) := by
  induction l with
  | nil => exact List.Lex.rel h
  | cons hd tl ih => exact List.Lex.cons ih

lemma profileLT_append_last {a : List ℕ} {x y : ℕ} (h : x < y) :
    profileLT (a ++ [x]) (a ++ [y]) := by
  unfold profileLT
  have hlen : min (a ++ [x]).length (a ++ [y]).length = a.length + 1 := by
    simp [List.length_append]
  rw [hlen]
  left
  have hleft : (a ++ [x]).take (a.length + 1) = a ++ [x] := by
    rw [List.take_of_length_le (by simp [List.length_append])]
  have hright : (a ++ [y]).take (a.length + 1) = a ++ [y] := by
    rw [List.take_of_length_le (by simp [List.length_append])]
  rw [hleft, hright]
  exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last a h)
/-- `profileLT (a :: t) [b]` whenever `a < b`: the common prefix has length 1
    and the single-element comparison decides. -/
lemma profileLT_cons_singleton {a b : ℕ} (t : List ℕ) (h : a < b) :
    profileLT (a :: t) [b] := by
  unfold profileLT
  have hmin : min (a :: t).length [b].length = 1 := by simp
  rw [hmin]
  left
  show (a :: t).take 1 < [b].take 1
  have h1 : (a :: t).take 1 = [a] := by simp
  have h2 : [b].take 1 = [b] := by simp
  rw [h1, h2]
  exact (List.lt_iff_lex_lt _ _).mpr ((List.lex_singleton_iff _ _).mpr h)

lemma profileLT_prefix_diverge {a : List ℕ} {x y : ℕ} (ys : List ℕ)
    (h : x < y) : profileLT (a ++ [x]) (a ++ y :: ys) := by
  unfold profileLT
  set la := a ++ [x]
  set lb := a ++ y :: ys
  have hlen_la : la.length = a.length + 1 := by simp [la, List.length_append]
  have hlen_lb : lb.length = a.length + 1 + ys.length := by
    change (a ++ y :: ys).length = a.length + 1 + ys.length
    simp [List.length_append, List.length_cons]
    omega
  have hm : min la.length lb.length = a.length + 1 := by
    rw [hlen_la, hlen_lb]; omega
  rw [hm]
  left
  have hleft : la.take (a.length + 1) = a ++ [x] := by
    rw [← hlen_la, List.take_of_length_le (Nat.le_refl _)]
  have hright : lb.take (a.length + 1) = a ++ [y] := by
    change (a ++ y :: ys).take (a.length + 1) = a ++ [y]
    rw [show y :: ys = [y] ++ ys from rfl, ← List.append_assoc]
    have hleny : (a ++ [y]).length = a.length + 1 := by simp [List.length_append]
    conv_lhs => rw [List.take_append_of_le_length (by rw [hleny])]
    simp [hleny]
  rw [hleft, hright]
  exact (List.lt_iff_lex_lt _ _).mpr (lex_append_last a h)
/-- Helper: if `profileLT a b`, then `profileLT (a ++ suffix) b` for any suffix.
    Appending to the smaller (better) profile preserves profileLT. -/
lemma profileLT_append_left {a b suffix : List ℕ} (h : profileLT a b) :
    profileLT (a ++ suffix) b := by
  rcases Nat.le_total a.length b.length with hle | hle
  · -- a.length ≤ b.length: profileLT a b must be lex-less (right disjunct impossible)
    unfold profileLT at h
    rw [min_eq_left hle] at h
    rcases h with hlex | ⟨heq, hgtr⟩
    · -- hlex: a.take a.length < b.take a.length
      have hlex_lex : List.Lex (fun x y => x < y) (a.take a.length) (b.take a.length) :=
        (List.lt_iff_lex_lt _ _).mp hlex
      have hlen : (a.take a.length).length = (b.take a.length).length := by
        simp [List.length_take, min_eq_left hle]
      have ha_take : a.take a.length = a := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
      have hm_new_le : a.length ≤ min (a ++ suffix).length b.length := by
        rw [List.length_append]
        exact Nat.le_min.mpr ⟨Nat.le_add_right _ _, hle⟩
      unfold profileLT
      have htake_as :
          (a ++ suffix).take (min (a ++ suffix).length b.length) =
          a.take a.length ++ suffix.take (min (a ++ suffix).length b.length - a.length) := by
        rw [List.take_append]
        have h1 : a.take (min (a ++ suffix).length b.length) = a.take a.length := by
          have := (List.take_eq_self_iff _).mpr hm_new_le
          rw [this]; exact ha_take.symm
        rw [h1]
      have htake_b :
          b.take (min (a ++ suffix).length b.length) =
          b.take a.length ++ (b.drop a.length).take (min (a ++ suffix).length b.length - a.length)
              := by
        have h1 : (b.take a.length).length = a.length := by
          simp [List.length_take, min_eq_left hle]
        have h2 : (b.take a.length).take (min (a ++ suffix).length b.length) = b.take a.length :=
          (List.take_eq_self_iff _).mpr (by rw [h1]; exact hm_new_le)
        have step1 :
            b.take (min (a ++ suffix).length b.length) =
            (b.take a.length ++ b.drop a.length).take (min (a ++ suffix).length b.length) :=
          congrArg (fun x => x.take (min (a ++ suffix).length b.length))
            (List.take_append_drop a.length b).symm
        rw [step1, List.take_append, h1, h2]
      -- Use change to expand profileLT's let-binding
      change (a ++ suffix).take (min (a ++ suffix).length b.length) <
        b.take (min (a ++ suffix).length b.length) ∨ _
      rw [htake_as, htake_b]
      left
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_both hlex_lex hlen _ _)
    · exfalso; omega
  · -- a.length > b.length: m_new = m_old = b.length, comparison exactly preserved
    have hm_old : min a.length b.length = b.length := min_eq_right hle
    have hm_new : min (a ++ suffix).length b.length = b.length :=
      min_eq_right (by simp only [List.length_append]; omega)
    have htake : (a ++ suffix).take b.length = a.take b.length := by
      rw [List.take_append_of_le_length hle]
    unfold profileLT at h
    rw [hm_old] at h
    unfold profileLT
    rw [hm_new]
    change (a ++ suffix).take b.length < b.take b.length ∨ _
    rw [htake]
    rcases h with hlex | ⟨heq, hgtr⟩
    · exact Or.inl hlex
    · exact Or.inr ⟨heq, by simp only [List.length_append]; omega⟩

/-- profileLT is irreflexive. -/
lemma profileLT_irrefl (a : List ℕ) : ¬profileLT a a := by
  intro h
  unfold profileLT at h
  rcases h with hlex | ⟨heq, hgtr⟩
  · -- hlex: take m a < take m a → contradiction
    have inst : Std.Asymm (fun (x y : List ℕ) => x < y) := inferInstance
    exact inst.asymm _ _ hlex hlex
  · exact Nat.lt_irrefl _ hgtr

lemma profileLT_asymm {a b : List ℕ} (h : profileLT a b) : ¬profileLT b a := by
  intro h2
  unfold profileLT at h h2
  have hm : min b.length a.length = min a.length b.length := by omega
  rw [hm] at h2
  have inst : Std.Asymm (fun (x y : List ℕ) => x < y) := inferInstance
  rcases h with hlex1 | ⟨heq1, hgtr1⟩
  · rcases h2 with hlex2 | ⟨heq2, hgtr2⟩
    · -- take m a < take m b and take m b < take m a → contradiction
      exact inst.asymm _ _ hlex1 hlex2
    · -- hlex1: take m a < take m b, heq2: take m b = take m a → take m a < take m a
      rw [← heq2] at hlex1
      exact inst.asymm _ _ hlex1 hlex1
  · rcases h2 with hlex2 | ⟨heq2, hgtr2⟩
    · -- heq1: take m a = take m b, hlex2: take m b < take m a → take m a < take m a
      rw [heq1] at hlex2
      exact inst.asymm _ _ hlex2 hlex2
    · -- Both prefix-extension: a.length > b.length and b.length > a.length
      omega

/-- `profileLT` is transitive. Via the `profileRank` strict-order embedding and
    trichotomy of `<` on lists. -/
lemma profileLT_trans {a b c : List ℕ} (hab : profileLT a b) (hbc : profileLT b c) :
    profileLT a c := by
  have h_elem_bound : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.max?.getD 0 := by
    intro l x hx
    cases h : l.max? with
    | none => simp [List.max?_eq_none_iff.mp h] at hx
    | some m =>
      have hm := (List.max?_eq_some_iff.mp h)
      simp only [Option.getD_some, ge_iff_le]; exact hm.2 x hx
  set maxLen := max (max a.length b.length) c.length
  set maxVal := max (max (a.max?.getD 0) (b.max?.getD 0)) (c.max?.getD 0)
  have ha_len : a.length ≤ maxLen := by simp [maxLen]
  have hb_len : b.length ≤ maxLen := by simp [maxLen]
  have hc_len : c.length ≤ maxLen := by simp [maxLen]
  have hae : ∀ x ∈ a, x ≤ maxVal := fun x hx =>
    Nat.le_trans (h_elem_bound a x hx) (by simp [maxVal])
  have hbe : ∀ x ∈ b, x ≤ maxVal := fun x hx =>
    Nat.le_trans (h_elem_bound b x hx) (by simp [maxVal])
  have hce : ∀ x ∈ c, x ≤ maxVal := fun x hx =>
    Nat.le_trans (h_elem_bound c x hx) (by simp [maxVal])
  have hra_lt_b := profileLT_rank maxLen maxVal hab ha_len hb_len hae hbe
  have hrb_lt_c := profileLT_rank maxLen maxVal hbc hb_len hc_len hbe hce
  have hra_lt_c : profileRank maxLen maxVal a < profileRank maxLen maxVal c :=
    Nat.lt_trans hra_lt_b hrb_lt_c
  by_contra h_neg
  by_cases hac : profileLT a c
  · exact h_neg hac
  · by_cases hca : profileLT c a
    · have hrc_lt_a := profileLT_rank maxLen maxVal hca hc_len ha_len hce hae
      exact Nat.lt_irrefl _ (Nat.lt_trans hra_lt_c hrc_lt_a)
    · simp only [profileLT] at hac hca
      have hm : min c.length a.length = min a.length c.length := by omega
      rw [hm] at hca
      have hn_lt_ac : ¬(a.take (min a.length c.length) < c.take (min a.length c.length)) :=
        fun h => hac (Or.inl h)
      have hn_ext_ac : a.take (min a.length c.length) = c.take (min a.length c.length) →
          ¬(a.length > c.length) :=
        fun heq h => hac (Or.inr ⟨heq, h⟩)
      have hn_lt_ca : ¬(c.take (min a.length c.length) < a.take (min a.length c.length)) :=
        fun h => hca (Or.inl h)
      have hn_ext_ca : c.take (min a.length c.length) = a.take (min a.length c.length) →
          ¬(c.length > a.length) :=
        fun heq h => hca (Or.inr ⟨heq, h⟩)
      rcases lt_trichotomy (a.take (min a.length c.length)) (c.take (min a.length c.length)) with
          hlt | heq | hgt
      · exact hn_lt_ac hlt
      · have h_not_gt : ¬(a.length > c.length) := hn_ext_ac heq
        have h_not_gt2 : ¬(c.length > a.length) := hn_ext_ca heq.symm
        have hlen_eq : a.length = c.length := by omega
        have ha_take : a.take (min a.length c.length) = a := by
          have hm : min a.length c.length = a.length := by rw [hlen_eq]; omega
          rw [hm]; exact (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        have hc_take : c.take (min a.length c.length) = c := by
          have hm : min a.length c.length = c.length := by rw [hlen_eq]; omega
          rw [hm]; exact (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        rw [ha_take, hc_take] at heq
        subst heq
        exact profileLT_asymm hab hbc
      · exact hn_lt_ca hgt

/-- `profileLEk` is transitive: `a ≼_k b` and `b ≼_k c` imply `a ≼_k c`.
    Four cases from the two disjunctions (profileLT or kcut-equal), using
    `profileLT_trans` for the (LT, LT) case and `eq_trans` for (eq, eq). -/
lemma profileLEk_trans (k : ℕ) {a b c : List ℕ}
    (hab : profileLEk k a b) (hbc : profileLEk k b c) :
    profileLEk k a c := by
  unfold profileLEk at hab hbc ⊢
  rcases hab with hlt_ab | heq_ab
  · rcases hbc with hlt_bc | heq_bc
    · exact Or.inl (profileLT_trans hlt_ab hlt_bc)
    · rw [heq_bc] at hlt_ab; exact Or.inl hlt_ab
  · rcases hbc with hlt_bc | heq_bc
    · rw [← heq_ab] at hlt_bc; exact Or.inl hlt_bc
    · exact Or.inr (heq_ab.trans heq_bc)



private lemma takeWhile_all_eq (p : ℕ → Bool) (l : List ℕ)
    (h : ∀ e ∈ l, p e = true) : l.takeWhile p = l := by
  exact List.takeWhile_eq_self_iff.mpr h

/-- Helper: if all elements of `l` satisfy `p`, then `dropWhile p l = []`. -/
private lemma dropWhile_all_eq (p : ℕ → Bool) (l : List ℕ)
    (h : ∀ e ∈ l, p e = true) : l.dropWhile p = [] := by
  exact List.dropWhile_eq_nil_iff.mpr h

/-- Helper: `l.isEmpty = true ↔ l = []`. -/
private lemma isEmpty_true_iff_eq_nil (l : List ℕ) : l.isEmpty = true ↔ l = ([] : List ℕ) := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons hd tl => simp [List.isEmpty] at h
  · intro h; rw [h]; rfl

private lemma bool_false_imp_ne_true {x : Bool} (h : x = false) : ¬ (x = true) := by
  intro h2
  rw [h] at h2
  exact absurd h2 (by decide)

/-- Predicate used by `kcut`: `decide (x < k)`. -/
private def kp (k : ℕ) (x : ℕ) : Bool := decide (x < k)

/-- Helper: `kcut k p = p` if every element of `p` is `< k`. -/
private lemma kcut_eq_self_of_all_lt (k : ℕ) (p : List ℕ)
    (h : ∀ e ∈ p, e < k) : kcut k p = p := by
  -- kcut k p = p.takeWhile (kp k) ++ (match p.dropWhile (kp k) with [] => [] | h::_ => [h])
  have h_all : ∀ e ∈ p, kp k e = true := fun e he => by simp [kp, h e he]
  change p.takeWhile (kp k) ++
      (match p.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]) = p
  rw [takeWhile_all_eq _ _ h_all, dropWhile_all_eq _ _ h_all]
  rw [List.append_nil]

/-- Helper: if `b` has an element `≥ k`, then `kcut k (b ++ suffix) = kcut k b`.
    Boundary is inside `b`, so the suffix has no effect. -/
lemma kcut_append_eq_of_boundary (k : ℕ) (b suffix : List ℕ)
    (hb : ∃ e ∈ b, k ≤ e) : kcut k (b ++ suffix) = kcut k b := by
  obtain ⟨e, he, hek⟩ := hb
  have hne : kp k e = false := by simp [kp, hek]
  -- takeWhile p b ≠ b: takeWhile p b has length < b.length
  have h_tw_b_len : ¬ (b.takeWhile (kp k)).length = b.length := by
    intro hlen
    have hpfx : (b.takeWhile (kp k)) <+: b := @List.takeWhile_prefix ℕ b (kp k)
    rcases hpfx with ⟨t, ht⟩
    have h_tlen : (b.takeWhile (kp k)).length + t.length = b.length := by
      have := congrArg List.length ht
      simpa [List.length_append] using this
    have ht_len : t.length = 0 := by omega
    have ht_empty : t = ([] : List ℕ) := by cases t with | nil => rfl | cons _ _ => simp at ht_len
    rw [ht_empty, List.append_nil] at ht
    rw [← ht] at he
    have hmem : kp k e = true := List.mem_takeWhile_imp he
    exact bool_false_imp_ne_true hne hmem
  -- dropWhile p b ≠ []
  have h_dw_b_nonempty : ¬ (b.dropWhile (kp k)).isEmpty = true := by
    intro h
    have hempty : b.dropWhile (kp k) = ([] : List ℕ) := (isEmpty_true_iff_eq_nil _).mp h
    have h_all := List.dropWhile_eq_nil_iff.mp hempty
    exact bool_false_imp_ne_true hne (h_all e he)
  -- Unfold kcut on both sides
  change (b ++ suffix).takeWhile (kp k) ++
      (match (b ++ suffix).dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]) =
    b.takeWhile (kp k) ++
      (match b.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h])
  rw [List.takeWhile_append, ite_eq_right h_tw_b_len]
  rw [List.dropWhile_append, ite_eq_right h_dw_b_nonempty]
  -- Goal: takeWhile p b ++ (match dropWhile p b ++ suffix ...)
  -- = takeWhile p b ++ (match dropWhile p b ...)
  -- Both extract the head of dropWhile p b
  rcases h_dw : b.dropWhile (kp k) with _ | ⟨hd, tl⟩
  · exfalso; apply h_dw_b_nonempty; rw [h_dw]; rfl
  · -- h_dw : b.dropWhile (kp k) = hd :: tl. Match RHS: [hd].
    -- Match LHS: [(hd :: tl) ++ suffix head] = [hd].
    rw [List.cons_append]

/-- Helper: if all elements of `b` are `< k` and `suffix ≠ []`, then there exists
    nonempty `middle` with `kcut k (b ++ suffix) = b ++ middle`. -/
private lemma kcut_append_extends_of_no_boundary (k : ℕ) (b suffix : List ℕ)
    (hb : ∀ e ∈ b, e < k) (hsuf : suffix ≠ ([] : List ℕ)) :
    ∃ middle : List ℕ, middle ≠ ([] : List ℕ) ∧ kcut k (b ++ suffix) = b ++ middle := by
  have h_all_b : ∀ e ∈ b, kp k e = true := fun e he => by simp [kp, hb e he]
  have hb_tw : b.takeWhile (kp k) = b := takeWhile_all_eq _ _ h_all_b
  have hb_dw : b.dropWhile (kp k) = ([] : List ℕ) := dropWhile_all_eq _ _ h_all_b
  -- Define middle explicitly and prove the equality
  refine ⟨suffix.takeWhile (kp k) ++
      (match suffix.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]), ?_, ?_⟩
  · -- middle ≠ []
    intro hm_empty
    rcases suffix with _ | ⟨hd, tl⟩
    · exact hsuf rfl
    · -- suffix = hd :: tl. Examine kp k hd.
      by_cases hpd : kp k hd = true
      · -- p hd = true → takeWhile (kp k) (hd::tl) = hd :: takeWhile (kp k) tl
        rw [List.takeWhile_cons, ite_eq_left hpd] at hm_empty
        -- hm_empty : (hd :: takeWhile p tl) ++ (match ...) = []
        rw [List.cons_append] at hm_empty
        simp at hm_empty
      · -- p hd = false → takeWhile (kp k) (hd::tl) = [], dropWhile (kp k) (hd::tl) = hd :: tl
        -- match (hd :: tl) gives [hd]
        rw [List.takeWhile_cons, ite_eq_right hpd] at hm_empty
        rw [List.dropWhile_cons, ite_eq_right hpd] at hm_empty
        -- hm_empty : [] ++ match (hd :: tl) with [] => [] | h::_ => [h] = []
        rw [List.nil_append] at hm_empty
        simp at hm_empty
  · -- kcut k (b ++ suffix) = b ++ middle
    change (b ++ suffix).takeWhile (kp k) ++
        (match (b ++ suffix).dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]) =
      b ++ (suffix.takeWhile (kp k) ++
        (match suffix.dropWhile (kp k) with | [] => ([] : List ℕ) | h :: _ => [h]))
    rw [List.takeWhile_append, ite_eq_left (by rw [hb_tw])]
    rw [List.dropWhile_append, ite_eq_left (by rw [hb_dw]; rfl)]
    exact (List.append_assoc _ _ _)

/-- Helper: `profileLT (b ++ middle) b` when `middle ≠ []`.
    Both lists have `b` as common prefix; `(b++middle).length > b.length`. -/
private lemma profileLT_strict_extend (b middle : List ℕ)
    (hmid : middle ≠ ([] : List ℕ)) :
    profileLT (b ++ middle) b := by
  unfold profileLT
  have h_mid_len : 0 < middle.length := by
    rcases middle with _ | ⟨h, t⟩
    · exact absurd rfl hmid
    · simp
  right
  refine ⟨?_, ?_⟩
  · rw [show min (b ++ middle).length b.length = b.length from
        Nat.min_eq_right (by rw [List.length_append]; omega)]
    rw [List.take_append_of_le_length (Nat.le_refl _)]
  · rw [List.length_append]; omega

/-- Helper: if `decide (x < k) = true`, then `kcut k (x :: la) = x :: kcut k la`. -/
private lemma kcut_cons_of_lt (k x : ℕ) (la : List ℕ)
    (h : decide (x < k) = true) : kcut k (x :: la) = x :: kcut k la :=
  kcut_cons_lt_of_lt k x la (of_decide_eq_true h)
/-- Helper: if `decide (x < k) ≠ true`, then `kcut k (x :: la) = [x]`. -/
private lemma kcut_cons_of_ge (k x : ℕ) (la : List ℕ)
    (h : ¬ decide (x < k) = true) : kcut k (x :: la) = [x] :=
  kcut_cons_ge_of_le k x la (by
    have h' : decide (x < k) = false := by simpa [Bool.not_eq_true] using h
    exact Nat.not_lt.mp (of_decide_eq_false h'))
/-- Helper: `profileLT (x :: la) (x :: lb) ↔ profileLT la lb`.
    Proved via `List.lex_cons_iff` after unfolding takes. -/
private lemma profileLT_cons_iff (x : ℕ) (la lb : List ℕ) :
    profileLT (x :: la) (x :: lb) ↔ profileLT la lb := by
  unfold profileLT
  have hm : min (x :: la).length (x :: lb).length = min la.length lb.length + 1 := by
    simp only [List.length_cons]; omega
  -- Substitute min and take
  rw [hm]
  -- Now goal has: take (min la.length lb.length + 1) (x :: la) etc.
  -- This is defeq x :: la.take (min la.length lb.length)
  constructor
  · rintro (hlex | ⟨heq, hgtr⟩)
    · left
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2] at hlex
      exact List.lex_cons_iff.mp hlex
    · right
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2] at heq
      refine ⟨by injection heq, ?_⟩
      have hla : (x :: la).length = la.length + 1 := rfl
      have hlb : (x :: lb).length = lb.length + 1 := rfl
      omega
  · rintro (hlex | ⟨heq, hgtr⟩)
    · left
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2]
      exact List.lex_cons_iff.mpr hlex
    · right
      have h1 : (x :: la).take (min la.length lb.length + 1) =
                 x :: la.take (min la.length lb.length) := rfl
      have h2 : (x :: lb).take (min la.length lb.length + 1) =
                 x :: lb.take (min la.length lb.length) := rfl
      rw [h1, h2]
      refine ⟨congrArg _ heq, ?_⟩
      have hla : (x :: la).length = la.length + 1 := rfl
      have hlb : (x :: lb).length = lb.length + 1 := rfl
      omega


/-- Raw cut-comparison: `profileLT` or equality — the shape of `profileLEk`
    without the cut level (`profileLEk k a b` is definitionally
    `cutLE (kcut k a) (kcut k b)`). -/
private def cutLE (a b : List ℕ) : Prop := profileLT a b ∨ a = b

/-- A cons-list compares below `[]` (longer is better at the empty take). -/
private lemma cutLE_cons_nil (x : ℕ) (A : List ℕ) : cutLE (x :: A) [] := by
  refine Or.inl ?_
  unfold profileLT
  simp

/-- `profileLT` against the empty list is impossible (the empty take is
    equal, and the longer side is the other one). -/
private lemma not_profileLT_nil (T : List ℕ) : ¬ profileLT [] T := by
  unfold profileLT
  simp

/-- A singleton compares below a cons-list iff its head is smaller: forwards
    by asymmetry against `profileLT_cons_singleton` (and the equal-head case
    reducing to the impossible `profileLT [] T`), backwards by
    `profileLT_of_head_lt`. -/
private lemma profileLT_singleton_cons_iff (x w : ℕ) (T : List ℕ) :
    profileLT [x] (w :: T) ↔ x < w := by
  constructor
  · intro h
    by_cases hlt : x < w
    · exact hlt
    · exfalso
      rcases Nat.lt_or_ge w x with hw | hge
      · exact profileLT_asymm h (profileLT_cons_singleton T hw)
      · have hx : x = w := by omega
        subst hx
        exact not_profileLT_nil T ((profileLT_cons_iff x [] T).mp h)
  · intro h
    exact profileLT_of_head_lt h [] T

/-- Head case analysis: a comparison between two cons-lists either orders the
    heads strictly, or (with equal heads) reduces to the tails. -/
private lemma cutLE_cons_cons {x y : ℕ} {A B : List ℕ}
    (h : cutLE (x :: A) (y :: B)) : x < y ∨ (x = y ∧ cutLE A B) := by
  unfold cutLE at h
  rcases h with hlt | heq
  · by_cases hxy : x = y
    · subst hxy
      exact Or.inr ⟨rfl, Or.inl ((profileLT_cons_iff x A B).mp hlt)⟩
    · rcases Nat.lt_or_ge x y with hlt' | hge
      · exact Or.inl hlt'
      · exfalso
        have hylt : y < x := by omega
        exact profileLT_asymm hlt (profileLT_of_head_lt hylt B A)
  · injection heq with hxy hAB
    exact Or.inr ⟨hxy, Or.inr hAB⟩

/-- Equal heads cancel in the raw cut-comparison. -/
private lemma cutLE_cons_iff_self (x : ℕ) (A B : List ℕ) :
    cutLE (x :: A) (x :: B) ↔ cutLE A B := by
  unfold cutLE
  constructor
  · rintro (hlt | heq)
    · exact Or.inl ((profileLT_cons_iff x A B).mp hlt)
    · injection heq with _ hAB
      exact Or.inr hAB
  · rintro (hlt | heq)
    · exact Or.inl ((profileLT_cons_iff x A B).mpr hlt)
    · exact Or.inr (by rw [heq])

/-- A singleton comparison passes to prefixes: `cutLE [x] Z` and `W <+: Z`
    imply `cutLE [x] W`. -/
private lemma cutLE_singleton_prefix {x : ℕ} {W Z : List ℕ}
    (hp : W <+: Z) (h : cutLE [x] Z) : cutLE [x] W := by
  obtain ⟨t, rfl⟩ := hp
  match W, t with
  | [], _ => exact cutLE_cons_nil x []
  | w :: ws, [] =>
    rw [List.append_nil] at h
    exact h
  | w :: ws, u :: ts =>
    rcases h with hlt | heq
    · have hlt' : profileLT [x] (w :: (ws ++ u :: ts)) := hlt
      have hxw : x < w := (profileLT_singleton_cons_iff x w (ws ++ u :: ts)).mp hlt'
      exact Or.inl ((profileLT_singleton_cons_iff x w ws).mpr hxw)
    · exfalso
      have hlen : ([x] : List ℕ).length = ((w :: ws) ++ u :: ts).length := by rw [heq]
      rw [List.length_singleton, List.length_append, List.length_cons,
          List.length_cons] at hlen
      omega

/-- Helper: extract head relation from Lex on cons lists. -/
private lemma lex_cons_heads (h₁ : ℕ) (t₁ : List ℕ) (h₂ : ℕ) (t₂ : List ℕ)
    (h : List.Lex (· < ·) (h₁ :: t₁) (h₂ :: t₂)) :
    h₁ < h₂ ∨ h₁ = h₂ := by
  cases h with
  | rel hr => left; exact hr
  | cons hc => right; rfl

/-- Aux: Lex on equal-length takes → profileLEk. -/
private lemma profileLEk_of_lex_aux (k : ℕ) :
    ∀ (m : ℕ) (a b : List ℕ), m = min a.length b.length →
      List.Lex (· < ·) (a.take m) (b.take m) →
      profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b := by
  intro m
  induction m with
  | zero => intro a b _ h; cases h
  | succ n ih =>
    intro a b hm hlex
    rcases a with _ | ⟨a₀, la⟩
    · simp [List.length] at hm
    rcases b with _ | ⟨b₀, lb⟩
    · simp [List.length] at hm
    rw [show (a₀ :: la).take (n+1) = a₀ :: la.take n from rfl,
        show (b₀ :: lb).take (n+1) = b₀ :: lb.take n from rfl] at hlex
    rcases lex_cons_heads a₀ _ b₀ _ hlex with hlt | heq
    · -- a₀ < b₀: profileLT via lex rel at head.
      left; unfold profileLT; left
      by_cases hpa : decide (a₀ < k) = true
      · by_cases hpb : decide (b₀ < k) = true
        · rw [kcut_cons_of_lt _ _ _ hpa, kcut_cons_of_lt _ _ _ hpb]
          have hla : (a₀ :: kcut k la).length = (kcut k la).length + 1 := rfl
          have hlb : (b₀ :: kcut k lb).length = (kcut k lb).length + 1 := rfl
          have hm_pos : 1 ≤ min (a₀ :: kcut k la).length (b₀ :: kcut k lb).length := by omega
          rw [← Nat.sub_add_cancel hm_pos]
          exact List.Lex.rel hlt
        · rw [kcut_cons_of_lt _ _ _ hpa, kcut_cons_of_ge _ _ _ hpb]
          rw [show min (a₀ :: kcut k la).length ([b₀]).length = 1 from by simp [List.length]]
          exact List.Lex.rel hlt
      · have ha_ge : k ≤ a₀ := by
          by_contra h'; push Not at h'; exact hpa (by simpa)
        have hpb : ¬ decide (b₀ < k) = true := by
          intro hbk; apply hpa
          have hb_lt : b₀ < k := by simpa using hbk
          have ha_lt : a₀ < k := Nat.lt_trans hlt hb_lt
          simpa
        rw [kcut_cons_of_ge _ _ _ hpa, kcut_cons_of_ge _ _ _ hpb]
        exact List.Lex.rel hlt
    · -- a₀ = b₀: cons case. Extract tail Lex via lex_cons_iff.
      subst heq
      have htail : List.Lex (· < ·) (la.take n) (lb.take n) :=
        List.lex_cons_iff.mp hlex
      by_cases hpa : decide (a₀ < k) = true
      · rw [kcut_cons_of_lt _ _ _ hpa, kcut_cons_of_lt _ _ _ hpa]
        have hn : n = min la.length lb.length := by simp [List.length] at hm; omega
        rcases ih la lb hn htail with hprof | heq
        · left; exact (profileLT_cons_iff a₀ (kcut k la) (kcut k lb)).mpr hprof
        · right; rw [heq]
      · right; rw [kcut_cons_of_ge _ _ _ hpa, kcut_cons_of_ge _ _ _ hpa]

/-- K-cut monotonicity. -/
lemma profileLEk_of_profileLT {k : ℕ} {a b : List ℕ}
    (h : profileLT a b) :
    profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b := by
  unfold profileLT at h
  rcases h with hlex | ⟨heq, hgtr⟩
  · exact profileLEk_of_lex_aux k (min a.length b.length) a b rfl hlex
  · -- Case 2: prefix extension. b is a strict prefix of a.
    -- a = b ++ suffix, suffix ≠ [].
    have hm : min a.length b.length = b.length := by omega
    rw [hm] at heq
    have hb_take : b.take b.length = b := (List.take_eq_self_iff _).mpr (Nat.le_refl _)
    rw [hb_take] at heq
    -- a = b ++ suffix
    have ha_suffix : a = b ++ a.drop b.length := by
      have htd := List.take_append_drop b.length a
      rw [heq] at htd
      exact htd.symm
    have hsuf_ne : a.drop b.length ≠ ([] : List ℕ) := by
      intro h
      have ha_eq : a = b := by rw [ha_suffix, h, List.append_nil]
      subst ha_eq
      exact absurd hgtr (by omega)
    -- Branch on whether b has element ≥ k
    by_cases hb_ge : ∃ e ∈ b, k ≤ e
    · -- Boundary in b → kcut k a = kcut k b
      right
      rw [ha_suffix]
      exact kcut_append_eq_of_boundary k b _ hb_ge
    · -- No boundary in b → kcut k b = b, kcut k a = b ++ middle (middle ≠ [])
      push Not at hb_ge
      left
      rw [ha_suffix]
      obtain ⟨middle, hmid_ne, hkcut_a⟩ := kcut_append_extends_of_no_boundary k b _ hb_ge hsuf_ne
      rw [hkcut_a]
      -- Also need kcut k b = b
      have hkcut_b : kcut k b = b := kcut_eq_self_of_all_lt k b hb_ge
      rw [hkcut_b]
      -- Goal: profileLT (b ++ middle) b, with middle ≠ []
      exact profileLT_strict_extend b middle hmid_ne

/-- **Pointwise ≤ on same-length lists → `List.Lex` or equal.**
    If `a.length = b.length` and every `a[i] ≤ b[i]`, then either all
    elements are equal (`a = b`) or the first differing position has
    `a[j] < b[j]` (giving `List.Lex (· < ·) a b`).
    Used for `normalize` monotonicity: dense ranks are ≤ original ranks. -/
lemma lex_of_pointwise_le (a b : List ℕ) (hlen : a.length = b.length)
    (hpw : ∀ i : Fin a.length, a.get i ≤ b.get (i.cast hlen)) :
    a = b ∨ List.Lex (· < ·) a b := by
  revert hpw hlen; revert b
  induction a with
  | nil =>
    intro b hlen hpw; left
    have : b.length = 0 := by rw [← hlen]; rfl
    exact (List.eq_nil_of_length_eq_zero this).symm
  | cons a₀ as ih =>
    intro b hlen hpw
    cases hb : b with
    | nil => rw [hb] at hlen; exact absurd hlen (by simp)
    | cons b₀ bs =>
    subst hb
    have h₀ : a₀ ≤ b₀ := hpw ⟨0, by simp⟩
    rcases Nat.lt_or_eq_of_le h₀ with hlt | heq
    · right; exact List.Lex.rel hlt
    · have hlen' : as.length = bs.length := by
        have : as.length + 1 = bs.length + 1 := by
          have := hlen; simp only [List.length_cons] at this; exact this
        omega
      have hpw' : ∀ i : Fin as.length, as.get i ≤ bs.get (i.cast hlen') := by
        intro i
        have hpos : i.val + 1 < (a₀ :: as).length := by
          have : (a₀ :: as).length = as.length + 1 := rfl; omega
        exact hpw ⟨i + 1, hpos⟩
      rcases ih bs hlen' hpw' with heq' | hlex
      · left; rw [heq', heq]
      · right; rw [heq]; exact List.Lex.cons hlex

/-- **Pointwise ≤ on same-length profiles → `profileLEk`.**
    If two rank-profiles have the same length and every element of the first
    is `≤` the corresponding element of the second, then `profileLEk k`
    holds for any `k`. This is the key lemma for **`normalize` monotonicity**
    (det:1463–1465): `normalize` preserves the rank tree (same profile length)
    and assigns dense ranks `≤` original ranks (`normalize_dense_rank_le`),
    so the normalized profile is pointwise `≤` the original, giving
    `profileLEk k (rp c' j) (rp c i)`.

    Proof: `lex_of_pointwise_le` gives `a = b ∨ List.Lex (· < ·) a b`.
    If `a = b`, kcuts are equal (`profileEqk`).
    If `List.Lex`, same length makes `profileLT` reduce to lex, then
    `profileLEk_of_profileLT` gives `profileLEk`. -/
lemma profileLEk_of_pointwise_le (a b : List ℕ) (k : ℕ) (hlen : a.length = b.length)
    (hpw : ∀ i : Fin a.length, a.get i ≤ b.get (i.cast hlen)) :
    profileLEk k a b := by
  rcases lex_of_pointwise_le a b hlen hpw with heq | hlex
  · right; rw [heq]
  · -- Same length → profileLT reduces to List.Lex on full lists
    -- profileLEk_of_profileLT gives profileLEk from profileLT
    have hprof : profileLT a b := by
      change a.take (min a.length b.length) < b.take (min a.length b.length) ∨ _
      rw [hlen]
      simp only [min_self, List.take_length]
      rw [show a.take b.length = a from List.take_of_length_le (by omega : a.length ≤ b.length)]
      left; exact hlex
    rcases profileLEk_of_profileLT hprof with hlt | heq
    · left; exact hlt
    · right; exact heq
/-- Step 2 (det:1498–1506): finitely many rank-profiles → the k-cut eventually
    stabilizes. After some `i₀`, `pᵢ =_k pᵢ₊₁` for all `i > i₀`.

    *Proof idea:* The k-cut `kcut k (profiles i)` is a list with elements
    in `{0, …, poolSize-1}` and length ≤ `arity`. There are finitely many such
    lists. Under the non-increasing `≽_k` order (Step 1), a non-increasing
    sequence over a finite set must eventually be constant (no infinite strict
    decreasing chain in a finite partial order).

    *Implementation:* We use an auxiliary lemma `aux_mono_bounded_stabilizes`
    (a non-decreasing ℕ-sequence bounded by `M` stabilizes by step `M`) applied
    to the rank-decrease counter `μ(i) := #{j < i | strict decrease at j}`.
    Each strict decrease introduces a fresh k-cut value (the no-cycle
    property, proven via `profileRank` which strictly decreases on
    `profileLT`), so `μ` is bounded by the size of the (finite) set of
    valid k-cuts. -/
lemma profile_stabilizes
    (profiles : ℕ → List ℕ) (k : ℕ) (bound : ℕ)
    (hmono : ∀ i, profileLEk k (profiles (i + 1)) (profiles i))
    (hbounded : ∀ i, (kcut k (profiles i)).length ≤ bound ∧
                      ∀ r ∈ kcut k (profiles i), r ≤ bound + k) :
    ∃ i₀, ∀ i ≥ i₀, profileEqk k (profiles i) (profiles (i + 1)) := by
  classical
  -- Let `c i := kcut k (profiles i)` and `r i := profileRank bound (bound+k) (c i)`.
  -- `profileRank` is a strict-order embedding: `profileLT a b → rank a < rank b`.
  -- Combined with `hmono` (each step is `≤_k`), `r` is non-increasing.
  -- Since `r` is bounded, it stabilizes (`aux_anti_bounded_stabilizes`).
  -- When `r` stabilizes, `c` cannot strictly decrease (else `r` would), so `c` stabilizes.

  -- Each step: `c(i+1) = c(i)` (rank unchanged) or `profileLT (c(i+1)) (c(i))`
  -- (rank strictly decreases). So the rank is non-increasing.
  have h_rank_anti : ∀ i,
      profileRank bound (bound + k) (kcut k (profiles (i+1))) ≤
      profileRank bound (bound + k) (kcut k (profiles i)) := by
    intro i
    rcases hmono i with hlt | heq
    · exact le_of_lt (profileLT_rank bound (bound + k) hlt
          (hbounded (i+1)).1 (hbounded i).1
          (hbounded (i+1)).2 (hbounded i).2)
    · rw [heq]
  -- The rank is bounded above by `(bound+k+2)^bound`.
  have h_rank_bdd : ∀ i,
      profileRank bound (bound + k) (kcut k (profiles i)) < (bound + k + 2) ^ bound := by
    intro i
    exact profileRank_bound bound (bound + k) (kcut k (profiles i)) (hbounded i).1 (hbounded i).2
  -- `r` is a non-increasing ℕ-sequence bounded above; it stabilizes.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≥ i₀,
      profileRank bound (bound + k) (kcut k (profiles (i+1))) =
      profileRank bound (bound + k) (kcut k (profiles i)) :=
    aux_anti_bounded_stabilizes
      (fun i => profileRank bound (bound + k) (kcut k (profiles i)))
      0 ((bound + k + 2) ^ bound - 1)
      h_rank_anti
      (fun i => Nat.zero_le _)
      (fun i => Nat.le_pred_of_lt (h_rank_bdd i))
  -- When `r` stabilizes, `c` cannot strictly decrease, so `c` is also stable.
  refine ⟨i₀, fun i hi => ?_⟩
  rcases hmono i with hlt | heq
  · exfalso
    have hrank_strict :=
      profileLT_rank bound (bound + k) hlt
        (hbounded (i+1)).1 (hbounded i).1 (hbounded (i+1)).2 (hbounded i).2
    have hrank_eq := hi₀ i hi
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (by omega) hrank_strict)
  · exact heq.symm

/-- **Shifted profile stabilization:** `profile_stabilizes` when the per-step
    monotonicity only holds from `M` on.  The stabilized index is returned in the
    original time coordinate. -/
lemma profile_stabilizes_of_eventually (profiles : ℕ → List ℕ) (k M bound : ℕ)
    (hmono : ∀ n, M ≤ n → profileLEk k (profiles (n + 1)) (profiles n))
    (hbounded : ∀ n, (kcut k (profiles n)).length ≤ bound ∧
      ∀ r ∈ kcut k (profiles n), r ≤ bound + k) :
    ∃ i₀, ∀ n ≥ i₀, profileEqk k (profiles n) (profiles (n + 1)) := by
  obtain ⟨i₀, hstab⟩ := profile_stabilizes (fun t => profiles (M + t)) k bound
    (fun t => hmono (M + t) (by omega)) (fun t => hbounded (M + t))
  refine ⟨M + i₀, fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = M + t := ⟨n - M, by omega⟩
  exact hstab t (by omega)

/-! ### Append/Lex helpers for the ≥k parent case -/

/-- Lex with equal-length left sides is preserved when appending arbitrary
    tails to both sides. -/
lemma lex_app_left_of_lex_length {α : Type*} [LinearOrder α] {X Z : List α}
    (h : List.Lex (α := α) (· < ·) X Z) (hlen : X.length = Z.length)
    (l₁ l₂ : List α) : List.Lex (α := α) (· < ·) (X ++ l₁) (Z ++ l₂) := by
  revert hlen
  induction h with
  | nil =>
    intro hlen
    cases Z with
    | nil => exact absurd hlen (by simp)
    | cons z zs => simp at hlen
  | rel hlt => intro _; exact List.Lex.rel hlt
  | cons _ h_ih =>
    intro hlen
    refine List.Lex.cons (h_ih ?_)
    simp only [List.length_cons] at hlen
    omega

/-- Lex is preserved when prepending a common prefix. -/
lemma lex_app_right_of_lex {α : Type*} [LinearOrder α] {a b : List α}
    (h : List.Lex (α := α) (· < ·) a b) (t : List α) :
    List.Lex (α := α) (· < ·) (t ++ a) (t ++ b) := by
  induction t with
  | nil => simpa using h
  | cons u t ih => exact List.Lex.cons ih

/-- `kcut k p = p` when every element of `p` is `< k`. -/
lemma kcut_of_all_lt {k : ℕ} {p : List ℕ} (h : ∀ x ∈ p, x < k) : kcut k p = p := by
  have hT : p.takeWhile (· < k) = p :=
    List.takeWhile_eq_self_iff.mpr
      (fun x hx => decide_eq_true_iff.mpr (h x hx))
  have hD : p.dropWhile (· < k) = [] :=
    List.dropWhile_eq_nil_iff.mpr
      (fun x hx => decide_eq_true_iff.mpr (h x hx))
  unfold kcut
  rw [hT, hD]
  simp

/-- The `<k`-takeWhile of `A ++ (r :: rest)` is `A` when `A` is all-`<k` and
    `r ≥ k` (the takeWhile stops at `r` regardless of `rest`). -/
lemma takeWhile_append_ge_cons {k r : ℕ} (rest : List ℕ) {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) :
    (A ++ (r :: rest)).takeWhile (· < k) = A := by
  induction A with
  | nil =>
    have hr' : ¬(r < k) := Nat.not_lt.mpr hr
    simp [hr']
  | cons a t ih =>
    have hdec : decide ((a : ℕ) < k) = true := decide_eq_true_iff.mpr (hA a (by simp))
    rw [List.cons_append, List.takeWhile_cons, hdec, ite_eq_left rfl,
      ih (fun x hx => hA x (by simp [hx]))]

/-- Generalized boundary k-cut: `kcut k (A ++ (r :: rest)) = A ++ [r]` when
    `A` is all-`<k` and `r ≥ k` (the first `≥k` element is the boundary `r`;
    the remaining `rest` is ignored). Needed for the old-side chain
    decomposition `chain = (<k segment) ++ (boundary :: rest)`. -/
lemma kcut_append_ge_cons {k r : ℕ} (rest : List ℕ) {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) :
    kcut k (A ++ (r :: rest)) = A ++ [r] := by
  have htake := takeWhile_append_ge_cons rest hA hr
  have hTD := List.takeWhile_append_dropWhile (p := fun x => decide (x < k))
    (l := A ++ (r :: rest))
  rw [htake] at hTD
  have hdrop : (A ++ (r :: rest)).dropWhile (· < k) = r :: rest := by
    have h1 : A ++ (A ++ (r :: rest)).dropWhile (· < k) = A ++ (r :: rest) := hTD
    exact List.append_right_injective _ h1
  unfold kcut
  rw [htake, hdrop]

/-- The `<k`-takeWhile of `A ++ [r]` is `A` when `A` is all-`<k` and `r ≥ k`. -/
lemma takeWhile_append_ge {k r : ℕ} {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) :
    (A ++ [r]).takeWhile (· < k) = A :=
  takeWhile_append_ge_cons [] hA hr
/-- `kcut k (A ++ [r]) = A ++ [r]` when `A` is all-`<k` and `r ≥ k`. -/
lemma kcut_append_boundary {k r : ℕ} {A : List ℕ}
    (hA : ∀ x ∈ A, x < k) (hr : k ≤ r) : kcut k (A ++ [r]) = A ++ [r] :=
  kcut_append_ge_cons [] hA hr
/-- The k-cut of a list starting with `h` still starts with `h` (the head is
    either taken by the `<k` prefix or is the ≥k boundary). -/
lemma kcut_cons_head {k h : ℕ} (t : List ℕ) :
    ∃ t' : List ℕ, kcut k (h :: t) = h :: t' := by
  unfold kcut
  by_cases hh : h < k
  · have hd : decide (h < k) = true := by simp [hh]
    simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
    exact ⟨_, rfl⟩
  · have hd : decide (h < k) = false := by simp; omega
    simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
    exact ⟨[], by simp⟩

/-- The k-cut of a list whose head is `≥ k` is the singleton of that head. -/
lemma kcut_cons_ge {k h : ℕ} (t : List ℕ) (hk : k ≤ h) :
    kcut k (h :: t) = [h] :=
  kcut_cons_ge_of_le k h t hk
/-- Same length + Lex implies `profileLT`. -/
lemma profileLT_of_lex_of_length_eq {a b : List ℕ}
    (hlex : List.Lex (· < ·) a b) (hlen : a.length = b.length) : profileLT a b := by
  have h1 : min a.length b.length = a.length := min_eq_left hlen.le
  have h2 : List.take a.length a = a := List.take_length
  have h3 : List.take a.length b = b := by rw [hlen]; exact List.take_length
  unfold profileLT
  simp only [h1, h2, h3]
  exact Or.inl hlex

/-- Divergent-prefix append: if `X` and `Y` have equal length and
    `profileLT X Y`, then `profileLT (X ++ [r₁]) (Y ++ [r₂])` for ANY boundary
    ranks `r₁ r₂` — the lex divergence lies strictly inside the common
    prefix, so the appended elements never matter. Case B's `<k`-prefixes
    diverge exactly here (the equal-boundary route is the other case). -/
lemma profileLT_append_diff_suffix {X Y : List ℕ} {r₁ r₂ : ℕ}
    (hlen : X.length = Y.length) (h : profileLT X Y) :
    profileLT (X ++ [r₁]) (Y ++ [r₂]) := by
  have hlex : List.Lex (· < ·) X Y := by
    simp only [profileLT] at h
    rcases h with h1 | ⟨_, h3⟩
    · have hmin : min X.length Y.length = X.length := min_eq_left hlen.le
      rw [hmin, List.take_length] at h1
      have hYtake : Y.take X.length = Y := by rw [hlen]; exact List.take_length
      rw [hYtake] at h1
      exact (List.lt_iff_lex_lt X Y).mp h1
    · omega
  have hlen' : (X ++ [r₁]).length = (Y ++ [r₂]).length := by simp [List.length_append, hlen]
  exact profileLT_of_lex_of_length_eq (List.Lex.append_both hlex hlen [r₁] [r₂]) hlen'

/-- `l.take n = l` when `n ≥ |l|`. -/
private lemma take_all_of_ge {l : List ℕ} {n : ℕ} (h : l.length ≤ n) : l.take n = l := by
  have h1 := List.take_append_drop n l
  rw [List.drop_eq_nil_of_le h, List.append_nil] at h1
  exact h1

/-- `l.take (m+1) = l.take m ++ [l[m]]` when `m < |l|`. -/
private lemma take_succ_get {l : List ℕ} {m : ℕ} (h : m < l.length) :
    l.take (m + 1) = l.take m ++ [l[m]] := by
  have h1 : l[m]? = some (l[m]'h) := List.getElem?_eq_getElem h
  rw [List.take_add_one, h1, Option.toList_some]

/-- **Boundary-append comparison:** if `X` and `Y` are all-`<k` lists, `r₁, r₂ ≥ k`,
    the chain comparison is `profileLT X Y ∨ X = Y`, and `r₁ ≤ r₂`, then
    `profileLT (X ++ [r₁]) (Y ++ [r₂]) ∨ (X ++ [r₁]) = (Y ++ [r₂])`. -/
lemma profileLT_append_boundaries {k : ℕ} {X Y : List ℕ} {r₁ r₂ : ℕ}
    (hX : ∀ x ∈ X, x < k) (_hY : ∀ y ∈ Y, y < k)
    (_hr₁ : k ≤ r₁) (hr₂ : k ≤ r₂)
    (hchain : profileLT X Y ∨ X = Y)
    (hr₁r₂ : r₁ ≤ r₂) :
    profileLT (X ++ [r₁]) (Y ++ [r₂]) ∨ (X ++ [r₁]) = (Y ++ [r₂]) := by
  rcases hchain with hlt | heq
  · -- the chains are strictly ordered: compare the (m+1)-prefixes
    simp only [profileLT] at hlt
    rcases hlt with h1 | h2
    · -- Form 1: X.take m < Y.take m
      rcases Nat.le_total X.length Y.length with hXY | hYX
      · -- |X| ≤ |Y|: m = |X|
        have hmeq : min X.length Y.length = X.length := Nat.min_eq_left hXY
        rw [hmeq] at h1
        rw [List.take_length] at h1
        -- h1 : X < Y.take |X|
        by_cases hYe : Y.length = X.length
        · -- equal lengths: both takes are the full appends
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = X.length + 1 := by
            rw [hL1, hL2]; omega
          have htakeX : (X ++ [r₁]).take (X.length + 1) = X ++ [r₁] :=
            take_all_of_ge (by rw [hL1])
          have htakeY : (Y ++ [r₂]).take (X.length + 1) = Y ++ [r₂] :=
            take_all_of_ge (by rw [hL2, hYe])
          have hYtake_eq : Y.take X.length = Y := by
            rw [show X.length = Y.length from hYe.symm, List.take_length]
          rw [hYtake_eq] at h1
          refine Or.inl ?_
          change List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 hYe.symm [r₁] [r₂])
        · -- |Y| > |X|: the second take is Y.take |X| ++ [Y[|X|]]
          have hYgt : X.length < Y.length := by omega
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = X.length + 1 := by
            rw [hL1, hL2]; omega
          have htakeX : (X ++ [r₁]).take (X.length + 1) = X ++ [r₁] :=
            take_all_of_ge (by rw [hL1])
          have htakeY : (Y ++ [r₂]).take (X.length + 1)
              = Y.take X.length ++ [Y[X.length]] := by
            rw [List.take_append, take_succ_get hYgt]
            have h0 : [r₂].take (X.length + 1 - Y.length) = [] := by
              have hsub : X.length + 1 - Y.length = 0 := by omega
              simp [hsub]
            rw [h0, List.append_nil]
          refine Or.inl ?_
          change List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 (by
            have h := List.length_take (i := X.length) (l := Y)
            omega) [r₁] [Y[X.length]])
      · -- |Y| ≤ |X|: m = |Y|, the second take is Y ++ [r₂]
        have hmeq : min X.length Y.length = Y.length := Nat.min_eq_right hYX
        rw [hmeq] at h1
        rw [List.take_length] at h1
        -- h1 : X.take |Y| < Y
        have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
        have htakeY : (Y ++ [r₂]).take (Y.length + 1) = Y ++ [r₂] :=
          take_all_of_ge (by rw [hL2])
        by_cases hXe : X.length = Y.length
        · -- |X| = |Y|: X.take |Y| = X, both takes are the full appends
          have hXfull : X.take Y.length = X := by
            rw [show Y.length = X.length from hXe.symm, List.take_length]
          rw [hXfull] at h1
          -- h1 : X < Y
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = Y.length + 1 := by
            rw [hL1, hL2, hXe]; omega
          have htakeX : (X ++ [r₁]).take (Y.length + 1) = X ++ [r₁] :=
            take_all_of_ge (by rw [hL1, hXe])
          refine Or.inl ?_
          change List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 hXe [r₁] [r₂])
        · -- |Y| < |X|: the first take is X.take |Y| ++ [X[|Y|]]
          have hYlt : Y.length < X.length := Nat.lt_of_le_of_ne hYX (fun h => hXe h.symm)
          have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
          have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = Y.length + 1 := by
            rw [hL1, hL2]; omega
          have htakeX : (X ++ [r₁]).take (Y.length + 1)
              = X.take Y.length ++ [X[Y.length]] := by
            rw [List.take_append, take_succ_get hYlt]
            have h0 : [r₁].take (Y.length + 1 - X.length) = [] := by
              have hsub : Y.length + 1 - X.length = 0 := by omega
              simp [hsub]
            rw [h0, List.append_nil]
          refine Or.inl ?_
          change List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
            (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
              = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
              (X ++ [r₁]).length > (Y ++ [r₂]).length)
          rw [hmin', htakeX, htakeY]
          exact Or.inl (lex_app_left_of_lex_length h1 (by
            have h := List.length_take (i := Y.length) (l := X)
            omega) [X[Y.length]] [r₂])
    · -- Form 2: X.take m = Y.take m ∧ |X| > |Y|
      obtain ⟨htake_eq, hlen_gt⟩ := h2
      have hYlt : Y.length < X.length := hlen_gt
      have hYle : Y.length ≤ X.length := Nat.le_of_lt hYlt
      have hmeq : min X.length Y.length = Y.length := Nat.min_eq_right hYle
      have hXtake_eq : X.take Y.length = Y := by
        rw [← hmeq, htake_eq, hmeq]
        exact List.take_length
      have hL1 : (X ++ [r₁]).length = X.length + 1 := by simp [List.length_append]
      have hL2 : (Y ++ [r₂]).length = Y.length + 1 := by simp [List.length_append]
      have hmin' : min (X ++ [r₁]).length (Y ++ [r₂]).length = Y.length + 1 := by
        rw [hL1, hL2]; omega
      have htakeX : (X ++ [r₁]).take (Y.length + 1) = Y ++ [X[Y.length]] := by
        rw [List.take_append, take_succ_get hYlt, hXtake_eq]
        have h0 : [r₁].take (Y.length + 1 - X.length) = [] := by
          have hsub : Y.length + 1 - X.length = 0 := by omega
          simp [hsub]
        rw [h0, List.append_nil]
      have htakeY : (Y ++ [r₂]).take (Y.length + 1) = Y ++ [r₂] :=
        take_all_of_ge (by rw [hL2])
      refine Or.inl ?_
      change List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
          < List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∨
        (List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (X ++ [r₁])
          = List.take (min (X ++ [r₁]).length (Y ++ [r₂]).length) (Y ++ [r₂]) ∧
          (X ++ [r₁]).length > (Y ++ [r₂]).length)
      rw [hmin', htakeX, htakeY]
      exact Or.inl (lex_app_right_of_lex (List.Lex.rel (by
        have hmem : X[Y.length] ∈ X := List.getElem_mem _
        have hlt2 : X[Y.length] < k := hX _ hmem
        omega)) Y)
  · -- X = Y: compare the appended boundary ranks
    rw [heq]
    rcases Nat.lt_trichotomy r₁ r₂ with h | h | h
    · exact Or.inl (profileLT_append_last h)
    · exact Or.inr (by rw [h])
    · exact absurd (by omega) (Nat.not_lt.mpr hr₁r₂)



end LeanNbadet.Determinize.Soundness
