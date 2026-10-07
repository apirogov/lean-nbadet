/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Profile.Order

/-!
# Profile theory: k-cut monotonicity and append laws

## Contents
- Descent of `profileLT` to k-cuts (`kcut_mono_of_common_prefix_lt`,
  `kcut_mono_of_prefix`).
- `kcutLast` boundary facts and the dropWhile head lemma.
- Cons/append laws for `profileLEk` (`profileLEk_append_ge`,
  `profileLEk_append_lt`).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

/-! ## kcut monotonicity (det:1489–1491)

`profileLT a b` descends to the k-cuts: either the cuts stay strictly
`profileLT`-ordered, or they coincide (when the divergence/boundary happens
at or after the ≥k boundary).  Engine of the equality-refinement route: with
`hmono` + `hstable` it forces the tracked chain and the reducedSucc chain to
share their k-cut boundary node. -/

/-- **kcut passes through small heads:** if `x < k`, the k-cut of `x :: l` is
    `x ::` the k-cut of `l`. -/
lemma kcut_cons_lt_of_lt (k x : ℕ) (l : List ℕ) (hx : x < k) :
    kcut k (x :: l) = x :: kcut k l := by
  simp only [kcut, List.takeWhile_cons, List.dropWhile_cons]
  have hxk : decide (x < k) = true := decide_eq_true hx
  simp only [hxk, ite_true, List.cons_append]

/-- **kcut stops at large heads:** if `k ≤ x`, the k-cut of `x :: l` is `[x]`. -/
lemma kcut_cons_ge_of_le (k x : ℕ) (l : List ℕ) (hx : k ≤ x) :
    kcut k (x :: l) = [x] := by
  simp only [kcut, List.takeWhile_cons, List.dropWhile_cons]
  have hxk : decide (x < k) = false := decide_eq_false (Nat.not_lt.mpr hx)
  simp only [hxk]
  cases h : l.dropWhile (fun z => decide (z < k)) with
  | nil => rfl
  | cons h' t => rfl


private lemma list_lt_cons_cons {X' Y' : List ℕ} (d : ℕ) :
    d :: X' < d :: Y' ↔ X' < Y' := by
  constructor
  · intro h
    cases h with
    | rel hxy => exact absurd hxy (Nat.lt_irrefl d)
    | cons h' => exact h'
  · exact fun h => List.Lex.cons h

/-- **Cons-lift for `profileLT`:** prepending the same head preserves the
    order. -/
lemma profileLT_cons_cons {X Y : List ℕ} (d : ℕ) (h : profileLT X Y) :
    profileLT (d :: X) (d :: Y) := by
  unfold profileLT at h ⊢
  rw [List.length_cons, List.length_cons, Nat.add_min_add_right]
  have htake : ∀ Z : List ℕ,
      (d :: Z).take (min X.length Y.length + 1) = d :: Z.take (min X.length Y.length) := by
    intro Z
    rw [List.take_cons (by omega), Nat.add_sub_cancel]
  rcases h with hlex | ⟨heq, hgt⟩
  · refine Or.inl ?_
    rw [htake X, htake Y]
    exact (list_lt_cons_cons d).mpr hlex
  · have heq' : (d :: X).take (min X.length Y.length + 1)
        = (d :: Y).take (min X.length Y.length + 1) := by
      rw [htake X, htake Y, heq]
    have hlen' : (d :: X).length > (d :: Y).length := by
      change X.length + 1 > Y.length + 1
      omega
    exact Or.inr ⟨heq', hlen'⟩

/-- **Head divergence dominates `profileLT`:** if the heads satisfy `x < y`,
    the cons-lists are profileLT-ordered regardless of the tails. -/
lemma profileLT_of_head_lt {x y : ℕ} (h : x < y) (X Y : List ℕ) :
    profileLT (x :: X) (y :: Y) := by
  unfold profileLT
  rw [List.length_cons, List.length_cons, Nat.add_min_add_right]
  refine Or.inl ?_
  rw [List.take_cons (by omega), List.take_cons (by omega)]
  exact List.Lex.rel h

private lemma List.drop_eq_getElem_cons {l : List ℕ} {t : ℕ} (h : t < l.length) :
    l.drop t = l[t] :: l.drop (t + 1) := by
  cases hd : l.drop t with
  | nil =>
    exfalso
    have hlen : (l.drop t).length = l.length - t := by simp [List.length_drop]
    rw [hd, List.length_nil] at hlen
    omega
  | cons x xs =>
    have h0 : l[t]? = some x := by
      have hdrop := List.getElem?_drop (xs := l) (i := t) (j := 0)
      rw [hd] at hdrop
      simpa using hdrop.symm
    have hxeq : x = l[t]'h :=
      Option.some.inj (h0.symm.trans (List.getElem?_eq_getElem h))
    have hxs : xs = l.drop (t + 1) := by
      have hdd : List.drop 1 (l.drop t) = l.drop (t + 1) :=
        List.drop_drop (i := 1) (j := t)
      rw [hd] at hdd
      simpa using hdd
    rw [hxeq, hxs]

/-- **Divergence extraction from list-lex:** `l₁ < l₂` with equal lengths
    diverges at some index: the first `t` elements agree, and the drops have
    heads `x < y`. -/
lemma list_lt_diverge {l₁ l₂ : List ℕ} (h : l₁ < l₂) (hlen : l₁.length = l₂.length) :
    ∃ t x y : ℕ, t < l₁.length ∧ l₁.take t = l₂.take t ∧ x < y ∧
      l₁.drop t = x :: l₁.drop (t + 1) ∧ l₂.drop t = y :: l₂.drop (t + 1) := by
  induction l₁ generalizing l₂ with
  | nil =>
    exfalso
    have hl2 : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons y t => simp only [List.length_cons, List.length_nil] at hlen; omega
    rw [hl2] at h
    cases h
  | cons u l₁' ih =>
    cases l₂ with
    | nil => exact absurd h (by cases h)
    | cons v l₂' =>
      have hlen' : l₁'.length = l₂'.length := by
        simp only [List.length_cons] at hlen
        omega
      cases h with
      | rel hxy =>
        have ht : (0 : ℕ) < (u :: l₁').length := by simp
        have htake0 : (u :: l₁').take 0 = (v :: l₂').take 0 := rfl
        have hd0u : (u :: l₁').drop 0 = u :: (u :: l₁').drop 1 :=
          List.drop_eq_getElem_cons (by simp : (0 : ℕ) < (u :: l₁').length)
        have hd0v : (v :: l₂').drop 0 = v :: (v :: l₂').drop 1 :=
          List.drop_eq_getElem_cons (by simp : (0 : ℕ) < (v :: l₂').length)
        exact ⟨0, u, v, ht, htake0, hxy, hd0u, hd0v⟩
      | cons h' =>
        obtain ⟨t, x, y, ht, hpre, hxy, hd1, hd2⟩ := ih h' hlen'
        refine ⟨t + 1, x, y, by simp only [List.length_cons] at ⊢; omega, ?_, hxy, ?_, ?_⟩
        · rw [List.take_cons (by omega), List.take_cons (by omega),
            Nat.add_sub_cancel, hpre]
        · have h1 : (u :: l₁').drop (t + 1) = l₁'.drop t :=
            List.drop_cons (by omega)
          have h2 : (u :: l₁').drop (t + 1 + 1) = l₁'.drop (t + 1) :=
            List.drop_cons (by omega)
          rw [h1, h2, hd1]
        · have h1 : (u :: l₂').drop (t + 1) = l₂'.drop t :=
            List.drop_cons (by omega)
          have h2 : (u :: l₂').drop (t + 1 + 1) = l₂'.drop (t + 1) :=
            List.drop_cons (by omega)
          rw [h1, h2, hd2]

/-- **Divergence descent:** if `a` and `b` agree on their first `t` elements
    and their `t`-th elements satisfy `x < y`, the k-cuts are strictly
    profileLT-ordered. -/
lemma kcut_mono_of_common_prefix_lt (k : ℕ) :
    ∀ (pre : List ℕ) (x y : ℕ) (s₁ s₂ : List ℕ), x < y →
    kcut k (pre ++ x :: s₁) = kcut k (pre ++ y :: s₂) ∨
    profileLT (kcut k (pre ++ x :: s₁)) (kcut k (pre ++ y :: s₂)) := by
  intro pre
  induction pre with
  | nil =>
    simp only [List.nil_append]
    intro x y s₁ s₂ hxy
    rcases Nat.lt_or_ge x k with hxk | hxk
    · rw [kcut_cons_lt_of_lt k x s₁ hxk]
      rcases Nat.lt_or_ge y k with hyk | hyk
      · rw [kcut_cons_lt_of_lt k y s₂ hyk]
        exact Or.inr (profileLT_of_head_lt hxy (kcut k s₁) (kcut k s₂))
      · rw [kcut_cons_ge_of_le k y s₂ hyk]
        exact Or.inr (profileLT_of_head_lt hxy (kcut k s₁) [])
    · rw [kcut_cons_ge_of_le k x s₁ hxk, kcut_cons_ge_of_le k y s₂ (by omega)]
      exact Or.inr (profileLT_singleton.mpr hxy)
  | cons d pre' ih =>
    simp only [List.cons_append]
    intro x y s₁ s₂ hxy
    rcases Nat.lt_or_ge d k with hdk | hdk
    · rw [kcut_cons_lt_of_lt k d (pre' ++ x :: s₁) hdk,
          kcut_cons_lt_of_lt k d (pre' ++ y :: s₂) hdk]
      rcases ih x y s₁ s₂ hxy with heq | hlt
      · exact Or.inl (by rw [heq])
      · exact Or.inr (profileLT_cons_cons d hlt)
    · rw [kcut_cons_ge_of_le k d (pre' ++ x :: s₁) hdk,
          kcut_cons_ge_of_le k d (pre' ++ y :: s₂) hdk]
      exact Or.inl rfl

/-- **Prefix descent:** if `b` is a proper prefix of `a`, the k-cuts are equal
    (when `b` has a ≥k boundary) or strictly profileLT-ordered. -/
lemma kcut_mono_of_prefix (k : ℕ) :
    ∀ (b a : List ℕ), b <+: a → b ≠ a →
    kcut k b = kcut k a ∨ profileLT (kcut k a) (kcut k b) := by
  intro b
  induction b with
  | nil =>
    intro a _ hne
    have ha : a ≠ [] := fun h => hne (by rw [h])
    have hcut_a : kcut k a ≠ [] := kcut_ne_nil_of_ne_nil ha
    have hlen_pos : 0 < (kcut k a).length := by
      by_contra h0
      exact hcut_a (List.length_eq_zero_iff.mp (by omega))
    refine Or.inr ?_
    unfold profileLT
    have hnil : kcut k [] = [] := rfl
    have hm0 : min (kcut k a).length (kcut k []).length = 0 := by
      rw [hnil, List.length_nil]
      exact Nat.min_eq_right (Nat.zero_le _)
    change List.take (min (kcut k a).length (kcut k []).length) (kcut k a)
        < List.take (min (kcut k a).length (kcut k []).length) (kcut k [])
        ∨ List.take (min (kcut k a).length (kcut k []).length) (kcut k a)
          = List.take (min (kcut k a).length (kcut k []).length) (kcut k [])
          ∧ (kcut k []).length < (kcut k a).length
    rw [hm0, List.take_zero]
    exact Or.inr ⟨rfl, hlen_pos⟩
  | cons d b' ih =>
    intro a hpre hne
    obtain ⟨rest, rfl⟩ := hpre
    simp only [List.cons_append]
    rcases Nat.lt_or_ge d k with hdk | hdk
    · rw [kcut_cons_lt_of_lt k d (b' ++ rest) hdk, kcut_cons_lt_of_lt k d b' hdk]
      have hrest : rest ≠ [] := by
        intro h0
        exact hne (by rw [h0]; simp)
      have hbne : b' ≠ b' ++ rest := by
        intro h0
        have hl : rest.length = 0 := by
          have h1 := congrArg List.length h0
          simp only [List.length_append] at h1
          omega
        exact hrest (List.length_eq_zero_iff.mp hl)
      rcases ih (b' ++ rest) ⟨rest, rfl⟩ hbne with heq | hlt
      · exact Or.inl (by rw [heq])
      · exact Or.inr (profileLT_cons_cons d hlt)
    · rw [kcut_cons_ge_of_le k d (b' ++ rest) hdk, kcut_cons_ge_of_le k d b' hdk]
      exact Or.inl rfl

/-- In a strictly-`<`-pairwise list, every element is ≤ the last element
    (sorted lists attain their maximum at the end). -/
lemma pairwise_lt_le_getLast {l : List ℕ} (h : l.Pairwise (· < ·)) :
    ∀ x ∈ l, x ≤ l.getLast?.getD 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    intro x hx
    simp only [List.pairwise_cons] at h
    obtain ⟨hall, hrest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · cases rest with
      | nil => simp
      | cons b t =>
        have hmem_b : b ∈ b :: t := by simp
        have hab : x < b := hall b hmem_b
        have hle := ih hrest b hmem_b
        change x ≤ (b :: t).getLast?.getD 0
        omega
    · have hle := ih hrest x hx_rest
      obtain ⟨z, hz⟩ : ∃ z, rest.getLast? = some z := by
        cases rest with
        | nil => exact absurd hx_rest (by simp)
        | cons b t => exact ⟨t.getLast?.getD b, by simp [List.getLast?_cons]⟩
      rw [hz] at hle
      have hle' : x ≤ z := by simpa using hle
      have hEq : (a :: rest).getLast?.getD 0 = z := by
        rw [List.getLast?_cons, hz]
        simp
      omega

/-- `profileEqk` implies `kcutLast` equality (k-cuts are equal → last elements equal). -/
lemma kcutLast_eq_of_profileEqk {k : ℕ} {a b : List ℕ}
    (h : profileEqk k a b) : kcutLast k a = kcutLast k b := by
  rw [profileEqk] at h
  rw [kcutLast, kcutLast, h]

/-- Head of `dropWhile (· < k) p` is NOT `< k` (it's the first element not dropped). -/
lemma head_dropWhile_not_lt {k : ℕ} {p : List ℕ} {hd : ℕ} {tl : List ℕ}
    (h : p.dropWhile (· < k) = hd :: tl) : ¬ (hd < k) := by
  induction p with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.dropWhile_cons] at h
    by_cases hp : decide (y < k) = true
    · rw [ite_eq_left hp] at h; exact ih h
    · rw [ite_eq_right hp] at h
      injection h with hy _
      subst hd; exact fun hlt => hp (by simp [hlt])

/-- **k-cut membership below the boundary** (persistence route): on an
    increasing profile, every element `< k` lies inside the k-cut — the
    boundary `hd` of the dropWhile-part is the first `≥ k` rank, and the
    strictly increasing profile keeps everything after it above `hd`. -/
lemma kcut_mem_lt {k : ℕ} {p : List ℕ} (hp : p.Pairwise (· < ·))
    {r : ℕ} (hr_mem : r ∈ p) (hr_k : r < k) : r ∈ kcut k p := by
  have hsplit : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
  rw [← hsplit] at hr_mem
  change r ∈ p.takeWhile (· < k) ++
    (match p.dropWhile (· < k) with
     | [] => ([] : List ℕ)
     | h :: _ => [h])
  rcases List.mem_append.mp hr_mem with h_tw | h_drop
  · exact List.mem_append_left _ h_tw
  · cases hdrop : p.dropWhile (· < k) with
    | nil => simp [hdrop] at h_drop
    | cons hd_val tl =>
      rw [hdrop] at h_drop
      have hhd_ge : k ≤ hd_val := by
        have := head_dropWhile_not_lt (k := k) (p := p)
          (hd := hd_val) (tl := tl) hdrop
        omega
      rcases List.mem_cons.mp h_drop with rfl | h_tl
      · omega
      · -- r comes after hd_val in the increasing profile: hd_val < r
        have hsplit2 : p = p.takeWhile (· < k) ++ hd_val :: tl := by
          refine hsplit.symm.trans ?_
          rw [hdrop]
        have hdrop_eq : p.drop (p.takeWhile (· < k)).length = hd_val :: tl := by
          set n := (p.takeWhile (· < k)).length with hn_def
          rw [hsplit2, List.drop_append, hn_def]
          simp
        have hpw : (hd_val :: tl).Pairwise (· < ·) := by
          rw [← hdrop_eq]
          exact List.drop_pairwise _ p hp
        cases hpw with
        | cons hfor _ =>
          have : hd_val < r := hfor r h_tl
          omega

/-- `kcutLast k p < k` implies `kcut k p = p` (no element ≥ k was found,
    so the k-cut is the entire profile). -/
lemma kcut_eq_self_of_kcutLast_lt {k : ℕ} {p : List ℕ}
    (h : kcutLast k p < k) : kcut k p = p := by
  -- If some x ≥ k is in p, the first such x is the last element of kcut,
  -- so kcutLast ≥ k. Hence kcutLast < k ⟹ no x ≥ k ⟹ takeWhile = p ⟹ kcut = p.
  by_cases hex : ∃ x ∈ p, k ≤ x
  · obtain ⟨x, hx_mem, hx_ge⟩ := hex
    have hdrop_ne : p.dropWhile (· < k) ≠ [] := by
      intro h
      rw [List.dropWhile_eq_nil_iff] at h
      have := h x hx_mem
      rw [decide_eq_true_iff] at this
      omega
    obtain ⟨hd, tl, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hhd_ge : k ≤ hd := by
      have hnot := head_dropWhile_not_lt hdrop_eq
      omega
    -- kcut = takeWhile ++ [hd], kcutLast = hd ≥ k, contradicting h
    have hkcut : kcut k p = p.takeWhile (· < k) ++ [hd] := by
      rw [kcut, hdrop_eq]
    have hlast : kcutLast k p = hd := by
      rw [kcutLast, hkcut, List.getLast?_append]
      simp
    rw [hlast] at h
    omega
  · -- No element ≥ k: all elements < k, so takeWhile = p, dropWhile = [], kcut = p
    push Not at hex
    have hdrop : p.dropWhile (· < k) = [] := by
      rw [List.dropWhile_eq_nil_iff]
      intro x hx; exact decide_eq_true_iff.mpr (hex x hx)
    have htw : p.takeWhile (· < k) = p := by
      rw [List.takeWhile_eq_self_iff]
      intro x hx; exact decide_eq_true_iff.mpr (hex x hx)
    rw [kcut, hdrop, List.append_nil, htw]

/-- `profileEqk k a b` + `kcutLast k a < k` implies `a = b`
    (k-cut = full profile, and k-cuts are equal). -/
lemma profile_eq_of_profileEqk_of_kcutLast_lt {k : ℕ} {a b : List ℕ}
    (h_eq : profileEqk k a b) (h_lt : kcutLast k a < k) : a = b := by
  have ha := kcut_eq_self_of_kcutLast_lt h_lt
  have hb := kcut_eq_self_of_kcutLast_lt (by rw [← kcutLast_eq_of_profileEqk h_eq]; exact h_lt)
  rw [profileEqk, ha, hb] at h_eq
  exact h_eq

/-- If `p` contains an element `≥ k`, then `kcutLast k p ≥ k`
    (the first `≥ k` element is the last element of the k-cut). -/
lemma kcutLast_ge_of_exists_ge {k : ℕ} {p : List ℕ}
    (h : ∃ x ∈ p, k ≤ x) : k ≤ kcutLast k p := by
  obtain ⟨x, hx_mem, hx_ge⟩ := h
  by_cases hdrop : p.dropWhile (· < k) = []
  · rw [List.dropWhile_eq_nil_iff] at hdrop
    have := hdrop x hx_mem
    rw [decide_eq_true_iff] at this
    omega
  · obtain ⟨hd, tl, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop
    have hhd_ge : k ≤ hd := by
      have hnot := head_dropWhile_not_lt hdrop_eq
      omega
    have hkcut : kcut k p = p.takeWhile (· < k) ++ [hd] := by
      rw [kcut, hdrop_eq]
    have hlast : kcutLast k p = hd := by
      rw [kcutLast, hkcut, List.getLast?_append]
      simp
    rw [hlast]; exact hhd_ge


/-- **Appending a rank `≥ k` gives `profileLEk` (hmono Gap 3: left-child case).**
    If `r ≥ k`, then `profileLEk k (p ++ [r]) p`. -/
lemma profileLEk_append_ge {k r : ℕ} {p : List ℕ} (hr : k ≤ r) :
    profileLEk k (p ++ [r]) p := by
  have hrk : decide (r < k) = false := by simp; omega
  by_cases h_drop : p.dropWhile (· < k) = []
  · -- Case 1: all elements of p are < k
    --   kcut k p = p; kcut k (p ++ [r]) = p ++ [r]; profileLT (p ++ [r]) p.
    left
    have h_all := List.dropWhile_eq_nil_iff.mp h_drop
    have h_take_p : p.takeWhile (· < k) = p := List.takeWhile_eq_self_iff.mpr h_all
    have hkcut_p : kcut k p = p := by
      unfold kcut; rw [h_drop, h_take_p]; simp
    have h_take_app : (p ++ [r]).takeWhile (· < k) = p := by
      rw [List.takeWhile_append_of_pos h_all]; simp [hrk]
    have h_drop_app : (p ++ [r]).dropWhile (· < k) = [r] := by
      rw [List.dropWhile_append_of_pos h_all]; simp [hrk]
    have hkcut_app : kcut k (p ++ [r]) = p ++ [r] := by
      unfold kcut; rw [h_take_app, h_drop_app]
    rw [hkcut_app, hkcut_p]
    change profileLT (p ++ [r]) p
    unfold profileLT
    simp [List.length_append,  List.take_length]
  · -- Case 2: p has element ≥ k, so kcut k (p ++ [r]) = kcut k p.
    right
    have h_p_eq : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
    have h_tw_neg : ¬ (p.takeWhile (· < k)).length = p.length := by
      intro h
      have h_sum : (p.takeWhile (· < k)).length + (p.dropWhile (· < k)).length = p.length := by
        rw [← List.length_append, h_p_eq]
      rw [h] at h_sum
      have h_dw : (p.dropWhile (· < k)).length = 0 := by omega
      exact h_drop (List.length_eq_zero_iff.mp h_dw)
    have h_take_app : (p ++ [r]).takeWhile (· < k) = p.takeWhile (· < k) := by
      rw [List.takeWhile_append, ite_eq_right h_tw_neg]
    have h_drop_app : (p ++ [r]).dropWhile (· < k) = p.dropWhile (· < k) ++ [r] := by
      rw [List.dropWhile_append]
      cases h : p.dropWhile (· < k) with
      | nil => exact absurd h h_drop
      | cons hd tl => simp []
    change kcut k (p ++ [r]) = kcut k p
    unfold kcut
    rw [h_take_app, h_drop_app]
    cases h : p.dropWhile (· < k) with
    | nil => exact absurd h h_drop
    | cons hd tl => simp []

/-- Appending an element `r < k` extends the k-cut's `takeWhile` block when
    the list had no boundary (cut grows by `[r]`) and leaves the cut
    unchanged otherwise (the scan stops before reaching the appended
    element). -/
lemma kcut_append_lt (k : ℕ) (r : ℕ) (p : List ℕ) (hr : r < k) :
    kcut k (p ++ [r]) =
      if p.dropWhile (· < k) = [] then kcut k p ++ [r] else kcut k p := by
  have hr1 : decide (r < k) = true := by simpa using hr
  induction p with
  | nil => simp [kcut, hr1]
  | cons x t ih =>
    rw [List.cons_append, kcut_cons]
    have hdw : (x :: t).dropWhile (· < k)
        = if x < k then t.dropWhile (· < k) else x :: t := by
      simp only [List.dropWhile_cons, decide_eq_true_eq]
    by_cases hxt : x < k
    · rw [ite_eq_left hxt, hdw, ite_eq_left hxt]
      by_cases htd : t.dropWhile (· < k) = []
      · rw [ite_eq_left htd, ih, ite_eq_left htd, kcut_cons, ite_eq_left hxt, List.cons_append]
      · rw [ite_eq_right htd, ih, ite_eq_right htd, kcut_cons, ite_eq_left hxt]
    · rw [ite_eq_right hxt, kcut_cons, ite_eq_right hxt]
      have hne : ¬ ((x :: t).dropWhile (· < k) = []) := by
        simp [hdw, ite_eq_right hxt]
      rw [ite_eq_right hne]

/-- Appending an element `r < k` never worsens the k-cut: either the cut
    grows by `[r]` (longer = better on the shared prefix) or the cut is
    unchanged (the appended element sits past the boundary).  The visit-case
    counterpart of `profileLEk_append_ge`. -/
lemma profileLEk_append_lt {k r : ℕ} {p : List ℕ} (hr : r < k) :
    profileLEk k (p ++ [r]) p := by
  simp only [profileLEk]
  rw [kcut_append_lt k r p hr]
  by_cases hd : p.dropWhile (· < k) = []
  · left
    simp only [profileLT]
    rw [ite_eq_left hd]
    rw [List.length_append, List.length_singleton, min_eq_right (Nat.le_succ _),
      List.take_append, Nat.sub_self, List.take_zero, List.append_nil]
    right
    exact ⟨rfl, by simp⟩
  · right
    simp [hd]


end LeanNbadet.Determinize.Soundness
