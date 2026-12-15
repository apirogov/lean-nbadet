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
- `kcutLast` boundary facts and the dropWhile head lemma.
- Cons/append laws for `profileLEk` (`profileLEk_append_ge`,
  `profileLEk_append_lt`).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness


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


end LeanNbadet.Determinize.Soundness
