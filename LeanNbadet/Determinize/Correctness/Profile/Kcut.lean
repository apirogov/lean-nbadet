/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.List.TakeWhile

/-!
# Profile theory: the k-cut (det:1397–1398)

The cut prefix `kcut` (up to and including the first rank `≥ k`), its boundary
rank `kcutLast`, prefix-monotonicity in the cut level, and the `List.drop`
helpers used by the lex-order development.  Pure list theory: no dependency on
the rank tree or the transition pipeline.

## Contents
- `kcut`, `kcutLast` and their basic laws (`kcut_subset_self`,
  `kcutLast_le_of_forall_le`, `kcutLast_eq_mem`).
- `kcut_prefix_of_le` (thesis step 2, det:1489–1491).
- `List.drop_append_eq`, `List.drop_pairwise`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness


/-! ## The k-cut (det:1397–1398) -/

/-- The **k-cut** of a rank-profile: the prefix up to and including the first
    rank ≥ k. If no rank ≥ k, returns the whole profile.

    Thesis (det:1397): `cut_k(a₁…aₙ) := a₁…aᵢ` with `i := min({n} ∪ {i | aᵢ ≥ k})`.

    Examples: `cut₂([1,2,4]) = [1,2]`, `cut₃([1,2,4]) = [1,2,4]`, `cut₁([1]) = [1]`. -/
def kcut (k : ℕ) (p : List ℕ) : List ℕ :=
  p.takeWhile (· < k) ++
    (match p.dropWhile (· < k) with
     | [] => []
     | h :: _ => [h])

/-- The last rank in the k-cut (= the rank at the cut boundary).
    Thesis (det:1443): `mᵢ := max cᵢ`. -/
def kcutLast (k : ℕ) (p : List ℕ) : ℕ :=
  (kcut k p).getLast?.getD 0

/-- **The k-cut is prefix-monotone in the cut level** (thesis
    det:1489–1491 deduction): for `k <= k'`, `kcut k p` is a prefix of
    `kcut k' p`.  Unconditional: the `takeWhile` block only grows with the
    level, and the inclusive boundary (the first rank `>= k`) either falls
    inside the larger block or coincides with the `k'`-boundary. -/
lemma kcut_prefix_of_le (k k' : ℕ) (p : List ℕ) (h : k ≤ k') :
    kcut k p <+: kcut k' p := by
  induction p with
  | nil => simp [kcut]
  | cons a p ih =>
    rcases Nat.lt_or_ge a k with hak | hak
    · have hak' : a < k' := Nat.lt_of_lt_of_le hak h
      have h1 : kcut k (a :: p) = a :: kcut k p := by
        simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
          decide_eq_true_iff.mpr hak]
        cases hd : p.dropWhile (· < k) with
        | nil => simp []
        | cons b t => simp []
      have h2 : kcut k' (a :: p) = a :: kcut k' p := by
        simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
          decide_eq_true_iff.mpr hak']
        cases hd : p.dropWhile (· < k') with
        | nil => simp []
        | cons b t => simp []
      rw [h1, h2]
      obtain ⟨t, ht⟩ := ih
      exact ⟨t, by simp [ht, List.cons_append]⟩
    · have hka : k ≤ a := hak
      rcases Nat.lt_or_ge a k' with hak' | hak'
      · -- k ≤ a < k': the k-cut stops at a (just [a]), the k'-cut continues
        have h1 : kcut k (a :: p) = [a] := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hka)]
          simp
        have h2 : kcut k' (a :: p) = a :: kcut k' p := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_true_iff.mpr hak']
          cases hd : p.dropWhile (· < k') with
          | nil => simp []
          | cons b t => simp []
        rw [h1, h2]
        exact ⟨kcut k' p, rfl⟩
      · -- k' ≤ a: both cuts stop at a
        have h1 : kcut k (a :: p) = [a] := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hka)]
          simp
        have h2 : kcut k' (a :: p) = [a] := by
          simp only [kcut, List.takeWhile_cons, List.dropWhile_cons,
            decide_eq_false_iff_not.mpr (Nat.not_lt.mpr hak')]
          simp
        rw [h1, h2]

/-- The k-cut is a sublist of the profile. -/
lemma kcut_subset_self (k : ℕ) (p : List ℕ) : ∀ x ∈ kcut k p, x ∈ p := by
  intro x hx
  unfold kcut at hx
  have hsplit : p.takeWhile (· < k) ++ p.dropWhile (· < k) = p := by simp
  rcases List.mem_append.mp hx with hm | hm
  · rw [← hsplit]
    exact List.mem_append.mpr (Or.inl hm)
  · have hmem : x ∈ p.dropWhile (· < k) := by
      cases hd : p.dropWhile (· < k) with
      | nil => rw [hd] at hm; simp at hm
      | cons h t =>
        rw [hd] at hm
        simp only [List.mem_singleton] at hm
        obtain ⟨rfl⟩ := hm
        exact List.mem_cons_self
    rw [← hsplit]
    exact List.mem_append.mpr (Or.inr hmem)

/-- The k-cut's boundary rank is bounded by any bound for the whole profile. -/
lemma kcutLast_le_of_forall_le {k : ℕ} {p : List ℕ} (r : ℕ)
    (hr : ∀ x ∈ p, x ≤ r) : kcutLast k p ≤ r := by
  unfold kcutLast
  cases hgl : (kcut k p).getLast? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact hr x (kcut_subset_self k p x (List.mem_of_getLast? hgl))

/-- Dropping a prefix preserves `Pairwise`. -/
theorem List.drop_pairwise {α : Type*} {R : α → α → Prop} :
    ∀ (n : ℕ) (l : List α), l.Pairwise R → (l.drop n).Pairwise R := by
  intro n
  induction n with
  | zero => intro l h; simpa using h
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact List.Pairwise.nil
    | cons a t =>
      change (t.drop n).Pairwise R
      cases h with
      | cons _ htail => exact ih t htail

end LeanNbadet.Determinize.Soundness
