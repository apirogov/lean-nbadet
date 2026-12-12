/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Profile.Kcut

/-!
# Profile theory: the "better-than" ordering (det:1357–1363)

## Contents
- `profileLT`: lex order on the common prefix, longer-on-ties better.
- `profileLEk`, `profileEqk`: the k-cut versions of the ordering.
- Basic laws: singletons, cons, the k-cut head, and the `List.Lex` bridge.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness


/-! ## The "better-than" ordering (det:1357–1363) -/

/-- `a ≺ b`: profile `a` is "better" (smaller position) than `b`.
    Thesis (det:1358–1360): lex order on the common prefix, with longer being
    better on ties (a strict prefix is WORSE, not better).

    By lem:rp_idx (det:1367–1372): `idx(p) < idx(q) ↔ rp(p) ≺ rp(q)`. -/
def profileLT (a b : List ℕ) : Prop :=
  let m := min a.length b.length
  a.take m < b.take m ∨ (a.take m = b.take m ∧ a.length > b.length)

/-- `a ≼_k b`: comparing k-cuts. `a ≤_k b` iff `cut_k(a) ≺ cut_k(b)` or
    `cut_k(a) = cut_k(b)`. -/
def profileLEk (k : ℕ) (a b : List ℕ) : Prop :=
  profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b

/-- `a =_k b`: k-cuts are equal. -/
def profileEqk (k : ℕ) (a b : List ℕ) : Prop :=
  kcut k a = kcut k b

/-- `kcut k [x] = [x]` for any `x` (singleton k-cut is always the singleton). -/
lemma kcut_singleton (k x : ℕ) : kcut k [x] = [x] := by
  simp only [kcut, List.takeWhile_cons, List.dropWhile_cons]
  by_cases hxk : decide (x < k)
  · -- x < k: takeWhile = [x], dropWhile = [] → [x] ++ [] = [x]
    simp [hxk, List.append_nil]
  · -- x ≥ k: takeWhile = [], dropWhile = [x] → [] ++ [x] = [x]
    simp [hxk, List.nil_append]


/-- `profileLT [a] [b] ↔ a < b` (lex order on singletons is just `<`). -/
lemma profileLT_singleton {a b : ℕ} : profileLT [a] [b] ↔ a < b := by
  unfold profileLT
  simp only [List.length_singleton, Nat.min_self]
  constructor
  · rintro (hlt | ⟨heq, hlen⟩)
    · exact (List.lex_singleton_iff _ _).mp hlt
    · omega
  · intro hlt
    left
    exact (List.lex_singleton_iff _ _).mpr hlt


/-- The k-cut of a cons-list: the head either extends the `takeWhile` block
    (when `< k`) or IS the inclusive boundary (when `≥ k`). -/
lemma kcut_cons (k : ℕ) (x : ℕ) (p : List ℕ) :
    kcut k (x :: p) = if x < k then x :: kcut k p else [x] := by
  unfold kcut
  simp only [List.takeWhile_cons, List.dropWhile_cons, decide_eq_true_eq]
  by_cases hx : x < k
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, List.cons_append]
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
    simp

/-- The head of the k-cut equals the head of the list (for nonempty lists):
    the first element survives either into `takeWhile` or into the boundary. -/
lemma kcut_head {k : ℕ} {A : List ℕ} (hA : A ≠ []) :
    (kcut k A).head? = A.head? := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a rest =>
    change (kcut k (a :: rest)).head? = some a
    unfold kcut
    by_cases hk : decide (a < k) = true
    · simp only [List.takeWhile_cons,  List.dropWhile_cons, hk]
      cases hdw : rest.dropWhile (· < k) with
      | nil => simp
      | cons b t => simp
    · have hnot : ¬ decide (a < k) := by omega
      have hd : decide (a < k) = false := by simp [hnot]
      simp only [List.takeWhile_cons,  List.dropWhile_cons, hd]
      simp

/-- The k-cut of a nonempty list is nonempty. -/
lemma kcut_ne_nil_of_ne_nil {k : ℕ} {A : List ℕ} (hA : A ≠ []) : kcut k A ≠ [] := by
  cases hkc : kcut k A with
  | nil =>
    exfalso
    have h_head := kcut_head (k := k) (A := A) hA
    rw [hkc] at h_head
    cases A with
    | nil => exact hA rfl
    | cons a t => simp at h_head
  | cons a t => exact List.cons_ne_nil a t



/-- `profileLEk` is invariant under replacing the left profile by an equal list. -/
lemma profileLEk_congr_left {k : ℕ} {a a' b : List ℕ} (h : a = a')
    (hle : profileLEk k a b) : profileLEk k a' b := by
  rw [h] at hle
  exact hle

end LeanNbadet.Determinize.Soundness
