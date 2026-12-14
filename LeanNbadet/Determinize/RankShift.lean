/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Attr.Core

/-!
# Rank shifting and list-filter primitives

The dense rank shift used by `normalize`, independent of the modular
construction, including the drop-past-a-missing-rank bound used by the generic
heuristic engine.
-/

@[expose] public section

namespace LeanNbadet.Determinize

/-- Number of entries of `ranks` strictly below `r`. -/
def rankShift (ranks : List ℕ) (r : ℕ) : ℕ :=
  (ranks.filter fun x => decide (x < r)).length

/-- **`rankShift` drops by one past a missing rank:** if `k < r` and `k` is
    absent from the (nodup) rank list, then `rankShift ranks r ≤ r - 1`
    (the present ranks `< r` inject into `{0,…,r-1} \ {k}`). -/
lemma rankShift_le_pred_of_missing {ranks : List ℕ} {k r : ℕ}
    (hnd : ranks.Nodup) (hklt : k < r) (hkmiss : k ∉ ranks) :
    rankShift ranks r ≤ r - 1 := by
  unfold rankShift
  set l := ranks.filter (fun x => decide (x < r)) with hl
  have hndl : l.Nodup := hnd.filter _
  have hsub : l.toFinset ⊆ (Finset.Iio r).erase k := by
    intro x hx
    rw [List.mem_toFinset, hl, List.mem_filter] at hx
    simp only [decide_eq_true_iff] at hx
    rw [Finset.mem_erase, Finset.mem_Iio]
    exact ⟨fun hxk => hkmiss (hxk ▸ hx.1), hx.2⟩
  rw [← List.toFinset_card_of_nodup hndl]
  calc (ranks.filter (fun x => decide (x < r))).toFinset.card
      ≤ ((Finset.Iio r).erase k).card := Finset.card_le_card hsub
    _ = (Finset.Iio r).card - 1 := Finset.card_erase_of_mem (Finset.mem_Iio.mpr hklt)
    _ = r - 1 := by simp

/-- Filtering is monotone in the predicate. -/
lemma filter_length_mono {p q : ℕ → Bool} (h : ∀ x, p x = true → q x = true)
    (l : List ℕ) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h a hp),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hq]
        exact ih

/-- A present element satisfying the predicate contributes at least one. -/
lemma filter_length_pos_of_mem {p : ℕ → Bool} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l) (hp : p x = true) : 1 ≤ (l.filter p).length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [List.filter_cons_of_pos hp, List.length_cons]; omega
    · by_cases ha : p a = true
      · rw [List.filter_cons_of_pos ha, List.length_cons]
        have := ih hx
        omega
      · rw [List.filter_cons_of_neg ha]
        exact ih hx

/-- Filter lengths split along a disjoint union of predicates. -/
lemma filter_or_length {p q : ℕ → Bool} {l : List ℕ}
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length
      = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := hdisj a
    by_cases hp : p a = true
    · have hq : q a = false := by
        by_contra hq
        exact h ⟨hp, by simpa using hq⟩
      rw [List.filter_cons_of_pos (by simp [hp, hq]), List.filter_cons_of_pos hp,
        List.filter_cons_of_neg (by simp [hq])]
      simp only [List.length_cons]
      rw [ih]
      omega
    · by_cases hq : q a = true
      · rw [List.filter_cons_of_pos (by simp [hp, hq]),
          List.filter_cons_of_neg hp, List.filter_cons_of_pos hq]
        simp only [List.length_cons]
        rw [ih]
        omega
      · rw [List.filter_cons_of_neg (by simp [hp, hq]),
          List.filter_cons_of_neg hp, List.filter_cons_of_neg hq]
        exact ih

end LeanNbadet.Determinize
