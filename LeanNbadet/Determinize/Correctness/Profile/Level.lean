/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Profile.Boundaries

/-!
# Profile theory: the level-passing lemma (room-bound analysis)

## Contents
- `takeWhile_eq_take_self`, `takeWhile_stop`, `takeWhile_prefix_of_le`.
- `kcut_struct` and the `match`/`drop` shape lemmas for the room bound.

Thesis: room-bound level passing (det:1508–1516).
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

/-! ## The level-passing lemma (room-bound analysis) -/

/-- **The takeWhile block is the take of its own length:** `p.take n` with
    `n := (p.takeWhile (· < k)).length` equals the takeWhile block. -/
lemma takeWhile_eq_take_self (k : ℕ) (p : List ℕ) :
    p.takeWhile (· < k) = p.take ((p.takeWhile (· < k)).length) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    by_cases hx : x < k
    · have h1 : (x :: p).takeWhile (· < k) = x :: p.takeWhile (· < k) := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
        exact ite_eq_left trivial
      have h2 : ((x :: p).takeWhile (· < k)).length
          = (p.takeWhile (· < k)).length + 1 := by
        rw [h1]; rfl
      rw [h2, h1]
      change x :: p.takeWhile (· < k)
          = x :: p.take ((p.takeWhile (· < k)).length)
      exact congrArg (fun l => x :: l) ih
    · have h1 : (x :: p).takeWhile (· < k) = [] := by
        simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr hx]
        exact ite_eq_right Bool.false_ne_true
      rw [h1]
      rfl

/-- **The takeWhile stops at its length:** if the k-block of `p` is shorter
    than `p` itself, then the entry of `p` at the block's length is NOT
    `< k` (it is the first ≥ k entry — the boundary that stopped the
    block). -/
lemma takeWhile_stop (k : ℕ) (p : List ℕ)
    (hlen : (p.takeWhile (· < k)).length < p.length) :
    ¬ (p[(p.takeWhile (· < k)).length] < k) := by
  induction p with
  | nil => simp at hlen
  | cons x p ih =>
    by_cases hx : x < k
    · intro hcon
      have htw : (x :: p).takeWhile (· < k) = x :: p.takeWhile (· < k) := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
        exact ite_eq_left trivial
      have hidx : ((x :: p).takeWhile (· < k)).length
          = (p.takeWhile (· < k)).length + 1 := by
        rw [htw]; rfl
      have hmem_lt : (p.takeWhile (· < k)).length < p.length := by
        have h2 := hlen
        rw [hidx] at h2
        have h3 : (x :: p).length = p.length + 1 := rfl
        omega
      -- hcon's value, abstracted through the proof-free ?-form
      obtain ⟨v, hv, hvlt⟩ : ∃ v : ℕ,
          (x :: p)[((x :: p).takeWhile (· < k)).length]? = some v ∧ v < k :=
        ⟨(x :: p)[((x :: p).takeWhile (· < k)).length],
          List.getElem?_eq_getElem hlen, hcon⟩
      have hv2 : p[(p.takeWhile (· < k)).length]? = some v := by
        have h1 : (x :: p)[((x :: p).takeWhile (· < k)).length]?
            = (x :: p)[(p.takeWhile (· < k)).length + 1]? := by rw [hidx]
        rw [h1, List.getElem?_cons_succ] at hv
        exact hv
      have hp : p[(p.takeWhile (· < k)).length] < k := by
        have h := List.getElem?_eq_getElem (i := (p.takeWhile (· < k)).length)
          (h := hmem_lt)
        rw [hv2] at h
        have heq : v = p[(p.takeWhile (· < k)).length] := by
          rw [Option.some.injEq] at h
          exact h
        exact heq ▸ hvlt
      exact ih hmem_lt hp
    · intro hcon
      have htw : (x :: p).takeWhile (· < k) = [] := by
        simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr hx]
        exact ite_eq_right Bool.false_ne_true
      have hidx0 : ((x :: p).takeWhile (· < k)).length = 0 := by
        rw [htw]; rfl
      obtain ⟨v, hv, hvlt⟩ : ∃ v : ℕ,
          (x :: p)[((x :: p).takeWhile (· < k)).length]? = some v ∧ v < k :=
        ⟨(x :: p)[((x :: p).takeWhile (· < k)).length],
          List.getElem?_eq_getElem hlen, hcon⟩
      rw [hidx0, List.getElem?_cons_zero] at hv
      exact hx (by
        have hxv : x = v := by rw [Option.some.injEq] at hv; exact hv
        rw [hxv]
        exact hvlt)


/-- **The takeWhile blocks are prefix-monotone in the cut level:** for
    `k ≤ k'`, the k-block of `p` is a prefix of the k'-block (the k'-block
    only extends further right). -/
lemma takeWhile_prefix_of_le (k k' : ℕ) (p : List ℕ) (h : k ≤ k') :
    p.takeWhile (· < k) <+: p.takeWhile (· < k') := by
  induction p with
  | nil => exact List.nil_prefix
  | cons x p ih =>
    rcases Nat.lt_or_ge x k with hx | hx
    · have hxk' : x < k' := Nat.lt_of_lt_of_le hx h
      have h1 : (x :: p).takeWhile (· < k) = x :: p.takeWhile (· < k) := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
        exact ite_eq_left trivial
      have h2 : (x :: p).takeWhile (· < k') = x :: p.takeWhile (· < k') := by
        simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hxk']
        exact ite_eq_left trivial
      rw [h1, h2]
      obtain ⟨t, ht⟩ := ih
      exact ⟨t, congrArg (fun l => x :: l) ht⟩
    · have h1 : (x :: p).takeWhile (· < k) = [] := by
        simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr
          (Nat.not_lt.mpr hx)]
        exact ite_eq_right Bool.false_ne_true
      rw [h1]
      exact List.nil_prefix



/-- **The cut-structure fact (the assembly's uniform transport):** the k-cut
    of `p` is `p.take n ++ [p[n]]` where `n := (p.takeWhile (· < k)).length`
    (when `n < |p|`), and `kcut k p = p` (when `n = |p|`; all entries < k).
    The cut position n is the first ≥ k index, and the boundary value is
    `p[n]` itself — carried from `takeWhile_stop`. -/
lemma kcut_struct (k : ℕ) (p : List ℕ) :
    kcut k p = p.take ((p.takeWhile (· < k)).length)
      ++ (match p.drop ((p.takeWhile (· < k)).length) with
          | [] => [] | h :: _ => [h]) := by
  have key : ∀ q : List ℕ, q.drop ((q.takeWhile (fun x => decide (x < k))).length)
      = q.dropWhile (fun x => decide (x < k)) := by
    intro q
    induction q with
    | nil => simp [List.dropWhile]
    | cons x q ih =>
      by_cases hx : x < k
      · have htw : (x :: q).takeWhile (fun z => decide (z < k))
            = x :: q.takeWhile (fun z => decide (z < k)) := by
          simp only [List.takeWhile_cons, decide_eq_true_iff.mpr hx]
          exact ite_eq_left trivial
        have hlen : ((x :: q).takeWhile (fun z => decide (z < k))).length
            = (q.takeWhile (fun z => decide (z < k))).length + 1 := by
          rw [htw]; rfl
        have hdw : (x :: q).dropWhile (fun z => decide (z < k))
            = q.dropWhile (fun z => decide (z < k)) := by
          simp only [List.dropWhile_cons, decide_eq_true_iff.mpr hx]
          exact ite_eq_left trivial
        rw [hlen, hdw]
        change q.drop ((q.takeWhile (fun z => decide (z < k))).length)
            = q.dropWhile (fun z => decide (z < k))
        exact ih
      · have htw : (x :: q).takeWhile (fun z => decide (z < k)) = [] := by
          simp only [List.takeWhile_cons, decide_eq_false_iff_not.mpr hx,
            ite_eq_right Bool.false_ne_true]
        have hlen : ((x :: q).takeWhile (fun z => decide (z < k))).length = 0 := by
          rw [htw]; rfl
        have hdw : (x :: q).dropWhile (fun z => decide (z < k)) = x :: q := by
          simp only [List.dropWhile_cons, decide_eq_false_iff_not.mpr hx,
            ite_eq_right Bool.false_ne_true]
        rw [hlen, hdw]
        rfl
  have hdropn := key p
  unfold kcut
  rw [hdropn]
  conv_lhs => rw [takeWhile_eq_take_self]
  rfl


/-- **The match-term length bound:** the tail-piece of the k-cut structure
    (the `match ... with | [] => [] | h :: _ => [h]` term) has length
    ≤ 1. -/
lemma match_length_le_one (n : ℕ) (p : List ℕ) :
    (match p.drop n with
    | [] => [] | h :: _ => [h]).length ≤ 1 := by
  cases hd : p.drop n with
  | nil => simp
  | cons h t => simp

/-- **The match-term's emptiness characterization:** the tail-piece is
    empty iff `n ≥ |p|` (the drop is empty exactly then). -/
lemma match_nil_iff (n : ℕ) (p : List ℕ) :
    (match p.drop n with
    | [] => [] | h :: _ => [h]) = [] ↔ p.drop n = [] := by
  constructor
  · intro h
    by_cases hcon : p.drop n = []
    · exact hcon
    · obtain ⟨c, t, hd'⟩ := List.exists_cons_of_ne_nil hcon
      rw [hd'] at h
      simp at h
  · intro h
    rw [h]

/-- **The drop-emptiness bound:** `p.drop n = []` iff `n ≥ |p|`. -/
lemma drop_nil_iff_le (n : ℕ) (p : List ℕ) :
    p.drop n = [] ↔ n ≥ p.length := by
  constructor
  · intro h
    rcases Nat.lt_or_ge n p.length with hlt | hge
    · have h1 : (p.drop n).length = p.length - n := by rw [List.length_drop]
      have h2 : (p.drop n).length = 0 := by rw [h]; rfl
      have h3 : 0 < p.length - n := by omega
      omega
    · exact hge
  · intro h
    exact List.drop_eq_nil_of_le h

end LeanNbadet.Determinize.Soundness
