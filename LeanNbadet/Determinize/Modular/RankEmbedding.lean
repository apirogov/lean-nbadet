/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline

/-!
# Rank relabeling (WP-MOD M5, Layer 0)

The base pipeline (`step` → `prune` → `merge` → `normalize`) uses ranks only
through *order* facts: injectivity, "fresh left-child ranks are above all old
ranks", and the order-preserving dense rerank of `normalize`.  The modular
construction reallocates ranks (dense per-tuple blocks, then the global
order-preserving `rankShift`), which is exactly such an order embedding.

This module starts the relabel-invariance library: statements of the base
pipeline are invariant under a strictly increasing relabeling of the ranks,
so the terminal tuple of a modular macro-state can reuse the base proofs (see
`PLAN.md`, WP-MOD M5, Layers 0–3).

## Contents
- `List.minD_map_of_monoOn`: `minD` (rank consolidation in `pruneWalk`)
  commutes with a relabeling that is strictly increasing on the ranks present.
-/

@[expose] public section

namespace LeanNbadet.Determinize

/-- A relabeling that is strictly increasing on the elements of `d :: l` is
    monotone there. -/
private lemma le_of_monoOn {d : ℕ} {l : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ d :: l, ∀ b ∈ d :: l, a < b → φ a < φ b) :
    ∀ a ∈ d :: l, ∀ b ∈ d :: l, a ≤ b → φ a ≤ φ b := by
  intro a ha b hb hab
  rcases lt_or_eq_of_le hab with h | h
  · exact le_of_lt (hmono a ha b hb h)
  · exact le_of_eq (congrArg φ h)

/-- `List.foldl min` commutes with a relabeling that is strictly increasing on
    the elements of `d :: l`. -/
private lemma foldl_min_map_of_monoOn {d : ℕ} {l : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ d :: l, ∀ b ∈ d :: l, a < b → φ a < φ b) :
    (l.map φ).foldl (fun a b => if a ≤ b then a else b) (φ d)
      = φ (l.foldl (fun a b => if a ≤ b then a else b) d) := by
  revert d
  induction l with
  | nil => intro d _; rfl
  | cons x xs ih =>
    intro d hmono
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hle := le_of_monoOn hmono
    have hsub : ∀ a, a ∈ d :: xs → a ∈ d :: x :: xs := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem d (List.mem_cons_of_mem x ha)
    by_cases hdx : d ≤ x
    · have hφ : φ d ≤ φ x := hle d (List.mem_cons_self ..) x (by simp) hdx
      simp only [hdx, hφ]
      exact ih (d := d) (fun a ha b hb hab => hmono a (hsub a ha) b (hsub b hb) hab)
    · have hlt : x < d := not_le.mp hdx
      have hφ : ¬ φ d ≤ φ x :=
        not_le_of_gt (hmono x (by simp) d (List.mem_cons_self ..) hlt)
      simp only [hdx, hφ]
      exact ih (d := x) (fun a ha b hb hab =>
        hmono a (List.mem_cons_of_mem d ha) b (List.mem_cons_of_mem d hb) hab)

/-- `List.minD` commutes with a relabeling `φ` that is strictly increasing on
    the ranks of `d :: l` (rank consolidation in `pruneWalk` is order-only). -/
lemma List.minD_map_of_monoOn {d : ℕ} {l : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ d :: l, ∀ b ∈ d :: l, a < b → φ a < φ b) :
    (l.map φ).minD (φ d) = φ (l.minD d) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    exact foldl_min_map_of_monoOn (d := x)
      (fun a ha b hb hab =>
        hmono a (List.mem_cons_of_mem d ha) b (List.mem_cons_of_mem d hb) hab)

namespace PreEntry

/-- Relabel the rank of a pre-slice entry; the set is untouched. -/
def relabel (φ : ℕ → ℕ) (e : PreEntry Q) : PreEntry Q :=
  ⟨e.s, φ e.r⟩

@[simp] lemma relabel_s (φ : ℕ → ℕ) (e : PreEntry Q) : (e.relabel φ).s = e.s := rfl

@[simp] lemma relabel_r (φ : ℕ → ℕ) (e : PreEntry Q) : (e.relabel φ).r = φ e.r := rfl

/-- Relabeling commutes with taking the rank list. -/
lemma relabel_ranks (φ : ℕ → ℕ) (ps : PreSlice Q) :
    (ps.map (relabel φ)).map (·.r) = ps.map (fun e => φ e.r) := by
  induction ps with
  | nil => rfl
  | cons e es ih => simp [ih]

end PreEntry

end LeanNbadet.Determinize
