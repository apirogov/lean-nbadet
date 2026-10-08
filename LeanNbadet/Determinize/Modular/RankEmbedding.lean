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

This module proves the relabel-invariance of the base pipeline, so the
terminal tuple of a modular macro-state can reuse the base proofs (see
`PLAN.md`, WP-MOD M5, Layers 0–3).

## Contents
- `List.minD_map_of_monoOn` / `List.minD_cons_map_of_monoOn`: rank
  consolidation commutes with a relabeling strictly increasing on the ranks
  present.
- `PreEntry.relabel` / `PruneWalkResult.relabel`: rank-only relabeling.
- `pruneWalk_relabel`: `pruneWalk` is equivariant under rank relabeling.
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
lemma foldl_min_map_of_monoOn {d : ℕ} {l : List ℕ} {φ : ℕ → ℕ}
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

/-- `minD` of a cons after relabeling: the consolidated rank maps. -/
lemma List.minD_cons_map_of_monoOn {h : ℕ} {trailing : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ h :: trailing, ∀ b ∈ h :: trailing, a < b → φ a < φ b) :
    (φ h :: trailing.map φ).minD (φ h) = φ ((h :: trailing).minD h) := by
  change (trailing.map φ).foldl (fun a b => if a ≤ b then a else b) (φ h)
      = φ (trailing.foldl (fun a b => if a ≤ b then a else b) h)
  exact foldl_min_map_of_monoOn hmono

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

namespace PruneWalkResult

/-- Relabel every rank occurring in a walk result. -/
def relabel (φ : ℕ → ℕ) (r : PruneWalkResult Q) : PruneWalkResult Q where
  sliceRev := r.sliceRev.map (PreEntry.relabel φ)
  ranksAtEmpty := r.ranksAtEmpty.map φ
  imgAlphaHat := r.imgAlphaHat.map φ

@[simp] lemma relabel_sliceRev (φ : ℕ → ℕ) (r : PruneWalkResult Q) :
    (r.relabel φ).sliceRev = r.sliceRev.map (PreEntry.relabel φ) := rfl

@[simp] lemma relabel_ranksAtEmpty (φ : ℕ → ℕ) (r : PruneWalkResult Q) :
    (r.relabel φ).ranksAtEmpty = r.ranksAtEmpty.map φ := rfl

@[simp] lemma relabel_imgAlphaHat (φ : ℕ → ℕ) (r : PruneWalkResult Q) :
    (r.relabel φ).imgAlphaHat = r.imgAlphaHat.map φ := rfl

end PruneWalkResult

/-- **`pruneWalk` is equivariant under rank relabeling**: mapping the ranks of
    the input, held entry and trailing list maps every emitted rank, while the
    sliced sets are untouched.  `R` bounds the ranks in play (it must contain
    every rank of `ps`, `held` and `trailing`); `φ` is strictly increasing
    on `R`. -/
lemma pruneWalk_relabel (ps : PreSlice Q) (held : Option (PreEntry Q))
    (trailing : List ℕ) (acc : PruneWalkResult Q) (R : List ℕ) (φ : ℕ → ℕ)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hps : ∀ e ∈ ps, e.r ∈ R) (hheld : ∀ h, held = some h → h.r ∈ R)
    (htrail : ∀ t ∈ trailing, t ∈ R)
    (hmono : ∀ a ∈ R, ∀ b ∈ R, a < b → φ a < φ b) :
    pruneWalk (ps.map (PreEntry.relabel φ)) (held.map (PreEntry.relabel φ))
        (trailing.map φ) (acc.relabel φ)
      = (pruneWalk ps held trailing acc).relabel φ := by
  revert hps hheld htrail held trailing acc
  induction ps with
  | nil =>
    intro held trailing acc hps hheld htrail
    cases held with
    | none => rfl
    | some h =>
      have hmem : ∀ a, a ∈ h.r :: trailing → a ∈ R := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hheld h rfl
        · exact htrail a ha
      have hrank := List.minD_cons_map_of_monoOn (h := h.r) (trailing := trailing) (φ := φ)
        (fun a ha b hb hab => hmono a (hmem a ha) b (hmem b hb) hab)
      simp only [List.map_nil, pruneWalk, Option.map_some, PruneWalkResult.relabel,
        PreEntry.relabel_s, PreEntry.relabel_r]
      rw [hrank]
      rfl
  | cons e rest ih =>
    intro held trailing acc hps hheld htrail
    have heR : e.r ∈ R := hps e List.mem_cons_self
    have hps_rest : ∀ e' ∈ rest, e'.r ∈ R :=
      fun e' he' => hps e' (List.mem_cons_of_mem e he')
    have hmem : ∀ a, a ∈ e.r :: trailing → a ∈ R := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact heR
      · exact htrail a ha
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [List.map_cons, PreEntry.relabel_s, pruneWalk, hne, ite_true,
          Option.map_none, PruneWalkResult.relabel]
        exact ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
          hps_rest (fun h hh => by cases hh; exact heR) (by simp)
      | some h =>
        have hmem_h : ∀ a, a ∈ h.r :: trailing → a ∈ R := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hheld h rfl
          · exact htrail a ha
        have hrank := List.minD_cons_map_of_monoOn (h := h.r) (trailing := trailing) (φ := φ)
          (fun a ha b hb hab => hmono a (hmem_h a ha) b (hmem_h b hb) hab)
        simp only [List.map_cons, PreEntry.relabel_s, PreEntry.relabel_r, pruneWalk, hne,
          ite_true, Option.map_some, PruneWalkResult.relabel]
        rw [hrank]
        exact ih (some e) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat }
          hps_rest (fun h' hh => by cases hh; exact heR) (by simp)
    · simp only [List.map_cons, PreEntry.relabel_s, pruneWalk, hne, ite_false,
        PruneWalkResult.relabel]
      exact ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat }
        hps_rest hheld (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact heR
          · exact htrail t ht')

/-- **`prune`'s slice is equivariant under rank relabeling** (the sets are
    untouched, only the rank values are mapped). -/
lemma prune_slice_relabel (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b) :
    (prune (ps.map (PreEntry.relabel φ))).slice
      = (prune ps).slice.map (PreEntry.relabel φ) := by
  have hw := pruneWalk_relabel ps none [] ⟨[], [], []⟩ (ps.map (·.r)) φ
    (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩)
    (by intro h hh; cases hh) (by simp) hmono
  simp only [PruneWalkResult.relabel, List.map_nil, Option.map_none] at hw
  rw [prune_slice, prune_slice, hw, List.map_reverse]

end LeanNbadet.Determinize
