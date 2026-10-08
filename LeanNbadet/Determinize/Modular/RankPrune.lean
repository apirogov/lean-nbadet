/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition

/-!
# Rank relabeling through `prune` (WP-MOD M5, Layer 0)

Continuation of `Modular/RankEmbedding.lean`: the signal data of `prune`
(`green`, `red`, `domRank`, and priority parity) is equivariant under a rank
relabeling that is strictly increasing on the ranks of the pre-slice.  This is
the second Layer-0 brick: the terminal tuple of a modular macro-state can run
the base `prune` reasoning on relabeled ranks.

## Contents
- `eq_of_monoOn`: a strictly increasing relabeling is injective on a list.
- `mem_filter_map_iff` / `mem_filter_notMem_map_iff`: filter membership under
  a relabeling.
- `prune_green_relabel`, `prune_red_relabel`: the signal sets are the images
  of the base signal sets.
-/

@[expose] public section

namespace LeanNbadet.Determinize

/-- A relabeling strictly increasing on the elements of a list is injective
    there. -/
lemma eq_of_monoOn {R : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ R, ∀ b ∈ R, a < b → φ a < φ b)
    {a b : ℕ} (ha : a ∈ R) (hb : b ∈ R) (h : φ a = φ b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (hmono a ha b hb hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (hmono b hb a ha hgt))

/-- **Filter membership under relabeling**: `x` occurs in the relabeled
    `green`-style filter iff it is the image of a base-filter element. -/
lemma mem_filter_map_iff {l m : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ l ++ m, ∀ b ∈ l ++ m, a < b → φ a < φ b) (x : ℕ) :
    x ∈ (l.map φ).filter (fun y => decide (y ∈ m.map φ))
      ↔ ∃ y ∈ l.filter (fun y => decide (y ∈ m)), φ y = x := by
  constructor
  · intro hx
    rw [List.mem_filter] at hx
    obtain ⟨hxl, hxm⟩ := hx
    obtain ⟨y, hyl, hyx⟩ := List.mem_map.mp hxl
    have hym : y ∈ m := by
      have hxm' : x ∈ m.map φ := of_decide_eq_true hxm
      obtain ⟨z, hzm, hzx⟩ := List.mem_map.mp hxm'
      have hzy : z = y := eq_of_monoOn hmono
        (List.mem_append_right _ hzm) (List.mem_append_left _ hyl) (hzx.trans hyx.symm)
      rwa [← hzy]
    refine ⟨y, ?_, hyx⟩
    rw [List.mem_filter]
    exact ⟨hyl, decide_eq_true hym⟩
  · rintro ⟨y, hy, rfl⟩
    rw [List.mem_filter] at hy
    rw [List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨y, hy.1, rfl⟩,
      decide_eq_true (List.mem_map.mpr ⟨y, of_decide_eq_true hy.2, rfl⟩)⟩

/-- **Filter complement membership under relabeling** (`red`-style). -/
lemma mem_filter_notMem_map_iff {l m : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ l ++ m, ∀ b ∈ l ++ m, a < b → φ a < φ b) (x : ℕ) :
    x ∈ (m.map φ).filter (fun y => decide (y ∉ l.map φ))
      ↔ ∃ y ∈ m.filter (fun y => decide (y ∉ l)), φ y = x := by
  constructor
  · intro hx
    rw [List.mem_filter] at hx
    obtain ⟨hxm, hxl⟩ := hx
    obtain ⟨y, hym, hyx⟩ := List.mem_map.mp hxm
    have hyl : y ∉ l := by
      intro hyl
      have : φ y ∈ l.map φ := List.mem_map.mpr ⟨y, hyl, rfl⟩
      exact (of_decide_eq_true hxl) (hyx ▸ this)
    refine ⟨y, ?_, hyx⟩
    rw [List.mem_filter]
    exact ⟨hym, decide_eq_true hyl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [List.mem_filter] at hy
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨y, hy.1, rfl⟩, decide_eq_true ?_⟩
    intro hc
    obtain ⟨z, hzl, hzy⟩ := List.mem_map.mp hc
    have hzy' : z = y := eq_of_monoOn hmono
      (List.mem_append_left _ hzl) (List.mem_append_right _ hy.1) hzy
    exact (of_decide_eq_true hy.2) (hzy' ▸ hzl)

/-- Every rank recorded at an empty position comes from the input. -/
lemma pruneWalk_ranksAtEmpty_subset (ps : PreSlice Q) (held : Option (PreEntry Q))
    (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ x ∈ (pruneWalk ps held trailing acc).ranksAtEmpty,
      x ∈ acc.ranksAtEmpty ∨ x ∈ ps.map (·.r) := by
  induction ps generalizing held trailing acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact Or.inl (by simpa [pruneWalk] using hx)
    | some e => exact Or.inl (by simpa [pruneWalk] using hx)
  | cons e rest ih =>
    have key2 : ∀ {x : ℕ}, x ∈ acc.ranksAtEmpty ∨ x ∈ rest.map (·.r) →
        x ∈ acc.ranksAtEmpty ∨ x ∈ (e :: rest).map (·.r) := by
      intro x h
      rcases h with h | h
      · exact Or.inl h
      · obtain ⟨e', he', hxe⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', List.mem_cons_of_mem e he', hxe⟩)
    have key : ∀ {x : ℕ}, x ∈ e.r :: acc.ranksAtEmpty ∨ x ∈ rest.map (·.r) →
        x ∈ acc.ranksAtEmpty ∨ x ∈ (e :: rest).map (·.r) := by
      intro x h
      rcases h with h | h
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (List.mem_map.mpr ⟨e, List.mem_cons_self, rfl⟩)
        · exact Or.inl h
      · obtain ⟨e', he', hxe⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', List.mem_cons_of_mem e he', hxe⟩)
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [pruneWalk, hne, ite_true] at hx
        exact key2 (ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)
      | some h =>
        simp only [pruneWalk, hne, ite_true] at hx
        exact key2 (ih (some e) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)
    · simp only [pruneWalk, hne, ite_false] at hx
      exact key (ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)

/-- **`prune`'s green signal is the image of the base green signal** under a
    rank relabeling strictly increasing on the input ranks. -/
lemma prune_green_relabel (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b) :
    ∀ x, x ∈ (prune (ps.map (PreEntry.relabel φ))).green
      ↔ ∃ g ∈ (prune ps).green, φ g = x := by
  have hslice := prune_slice_relabel ps φ hmono
  have hw := pruneWalk_relabel ps none [] ⟨[], [], []⟩ (ps.map (·.r)) φ
    (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩)
    (by intro h hh; cases hh) (by simp) hmono
  simp only [PruneWalkResult.relabel, List.map_nil, Option.map_none] at hw
  have hslice_map : ((prune (ps.map (PreEntry.relabel φ))).slice.map (·.r))
      = ((prune ps).slice.map (·.r)).map φ := by
    rw [hslice, PreEntry.relabel_ranks, List.map_map]
    rfl
  have hRA : (pruneWalk (ps.map (PreEntry.relabel φ)) none [] ⟨[], [], []⟩).ranksAtEmpty
      = (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty.map φ := by
    rw [hw]
  have hmem : ∀ x ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty, x ∈ ps.map (·.r) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact prune_slice_ranks_subset ps x hx
    · have h := pruneWalk_ranksAtEmpty_subset ps none [] ⟨[], [], []⟩ x hx
      simpa using h
  have hmono' : ∀ a ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty,
      ∀ b ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty, a < b → φ a < φ b :=
    fun a ha b hb hab => hmono a (hmem a ha) b (hmem b hb) hab
  intro x
  simp only [prune_green, Set.mem_ofPred_eq, hslice_map, hRA]
  exact mem_filter_map_iff hmono' x

/-- **`prune`'s red signal is the image of the base red signal** under a rank
    relabeling strictly increasing on the input ranks. -/
lemma prune_red_relabel (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b) :
    ∀ x, x ∈ (prune (ps.map (PreEntry.relabel φ))).red
      ↔ ∃ r ∈ (prune ps).red, φ r = x := by
  have hslice := prune_slice_relabel ps φ hmono
  have hw := pruneWalk_relabel ps none [] ⟨[], [], []⟩ (ps.map (·.r)) φ
    (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩)
    (by intro h hh; cases hh) (by simp) hmono
  simp only [PruneWalkResult.relabel, List.map_nil, Option.map_none] at hw
  have hslice_map : ((prune (ps.map (PreEntry.relabel φ))).slice.map (·.r))
      = ((prune ps).slice.map (·.r)).map φ := by
    rw [hslice, PreEntry.relabel_ranks, List.map_map]
    rfl
  have hIA : (pruneWalk (ps.map (PreEntry.relabel φ)) none [] ⟨[], [], []⟩).imgAlphaHat
      = (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.map φ := by
    rw [hw]
  have hmem : ∀ x ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat, x ∈ ps.map (·.r) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact prune_slice_ranks_subset ps x hx
    · have h := pruneWalk_imgAlphaHat_subset ps none [] ⟨[], [], []⟩ x hx
      simpa using h
  have hmono' : ∀ a ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat,
      ∀ b ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat, a < b → φ a < φ b :=
    fun a ha b hb hab => hmono a (hmem a ha) b (hmem b hb) hab
  intro x
  simp only [prune_red, Set.mem_ofPred_eq, hslice_map, hIA]
  exact mem_filter_notMem_map_iff hmono' x

end LeanNbadet.Determinize
