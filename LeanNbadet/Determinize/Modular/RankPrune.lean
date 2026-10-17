/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.ComponentOf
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

open MacroState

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

/-- `List.minD` is independent of its default on a nonempty list. -/
lemma List.minD_eq_of_ne_nil {l : List ℕ} (h : l ≠ []) (d d' : ℕ) :
    l.minD d = l.minD d' := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- List-level filter membership under relabeling (`green`-style). -/
lemma filter_map_of_monoOn {l m : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ l ++ m, ∀ b ∈ l ++ m, a < b → φ a < φ b) :
    (l.map φ).filter (fun y => decide (y ∈ m.map φ))
      = (l.filter (fun y => decide (y ∈ m))).map φ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hiff : (φ a ∈ m.map φ) ↔ a ∈ m := by
      constructor
      · intro hc
        obtain ⟨z, hz, hza⟩ := List.mem_map.mp hc
        have hza' : z = a := eq_of_monoOn hmono (List.mem_append_right _ hz)
          (List.mem_append_left _ (List.mem_cons_self ..)) hza
        rwa [hza'] at hz
      · intro h
        exact List.mem_map.mpr ⟨a, h, rfl⟩
    have hlift : ∀ x, x ∈ t ++ m → x ∈ (a :: t) ++ m := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_cons_of_mem a hx)
      · exact List.mem_append_right _ hx
    have hrec := ih (fun x hx y hy hxy => hmono x (hlift x hx) y (hlift y hy) hxy)
    by_cases h : a ∈ m
    · have h' : φ a ∈ m.map φ := hiff.mpr h
      rw [List.map_cons,
        List.filter_cons_of_pos (p := fun y => decide (y ∈ m.map φ)) (decide_eq_true h'),
        List.filter_cons_of_pos (p := fun y => decide (y ∈ m)) (decide_eq_true h),
        List.map_cons, hrec]
    · have h' : ¬ φ a ∈ m.map φ := fun hc => h (hiff.mp hc)
      rw [List.map_cons,
        List.filter_cons_of_neg (p := fun y => decide (y ∈ m.map φ))
          (by rw [decide_eq_false h']; exact Bool.false_ne_true),
        List.filter_cons_of_neg (p := fun y => decide (y ∈ m))
          (by rw [decide_eq_false h]; exact Bool.false_ne_true), hrec]

/-- List-level filter complement membership under relabeling (`red`-style). -/
lemma filter_notMem_map_of_monoOn {l m : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ a ∈ l ++ m, ∀ b ∈ l ++ m, a < b → φ a < φ b) :
    (m.map φ).filter (fun y => decide (y ∉ l.map φ))
      = (m.filter (fun y => decide (y ∉ l))).map φ := by
  induction m with
  | nil => rfl
  | cons a t ih =>
    have hiff : (φ a ∉ l.map φ) ↔ a ∉ l := by
      constructor
      · intro hc hl
        exact hc (List.mem_map.mpr ⟨a, hl, rfl⟩)
      · intro hc hcl
        obtain ⟨z, hz, hza⟩ := List.mem_map.mp hcl
        have hza' : z = a := eq_of_monoOn hmono (List.mem_append_left _ hz)
          (List.mem_append_right _ (List.mem_cons_self ..)) hza
        exact hc (hza' ▸ hz)
    have hlift : ∀ x, x ∈ l ++ t → x ∈ l ++ a :: t := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem a hx)
    have hrec := ih (fun x hx y hy hxy => hmono x (hlift x hx) y (hlift y hy) hxy)
    by_cases h : a ∉ l
    · have h' : φ a ∉ l.map φ := hiff.mpr h
      rw [List.map_cons,
        List.filter_cons_of_pos (p := fun y => decide (y ∉ l.map φ)) (decide_eq_true h'),
        List.filter_cons_of_pos (p := fun y => decide (y ∉ l)) (decide_eq_true h),
        List.map_cons, hrec]
    · have h' : ¬ φ a ∉ l.map φ := fun hc => h (hiff.mp hc)
      rw [List.map_cons,
        List.filter_cons_of_neg (p := fun y => decide (y ∉ l.map φ))
          (by rw [decide_eq_false h']; exact Bool.false_ne_true),
        List.filter_cons_of_neg (p := fun y => decide (y ∉ l))
          (by rw [decide_eq_false h]; exact Bool.false_ne_true), hrec]

/-- Every rank of `pruneA` comes from the input. -/
lemma pruneA_mem_ranks (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ x ∈ pruneA ps, x ∈ ps.map (·.r) := by
  intro x hx
  rw [pruneA, List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [pruneG] at hx
    rw [List.mem_filter] at hx
    exact prune_slice_ranks_subset ps x hx.1
  · simp only [pruneR] at hx
    rw [List.mem_filter] at hx
    have h := pruneWalk_imgAlphaHat_subset ps none [] ⟨[], [], []⟩ x hx.1
    simpa using h

/-- The signal list `A` is the image of the base signal list under a rank
    relabeling strictly increasing on the input ranks. -/
lemma pruneA_map_relabel (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b) :
    pruneA (ps.map (PreEntry.relabel φ)) = (pruneA ps).map φ := by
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
  have hIA : (pruneWalk (ps.map (PreEntry.relabel φ)) none [] ⟨[], [], []⟩).imgAlphaHat
      = (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.map φ := by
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
  have hmem' : ∀ x ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat, x ∈ ps.map (·.r) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact prune_slice_ranks_subset ps x hx
    · have h := pruneWalk_imgAlphaHat_subset ps none [] ⟨[], [], []⟩ x hx
      simpa using h
  have hmono'' : ∀ a ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat,
      ∀ b ∈ (prune ps).slice.map (·.r)
      ++ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat, a < b → φ a < φ b :=
    fun a ha b hb hab => hmono a (hmem' a ha) b (hmem' b hb) hab
  rw [pruneA, pruneA, List.map_append]
  congr 1
  · simp only [pruneG]
    rw [hslice_map, hRA]
    exact filter_map_of_monoOn hmono'
  · simp only [pruneR]
    rw [hIA, hslice_map]
    exact filter_notMem_map_of_monoOn hmono''

/-- **`prune`'s dominating rank is mapped by the relabeling** (when the base
    transition has a genuine event, i.e. `A ≠ ∅`). -/
lemma prune_domRank_relabel (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b)
    (hA : pruneA ps ≠ []) :
    (prune (ps.map (PreEntry.relabel φ))).domRank = φ ((prune ps).domRank) := by
  have hmap := pruneA_map_relabel ps φ hmono
  have hmonoA : ∀ a ∈ pruneA ps, ∀ b ∈ pruneA ps, a < b → φ a < φ b :=
    fun a ha b hb hab => hmono a (pruneA_mem_ranks ps a ha) b (pruneA_mem_ranks ps b hb) hab
  have hne' : (pruneA ps).map φ ≠ [] := fun hnil => hA (List.map_eq_nil_iff.mp hnil)
  rw [prune_domRank', prune_domRank', hmap]
  rw [List.minD_eq_of_ne_nil hne' (2 * Fintype.card Q + 1) (φ (2 * Fintype.card Q + 1))]
  exact List.minD_map_of_monoOn (d := 2 * Fintype.card Q + 1) hmonoA

/-- **Priority parity is invariant under rank relabeling** — the
    acceptance-relevant part of `prune` (det:428–429). -/
lemma prune_priority_even_relabel (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b) :
    Even (prune (ps.map (PreEntry.relabel φ))).priority
      ↔ Even (prune ps).priority := by
  have hmonoA : ∀ a ∈ pruneA ps, ∀ b ∈ pruneA ps, a < b → φ a < φ b :=
    fun a ha b hb hab =>
      hmono a (pruneA_mem_ranks ps a ha) b (pruneA_mem_ranks ps b hb) hab
  have hA' : pruneA (ps.map (PreEntry.relabel φ)) = (pruneA ps).map φ :=
    pruneA_map_relabel ps φ hmono
  by_cases hA : pruneA ps = []
  · have hA'' : pruneA (ps.map (PreEntry.relabel φ)) = [] := by
      rw [hA', hA]; rfl
    have hgreen : (prune ps).green = ∅ := by
      ext n
      constructor
      · intro hn
        simp only [prune_green, Set.mem_ofPred_eq] at hn
        have hG : pruneG ps = [] := (List.append_eq_nil_iff.mp hA).1
        simp only [hG, List.not_mem_nil] at hn
      · intro hn
        simp only [Set.mem_empty_iff_false] at hn
    have hgreen' : (prune (ps.map (PreEntry.relabel φ))).green = ∅ := by
      ext n
      constructor
      · intro hn
        simp only [prune_green, Set.mem_ofPred_eq] at hn
        have hG : pruneG (ps.map (PreEntry.relabel φ)) = [] :=
          (List.append_eq_nil_iff.mp hA'').1
        simp only [hG, List.not_mem_nil] at hn
      · intro hn
        simp only [Set.mem_empty_iff_false] at hn
    rw [priority_even_iff_green, priority_even_iff_green, hgreen, hgreen']
    exact iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)
  · rw [priority_even_iff_green, priority_even_iff_green,
      prune_domRank_relabel ps φ hmono hA]
    constructor
    · intro hmem'
      rw [prune_green_relabel ps φ hmono] at hmem'
      obtain ⟨g, hg, hgk⟩ := hmem'
      have hgA : g ∈ pruneA ps := by
        simp only [prune_green, Set.mem_ofPred_eq] at hg
        exact List.mem_append_left _ (by simpa only [pruneG] using hg)
      have hkA : (prune ps).domRank ∈ pruneA ps := by
        rw [prune_domRank']
        exact minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hA
      have hgk' : g = (prune ps).domRank := eq_of_monoOn hmonoA hgA hkA hgk
      rwa [hgk'] at hg
    · intro hk
      rw [prune_green_relabel ps φ hmono]
      exact ⟨(prune ps).domRank, hk, rfl⟩

/-- Filtering a mapped list by a predicate on the values equals filtering the
    source list by the composed predicate (length form, no injectivity). -/
lemma length_filter_map_comp {α : Type*} (l : List α) (f : α → ℕ) (p : ℕ → Bool) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  rw [List.filter_map, List.length_map]
  rfl

/-- Strict-filter lengths are invariant under a relabeling strictly
    increasing on the reference element and the list. -/
lemma filter_length_map_monoOn_lt (l : List ℕ) (φ : ℕ → ℕ) (r : ℕ)
    (hmono : ∀ a ∈ r :: l, ∀ b ∈ r :: l, a < b → φ a < φ b) :
    ((l.map φ).filter (fun x => decide (x < φ r))).length
      = (l.filter (fun x => decide (x < r))).length := by
  rw [length_filter_map_comp]
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  by_cases h : x < r
  · have h' : φ x < φ r := hmono x (List.mem_cons_of_mem _ hx) r (List.mem_cons_self ..) h
    simp [h, h']
  · have h' : ¬ φ x < φ r := by
      intro hc
      have hle : r ≤ x := Nat.le_of_not_lt h
      have hφle : φ r ≤ φ x :=
        le_of_monoOn hmono r (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) hle
      omega
    simp [h, h']

/-- Equality-filter lengths are invariant under a relabeling injective on the
    reference element and the list. -/
lemma filter_length_map_monoOn_eq (l : List ℕ) (φ : ℕ → ℕ) (r : ℕ)
    (hmono : ∀ a ∈ r :: l, ∀ b ∈ r :: l, a < b → φ a < φ b) :
    ((l.map φ).filter (fun x => decide (x = φ r))).length
      = (l.filter (fun x => decide (x = r))).length := by
  rw [length_filter_map_comp]
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  by_cases h : x = r
  · subst h; simp
  · have h' : φ x ≠ φ r := fun hc =>
      h (eq_of_monoOn hmono (List.mem_cons_of_mem _ hx) (List.mem_cons_self ..) hc)
    simp [h, h']

/-- **`normalize` is invariant under rank relabeling**: the dense
    order-preserving rerank of an order-isomorphic slice is the same. -/
lemma normalize_map_relabel (ps : PreSlice Q) (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b) :
    normalize (ps.map (PreEntry.relabel φ)) = normalize ps := by
  set rl := ps.map (PreEntry.relabel φ) with hrl
  have hlen : rl.length = ps.length := by simp [hrl]
  have hmono' : ∀ a ∈ ps.map (·.r), ∀ b ∈ ps.map (·.r), a < b → φ a < φ b := hmono
  apply List.ext_getElem
  · rw [normalize_length, normalize_length, hlen]
  · intro i h1 h2
    have hi : i < ps.length := by rwa [normalize_length, hlen] at h1
    have hi' : i < rl.length := by rw [hlen]; exact hi
    have hrr : rl[i]'hi' = (ps[i]'hi).relabel φ := by
      subst rl
      simp only [List.getElem_map]
    have hset : ((normalize rl)[i]'h1).s = ((normalize ps)[i]'h2).s := by
      rw [normalize_get_s _ _ hi', normalize_get_s _ _ hi, hrr, PreEntry.relabel_s]
    have hrank : ((normalize rl)[i]'h1).r = ((normalize ps)[i]'h2).r := by
      have hcountL : ((normalize rl)[i]'h1).r
          = (rl.filter (fun e' => decide (e'.r < (rl[i]'hi').r))).length
            + ((rl.take i).filter (fun e' => decide (e'.r = (rl[i]'hi').r))).length := by
        unfold normalize
        exact congrArg PreEntry.r (List.getElem_mapIdx)
      have hcountR : ((normalize ps)[i]'h2).r
          = (ps.filter (fun e' => decide (e'.r < (ps[i]'hi).r))).length
            + ((ps.take i).filter (fun e' => decide (e'.r = (ps[i]'hi).r))).length := by
        unfold normalize
        exact congrArg PreEntry.r (List.getElem_mapIdx)
      have hφi : (rl[i]'hi').r = φ (ps[i]'hi).r := by
        rw [hrr]
        rfl
      rw [hcountL, hφi, hcountR]
      congr 1
      · -- `<` counts
        have hmonoCons : ∀ a ∈ (ps[i]'hi).r :: ps.map (·.r),
            ∀ b ∈ (ps[i]'hi).r :: ps.map (·.r), a < b → φ a < φ b := by
          intro a ha b hb hab
          apply hmono' a ?_ b ?_ hab
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
            · exact ha
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
            · exact hb
        calc (rl.filter (fun e' => decide (e'.r < φ (ps[i]'hi).r))).length
            = ((rl.map (·.r)).filter (fun x => decide (x < φ (ps[i]'hi).r))).length :=
              (length_filter_map_comp rl (·.r) (fun x => decide (x < φ (ps[i]'hi).r))).symm
          _ = (((ps.map (·.r)).map φ).filter
                (fun x => decide (x < φ (ps[i]'hi).r))).length := by
              rw [show rl.map (·.r) = (ps.map (·.r)).map φ from by
                rw [hrl, PreEntry.relabel_ranks, List.map_map]
                rfl]
          _ = ((ps.map (·.r)).filter (fun x => decide (x < (ps[i]'hi).r))).length :=
              filter_length_map_monoOn_lt (ps.map (·.r)) φ _ hmonoCons
          _ = (ps.filter (fun e' => decide (e'.r < (ps[i]'hi).r))).length :=
              length_filter_map_comp ps (·.r) _
      · -- `=` counts
        have hmonoT : ∀ a ∈ (ps[i]'hi).r :: (ps.take i).map (·.r),
            ∀ b ∈ (ps[i]'hi).r :: (ps.take i).map (·.r), a < b → φ a < φ b := by
          intro a ha b hb hab
          apply hmono' a ?_ b ?_ hab
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
              exact List.mem_map.mpr ⟨e, List.mem_of_mem_take he, rfl⟩
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
              exact List.mem_map.mpr ⟨e, List.mem_of_mem_take he, rfl⟩
        calc ((rl.take i).filter (fun e' => decide (e'.r = φ (ps[i]'hi).r))).length
            = (((rl.take i).map (·.r)).filter
                (fun x => decide (x = φ (ps[i]'hi).r))).length :=
              (length_filter_map_comp (rl.take i) (·.r)
                (fun x => decide (x = φ (ps[i]'hi).r))).symm
          _ = ((((ps.take i).map (·.r)).map φ).filter
                (fun x => decide (x = φ (ps[i]'hi).r))).length := by
              rw [show (rl.take i).map (·.r) = ((ps.take i).map (·.r)).map φ from by
                rw [hrl, ← List.map_take, PreEntry.relabel_ranks, List.map_map]
                rfl]
          _ = (((ps.take i).map (·.r)).filter
                (fun x => decide (x = (ps[i]'hi).r))).length :=
              filter_length_map_monoOn_eq ((ps.take i).map (·.r)) φ _ hmonoT
          _ = ((ps.take i).filter (fun e' => decide (e'.r = (ps[i]'hi).r))).length :=
              length_filter_map_comp (ps.take i) (·.r) _
    rw [PreEntry.mk.injEq]
    exact ⟨hset, hrank⟩
/-! ## Merge-spec relabeling (opt:246–249) -/

/-- **Transport of a merge spec along a rank relabeling**: the group labels are
    unchanged, only the rank values move (opt:246–249).  The monotonicity
    hypothesis covers the dominating rank `k` as well. -/
def MergeSpec.relabel {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b) :
    MergeSpec (ps.map (PreEntry.relabel φ)) (φ k) where
  ps_ne := by simpa using σ.ps_ne
  grp := fun i => σ.grp (Fin.cast (by rw [List.length_map]) i)
  mono := by
    intro i j hij
    exact σ.mono (Fin.cast (by rw [List.length_map]) i)
      (Fin.cast (by rw [List.length_map]) j) (by simpa using hij)
  start0 := by
    change σ.grp (Fin.cast (by rw [List.length_map])
      (⟨0, by simpa using σ.ps_ne⟩ : Fin (ps.map (PreEntry.relabel φ)).length)) = 0
    rw [show (Fin.cast (by rw [List.length_map])
      (⟨0, by simpa using σ.ps_ne⟩ : Fin (ps.map (PreEntry.relabel φ)).length) :
        Fin ps.length) = (⟨0, σ.ps_ne⟩ : Fin ps.length) from Fin.ext rfl]
    exact σ.start0
  noSkip := by
    intro i h
    have h' : (i : ℕ) + 1 < ps.length := by
      simpa only [List.length_map] using h
    have hi : (i : ℕ) < ps.length := by
      simpa only [List.length_map] using i.isLt
    change σ.grp (Fin.cast (by rw [List.length_map])
        (⟨(i : ℕ) + 1, h⟩ : Fin (ps.map (PreEntry.relabel φ)).length))
      ≤ σ.grp (Fin.cast (by rw [List.length_map]) i) + 1
    rw [show (Fin.cast (by rw [List.length_map])
        (⟨(i : ℕ) + 1, h⟩ : Fin (ps.map (PreEntry.relabel φ)).length) :
          Fin ps.length) = ⟨(i : ℕ) + 1, h'⟩ from Fin.ext rfl,
      show (Fin.cast (by rw [List.length_map]) i : Fin ps.length)
          = ⟨(i : ℕ), hi⟩ from Fin.ext rfl]
    exact σ.noSkip ⟨(i : ℕ), hi⟩ h'
  lt_k_single := by
    intro l hl i hi
    have hl' : l.val < ps.length := by
      simpa only [List.length_map] using l.isLt
    simp only [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_r] at hl
    have hr : (ps[l.val]'hl').r < k := by
      by_contra hnot
      have hle : k ≤ (ps[l.val]'hl').r := Nat.le_of_not_lt hnot
      have hφle : φ k ≤ φ ((ps[l.val]'hl').r) :=
        le_of_monoOn hmono k (List.mem_cons_self ..) ((ps[l.val]'hl').r)
          (List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨ps[l.val]'hl', List.getElem_mem hl', rfl⟩)) hle
      exact absurd hl (Nat.not_lt.mpr hφle)
    have hrcast : (ps[Fin.cast (by rw [List.length_map]) l]'
        (Fin.cast (by rw [List.length_map]) l).isLt).r < k :=
      show (ps[l.val]'hl').r < k from hr
    have hgrp : σ.grp (Fin.cast (by rw [List.length_map]) i) =
        σ.grp (Fin.cast (by rw [List.length_map]) l) := hi
    have hres := σ.lt_k_single (Fin.cast (by rw [List.length_map]) l)
      hrcast (Fin.cast (by rw [List.length_map]) i) hgrp
    simpa only [Fin.val_cast] using hres
  eq_k_right := by
    intro l hl i hli
    have hl' : l.val < ps.length := by
      simpa only [List.length_map] using l.isLt
    simp only [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_r] at hl
    have hr : (ps[l.val]'hl').r = k :=
      eq_of_monoOn hmono
        (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨ps[l.val]'hl', List.getElem_mem hl', rfl⟩))
        (List.mem_cons_self ..) hl
    have hrcasteq : (ps[Fin.cast (by rw [List.length_map]) l]'
        (Fin.cast (by rw [List.length_map]) l).isLt).r = k :=
      show (ps[l.val]'hl').r = k from hr
    intro hgrp
    have hli' : (Fin.cast (by rw [List.length_map]) l : Fin ps.length) <
        Fin.cast (by rw [List.length_map]) i := by
      simpa using hli
    exact σ.eq_k_right (Fin.cast (by rw [List.length_map]) l)
      hrcasteq (Fin.cast (by rw [List.length_map]) i)
      hli' (by simpa using hgrp)

/-- **Inverse relabel of a merge spec (pullback along a rank embedding):** a spec
    on the relabeled slice `ps.map (relabel φ)` pulls back to a spec on `ps` with
    the same group labels (the slices have equal length).  The threshold matches
    via `hκ : φ k = K` together with the strict monotonicity `hmono` on the ranks
    in play.  This is the inverse of `MergeSpec.relabel`. -/
def MergeSpec.unrelabel {ps : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (ps.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K) :
    MergeSpec ps k where
  ps_ne := by
    have h := σg.ps_ne
    simpa only [List.length_map] using h
  grp := fun i => σg.grp (Fin.cast (by rw [List.length_map]) i)
  mono := by
    intro i j hij
    exact σg.mono (Fin.cast (by rw [List.length_map]) i)
      (Fin.cast (by rw [List.length_map]) j) (by simpa using hij)
  start0 := by
    change σg.grp (Fin.cast (by rw [List.length_map])
      (⟨0, by simpa only [List.length_map] using σg.ps_ne⟩ : Fin ps.length)) = 0
    rw [show (Fin.cast (by rw [List.length_map])
        (⟨0, by simpa only [List.length_map] using σg.ps_ne⟩ : Fin ps.length) :
          Fin (ps.map (PreEntry.relabel φ)).length)
        = (⟨0, σg.ps_ne⟩ : Fin (ps.map (PreEntry.relabel φ)).length) from Fin.ext rfl]
    exact σg.start0
  noSkip := by
    intro i h
    have h' : (i : ℕ) + 1 < (ps.map (PreEntry.relabel φ)).length := by
      simpa only [List.length_map] using h
    have hi : (i : ℕ) < (ps.map (PreEntry.relabel φ)).length := by
      simpa only [List.length_map] using i.isLt
    change σg.grp (Fin.cast (by rw [List.length_map]) (⟨(i:ℕ)+1, h⟩ : Fin ps.length))
      ≤ σg.grp (Fin.cast (by rw [List.length_map]) i) + 1
    rw [show (Fin.cast (by rw [List.length_map]) (⟨(i:ℕ)+1, h⟩ : Fin ps.length) :
          Fin (ps.map (PreEntry.relabel φ)).length) = ⟨(i:ℕ)+1, h'⟩ from Fin.ext rfl,
      show (Fin.cast (by rw [List.length_map]) i :
          Fin (ps.map (PreEntry.relabel φ)).length)
          = ⟨(i:ℕ), hi⟩ from Fin.ext rfl]
    exact σg.noSkip ⟨(i:ℕ), hi⟩ h'
  lt_k_single := by
    intro l hl i hi
    have hr_mem : (ps[l]'l.isLt).r ∈ ps.map (·.r) :=
      List.mem_map.mpr ⟨ps[l]'l.isLt, List.getElem_mem l.isLt, rfl⟩
    have hφlt : φ ((ps[l]'l.isLt).r) < K := by
      rw [← hκ]
      exact hmono _ (List.mem_cons_of_mem _ hr_mem) _ (List.mem_cons_self ..) hl
    have hgl : ((ps.map (PreEntry.relabel φ))[Fin.cast (by rw [List.length_map]) l]'
        (Fin.cast (by rw [List.length_map]) l).isLt).r < K := by
      have heq : ((ps.map (PreEntry.relabel φ))[Fin.cast (by rw [List.length_map]) l]'
          (Fin.cast (by rw [List.length_map]) l).isLt).r = φ ((ps[l]'l.isLt).r) := by
        have h2 : (Fin.cast (by rw [List.length_map]) l :
            Fin (ps.map (PreEntry.relabel φ)).length)
            = ⟨l.val, by simpa only [List.length_map] using l.isLt⟩ := Fin.ext rfl
        rw [h2]
        simp only [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_r]
      rw [heq]; exact hφlt
    have hres := σg.lt_k_single (Fin.cast (by rw [List.length_map]) l) hgl
      (Fin.cast (by rw [List.length_map]) i) hi
    simpa only [Fin.val_cast] using hres
  eq_k_right := by
    intro l hl i hli hgrp
    have hgl : ((ps.map (PreEntry.relabel φ))[Fin.cast (by rw [List.length_map]) l]'
        (Fin.cast (by rw [List.length_map]) l).isLt).r = K := by
      have heq : ((ps.map (PreEntry.relabel φ))[Fin.cast (by rw [List.length_map]) l]'
          (Fin.cast (by rw [List.length_map]) l).isLt).r = φ ((ps[l]'l.isLt).r) := by
        have h2 : (Fin.cast (by rw [List.length_map]) l :
            Fin (ps.map (PreEntry.relabel φ)).length)
            = ⟨l.val, by simpa only [List.length_map] using l.isLt⟩ := Fin.ext rfl
        rw [h2]
        simp only [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_r]
      rw [heq, hl]; exact hκ
    have hli' : (Fin.cast (by rw [List.length_map]) l : Fin (ps.map (PreEntry.relabel φ)).length)
        < Fin.cast (by rw [List.length_map]) i := by
      simpa only [Fin.lt_def, Fin.val_cast] using hli
    exact σg.eq_k_right (Fin.cast (by rw [List.length_map]) l) hgl
      (Fin.cast (by rw [List.length_map]) i) hli' hgrp

/-- The pulled-back spec's group label is the global one at the cast index. -/
lemma MergeSpec.unrelabel_grp {ps : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (ps.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K) (i : Fin ps.length) :
    (σg.unrelabel hmono hκ).grp i = σg.grp (Fin.cast (by rw [List.length_map]) i) := rfl

/-- The group label of a relabeled spec is the original one at the cast index. -/
lemma MergeSpec.relabel_grp {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b)
    (i : Fin (ps.map (PreEntry.relabel φ)).length) :
    (σ.relabel φ hmono).grp i = σ.grp (Fin.cast (by rw [List.length_map]) i) := rfl

/-- The number of merged groups is unchanged by relabeling. -/
lemma MergeSpec.grpMax_relabel {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b) :
    (σ.relabel φ hmono).grpMax = σ.grpMax := by
  have hpos : 0 < (ps.map (PreEntry.relabel φ)).length := by
    simpa only [List.length_map] using σ.ps_ne
  change σ.grp (Fin.cast (by rw [List.length_map])
      (⟨(ps.map (PreEntry.relabel φ)).length - 1, by omega⟩ :
        Fin (ps.map (PreEntry.relabel φ)).length))
    = σ.grp ⟨ps.length - 1, by have h := σ.ps_ne; omega⟩
  congr 1
  apply Fin.ext
  change (ps.map (PreEntry.relabel φ)).length - 1 = ps.length - 1
  rw [List.length_map]

/-- Successor form of `grpMax_relabel`, convenient for `Fin.cast`. -/
lemma MergeSpec.grpMax_relabel_succ {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b) :
    (σ.relabel φ hmono).grpMax + 1 = σ.grpMax + 1 :=
  congrArg (· + 1) (MergeSpec.grpMax_relabel σ φ hmono)

/-- **A merged group's entry is the relabeled base entry.**  The group label
    function is shared, the union is unchanged, and the group's minimum rank
    `sInf` is mapped to `φ` of the base minimum. -/
lemma mergedEntry_relabel {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b)
    (j : Fin (σ.grpMax + 1)) :
    mergedEntry (ps.map (PreEntry.relabel φ)) (σ.relabel φ hmono)
        (Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j) =
      (mergedEntry ps σ j).relabel φ := by
  have hv : ((Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j :
      Fin ((σ.relabel φ hmono).grpMax + 1)) : ℕ) = (j : ℕ) := rfl
  rw [PreEntry.mk.injEq]
  constructor
  · ext q
    rw [PreEntry.relabel_s, mem_mergedEntry_s, mem_mergedEntry_s]
    constructor
    · rintro ⟨i, hi, hq⟩
      have hi' : i.val < ps.length := by
        simpa only [List.length_map] using i.isLt
      have hci : (Fin.cast (by rw [List.length_map]) i : Fin ps.length) =
          ⟨i.val, hi'⟩ := Fin.ext rfl
      refine ⟨Fin.cast (by rw [List.length_map]) i, ?_, ?_⟩
      · exact hi
      · rw [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_s] at hq
        rw [show (Fin.cast (by rw [List.length_map]) i : Fin ps.length) =
          ⟨i.val, hi'⟩ from Fin.ext rfl]
        exact hq
    · rintro ⟨i, hi, hq⟩
      refine ⟨⟨i.val, by simpa only [List.length_map] using i.isLt⟩, ?_, ?_⟩
      · exact hi
      · rw [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_s]
        simpa only [Fin.getElem_fin, List.length_map] using hq
  · apply le_antisymm
    · obtain ⟨i, hi, hr⟩ := mergedEntry_rank_mem σ j
      let i' : Fin (ps.map (PreEntry.relabel φ)).length :=
        ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
      have hci : (Fin.cast (by rw [List.length_map]) i' : Fin ps.length) = i := Fin.ext rfl
      have hgrp : (σ.relabel φ hmono).grp i' =
          (Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j : ℕ) := by
        rw [MergeSpec.relabel_grp, hci, hv]
        exact hi
      have hle := mergedEntry_rank_le_of_grp' (σ.relabel φ hmono) i'
        (Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j) hgrp
      calc (mergedEntry (ps.map (PreEntry.relabel φ)) (σ.relabel φ hmono)
              (Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j)).r
          ≤ ((ps.map (PreEntry.relabel φ))[i']'i'.isLt).r := hle
        _ = φ ((ps[i]).r) := by
            simp only [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_r]
            exact congrArg φ (congrArg PreEntry.r
              (getElem_congr_idx (c := ps) (i := i'.val) (j := i.val) rfl))
        _ = φ ((mergedEntry ps σ j).r) := by rw [← hr]
    · obtain ⟨i', hi', hr'⟩ := mergedEntry_rank_mem (σ.relabel φ hmono)
        (Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j)
      let i : Fin ps.length := ⟨i'.val, by simpa only [List.length_map] using i'.isLt⟩
      have hci : (Fin.cast (by rw [List.length_map]) i' : Fin ps.length) = i := Fin.ext rfl
      have hgrp : σ.grp i = (j : ℕ) := by
        rw [MergeSpec.relabel_grp, hci, hv] at hi'
        exact hi'
      have hbase_le : (mergedEntry ps σ j).r ≤ (ps[i]).r :=
        mergedEntry_rank_le_of_grp' σ i j hgrp
      obtain ⟨i₀, _, hr₀⟩ := mergedEntry_rank_mem σ j
      have hmem₀ : (mergedEntry ps σ j).r ∈ ps.map (·.r) :=
        List.mem_map.mpr ⟨ps[i₀]'i₀.isLt, List.getElem_mem i₀.isLt, hr₀.symm⟩
      have hmem₁ : (ps[i]).r ∈ ps.map (·.r) :=
        List.mem_map.mpr ⟨ps[i]'i.isLt, List.getElem_mem i.isLt, rfl⟩
      have hφle : φ ((mergedEntry ps σ j).r) ≤ φ ((ps[i]).r) :=
        le_of_monoOn hmono (mergedEntry ps σ j).r (List.mem_cons_of_mem _ hmem₀)
          (ps[i]).r (List.mem_cons_of_mem _ hmem₁) hbase_le
      calc φ ((mergedEntry ps σ j).r) ≤ φ ((ps[i]).r) := hφle
        _ = ((ps.map (PreEntry.relabel φ))[i']'i'.isLt).r := by
            simp only [Fin.getElem_fin, List.getElem_map, PreEntry.relabel_r]
            exact congrArg φ (congrArg PreEntry.r
              (getElem_congr_idx (c := ps) (i := i'.val) (j := i.val) rfl))
        _ = (mergedEntry (ps.map (PreEntry.relabel φ)) (σ.relabel φ hmono)
              (Fin.cast (MergeSpec.grpMax_relabel_succ σ φ hmono).symm j)).r := hr'.symm

/-- **`mergeSlice` is equivariant under rank relabeling** (opt:246–249):
    merging commutes with a strict order embedding of the ranks, keeping the
    same group labels. -/
lemma mergeSlice_relabel {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) (φ : ℕ → ℕ)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b) :
    mergeSlice (ps.map (PreEntry.relabel φ)) (σ.relabel φ hmono)
      = (mergeSlice ps σ).map (PreEntry.relabel φ) := by
  rw [mergeSlice_eq, mergeSlice_eq, List.map_ofFn]
  rw [List.ofFn_congr (MergeSpec.grpMax_relabel_succ σ φ hmono)]
  apply List.ofFn_inj.mpr
  funext j
  exact mergedEntry_relabel σ φ hmono j

/-- **Merge of a relabeled slice under a spec equals the relabel of the merge under
    the pulled-back spec** (`unrelabel` then `relabel` is the identity on group
    labels, and `mergeSlice` depends only on `grp`).  This is the merge-step
    correspondence for the terminal-regime reduction. -/
lemma mergeSlice_unrelabel_map_relabel {ps : PreSlice Q} {k K : ℕ} {φ : ℕ → ℕ}
    (σg : MergeSpec (ps.map (PreEntry.relabel φ)) K)
    (hmono : ∀ a ∈ k :: ps.map (·.r), ∀ b ∈ k :: ps.map (·.r), a < b → φ a < φ b)
    (hκ : φ k = K) :
    mergeSlice (ps.map (PreEntry.relabel φ)) σg
      = (mergeSlice ps (σg.unrelabel hmono hκ)).map (PreEntry.relabel φ) := by
  rw [← mergeSlice_relabel (σg.unrelabel hmono hκ) φ hmono]
  apply mergeSlice_congr_grp
  intro j
  rw [MergeSpec.relabel_grp, MergeSpec.unrelabel_grp]
  congr 1

/-- **Settled green bridge:** in the settled regime, tuple `i`'s pruned green
    signal is the `φ`-image of the base `step`-prune's green signal. -/
lemma mPruneOf_green_settled (nba : Cslib.Automata.NA.Buchi Q A) [Fintype Q] (s : MacroState Q σ)
    (x : A) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i) :
    ∀ y, y ∈ (mPruneOf nba s x dec i).green
      ↔ ∃ g ∈ (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
          (dec := dec)).green,
          (fun r => if s.poolSize ≤ r then r + s.offset i else r) g = y := by
  intro y
  rw [mPruneOf_green_settled_step nba s x dec i hsub hSnew,
      mStep_comps_eq_relabel nba s x i hpos hne]
  rw [(prune_snoc_empty_slice_green
        ((LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
          (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)))
        ((mStep nba s x).poolSize + i) hbig).2]
  exact prune_green_relabel _ _
    (fun a ha b hb hab =>
      MComponent.step_rank_relabel_lt nba ((s.comps i).toComponent hpos hne) x (s.offset i)
        ha hb hab) y

/-- **Settled domRank bridge:** in the settled regime, tuple `i`'s pruned
    dominating rank is the `φ`-image of the base `step`-prune's dominating
    rank. -/
lemma mPruneOf_domRank_settled (nba : Cslib.Automata.NA.Buchi Q A) [Fintype Q] (s : MacroState Q σ)
    (x : A) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice, e.r < (mStep nba s x).poolSize + i)
    (hnd : (prune ((mStep nba s x).comps i).toPreSlice (dec := dec)).domRank
      < 2 * Fintype.card Q + 1)
    (hA : pruneA (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x) ≠ []) :
    (mPruneOf nba s x dec i).domRank
      = (fun r => if s.poolSize ≤ r then r + s.offset i else r)
          ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := dec)).domRank) := by
  rw [mPruneOf_domRank_settled_step nba s x dec i hsub hSnew hbig hnd,
      mStep_comps_eq_relabel nba s x i hpos hne]
  exact prune_domRank_relabel _ _
    (fun a ha b hb hab =>
      MComponent.step_rank_relabel_lt nba ((s.comps i).toComponent hpos hne) x (s.offset i)
        ha hb hab) hA

/-- **Merged-slice correspondence for a settled tuple** (the merge step of the
    terminal-regime reduction): `mergedSlices i` (merged under the global spec at
    threshold `mK`) is the base `mergeSlice` of tuple `i`'s `toComponent` pruned
    slice under the pulled-back local spec, with ranks relabeled by `φ`.  The
    threshold match `hκ : φ k = mK` and strictness `hmono` are supplied by the
    terminal regime. -/
lemma mergedSlices_eq_map_relabel (nba : Cslib.Automata.NA.Buchi Q A) [Fintype Q]
    (s : MacroState Q σ) (x : A) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x dec i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x dec)
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b) :
    mergedSlices nba s x dec σs i
      = (mergeSlice ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
            hpos hne) x) (dec := dec)).slice)
          (((mPruneOf_slice_settled nba s x dec i hpos hne hsub hSnew hbig) ▸
            σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
              (mGreen nba s x dec) hlen).unrelabel hmono hκ)).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)) := by
  rw [mergedSlices_pos nba s x dec σs i hlen]
  rw [mergeSlice_transport
    (mPruneOf_slice_settled nba s x dec i hpos hne hsub hSnew hbig) _]
  exact mergeSlice_unrelabel_map_relabel _ hmono hκ

end LeanNbadet.Determinize
