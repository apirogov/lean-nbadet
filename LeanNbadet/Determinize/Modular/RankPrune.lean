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

end LeanNbadet.Determinize
