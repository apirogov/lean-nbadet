/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.State
public import LeanNbadet.Determinize.Correctness.ProfileTheory

/-!
# Modular rank-profile order (M5 Layer 3, route B)

The `profileLT`-order on `MComponent` rank-profiles corresponds to the
left-to-right position order (`rp_idx`), mirroring the base `RankTree.rp_idx`.
This is the key lemma for the soundness monotonicity (`profile_monotone`).

Thesis references: `det:1367–1372`, `det:1454–1532`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open LeanNbadet.Determinize.Soundness

/-- Lexicographic order on `ℕ`-lists is preserved by a map that is strictly
    increasing on the elements of the two lists. -/
lemma lex_map_of_strictOn (l₁ : List ℕ) {l₂ : List ℕ} {φ : ℕ → ℕ}
    (w : ∀ x ∈ l₁, ∀ y ∈ l₂, x < y → φ x < φ y) (h : l₁ < l₂) :
    l₁.map φ < l₂.map φ := by
  induction l₁ generalizing l₂ with
  | nil => cases h with | nil => exact List.Lex.nil
  | cons a l₁ ih =>
    cases h with
    | rel hab =>
      exact List.Lex.rel (w a (List.mem_cons_self ..) _ (List.mem_cons_self ..) hab)
    | cons htl =>
      exact List.Lex.cons (ih (fun x hx y hy hxy =>
        w x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) htl)

/-- `profileLT` is preserved by a map that is strictly increasing on the two
    lists' elements (rank relabeling invariance). -/
lemma profileLT_map_of_strictOn {a b : List ℕ} {φ : ℕ → ℕ}
    (hmono : ∀ x ∈ a, ∀ y ∈ b, x < y → φ x < φ y)
    (h : profileLT a b) : profileLT (a.map φ) (b.map φ) := by
  unfold profileLT at h ⊢
  dsimp only at h ⊢
  rw [List.length_map, List.length_map]
  have ha : (a.map φ).take (min a.length b.length)
      = (a.take (min a.length b.length)).map φ :=
    (List.map_take (l := a) (i := min a.length b.length) (f := φ)).symm
  have hb : (b.map φ).take (min a.length b.length)
      = (b.take (min a.length b.length)).map φ :=
    (List.map_take (l := b) (i := min a.length b.length) (f := φ)).symm
  rw [ha, hb]
  rcases h with hlex | ⟨heq, hlen⟩
  · left
    exact lex_map_of_strictOn _
      (fun x hx y hy hxy => hmono x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy) hxy)
      hlex
  · right
    exact ⟨by rw [heq], hlen⟩

/-- `takeWhile` depends only on the predicate on the list's elements. -/
lemma takeWhile_congr {p : List ℕ} {f g : ℕ → Bool}
    (h : ∀ x ∈ p, f x = g x) : p.takeWhile f = p.takeWhile g := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.takeWhile_cons, List.takeWhile_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- The k-cut commutes with a rank relabeling that respects the cut threshold
    on the ranks in play. -/
lemma kcut_map_of_strictOn {p : List ℕ} {ψ : ℕ → ℕ} {k : ℕ}
    (hiff : ∀ x ∈ p, (ψ x < ψ k ↔ x < k)) :
    kcut (ψ k) (p.map ψ) = (kcut k p).map ψ := by
  induction p with
  | nil => simp [kcut]
  | cons a p ih =>
    have ha := hiff a (List.mem_cons_self ..)
    have hp := ih (fun x hx => hiff x (List.mem_cons_of_mem a hx))
    rw [List.map_cons, kcut_cons, kcut_cons]
    by_cases hak : a < k
    · rw [ite_eq_left hak, ite_eq_left (ha.mpr hak), List.map_cons, hp]
    · rw [ite_eq_right hak, ite_eq_right (fun h => hak (ha.mp h))]
      rfl

/-- `profileLEk` is preserved by a rank relabeling that is strictly increasing
    on the ranks in play (`a`, `b` and the cut level `k`). -/
lemma profileLEk_map_of_strictOn {a b : List ℕ} {ψ : ℕ → ℕ} {k : ℕ}
    (hmono : ∀ x ∈ a ++ b ++ [k], ∀ y ∈ a ++ b ++ [k], x < y → ψ x < ψ y)
    (h : profileLEk k a b) : profileLEk (ψ k) (a.map ψ) (b.map ψ) := by
  have mema : ∀ {x : ℕ}, x ∈ a → x ∈ a ++ b ++ [k] := by
    intro x hx; simp only [List.mem_append]; tauto
  have memb : ∀ {x : ℕ}, x ∈ b → x ∈ a ++ b ++ [k] := by
    intro x hx; simp only [List.mem_append]; tauto
  have memk : k ∈ a ++ b ++ [k] := by simp
  have hiff : ∀ (l : List ℕ), l = a ∨ l = b →
      ∀ x ∈ l, (ψ x < ψ k ↔ x < k) := by
    intro l hl x hx
    have hx' : x ∈ a ++ b ++ [k] := by
      rcases hl with rfl | rfl
      · exact mema hx
      · exact memb hx
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · exact absurd hlt (not_lt_of_ge (le_of_lt (hmono k memk x hx' hgt)))
      · subst heq; exact absurd hlt (lt_irrefl _)
    · intro hlt; exact hmono x hx' k memk hlt
  unfold profileLEk at h ⊢
  rw [kcut_map_of_strictOn (p := a) (hiff a (Or.inl rfl)),
      kcut_map_of_strictOn (p := b) (hiff b (Or.inr rfl))]
  rcases h with hlt | heq
  · left
    exact profileLT_map_of_strictOn
      (fun x hx y hy hxy =>
        hmono x (mema (kcut_subset_self k a x hx)) y (memb (kcut_subset_self k b y hy)) hxy)
      hlt
  · right; rw [heq]


end LeanNbadet.Determinize
