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

namespace MComponent

variable {Q : Type*} {pool : ℕ} (c : MComponent Q pool)

attribute [local instance] Classical.propDecidable

/-- **`lem:rp_idx`:** position order is profile order. -/
lemma rp_idx {p q : Fin c.arity} :
    (p : ℕ) < q ↔ profileLT (c.rankProfile p) (c.rankProfile q) := by
  have aux : ∀ (d : ℕ) (a b : Fin c.arity),
      (a : ℕ) < (b : ℕ) → (b : ℕ) - (a : ℕ) - 1 = d →
      profileLT (c.rankProfile a) (c.rankProfile b) := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' a b hab hdeq
    by_cases hpar : c.parent a = none
    · have hrp_a : c.rankProfile a = [(c.rank a).val] :=
        rankProfile_root c (hpos := by have := a.isLt; omega) hpar
      have hbound : ∀ x, x ∈ c.rankProfile b → (c.rank a).val < x :=
        rankProfile_elements_strict_bound c hpar hab
      rw [hrp_a]
      cases hrp_b : c.rankProfile b with
      | nil =>
        rw [List.eq_nil_iff_length_eq_zero] at hrp_b
        have := rankProfile_nonempty c (hpos := by have := a.isLt; omega) b
        omega
      | cons first_elem rest =>
        have hmem : first_elem ∈ c.rankProfile b := by rw [hrp_b]; simp [List.mem_cons]
        have hlt : (c.rank a).val < first_elem := hbound first_elem hmem
        exact @profileLT_prefix_diverge [] _ _ rest hlt
    · obtain ⟨r, hpar_r⟩ := Option.ne_none_iff_exists.mp hpar
      have hpar_r : c.parent a = some r := hpar_r.symm
      have har : (a : ℕ) < (r : ℕ) := parent_right_of c hpar_r
      have hrp_a : c.rankProfile a = c.rankProfile r ++ [(c.rank a).val] :=
        rankProfile_cons_parent c (hpos := by have := a.isLt; omega) hpar_r
      by_cases hr_eq_q : (r : ℕ) = (b : ℕ)
      · have hr_fin_eq : r = b := Fin.eq_of_val_eq hr_eq_q
        rw [hr_fin_eq] at hrp_a
        rw [hrp_a]
        have hlen_a : (c.rankProfile b ++ [(c.rank a).val]).length
            = (c.rankProfile b).length + 1 := by simp [List.length_append]
        have hm : min (c.rankProfile b ++ [(c.rank a).val]).length (c.rankProfile b).length
            = (c.rankProfile b).length := by rw [hlen_a]; omega
        have htake_left : (c.rankProfile b ++ [(c.rank a).val]).take
            (c.rankProfile b).length = c.rankProfile b := by
          rw [List.take_append_of_le_length (Nat.le_refl _),
              (List.take_eq_self_iff _).mpr (Nat.le_refl _)]
        have htake_right : (c.rankProfile b).take (c.rankProfile b).length
            = c.rankProfile b :=
          (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        right
        show (c.rankProfile b ++ [(c.rank a).val]).take
            (min (c.rankProfile b ++ [(c.rank a).val]).length (c.rankProfile b).length) =
            (c.rankProfile b).take
            (min (c.rankProfile b ++ [(c.rank a).val]).length (c.rankProfile b).length)
            ∧ (c.rankProfile b ++ [(c.rank a).val]).length > (c.rankProfile b).length
        rw [hm, htake_left, htake_right]
        exact ⟨rfl, by omega⟩
      · by_cases hrb : (r : ℕ) < (b : ℕ)
        · have hd'' : (b : ℕ) - (r : ℕ) - 1 < d' := by omega
          have hih := hd' ((b : ℕ) - (r : ℕ) - 1) hd'' r b hrb (by rfl)
          rw [hrp_a]
          exact profileLT_append_left hih
        · have hqr : (b : ℕ) < (r : ℕ) := by omega
          obtain ⟨s, hpar_s, hqs, hsr⟩ := parent_in_interval c hpar_r hab hqr
          have hrp_b : c.rankProfile b = c.rankProfile s ++ [(c.rank b).val] :=
            rankProfile_cons_parent c (hpos := by have := a.isLt; omega) hpar_s
          by_cases hsr_eq : (s : ℕ) = (r : ℕ)
          · have hrank_lt : (c.rank a).val < (c.rank b : ℕ) :=
              parent_interval_strict c hpar_r hab hqr
            rw [hrp_a, hrp_b]
            have hs_fin : s = r := Fin.eq_of_val_eq hsr_eq
            rw [hs_fin]
            exact profileLT_append_last hrank_lt
          · have h_extends : ∃ middle, c.rankProfile s = c.rankProfile r ++ middle ∧
                ∀ x ∈ middle, (c.rank a).val < x :=
              rankProfile_extends c hpar_r (by omega) (by omega)
            obtain ⟨middle, hrp_s_extends, hmiddle_gt⟩ := h_extends
            have hrank_lt : (c.rank a).val < (c.rank b : ℕ) :=
              parent_interval_strict c hpar_r hab hqr
            rw [hrp_a, hrp_b, hrp_s_extends]
            by_cases h_middle : middle = []
            · rw [h_middle, List.append_nil]
              exact profileLT_append_last hrank_lt
            · obtain ⟨c1, rest, h_middle_decomp⟩ : ∃ c1 rest, middle = c1 :: rest := by
                cases middle with
                | nil => exact absurd rfl h_middle
                | cons hd tl => exact ⟨hd, tl, rfl⟩
              have hc1_gt : (c.rank a).val < c1 := by
                rw [h_middle_decomp] at hmiddle_gt
                exact hmiddle_gt c1 (by simp)
              rw [h_middle_decomp, List.append_assoc]
              exact @profileLT_prefix_diverge (c.rankProfile r) _ _
                (rest ++ [(c.rank b).val]) hc1_gt
  constructor
  · intro hpq
    exact aux ((q : ℕ) - (p : ℕ) - 1) p q hpq (by rfl)
  · intro hprof
    by_contra hnpq
    push Not at hnpq
    by_cases hp_eq : (p : ℕ) = (q : ℕ)
    · have : p = q := Fin.eq_of_val_eq hp_eq
      subst this
      exact profileLT_irrefl _ hprof
    · have hqp : (q : ℕ) < (p : ℕ) := by omega
      have hrev := aux ((p : ℕ) - (q : ℕ) - 1) q p hqp (by rfl)
      exact profileLT_asymm hrev hprof

/-- **Within-component profile monotonicity:** if `q'` is at a position `≤ q`'s
    in the same component, then `q'`'s rank-profile is `≤_ki` `q`'s. -/
lemma profile_monotone (ki : ℕ) {q q' : Q} (hq : q ∈ c.Qt) (hq' : q' ∈ c.Qt)
    (i : Fin c.arity) (hi : q ∈ c.sets i) (j : Fin c.arity) (hj : q' ∈ c.sets j)
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    profileLEk ki (c.rankProfileOf q' hq') (c.rankProfileOf q hq) := by
  have hidx_q : c.idxOf q = some i := c.idxOf_eq_some_of_mem hi
  have hidx_q' : c.idxOf q' = some j := c.idxOf_eq_some_of_mem hj
  unfold MComponent.rankProfileOf
  simp only [hidx_q, hidx_q']
  rcases Nat.lt_or_eq_of_le hji with hj_lt_i | hj_eq_i
  · exact profileLEk_of_profileLT ((rp_idx (c := c)).mp hj_lt_i)
  · right
    rw [Fin.eq_of_val_eq hj_eq_i]

end MComponent

end LeanNbadet.Determinize
