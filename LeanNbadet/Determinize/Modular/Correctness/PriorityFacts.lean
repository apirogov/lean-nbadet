/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa

/-!
# Shared priority and parity facts

Basic priority/parity facts shared by the direct modular analysis and the
single-tuple bridge: eventual lower bounds from finitely-often small priorities
and the genuine-event bound on the base dominating rank.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

/-- If every priority `< 2r+2` occurs only finitely often, then eventually the
    emitted priority is at least `2r+2`. -/
lemma eventually_two_mul_add_two_le_of_forall_lt_not_frequently (u : ℕ → ℕ) {r : ℕ}
    (h : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop, u n = p) :
    ∀ᶠ n in atTop, 2 * r + 2 ≤ u n := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ᶠ n in atTop, u n ≠ p) →
      ∀ᶠ n in atTop, ∀ p ∈ s, u n ≠ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hh
        rw [Finset.forall_mem_insert] at hh
        filter_upwards [hh.1, ih hh.2] with n h1 h2
        rw [Finset.forall_mem_insert]
        exact ⟨h1, h2⟩
  have hall := key (Finset.range (2 * r + 2))
    (fun p hp => Filter.not_frequently.mp (h p (Finset.mem_range.mp hp)))
  filter_upwards [hall] with n hn
  by_contra hlt
  push Not at hlt
  exact hn (u n) (Finset.mem_range.mpr hlt) rfl

end MacroState

open MacroState

/-- **Genuine-event ⟹ genuine dominating rank**: if the base transition has an
    event (`pruneA ≠ []`) and the rank range fits the sentinel
    (`poolSize + arity ≤ 2|Q|`), then `domRank < 2|Q|+1`. -/
lemma domRank_lt_sentinel_of_pruneA_ne_nil (nba : NA.Buchi Q Symbol)
    (c : Component Q ps) (x : Symbol) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [])
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    (prune (LeanNbadet.Determinize.step nba c x)).domRank < 2 * Fintype.card Q + 1 := by
  have hmem := minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hne
  have hgr := (mem_pruneA (LeanNbadet.Determinize.step nba c x) _).mp hmem
  have hlt := active_rank_lt_step nba c x _ hgr
  rw [prune_domRank']
  exact lt_of_le_of_lt (List.minD_le_of_mem _ _ _ hmem) (by omega)

end LeanNbadet.Determinize
