/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Automata.Acceptance

/-!
# Finite shifts of eventual and frequent predicates
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

/-- A finite time shift does not change frequent occurrence. -/
lemma frequently_add_iff (p : ℕ → Prop) (N : ℕ) :
    (∃ᶠ n in Filter.atTop, p (n + N)) ↔ (∃ᶠ n in Filter.atTop, p n) := by
  rw [Filter.frequently_atTop, Filter.frequently_atTop]
  constructor
  · intro h M
    obtain ⟨n, hnM, hn⟩ := h M
    exact ⟨n + N, by omega, hn⟩
  · intro h M
    obtain ⟨m, hm, hmp⟩ := h (M + N)
    refine ⟨m - N, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact hmp

/-- A finite time shift does not change eventual occurrence. -/
lemma eventually_add_iff (p : ℕ → Prop) (N : ℕ) :
    (∀ᶠ n in Filter.atTop, p (n + N)) ↔ (∀ᶠ n in Filter.atTop, p n) := by
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a + N, fun b hb => ?_⟩
    have hbN : b - N ≥ a := by omega
    have h := ha (b - N) hbN
    rwa [Nat.sub_add_cancel (by omega)] at h
  · rintro ⟨a, ha⟩
    exact ⟨a, fun b hb => ha (b + N) (by omega)⟩

end LeanNbadet.Determinize
