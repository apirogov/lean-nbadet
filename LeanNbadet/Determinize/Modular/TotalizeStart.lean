/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Packaging

/-!
# Start-set totalization

Totalize an NBA's transition relation and add a dummy start exactly when the
original start set is empty.  This utility is independent of the executable
modular gate, so abstract language theorems can use it without import cycles.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Totalization with a dummy start when the original start set is empty. -/
noncomputable def totalizeStart (nba : NA.Buchi Q Symbol) : NA.Buchi (Option Q) Symbol := by
  classical
  exact { Packaging.totalize nba with
    start := if h : nba.start.Nonempty then (Packaging.totalize nba).start else {none} }

/-- The start-totalized automaton has a nonempty start set. -/
lemma totalizeStart_start_nonempty (nba : NA.Buchi Q Symbol) :
    (totalizeStart nba).start.Nonempty := by
  by_cases h : nba.start.Nonempty
  · simpa [totalizeStart, h] using Packaging.totalize_start_nonempty nba h
  · simp [totalizeStart, h]

/-- The start-totalized automaton has a total transition relation. -/
lemma totalizeStart_total (nba : NA.Buchi Q Symbol) :
    ∀ (a : Option Q) (x : Symbol), ∃ b, (totalizeStart nba).Tr a x b := by
  simpa [totalizeStart] using Packaging.totalize_total nba

/-- `totalizeStart` preserves the language, including the empty-start case. -/
theorem totalizeStart_accepts_iff (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (totalizeStart nba) w ↔ ωAcceptor.Accepts nba w := by
  by_cases h : nba.start.Nonempty
  · simpa [totalizeStart, h] using Packaging.totalize_accepts_iff nba w
  · have hstart : (totalizeStart nba).start = {none} := by simp [totalizeStart, h]
    have hempty : ¬ ωAcceptor.Accepts nba w := by
      rintro ⟨ss, hrun, _⟩
      exact h ⟨ss 0, hrun.start⟩
    constructor
    · rintro ⟨ss, hrun, hacc⟩
      exfalso
      have hs0 : ss 0 = none := by
        have := hrun.start
        simpa [hstart] using this
      have habs : ∀ n, ss n = none := by
        intro n
        induction n with
        | zero => exact hs0
        | succ n ih =>
          have ht := hrun.trans n
          rw [ih] at ht
          cases hnext : ss (n + 1) with
          | none => rfl
          | some q =>
            rw [hnext] at ht
            simp [totalizeStart, Packaging.totalize] at ht
      obtain ⟨n, hn⟩ := hacc.exists
      rw [habs n] at hn
      simp [totalizeStart, Packaging.totalize] at hn
    · exact fun hc => absurd hc hempty

end LeanNbadet.Determinize
