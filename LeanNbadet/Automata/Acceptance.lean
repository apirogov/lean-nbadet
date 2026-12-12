/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Automata.Dpa

/-!
# Acceptance depends only on priorities

Generic DPA acceptance congruence for equal priority sequences.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Cslib Automata

variable {Symbol : Type*}

/-- DPA acceptance depends only on the priority sequence. -/
lemma dpa_accepts_congr_prioSeq {State₁ State₂ : Type*}
    (A : DPA State₁ Symbol) (B : DPA State₂ Symbol)
    (w : ωSequence Symbol) (h : A.prioSeq w = B.prioSeq w) :
    ωAcceptor.Accepts A w ↔ ωAcceptor.Accepts B w := by
  constructor
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · rwa [h] at hfreq
    · intro p hp
      rw [← h]
      exact hmin p hp
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · rwa [← h] at hfreq
    · intro p hp
      rw [h]
      exact hmin p hp

end LeanNbadet.Determinize
