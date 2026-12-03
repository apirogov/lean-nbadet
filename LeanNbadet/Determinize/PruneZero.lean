/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline

/-!
# Rank-0 bit encoding

The executable rank-0 cast bridge in `Modular/ExtBits.lean` only needs the
`(nonempty?, rank = 0?)` encoding of a pre-slice entry.  The former scan and
congruence development was not connected to the final proof and has been
removed; the definition below is the surviving interface.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}

/-- Encode a pre-slice entry by its nonemptiness and whether its rank is `0`. -/
def zeroBit [dec : ∀ s : Set Q, Decidable s.Nonempty] (e : PreEntry Q) : Bool × Bool :=
  (decide e.s.Nonempty, decide (e.r = 0))

end LeanNbadet.Determinize
