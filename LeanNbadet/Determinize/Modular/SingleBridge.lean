/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Correctness.Packaging
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# Single-tuple modular/base bridge

The regression bridge between the one-tuple modular DPA and the executable base
`determinizeG`. Kept out of the modular correctness core so that core does not
depend on the base soundness capstone.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec LeanNbadet.Determinize.Packaging
open MacroState
open LeanNbadet.Determinize.Completeness

variable {Q Symbol : Type*}

/-- **The single-tuple modular regression gate against the base construction:**
    the one-tuple modular DPA with identity merge and the executable base
    `determinizeG` (identity merge) accept exactly the same words. -/
theorem mDPA_single_accepts_iff_determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts
          (determinizeG nba (identityEMergeStrategy (Q := Q))
            (startSlice nba) (startSlice_rank_lt nba)) w := by
  rw [← ωAcceptor.mem_language, ← ωAcceptor.mem_language,
    determinizeG_language nba (identityEMergeStrategy (Q := Q))
      (identityMergeStrategy Q) strategyCorr_identity hne htotal]
  exact mDPA_single_language nba w hne htotal

end LeanNbadet.Determinize
