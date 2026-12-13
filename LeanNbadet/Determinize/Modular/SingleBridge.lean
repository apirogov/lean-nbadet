/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.PoolFrom
public import LeanNbadet.Automata.Acceptance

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
            (startSlice nba) (startSlice_rank_lt nba)) w :=
  dpa_accepts_congr_prioSeq _ _ w
    (mDPA_single_prioSeq_eq_determinizeG nba w hne htotal)

/-- For any compatible strategy pair, the modular single-tuple DPA and base DPA
accept the same words. -/
theorem mDPA_single_any_accepts_iff_determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q) σsAbs) w
      ↔ ωAcceptor.Accepts (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)) w :=
  dpa_accepts_congr_prioSeq _ _ w
    (mDPA_single_prioSeq_eq_determinizeG_any nba σs σsAbs hσ w hne htotal)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize.Completeness

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec LeanNbadet.Determinize.Packaging
open MacroState

variable {Q Symbol : Type*}

/-- The executable base DPA recognizes the NBA language for every compatible
strategy pair, via the modular single-tuple construction. -/
theorem determinizeG_accepts_iff_any [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : StrategyCorr σs σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)) w
      ↔ ωAcceptor.Accepts nba w := by
  have hbridge := mDPA_single_any_accepts_iff_determinizeG nba σs σsAbs hσ w hne htotal
  have hmod := modular_language_of_nonempty_total nba (ModularSetup.single (Q := Q))
    σsAbs w hne htotal (by
      intro c
      refine ⟨⟨0, by simp [ModularSetup.single]⟩, ?_⟩
      intro q _hq
      exact Set.mem_univ q)
  exact hbridge.symm.trans hmod

end LeanNbadet.Determinize.Completeness
