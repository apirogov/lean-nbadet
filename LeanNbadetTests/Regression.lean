/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ModularLanguage
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# Base-vs-modular regression for multi-SCC NBAs

The base construction and the tuple-per-SCC modular construction both accept
exactly the NBA language.  This file states the direct language equality for
any compatible executable/abstract merge-strategy pair.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Completeness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

/-- **The base construction and the tuple-per-SCC modular construction agree
    for every compatible merge-strategy pair.**  The NBA may have arbitrarily
    many SCCs; `sccSetup` splits them into separate modular tuples. -/
theorem determinizeG_language_eq_modular_scc [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.language
        (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba))
      = ωAcceptor.language
          (mDPA nba (sccSetup nba) (ambientDec Q) σsAbs) := by
  have hbase : ωAcceptor.language
      (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba))
        = ωAcceptor.language nba :=
    determinizeG_language nba σs σsAbs hσ hne htotal
  have hmod : ωAcceptor.language
      (mDPA nba (sccSetup nba) (ambientDec Q) σsAbs)
        = ωAcceptor.language nba := by
    ext w
    change w ∈ ωAcceptor.language (mDPA nba (sccSetup nba) (ambientDec Q) σsAbs) ↔
      w ∈ ωAcceptor.language nba
    rw [ωAcceptor.mem_language, ωAcceptor.mem_language]
    exact modular_language_scc nba σsAbs w hne htotal
  exact hbase.trans hmod.symm

end LeanNbadet.Determinize
