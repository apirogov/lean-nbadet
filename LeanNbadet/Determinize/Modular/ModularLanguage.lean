/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Modular.EmptyStore
public import LeanNbadet.Determinize.Modular.RejectingBridge
public import LeanNbadet.Determinize.Modular.SccSetup

/-!
# Modular language capstones

The public language theorems for the abstract modular DPA: the general
SCC-preserving theorem `modular_language_of_nonempty_total`, its canonical
`sccSetup` instance `modular_language_scc`, and the one-tuple regression gate
`mDPA_single_language`.

`modular_language_of_nonempty_total` and `modular_language_scc` are
specializations at the rejecting store
(`modular_language_of_admissible_rejecting`); the single-tuple gate
`mDPA_single_language` is the empty-store instance (`modular_language_of_base`
in `Modular/EmptyStore.lean`).  This module contains no separate correctness
engine; the executable and packaging layers depend only on these names.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

variable {Q Symbol : Type*}

/-- The modular DPA is language-equivalent to the NBA for every merge strategy
and SCC-preserving tuple setup, assuming a nonempty start set and totality. -/
theorem modular_language_of_nonempty_total [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_of_admissible_rejecting nba σ (ambientDec Q) σs w hne htotal hSCC

/-- The canonical one-tuple-per-SCC modular DPA recognizes the NBA language. -/
theorem modular_language_scc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (sccSetup nba) (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_of_nonempty_total nba (sccSetup nba) σs w hne htotal
    (sccSetup_sccPreserving nba)

/-- The single-tuple modular DPA with identity merge recognizes the NBA language,
    through the empty-store (no-buffer/base) admissibility instance. -/
theorem mDPA_single_language (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_base nba (ModularSetup.single (Q := Q))
    (identityMergeStrategy Q) w hne htotal (by
      intro c
      refine ⟨⟨0, by simp [ModularSetup.single]⟩, ?_⟩
      intro q _hq
      exact Set.mem_univ q)

end LeanNbadet.Determinize
