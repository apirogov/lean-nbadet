/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Modular.RejectingBridge
public import LeanNbadet.Determinize.Modular.SccSetup

/-!
# Modular language compatibility interface

The general modular language theorem is derived from the store-parametric
heuristic engine instantiated at `PluginFamily.ofPlugin rejectingPlugin`.  This
module keeps the original public theorem names used by the executable and
packaging layers; the former duplicated profile/pool engine has been removed.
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

/-- The single-tuple modular DPA with identity merge recognizes the NBA language. -/
theorem mDPA_single_language (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_nonempty_total nba (ModularSetup.single (Q := Q))
    (identityMergeStrategy Q) w hne htotal (by
      intro c
      refine ⟨⟨0, by simp [ModularSetup.single]⟩, ?_⟩
      intro q _hq
      exact Set.mem_univ q)

end LeanNbadet.Determinize
