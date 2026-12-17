/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Exec

/-!
# Shared merge-strategy choices

This module provides the public `MergeChoice` object shared by the canonical
NBA → DPA entry points and the computable concrete driver.  Its three values
`.identity`, `.safra`, and `.maxCollapse` are predefined certified strategy
choices: `toStrategy` selects the executable strategy, `toAbstract` selects the
corresponding abstract strategy, and `strategyCorr` certifies their
compatibility.  Custom executable/abstract strategy pairs remain supported by
the generic `EMergeStrategy`/`MergeStrategy` entry points with an explicit
`StrategyCorr` proof.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open LeanNbadet.Determinize.Exec

/-- The three supported merge-strategy choices. -/
inductive MergeChoice where
  /-- Identity (Muller–Schupp) merge. -/
  | identity
  /-- Safra-emulation merge. -/
  | safra
  /-- Coarsest max-collapse merge. -/
  | maxCollapse
deriving DecidableEq, Repr

namespace MergeChoice

/-- The executable merge strategy selected by a `MergeChoice`. -/
def toStrategy (Q : Type*) : MergeChoice → EMergeStrategy Q
  | .identity => identityEMergeStrategy (Q := Q)
  | .safra => safraEMergeStrategy Q
  | .maxCollapse => maxCollapseEMergeStrategy (Q := Q)

/-- The abstract merge strategy selected by a `MergeChoice`. -/
noncomputable def toAbstract (Q : Type*) : MergeChoice → MergeStrategy Q
  | .identity => identityMergeStrategy Q
  | .safra => safraStrategy Q
  | .maxCollapse => maxCollapseStrategy Q

/-- The selected executable strategy corresponds to the selected abstract one. -/
theorem strategyCorr (Q : Type*) [DecidableEq Q] (m : MergeChoice) :
    Packaging.StrategyCorr (m.toStrategy Q) (m.toAbstract Q) := by
  cases m
  · exact Packaging.strategyCorr_identity
  · exact Packaging.strategyCorr_safra
  · exact Packaging.strategyCorr_maxCollapse

end MergeChoice

end LeanNbadet.Determinize
