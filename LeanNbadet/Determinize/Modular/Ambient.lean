/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init

/-!
# Ambient classical decisions

The canonical nonemptiness decision used by the set-valued pipeline.  It is
kept in a leaf module so every modular file can name the same instance without
depending on a specific construction layer.
-/

@[expose] public section

namespace LeanNbadet.Determinize

/-- Canonical classical nonemptiness decision for set-valued pipeline data. -/
noncomputable def ambientDec (Q : Type*) : ∀ t : Set Q, Decidable t.Nonempty :=
  fun t => Classical.propDecidable t.Nonempty

end LeanNbadet.Determinize
