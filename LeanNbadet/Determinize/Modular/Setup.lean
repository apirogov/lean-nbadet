/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import Cslib.Computability.Automata.DA.Basic

/-!
# Modular setup parameters

The tuple count and disjoint responsibility assignment shared by the modular
construction and its executable views.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set

variable {Q : Type*}

/-- **Fixed construction parameters** (opt:146–158): `m` determinization
    tuples, tuple `i` responsible for the states `prt i`.  Responsibilities
    are pairwise disjoint.  (SCC-preservation and coverage of the
    non-rejecting SCCs are hypotheses of the correctness theorem, not
    type-level constraints.) -/
structure ModularSetup (Q : Type*) where
  /-- Number of determinization tuples. -/
  m : ℕ
  /-- Responsibility map `prt`. -/
  prt : Fin m → Set Q
  /-- Responsibilities are pairwise disjoint. -/
  prt_disjoint : ∀ i j : Fin m, i ≠ j → Disjoint (prt i) (prt j)

namespace ModularSetup

/-- The single-tuple setup: everything is assigned to tuple `0`. -/
def single : ModularSetup Q where
  m := 1
  prt := fun _ => Set.univ
  prt_disjoint := by intro i j hij; exact absurd (Subsingleton.elim i j) hij

end ModularSetup

end LeanNbadet.Determinize
