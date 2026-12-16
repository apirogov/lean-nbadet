/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Rule

/-!
# Readable view of concrete executable family states

A small explicit view for `FamStateE` values: the pool size, each tuple slice as
a list of sorted state sets paired with ranks, and the sorted deferred store.
This keeps the concrete data inspectable without installing a fragile global
`Repr` instance for `FamStateE`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

variable {Q Symbol : Type*}

/-- Readable projection of an executable family state. -/
structure FamStateView (Q : Type*) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- Per-tuple slices, each entry a sorted state list and its rank. -/
  comps : List (List (List Q × ℕ))
  /-- Sorted contents of the deferred store. -/
  store : List Q
deriving Repr, DecidableEq

namespace FamStateE

variable [DecidableEq Q] [Fintype Q] {σ : SetupE Q}

/-- Readable view of a concrete executable family state. -/
def view [LinearOrder Q] [DecidableRel (· ≤ · : Q → Q → Prop)]
    (s : FamStateE Q σ) : FamStateView Q where
  poolSize := s.poolSize
  comps := (List.ofFn s.comps).map fun c =>
    c.map fun e => ((e.s.sort (· ≤ ·)), e.r)
  store := s.store.sort (· ≤ ·)

/-- String rendering of the concrete family-state view. -/
def render [LinearOrder Q] [DecidableRel (· ≤ · : Q → Q → Prop)] [Repr Q]
    (s : FamStateE Q σ) : String :=
  reprStr s.view

end FamStateE

end LeanNbadet.Determinize
