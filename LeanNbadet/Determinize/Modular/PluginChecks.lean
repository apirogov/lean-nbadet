/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Plugin

/-!
# Sanity checks for the modular plugin instances

These lemmas record the local mechanics of the deterministic-SCC and
accepting-SCC rules.  They are the plugin-level counterpart of the base
`step`/relocation sanity checks.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The deterministic rule keeps the arity. -/
@[simp] lemma deterministicComponentRule_step_arity (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
      off poolSize' h).arity) = c.arity := rfl

/-- The deterministic rule uses reduced successors as its sets. -/
@[simp] lemma deterministicComponentRule_step_sets (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).sets i = c.reducedSucc nba i x := rfl

/-- The deterministic rule inherits the rank value. -/
@[simp] lemma deterministicComponentRule_step_rank (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).rank i).val = (c.rank i).val := rfl

/-- The breakpoint rule keeps the standard step. -/
@[simp] lemma breakpointComponentRule_step (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (breakpointComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off poolSize' h
      = MComponent.step nba c x off poolSize' h := rfl

/-- The rejecting store keeps its carrier unchanged. -/
@[simp] lemma rejectingStoreRule_absorb (st W : Set Q) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).absorb st W = st ∪ W := rfl


lemma breakpointRelocateStore_snd_of_empty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (∅, store) := by
  simp [breakpointRelocateStore, hQt]

lemma breakpointRelocateStore_snd_of_nonempty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (incoming, ∅) := by
  simp [breakpointRelocateStore, hQt]

end LeanNbadet.Determinize
