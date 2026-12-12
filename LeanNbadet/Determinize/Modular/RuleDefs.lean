/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.Data.MComponent

/-!
# Rule interfaces

The abstract per-tuple component rule and unmanaged-store rule interfaces.
These are deliberately below the plugin interpreter so abstract and executable
rule dispatches can share the same vocabulary.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- All ranks of a component lie in the half-open interval `[lo, hi)`. -/
def RankBlock {poolSize : ℕ} (c : MComponent Q poolSize) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ (c.rank j).val ∧ (c.rank j).val < hi

/-- A pluggable rule for one managed determinization tuple.

`step` is intentionally stated in the same form as `MComponent.step`: the
global core supplies the tuple-local rank offset `off` and the target pool
`poolSize'`.  A rule may split the tuple (standard / breakpoint) or not split
it (deterministic), but it must use the globally allocated fresh ranks.

`signals` abstracts the component-specific notion of green and red ranks after
pruning.  The standard rule returns the prune result's own green/red sets; the
breakpoint and deterministic rules override them.  The unmanaged store has no
signals at all. -/
structure ComponentRule (Q Symbol : Type*) where
  /-- Local transition of one managed component. -/
  step : (nba : NA.Buchi Q Symbol) → {poolSize : ℕ} →
    (c : MComponent Q poolSize) → (x : Symbol) → (off poolSize' : ℕ) →
    poolSize + off + c.arity ≤ poolSize' → MComponent Q poolSize'
  /-- Component-specific green/red signal extraction after pruning. -/
  signals : (nba : NA.Buchi Q Symbol) → PruneResult Q → Set ℕ × Set ℕ
  /-- Component-specific relocation: remove the wrongly-placed states, then
      decide which incoming states to add as a fresh rightmost set. -/
  relocate : {poolSize : ℕ} → (c : MComponent Q poolSize) → (wrong incoming : Set Q) →
    (freshRank poolSize' : ℕ) → freshRank < poolSize' → poolSize ≤ poolSize' →
    poolSize ≤ freshRank → Disjoint incoming c.Qt → MComponent Q poolSize'
  /-- Store-aware relocation: component, states deferred to the store, and
      states released from the store. -/
  relocateStore : {poolSize : ℕ} → (c : MComponent Q poolSize) → (wrong incoming store : Set Q) →
    (freshRank poolSize' : ℕ) → freshRank < poolSize' → poolSize ≤ poolSize' →
    poolSize ≤ freshRank → Disjoint incoming c.Qt →
    MComponent Q poolSize' × Set Q × Set Q
  /-- Step ranks are old tuple ranks or fresh step-block ranks. -/
  step_rank_old_or_fresh : (nba : NA.Buchi Q Symbol) → {poolSize : ℕ} →
    (c : MComponent Q poolSize) → (x : Symbol) → (off poolSize' : ℕ) →
    (h : poolSize + off + c.arity ≤ poolSize') →
    ∀ j : Fin (step nba c x off poolSize' h).arity,
      ((step nba c x off poolSize' h).rank j).val ∈
          Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
        (poolSize + off ≤ ((step nba c x off poolSize' h).rank j).val ∧
          ((step nba c x off poolSize' h).rank j).val < poolSize + off + c.arity)
  /-- Relocation ranks are old tuple ranks or the single fresh rank. -/
  relocateStore_rank_old_or_fresh : {poolSize : ℕ} → (c : MComponent Q poolSize) →
    (wrong incoming store : Set Q) → (freshRank poolSize' : ℕ) →
    (hfresh : freshRank < poolSize') → (hle : poolSize ≤ poolSize') →
    (hpoolFresh : poolSize ≤ freshRank) → (hin : Disjoint incoming c.Qt) →
    ∀ j : Fin (relocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1.arity,
      ((relocateStore c wrong incoming store freshRank poolSize'
          hfresh hle hpoolFresh hin).1.rank j).val ∈
          Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
        ((relocateStore c wrong incoming store freshRank poolSize'
          hfresh hle hpoolFresh hin).1.rank j).val = freshRank

/-- A pluggable rule for the states that are outside every managed tuple.

The store is represented by a set of states.  A rule chooses its carrier
(the states currently stored), its successor image, and how newly reached
unmanaged states are absorbed.  The store contributes no green/red ranks and
therefore never participates in the global priority choice. -/
structure StoreRule (Q Symbol : Type*) where
  /-- The states represented by the current store. -/
  carrier : Set Q → Set Q
  /-- Initial store from the unassigned initial states. -/
  init : Set Q → Set Q
  /-- Successor image of the store. -/
  step : (nba : NA.Buchi Q Symbol) → Set Q → Symbol → Set Q
  /-- Add newly reached unmanaged states to the store. -/
  absorb : Set Q → Set Q → Set Q
  /-- Relocation update: store, `W₀`, `⋃Wᵢ`, and the managed union `U`. -/
  relocate : Set Q → Set Q → Set Q → Set Q → Set Q

/-- The empty store: the base construction assigns every state to a managed
    component. -/
def emptyStoreRule : StoreRule Q Symbol where
  carrier := fun _ => ∅
  init := fun _ => ∅
  step := fun _ _ _ => ∅
  absorb := fun _ _ => ∅
  relocate := fun _ _ _ _ => ∅

@[simp] lemma emptyStoreRule_carrier (st : Set Q) :
    (emptyStoreRule (Q := Q) (Symbol := Symbol)).carrier st = ∅ := rfl

@[simp] lemma emptyStoreRule_step (nba : NA.Buchi Q Symbol) (st : Set Q) (x : Symbol) :
    (emptyStoreRule (Q := Q) (Symbol := Symbol)).step nba st x = ∅ := rfl

end LeanNbadet.Determinize
