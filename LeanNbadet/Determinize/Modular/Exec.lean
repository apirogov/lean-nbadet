/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Determinize.Modular.Transition

/-!
# Executable modular determinization (WP-EXEC)

The abstract modular construction (`Modular/State.lean`,
`Modular/Transition.lean`) works over `Set Q` and an abstract `MergeStrategy`,
so it cannot be `#eval`ed.  This module is the executable refinement: finite
partition tables, per-tuple `EComponent`s, an executable relocation, and (in
later stages) the executable global prune/merge/rerank pipeline.

The representation reuses the base executable mirror types (`EEntry`,
`ESlice`, `EComponent`, `EMergeStrategy`) from `Determinize/Exec.lean`.  The
correspondence lemmas (`*_corr`) relate the executable data to the abstract
`MComponent`/`MacroState`/`Relocate` definitions, so the correctness theorems
of the abstract construction transfer without re-proving the language theory.

## Correspondence conventions

Executable components carry no proof fields (their ranks are `Fin poolSize`,
so bounds are automatic).  `EComponentCorr c cE` records that the abstract
component `c` and the executable component `cE` have the same arity, equal
sets under the `Finset`/`Set` coercion, and equal rank values.  All comparison
lemmas are stated at natural-number indices to keep the `Fin` casts confined
to the proofs.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q : Type*} {Symbol : Type*}

/-! ## Executable finite partition tables -/

/-- An executable modular setup: the tuple count and the responsibility table
    as finite sets (the mirror of `ModularSetup`).  Responsibilities are
    pairwise disjoint. -/
structure SetupE (Q : Type*) [DecidableEq Q] where
  /-- Number of determinization tuples. -/
  m : ℕ
  /-- The executable responsibility table `prt`. -/
  prtE : Fin m → Finset Q
  /-- Responsibilities are pairwise disjoint. -/
  prtE_pairwise : ∀ i j : Fin m, i ≠ j → Disjoint (prtE i) (prtE j)

namespace SetupE

variable [DecidableEq Q] (σ : SetupE Q)

/-- The abstract setup represented by an executable table. -/
def toSetup : ModularSetup Q where
  m := σ.m
  prt := fun i => ↑(σ.prtE i)
  prt_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    exact Finset.disjoint_left.mp (σ.prtE_pairwise i j hij) hqi hqj

@[simp] lemma toSetup_m : σ.toSetup.m = σ.m := rfl

@[simp] lemma toSetup_prt (i : Fin σ.m) : σ.toSetup.prt i = ↑(σ.prtE i) := rfl

end SetupE

/-! ## Executable macro-states -/

/-- An executable modular macro-state: a shared rank pool, one executable
    component per tuple, and a finite buffer.  The abstract invariants
    (`rank_disjoint`, `sets_disjoint`, …) are not stored — they are needed only
    when transferring results back to `MacroState`. -/
structure MacroStateE (Q : Type*) [DecidableEq Q] (σ : SetupE Q) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The `m` executable components. -/
  comps : Fin σ.m → EComponent Q poolSize
  /-- States not managed by any tuple. -/
  buffer : Finset Q

/-! ## Component correspondence -/

/-- Correspondence between an abstract modular component and an executable
    one: same arity, equal sets under the `Finset`/`Set` coercion, and equal
    rank values.  The pool sizes are related explicitly because they are
    parameters of `MComponent`/`EComponent`. -/
structure EComponentCorr {poolSize poolSizeE : ℕ} (c : MComponent Q poolSize)
    (cE : EComponent Q poolSizeE) : Prop where
  /-- The shared rank pools have the same size. -/
  pool_eq : poolSize = poolSizeE
  /-- The tuple lengths agree. -/
  arity_eq : c.arity = cE.arity
  /-- Position-wise set agreement. -/
  sets_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ↑(cE.sets ⟨j, hjE⟩) = c.sets ⟨j, hj⟩
  /-- Position-wise rank-value agreement. -/
  rank_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ((cE.rank ⟨j, hjE⟩ : ℕ) = (c.rank ⟨j, hj⟩ : ℕ))

namespace EComponent

variable [DecidableEq Q] {poolSize : ℕ}

/-- The union of an executable component's sets — the mirror of
    `MComponent.Qt`. -/
def qtE (c : EComponent Q poolSize) : Finset Q :=
  Finset.univ.biUnion c.sets

end EComponent

/-- The tracked set of an executable component is the coercion of the
    abstract tracked set. -/
theorem coe_qtE [DecidableEq Q] {poolSize poolSizeE : ℕ} {c : MComponent Q poolSize}
    {cE : EComponent Q poolSizeE} (h : EComponentCorr c cE) :
    ↑(EComponent.qtE cE) = c.Qt := by
  ext q
  simp only [EComponent.qtE, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
    true_and, MComponent.Qt, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hq⟩
    let jA : Fin c.arity := ⟨j.1, by have := j.2; have := h.arity_eq; omega⟩
    refine ⟨jA, ?_⟩
    have hq' : q ∈ (↑(cE.sets j) : Set Q) := hq
    exact h.sets_eq j.1 jA.2 j.2 ▸ hq'
  · rintro ⟨j, hq⟩
    let jE : Fin cE.arity := ⟨j.1, by have := j.2; have := h.arity_eq; omega⟩
    refine ⟨jE, ?_⟩
    have hq' : q ∈ (↑(cE.sets jE) : Set Q) := (h.sets_eq j.1 j.2 jE.2).symm ▸ hq
    exact hq'

end LeanNbadet.Determinize
