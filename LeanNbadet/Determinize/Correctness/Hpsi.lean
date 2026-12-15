/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import LeanNbadet.Determinize.Data.Component
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Correctness.ProfileTheory

/-!
# Macro-state sequence and tree-preserving transition (det:1428–1448)

`MacroStateAt` packages a `Component` with its rank pool, and `macroTransition`
wraps the merge/normalize transition into the next macro-state.  These two
definitions are the surviving core of the former ψ-translation file; the
per-position ψ lemmas were retired with the base soundness engine.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## Tree-preserving macro-state sequence (R4 foundation) -/

/-- The macro-state sequence: `c₀ = initialComponent`, `c_{i+1} = transition`.

    Thesis (det:1429–1430): "Take the run of B on w and consider its sequence
    of ranked slices s₀, s₁, … with sᵢ = (αᵢ, tᵢ)."

    The macro-state's arity changes at each step (prune may drop entries),
    so we use `∃ n, Component Q n` to package the component with its pool size. -/
structure MacroStateAt (Q : Type*) where
  /-- Size of the component's rank pool. -/
  poolSize : ℕ
  /-- The successor component. -/
  comp : Component Q poolSize

/-- Tree-preserving `macroTransition` (R4): wraps `msComponentTransition`
    (merge + normalize + preSliceToComponent), producing a `MacroStateAt`
    whose `comp.rank i = (transSliceM …).get i |>.r` (the slice's `.r` field,
    NOT `id`).  The rank tree is preserved, so `rankProfile` is a
    multi-element rank-tree path.  Parametrized by the merge strategy `σ`
    (det:1128–1133); the identity strategy recovers the Muller–Schupp
    pipeline. -/
noncomputable def macroTransition (nba : NA.Buchi Q Symbol) [Fintype Q]
    (ms : MacroStateAt Q) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba ms.comp x)).slice).length) :
    MacroStateAt Q :=
  ⟨(transSliceM nba ms.comp x σ hpos).length,
   msComponentTransition nba ms.comp x σ hpos⟩

/-! ## The identity-strategy bridges -/

end LeanNbadet.Determinize.Soundness
