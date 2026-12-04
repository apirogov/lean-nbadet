/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E2

/-!
# completeness E2Transition — identity-transition bridges

The identity-merge transition spec and its arity bridge, used by the base
executable completeness assembly in `Main`.  The σ-general transition analysis
lives in `E2σ`.

## Contents
- `pipeSpec`, `msComponentTransition_arity_eq`.
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## The transition spec and the next-component connections

A named spec for the identity transition's merge (the `σ.choose` argument of
`msComponentTransition`/`transSliceM`), plus the two rfl-connections between
a component's projections and the transition slice.  This avoids the
internal-argument plumbing entirely. -/

/-- The merge spec of the identity transition at `(c, x)`. -/
noncomputable def pipeSpec [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  (identityMergeStrategy Q).choose (prune (step nba c x)).slice
    (prune (step nba c x)).domRank (prune (step nba c x)).green
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)


/-- The arity of the next component is the merged slice's length. -/
lemma msComponentTransition_arity_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity
      = (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)).length := by
  unfold msComponentTransition preSliceToComponentNormalize preSliceToComponent
  change (normalize (mergeSlice (prune (step nba c x)).slice _)).length
    = (mergeSlice (prune (step nba c x)).slice (pipeSpec nba c x hpos)).length
  rw [normalize_length, mergeSlice_length, mergeSlice_length]
  rfl


end LeanNbadet.Determinize.Completeness
