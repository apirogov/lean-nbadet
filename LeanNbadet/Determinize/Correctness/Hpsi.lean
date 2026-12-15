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
# The ψ-translation (ANC) lemma family for `hmono` (det:1468–1496)

Standalone, explicitly-parameterized versions of the `have`-ladder that used
to live inside `hmono_step` (Soundness.lean).

**Common setup.** Fix:

* a component `c : Component Q poolSize`, a symbol `x`,
* the pipeline slices `ps = step c x`, `pr = prune ps` (we phrase hypotheses
  concretely about `(prune (step c x))` so that no `let`-unfolding is needed
  at the call sites),
* a threshold `k` with `hdom : k ≤ (prune (step c x)).domRank`,
* a "next" component `c₁ : Component Q n` (the transition's target) together
  with the two facts that tie it to the slices:
  - `hc1_rank : ∀ i : Fin c₁.arity, (c₁.rank i : ℕ) = (ns.get i).r` where
    `ns = normalize (prune (step c x)).slice`, and
  - `hc1_sets : ∀ i, c₁.sets i = (ns.get i).s`

Then every position `j` with `(c.rank j : ℕ) < k` has a surviving right-child
entry in the pruned slice; the position map `ψ j` picks the canonical slot.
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
