/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginChecks
public import LeanNbadet.Determinize.PruneZero

/-!
# `MComponent.castLE` commutes with `step` up to rank-0 bits

The rank-`0` prune scan consumes a pre-slice only through `zeroBit`
(`PruneZero`), which records the non-emptiness of the set and whether the rank
is `0`.  Casting a component into a larger shared rank pool keeps its sets and
its rank values unchanged, and `step` re-derives both the child sets and the
inherited right-child ranks from the source component.  The only ranks that
move are the fresh left-child ranks `pool + off + i` (respectively
`pool' + off' + i`), which are positive on both sides because a component's
arity is at most its pool size.  Hence the `zeroBit`-coded step output is
invariant under `MComponent.castLE`.

This is the ingredient needed to transport rank-`0` green/red statements
across a pool extension (for example the active-to-extended-setup component map
of the rejecting plugin).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Casting a component to a larger shared rank pool leaves the `zeroBit`-coded
step output unchanged: neither the child sets nor the (in)equality of a rank
with `0` depend on the ambient pool size. -/
lemma step_castLE_zeroBits_eq [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (nba : NA.Buchi Q Symbol) {pool pool' : ℕ}
    (c : MComponent Q pool) (hle : pool ≤ pool') (x : Symbol)
    (off off' poolSize poolSize' : ℕ)
    (h1 : pool + off + c.arity ≤ poolSize)
    (h2 : pool' + off' + (MComponent.castLE hle c).arity ≤ poolSize') :
    (MComponent.step nba (MComponent.castLE hle c) x off' poolSize' h2).toPreSlice.map
        (zeroBit (Q := Q)) =
      (MComponent.step nba c x off poolSize h1).toPreSlice.map (zeroBit (Q := Q)) := by
  classical
  simp only [MComponent.toPreSlice, List.map_ofFn, Function.comp_def]
  change List.ofFn (fun j : Fin (c.arity * 2) =>
      zeroBit (Q := Q) ⟨(MComponent.castLE hle c).stepSet nba x j,
        ((MComponent.castLE hle c).stepRank off' poolSize' h2 j).val⟩) =
    List.ofFn (fun j : Fin (c.arity * 2) =>
      zeroBit (Q := Q) ⟨c.stepSet nba x j, (c.stepRank off poolSize h1 j).val⟩)
  apply List.ofFn_inj.mpr
  funext j
  simp only [zeroBit, MComponent.stepSet, MComponent.stepRank, MComponent.castLE_stepSplit,
    MComponent.castLE_leftChild, MComponent.castLE_rightChild]
  have hjval : (j : ℕ) < c.arity * 2 := j.isLt
  have harity : 0 < c.arity := by omega
  have hpl : c.arity ≤ pool := c.arity_le_poolSize
  have hpl' : c.arity ≤ pool' := by
    have h := (MComponent.castLE hle c).arity_le_poolSize
    rwa [MComponent.castLE_arity] at h
  by_cases hb : (c.stepSplit j).2.val = 0
  · simp only [hb, ite_true,
      decide_eq_false (by omega : ¬ (pool' + off' + (c.stepSplit j).1.val = 0)),
      decide_eq_false (by omega : ¬ (pool + off + (c.stepSplit j).1.val = 0))]
  · simp only [hb]
    rfl

end LeanNbadet.Determinize
