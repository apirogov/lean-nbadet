import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MacroState

/-!
# Modular transition layer (thesis `optimizations.tex` §1)

The parts of the modular construction that operate on the list representation
(`PreSlice`): per-tuple `prune` (det:402–429, opt:236–238), the per-tuple
`merge` (opt:246–249) and the global `normalize` (opt:250–251).  The state
types and `step`/`relocate` live in `MacroState.lean`.

Thesis references: `opt:NNN` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
-/

namespace LeanNbadet.Determinize

open Set Cslib Automata

namespace MComponent

/-- The component as a pre-slice — the list representation that `prune`,
    `mergeSlice` and their lemmas consume.  Entry `i` is `(Sᵢ, αᵢ)`. -/
def toPreSlice (c : MComponent Q poolSize) : PreSlice Q :=
  List.ofFn (fun i : Fin c.arity => (⟨c.sets i, (c.rank i).val⟩ : PreEntry Q))

@[simp] lemma toPreSlice_length (c : MComponent Q poolSize) :
    c.toPreSlice.length = c.arity := by
  simp [toPreSlice]

/-- Per-tuple `prune` (det:402–429; opt:236–238): consolidate the component's
    tuple and collect its green/red signal ranks and its (tuple-local)
    priority.  The global signals are the unions of these over the tuples
    (opt:238–244). -/
noncomputable def mPrune (c : MComponent Q poolSize) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] : PruneResult Q :=
  prune c.toPreSlice (dec := dec)

end MComponent

end LeanNbadet.Determinize
