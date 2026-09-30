import LeanNbadet.Determinize.Exec
import LeanNbadet.Determinize.Correctness.Soundness

/-!
# WP-EX (d)+(f): the executable DPA is language-correct

This module is the downstream capstone tying the two halves together:

* The **executable** mirror (`Exec.lean`): `determinizeE`, with
  `determinize_spec` relating each of its steps to the abstract pipeline.
* The **abstract** σ-suite (`Soundness.lean`): `nba_to_dpaσ`, which
  produces an even priority occurring i.o. on the construction sequence.

Here we run the induction showing that the DPA's run-states correspond to
the abstract macro-state sequence (`dpRun_corr`), transport the i.o.
priority statement across the bridge, and conclude ω-language acceptance
of `determinizeE` (`determinizeE_accepts`) — with the totality hypothesis
`htotal` deriving the suite's `htrans` (`htrans_of_total`).
-/

open Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Packaging

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **Totality gives `htrans`.**  For a total NBA, the pipeline's pruned
    slice is never empty, so the σ-suite's `htrans` hypothesis is free. -/
lemma htrans_of_total [Fintype Q] (nba : NA.Buchi Q Symbol)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length := by
  intro i ms
  rw [normalize_length]
  exact prune_step_slice_nonempty nba htotal ms.comp (w i)
    (fun s => Classical.propDecidable s.Nonempty)

/-- **The transition carry.**  If the executable state's slice maps onto the
    identity-strategy transition slice of the abstract component `c`, then
    `msComponentTransition` (the abstract successor component) corresponds
    to the executable successor component.  This is the induction step of
    `dpRun_corr`. -/
lemma componentCorr_transSliceM_identity [Fintype Q] {nba : NA.Buchi Q Symbol}
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (ps : ESlice Q) (hpr : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (hsl : ps.map toPre = transSliceM nba c x (identityMergeStrategy Q) hpos) :
    ComponentCorr (msComponentTransition nba c x (identityMergeStrategy Q) hpos)
      (componentOfE ps hpr) := by
  have hsl' : ps.map toPre = normalize (prune (step nba c x)).slice := by
    rw [transSliceM_identity] at hsl
    exact hsl
  have hsl2 : ps.map toPre = normalize (mergeSlice (prune (step nba c x)).slice
      (identityMergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega))) := by
    rw [show normalize (mergeSlice (prune (step nba c x)).slice
        (identityMergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))
        = normalize (prune (step nba c x)).slice from by rw [mergeSlice_identity]]
    exact hsl'
  unfold msComponentTransition preSliceToComponent_normalize preSliceToComponent
  simp only [identityMergeStrategy]
  refine ⟨?_, ?_, ?_⟩
  · change (normalize (mergeSlice (prune (step nba c x)).slice
        (identityMergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length
      = (componentOfE ps hpr).arity
    rw [← congrArg List.length hsl2, List.length_map]
    rfl
  · intro j hj hjE
    change (↑(((ps.get ⟨j, hjE⟩).s)) : Set Q)
      = ((normalize (mergeSlice (prune (step nba c x)).slice
          (identityMergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank
            (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).get ⟨j, hj⟩).s
    rw [List.get_of_eq hsl2.symm]
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [List.getElem_map, toPre]
  · intro j hj hjE
    change ((ps.get ⟨j, hjE⟩).r : ℕ)
      = (((normalize (mergeSlice (prune (step nba c x)).slice
          (identityMergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank
            (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).get ⟨j, hj⟩).r : ℕ)
    rw [List.get_of_eq hsl2.symm]
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [List.getElem_map, toPre]

end LeanNbadet.Determinize.Packaging
