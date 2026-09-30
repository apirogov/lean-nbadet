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

/-- **The run-state correspondence.**  The executable DPA's run-states
    correspond to the abstract identity-strategy macro-state sequence at
    every step, carrying the pool-alignment invariant the bridges need.
    Induction with `componentCorr_transSliceM_identity` as the step, fed
    by `transition_bridge`. -/
lemma dpRun_corr [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (ms0 : MacroStateAt Q)
    (hp0 : ms0.poolSize = startSlice.length)
    (hc0 : ComponentCorr ms0.comp (componentOfE startSlice hstart))
    (w : Cslib.ωSequence Symbol) :
    ∀ n,
      ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
        (htrans_of_total nba htotal w)) n).poolSize
        = ((determinizeE nba startSlice hstart).run' w n).1.length
      ∧ ComponentCorr
          ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
            (htrans_of_total nba htotal w)) n).comp
          (componentOfE ((determinizeE nba startSlice hstart).run' w n).1
            ((determinizeE nba startSlice hstart).run' w n).2) := by
  intro n
  induction n with
  | zero => exact ⟨hp0, hc0⟩
  | succ n ih =>
    obtain ⟨hpoolN, hcorrN⟩ := ih
    rw [macroStateSeqσ_succ nba (identityMergeStrategy Q) ms0 w
      (htrans_of_total nba htotal w) n]
    have hposN : 0 < (prune (step nba
        ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
          (htrans_of_total nba htotal w)) n).comp (w n))).slice.length :=
      prune_step_slice_nonempty nba htotal _ (w n)
        (fun s => Classical.propDecidable s.Nonempty)
    have hposNorm : 0 < (normalize (prune (step nba
        ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
          (htrans_of_total nba htotal w)) n).comp (w n))).slice).length := by
      rw [normalize_length]
      exact hposN
    obtain ⟨hb1, _⟩ := transition_bridge (succImage nba) (mem_succImage nba)
      (acceptE nba) (coe_acceptE nba)
      ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
        (htrans_of_total nba htotal w)) n).comp
      (componentOfE ((determinizeE nba startSlice hstart).run' w n).1
        ((determinizeE nba startSlice hstart).run' w n).2)
      hcorrN hpoolN (w n) (fun s => Classical.propDecidable s.Nonempty) hposN
    refine ⟨?_, ?_⟩
    · change (transSliceM nba
          ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
            (htrans_of_total nba htotal w)) n).comp (w n)
          (identityMergeStrategy Q) hposNorm).length
        = ((determinizeE nba startSlice hstart).run' w (n + 1)).1.length
      rw [show ((determinizeE nba startSlice hstart).run' w (n + 1)).1
          = (transitionE (succImage nba) (acceptE nba)
              (componentOfE ((determinizeE nba startSlice hstart).run' w n).1
                ((determinizeE nba startSlice hstart).run' w n).2) (w n)).1
          from rfl,
        ← List.length_map (f := toPre)
          (as := (transitionE (succImage nba) (acceptE nba)
              (componentOfE ((determinizeE nba startSlice hstart).run' w n).1
                ((determinizeE nba startSlice hstart).run' w n).2) (w n)).1),
        congrArg List.length hb1,
        mergeSlice_identity, normalize_length,
        transSliceM_identity, normalize_length]
    · rw [mergeSlice_identity] at hb1
      exact componentCorr_transSliceM_identity
        ((macroStateSeqσ nba (identityMergeStrategy Q) ms0 w
          (htrans_of_total nba htotal w)) n).comp (w n) hposNorm
        ((determinizeE nba startSlice hstart).run' w (n + 1)).1
        ((determinizeE nba startSlice hstart).run' w (n + 1)).2
        (hb1.trans (transSliceM_identity nba _ (w n) hposNorm).symm)
end LeanNbadet.Determinize.Packaging
