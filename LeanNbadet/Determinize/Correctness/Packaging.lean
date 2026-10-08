/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Determinize.Correctness.Soundness

/-!
# The executable DPA is language-correct

This module is the downstream capstone tying the two halves together:

* The **executable** mirror (`Exec.lean`): `determinizeE`, with
  `determinize_spec` relating each of its steps to the abstract pipeline.
* The **abstract** σ-suite (`Soundness.lean`): `nba_to_dpaσ`, which
  produces an even priority occurring i.o. on the construction sequence.

The generic block proves the run-state correspondence (`dpRun_corr_G`) and
the i.o. priority transport (`prioSeq_eq_pipeline_G`) for any compatible
strategy pair; the identity theorems (`dpRun_corr`, `prioSeq_eq_pipeline`,
`determinizeE_accepts`) are *derived* specializations at
`strategyCorr_identity`, via `determinizeG_identity` (Exec.lean).  The
totality hypothesis `htotal` derives the suite's `htrans` (`htrans_of_total`).

Thesis: soundness is `lem:nba_to_dpa` (det:1424); the overall statement is
`thm:det_correctness` (det:1308–1313); the strategy emulations are
`prp:emulate-safra` (det:1289–1294).
-/

@[expose] public section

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

/-- The canonical start slice: one entry holding the NBA's start states
    with the fresh rank `0`. -/
noncomputable def startSlice [Fintype Q] (nba : NA.Buchi Q Symbol) : ESlice Q :=
    [⟨nba.start.toFinset, 0⟩]

lemma startSlice_rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol) :
    ∀ i : Fin (startSlice nba).length, ((startSlice nba).get i).r < (startSlice nba).length := by
  intro i
  have h0 : (i : ℕ) = 0 := by
    have hi := i.isLt
    simp only [startSlice, List.length_cons, List.length_nil] at hi
    omega
  have hi_eq : i = ⟨0, by simp [startSlice]⟩ := Fin.ext h0
  rw [hi_eq]
  simp [startSlice]

lemma startSlice_get [Fintype Q] (nba : NA.Buchi Q Symbol) (i : Fin (startSlice nba).length) :
    (startSlice nba).get i = ⟨nba.start.toFinset, 0⟩ := by
  have h0 : (i : ℕ) = 0 := by
    have hi := i.isLt
    simp only [startSlice, List.length_cons, List.length_nil] at hi
    omega
  have hi_eq : i = ⟨0, by simp [startSlice]⟩ := Fin.ext h0
  rw [hi_eq]
  rfl

/-- The canonical initial macro-state: one set holding the NBA's start
    states with the fresh rank `0` (the abstract mirror of `startSlice`). -/
noncomputable def initialMacroState (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty) : MacroStateAt Q :=
  ⟨1, { arity := 1
      , arity_pos := Nat.one_pos
      , sets := fun _ => nba.start
      , rank := fun _ => 0
      , rank_injective := fun i j _ => Subsingleton.elim i j
      , disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      , nonempty := fun _ => hne }⟩

lemma initialMacroState_poolSize [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty) :
    (initialMacroState nba hne).poolSize = (startSlice nba).length := rfl

lemma initialMacroState_corr [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty) :
    ComponentCorr (initialMacroState nba hne).comp
      (componentOfE (startSlice nba) (startSlice_rank_lt nba)) :=
  { arity_eq := rfl
  , sets_eq := fun j _ hjE => by
      change (↑(((startSlice nba).get ⟨j, hjE⟩).s)) = nba.start
      rw [startSlice_get]
      exact Set.coe_toFinset nba.start
  , rank_eq := fun j _ hjE => by
      change (((startSlice nba).get ⟨j, hjE⟩).r) = 0
      rw [startSlice_get] }

lemma initialMacroState_hinit (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty) {q : Q} (hq : q ∈ nba.start) :
    q ∈ (initialMacroState nba hne).comp.Qt :=
  Set.mem_iUnion.mpr ⟨⟨0, by simp [initialMacroState]⟩, hq⟩

/-! ## The generic language-level correctness (`determinizeG`) -/

/-- The abstract strategy's choice at a component transition (a named spec
    for `transSliceM`/`msComponentTransition`). -/
noncomputable def absSpec [Fintype Q] (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) (σsAbs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    MergeSpec (prune (step nba c x)).slice (prune (step nba c x)).domRank :=
  σsAbs.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
    (prune (step nba c x)).green
    (by have hlen := normalize_length (prune (step nba c x)).slice; omega)

lemma transSliceM_eq_absSpec [Fintype Q] {nba : NA.Buchi Q Symbol} {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) (σsAbs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    transSliceM nba c x σsAbs hpos
      = normalize (mergeSlice (prune (step nba c x)).slice (absSpec nba c x σsAbs hpos)) := rfl

/-- **The generic transition carry:** if the executable state's slice maps
    onto the `σsAbs`-transition slice of the abstract component `c`, then
    `msComponentTransition` corresponds to the executable successor. -/
lemma componentCorr_transSliceM_gen [Fintype Q] {nba : NA.Buchi Q Symbol}
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) (σsAbs : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    (ps : ESlice Q) (hpr : ∀ i : Fin ps.length, (ps.get i).r < ps.length)
    (hsl : ps.map toPre = normalize (mergeSlice (prune (step nba c x)).slice
      (absSpec nba c x σsAbs hpos))) :
    ComponentCorr (msComponentTransition nba c x σsAbs hpos) (componentOfE ps hpr) := by
  unfold msComponentTransition preSliceToComponentNormalize preSliceToComponent
  refine ⟨?_, ?_, ?_⟩
  · change (normalize (mergeSlice (prune (step nba c x)).slice
        (absSpec nba c x σsAbs hpos))).length = (componentOfE ps hpr).arity
    rw [← congrArg List.length hsl, List.length_map]
    rfl
  · intro j hj hjE
    change (↑((ps.get ⟨j, hjE⟩).s) : Set Q)
      = ((normalize (mergeSlice (prune (step nba c x)).slice
          (absSpec nba c x σsAbs hpos))).get ⟨j, hj⟩).s
    rw [List.get_of_eq hsl.symm]
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [List.getElem_map, toPre]
  · intro j hj hjE
    change ((ps.get ⟨j, hjE⟩).r : ℕ)
      = (((normalize (mergeSlice (prune (step nba c x)).slice
          (absSpec nba c x σsAbs hpos))).get ⟨j, hj⟩).r : ℕ)
    rw [List.get_of_eq hsl.symm]
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [List.getElem_map, toPre]

/-- **Strategy compatibility.**  The executable strategy `σs` and the
    abstract strategy `σsAbs` produce the same merged slice at corresponding
    arguments (the representation/equality hypotheses connect a concrete
    executable slice with an abstract one). -/
structure StrategyCorr [DecidableEq Q] (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) :
    Prop where
  compat : ∀ (psE : ESlice Q) (kE : ℕ) (GE : List ℕ) (hE : 0 < psE.length)
      (ps : PreSlice Q) (kA : ℕ) (GA : Set ℕ) (hA : 0 < ps.length),
    ps = psE.map toPre → kA = kE → GA = {n : ℕ | n ∈ GE} →
    mergeSlice ps (σsAbs.choose ps kA GA hA)
      = mergeSlice (psE.map toPre) (σs.choose psE kE GE hE).toMergeSpec

/-- The `determinizeG` transition slice is the generic transition's slice. -/
lemma determinizeG_tr_slice [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (c : DState Q) (x : Symbol)
    (hposE : 0 < (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE c.1 c.2) x)).slice.length) :
    ((determinizeG nba σs startSlice hstart).tr c x).1
      = (transitionGE (succImage nba) (acceptE nba) (componentOfE c.1 c.2) x
          (σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).slice
            (pruneE (stepE (succImage nba) (acceptE nba)
              (componentOfE c.1 c.2) x)).domRank (pruneE (stepE (succImage nba) (acceptE nba)
                  (componentOfE c.1 c.2) x)).green hposE)).1 := by
  dsimp only [determinizeG, dtrG, nextSliceGE, mergeSliceGEOpt, transitionGE]
  rw [dite_eq_left hposE]

/-- **The generic run-state correspondence.**  For a compatible pair
    (`σs` executable, `σsAbs` abstract), the `determinizeG` run-states
    correspond to the abstract `σsAbs` macro-state sequence at every step. -/
lemma dpRun_corr_G [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (startSlice : ESlice Q)
    (hstart : ∀ i : Fin startSlice.length, (startSlice.get i).r < startSlice.length)
    (ms0 : MacroStateAt Q)
    (hp0 : ms0.poolSize = startSlice.length)
    (hc0 : ComponentCorr ms0.comp (componentOfE startSlice hstart))
    (w : Cslib.ωSequence Symbol) :
    ∀ n,
      ((macroStateSeqσ nba σsAbs ms0 w (htrans_of_total nba htotal w)) n).poolSize
        = ((determinizeG nba σs startSlice hstart).run' w n).1.length
      ∧ ComponentCorr
          ((macroStateSeqσ nba σsAbs ms0 w (htrans_of_total nba htotal w)) n).comp
          (componentOfE ((determinizeG nba σs startSlice hstart).run' w n).1
            ((determinizeG nba σs startSlice hstart).run' w n).2) := by
  intro n
  induction n with
  | zero => exact ⟨hp0, hc0⟩
  | succ n ih =>
    obtain ⟨hpoolN, hcorrN⟩ := ih
    rw [macroStateSeqσ_succ nba σsAbs ms0 w (htrans_of_total nba htotal w) n]
    set cN : Component Q ((macroStateSeqσ nba σsAbs ms0 w
        (htrans_of_total nba htotal w)) n).poolSize :=
      ((macroStateSeqσ nba σsAbs ms0 w (htrans_of_total nba htotal w)) n).comp with hcN
    set psN : ESlice Q := ((determinizeG nba σs startSlice hstart).run' w n).1 with hpsN
    set hprN : ∀ i : Fin psN.length, (psN.get i).r < psN.length :=
      ((determinizeG nba σs startSlice hstart).run' w n).2 with hhprN
    have hposA : 0 < (prune (step nba cN (w n))).slice.length :=
      prune_step_slice_nonempty nba htotal cN (w n)
        (fun s => Classical.propDecidable s.Nonempty)
    have hposNorm : 0 < (normalize (prune (step nba cN (w n))).slice).length := by
      rw [normalize_length]
      exact hposA
    have hpb := prune_step_result_bridge (succImage nba)
      (fun q x q' => mem_succImage nba q x q') (acceptE nba) (coe_acceptE nba)
      cN (componentOfE psN hprN) hcorrN hpoolN (w n)
      (fun s => Classical.propDecidable s.Nonempty)
    have hslice : (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE psN hprN) (w n))).slice.map toPre
        = (prune (step nba cN (w n))).slice :=
      congrArg PruneResult.slice hpb
    have hdom : (prune (step nba cN (w n))).domRank
        = (pruneE (stepE (succImage nba) (acceptE nba)
            (componentOfE psN hprN) (w n))).domRank :=
      (congrArg PruneResult.domRank hpb).symm
    have hgreen : (prune (step nba cN (w n))).green
        = {m : ℕ | m ∈ (pruneE (stepE (succImage nba) (acceptE nba)
            (componentOfE psN hprN) (w n))).green} :=
      (congrArg PruneResult.green hpb).symm
    have hposE : 0 < (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE psN hprN) (w n))).slice.length := by
      rw [← List.length_map (f := toPre)
          (as := (pruneE (stepE (succImage nba) (acceptE nba)
            (componentOfE psN hprN) (w n))).slice),
        congrArg List.length hslice]
      exact hposA
    set σE : EMergeSpec (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE psN hprN) (w n))).slice
        (pruneE (stepE (succImage nba) (acceptE nba)
          (componentOfE psN hprN) (w n))).domRank :=
      σs.choose (pruneE (stepE (succImage nba) (acceptE nba)
        (componentOfE psN hprN) (w n))).slice
        (pruneE (stepE (succImage nba) (acceptE nba)
          (componentOfE psN hprN) (w n))).domRank
              (pruneE (stepE (succImage nba) (acceptE nba) (componentOfE psN hprN) (w n))).green
              hposE with hσE
    have hb1 := (transition_bridge_gen (succImage nba)
      (fun q x q' => mem_succImage nba q x q') (acceptE nba) (coe_acceptE nba)
      cN (componentOfE psN hprN) hcorrN hpoolN (w n)
      (fun s => Classical.propDecidable s.Nonempty) σE).1
    set psS : ESlice Q := (transitionGE (succImage nba) (acceptE nba)
      (componentOfE psN hprN) (w n) σE).1 with hpsS
    have hsucc : ((determinizeG nba σs startSlice hstart).run' w (n + 1)).1 = psS := by
      change ((determinizeG nba σs startSlice hstart).tr
        ((determinizeG nba σs startSlice hstart).run' w n) (w n)).1 = psS
      rw [determinizeG_tr_slice nba σs startSlice hstart
        ((determinizeG nba σs startSlice hstart).run' w n) (w n) hposE]
    have hprS : ∀ i : Fin psS.length, (psS.get i).r < psS.length := by
      rw [← hsucc]
      exact ((determinizeG nba σs startSlice hstart).run' w (n + 1)).2
    have hT1 : transSliceM nba cN (w n) σsAbs hposNorm
        = normalize (mergeSlice (prune (step nba cN (w n))).slice
            (absSpec nba cN (w n) σsAbs hposNorm)) :=
      transSliceM_eq_absSpec cN (w n) σsAbs hposNorm
    have hsl : psS.map toPre = transSliceM nba cN (w n) σsAbs hposNorm := by
      rw [hT1]
      have hcompat := hσ.compat (pruneE (stepE (succImage nba) (acceptE nba)
          (componentOfE psN hprN) (w n))).slice
        (pruneE (stepE (succImage nba) (acceptE nba)
          (componentOfE psN hprN) (w n))).domRank
        (pruneE (stepE (succImage nba) (acceptE nba)
          (componentOfE psN hprN) (w n))).green hposE
        (prune (step nba cN (w n))).slice (prune (step nba cN (w n))).domRank
        (prune (step nba cN (w n))).green hposA
        hslice.symm hdom hgreen
      rw [show absSpec nba cN (w n) σsAbs hposNorm
          = σsAbs.choose (prune (step nba cN (w n))).slice
              (prune (step nba cN (w n))).domRank
              (prune (step nba cN (w n))).green hposA from rfl]
      rw [hcompat]
      exact hb1
    refine ⟨?_, ?_⟩
    · change (transSliceM nba cN (w n) σsAbs hposNorm).length
        = ((determinizeG nba σs startSlice hstart).run' w (n + 1)).1.length
      rw [hsucc, ← List.length_map (f := toPre) (as := psS), ← congrArg List.length hsl]
    · have hstate : ((determinizeG nba σs startSlice hstart).run' w (n + 1))
          = (⟨psS, hprS⟩ : DState Q) := Subtype.ext hsucc
      rw [hstate]
      exact componentCorr_transSliceM_gen cN (w n) σsAbs hposNorm psS hprS hsl

/-- **The generic priority sequence is the pipeline's priority sequence**
    (the `σsAbs` macro-state sequence), by `dpRun_corr_G` plus
    `determinizeG_spec` at every step. -/
lemma prioSeq_eq_pipeline_G [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hne : nba.start.Nonempty) (w : Cslib.ωSequence Symbol) :
    ∀ n, (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n
      = (prune (step nba
          ((macroStateSeqσ nba σsAbs (initialMacroState nba hne) w
            (htrans_of_total nba htotal w)) n).comp (w n))).priority := by
  intro n
  have hcorr := dpRun_corr_G nba σs σsAbs hσ htotal (startSlice nba) (startSlice_rank_lt nba)
    (initialMacroState nba hne) (initialMacroState_poolSize nba hne)
    (initialMacroState_corr nba hne) w
  set cN : Component Q ((macroStateSeqσ nba σsAbs (initialMacroState nba hne) w
      (htrans_of_total nba htotal w)) n).poolSize :=
    ((macroStateSeqσ nba σsAbs (initialMacroState nba hne) w
      (htrans_of_total nba htotal w)) n).comp with hcN
  set psN : ESlice Q := ((determinizeG nba σs (startSlice nba)
      (startSlice_rank_lt nba)).run' w n).1 with hpsN
  set hprN : ∀ i : Fin psN.length, (psN.get i).r < psN.length :=
    ((determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).run' w n).2 with hhprN
  have hposA : 0 < (prune (step nba cN (w n))).slice.length :=
    prune_step_slice_nonempty nba htotal cN (w n)
      (fun s => Classical.propDecidable s.Nonempty)
  have hpb := prune_step_result_bridge (succImage nba)
    (fun q x q' => mem_succImage nba q x q') (acceptE nba) (coe_acceptE nba)
    cN (componentOfE psN hprN) (hcorr n).2 (hcorr n).1 (w n)
    (fun s => Classical.propDecidable s.Nonempty)
  have hslice : (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE psN hprN) (w n))).slice.map toPre
      = (prune (step nba cN (w n))).slice :=
    congrArg PruneResult.slice hpb
  have hposE : 0 < (pruneE (stepE (succImage nba) (acceptE nba)
      (componentOfE psN hprN) (w n))).slice.length := by
    rw [← List.length_map (f := toPre)
        (as := (pruneE (stepE (succImage nba) (acceptE nba)
          (componentOfE psN hprN) (w n))).slice),
      congrArg List.length hslice]
    exact hposA
  exact (determinizeG_spec nba σs (startSlice nba) (startSlice_rank_lt nba)
    ((determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).run' w n)
    (fun s => Classical.propDecidable s.Nonempty)
    cN (hcorr n).1 (hcorr n).2 (w n) hposE).1

/-- **The identity strategies are compatible** (both reduce to
    `identityMergeSpec`). -/
lemma strategyCorr_identity [DecidableEq Q] :
    StrategyCorr (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q) where
  compat := by
    intro psE kE GE hE ps kA GA hA hps hk hG
    cases hps
    simp only [identityMergeStrategy]
    rw [mergeSlice_identity, identityEMergeSpec_toMergeSpec, mergeSlice_identity]

/-- **The Safra strategies are compatible.**  The executable grouping is
    exactly the abstract Safra grouping on represented slices (their
    boundary-cut predicates agree, hence so do the group labels). -/
theorem strategyCorr_safra [DecidableEq Q] :
    StrategyCorr (safraEMergeStrategy Q) (safraStrategy Q) where
  compat := by
    intro psE kE GE hE ps kA GA hA hps hk hG
    subst hps
    apply mergeSlice_congr_grp
    intro i
    change safraGrpFun (psE.map toPre) kA GA (i : ℕ) = safraGrpFunE psE kE GE (i : ℕ)
    rw [safraGrpFunE_eq, ← hk, ← hG]

/-- **The max-collapse strategies are compatible.**  Both are the greedy
    coarsest admissible grouping: the abstract label `maxGrp` is the count of
    forced boundaries (`maxGrp_eq_count`), which is the executable
    `maxCollapseGrp` (`maxCollapseGrp_eq_count`). -/
theorem strategyCorr_maxCollapse [DecidableEq Q] :
    StrategyCorr (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q) where
  compat := by
    intro psE kE GE hE ps kA GA hA hps hk hG
    subst hps
    apply mergeSlice_congr_grp
    intro i
    change maxGrp (psE.map toPre) kA hA i
      = (maxCollapseEMergeSpec psE kE hE).toMergeSpec.grp i
    change maxGrp (psE.map toPre) kA hA i
      = maxCollapseGrp psE kE
          (Fin.cast (by simp : (psE.map toPre).length = psE.length) i)
    rw [← hk, maxGrp_eq_count, maxCollapseGrp_eq_count,
      show (Fin.cast (by simp : (psE.map toPre).length = psE.length) i : ℕ) = (i : ℕ)
        from by simp]

/-- **The language level: `determinizeG` accepts the NBA's language**
    (lem:nba_to_dpa, det:1424) for any compatible strategy pair.  The generic
    mirror of `determinizeE_accepts`. -/
theorem determinizeG_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)) w := by
  have hne : nba.start.Nonempty :=
    ⟨acceptingRun nba w haccept 0, acceptingRun_start nba w haccept⟩
  obtain ⟨m, hio, heven, hno⟩ :=
    nba_to_dpaσ nba σsAbs w haccept (initialMacroState nba hne)
      (initialMacroState_hinit nba hne (acceptingRun_start nba w haccept))
      (htrans_of_total nba htotal w)
  have hprio := prioSeq_eq_pipeline_G nba σs σsAbs hσ htotal hne w
  refine ⟨m, heven, ?_, ?_⟩
  · rw [Filter.frequently_atTop]
    intro j
    obtain ⟨i, hi, hpi⟩ := hio j
    exact ⟨i, hi, by rw [hprio i]; exact hpi⟩
  · intro p hp hfreq
    obtain ⟨i₀, hi₀⟩ := hno p hp
    obtain ⟨i, hi, hpi⟩ := (Filter.frequently_atTop.mp hfreq) i₀
    exact hi₀ i hi (by rw [← hprio i]; exact hpi)

/-- **Executable Safra determinization accepts the NBA's language.** -/
theorem determinizeSafra_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
      (determinizeG nba (safraEMergeStrategy Q) (startSlice nba) (startSlice_rank_lt nba)) w :=
  determinizeG_accepts nba (safraEMergeStrategy Q) (safraStrategy Q)
    strategyCorr_safra htotal w haccept

/-- **Executable max-collapse determinization accepts the NBA's language.** -/
theorem determinizeMaxCollapse_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
      (determinizeG nba (maxCollapseEMergeStrategy (Q := Q)) (startSlice nba)
        (startSlice_rank_lt nba)) w :=
  determinizeG_accepts nba (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q)
    strategyCorr_maxCollapse htotal w haccept

/-! ## The identity specialization

The generic block above is the primary development.  The identity instances
(`determinizeE`, `strategyCorr_identity`) are specializations, not parallel
proofs: `determinizeG_identity` (Exec.lean) identifies
`determinizeG nba identityEMergeStrategy` with `determinizeE`. -/

/-- **The run-state correspondence** (`dpRun_corr_G` at the identity pair). -/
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
  have h := dpRun_corr_G nba (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    strategyCorr_identity htotal startSlice hstart ms0 hp0 hc0 w
  have hrun : ∀ n, (determinizeG nba (identityEMergeStrategy (Q := Q)) startSlice hstart).run' w n
      = (determinizeE nba startSlice hstart).run' w n := fun n =>
    congrArg (fun a => a.run' w n) (determinizeG_identity nba startSlice hstart)
  intro n
  have hn := h n
  rw [hrun n] at hn
  exact hn

/-- **The executable DPA's runs stay in a finite slice space:** every state
    reached along a run from the canonical start has slice length at most
    `|Q|` (the states are valid components after the first step, and the
    initial slice has length one).  Consequently all run states lie in the
    finite set of slices of length `≤ |Q|` with ranks in range. -/
theorem determinizeE_run_length_le [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n).1.length
      ≤ Fintype.card Q := by
  have hcorr := dpRun_corr nba htotal (startSlice nba) (startSlice_rank_lt nba)
    (initialMacroState nba hne) (initialMacroState_poolSize nba hne)
    (initialMacroState_corr nba hne) w
  rcases n with _ | m
  · have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
    change ((startSlice nba).length) ≤ Fintype.card Q
    simp only [startSlice, List.length_cons, List.length_nil]
    omega
  · rw [← (hcorr (m + 1)).1]
    rw [← macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
      (initialMacroState nba hne) w (htrans_of_total nba htotal w) (m + 1) (by omega)]
    exact Component.arity_le_card _


/-- **The finite-state executable DPA.**  `determinizeE` restricted to the
    finite type of slices of length at most `|Q|`; the fallback keeps the
    transition total, but `determinizeE_run_length_le` shows it is never
    taken along a run. -/
noncomputable def determinizeEFin [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty) :
    DPA {c : DState Q // c.1.length ≤ Fintype.card Q} Symbol where
  tr c x :=
    if h : (dtr (succImage nba) (acceptE nba) c.1 x).1.length ≤ Fintype.card Q then
      ⟨dtr (succImage nba) (acceptE nba) c.1 x, h⟩
    else c
  start := ⟨⟨startSlice nba, startSlice_rank_lt nba⟩, by
    have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
    change (startSlice nba).length ≤ Fintype.card Q
    simp only [startSlice, List.length_cons, List.length_nil]
    omega⟩
  prio c x := dprio (succImage nba) (acceptE nba) c.1 x

/-- **The finite DPA's run is the executable DPA's run** (the fallback branch
    is never taken, by the run bound). -/
lemma determinizeEFin_run [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    (determinizeEFin nba hne).run' w n
      = ⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n,
          determinizeE_run_length_le nba hne htotal w n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (determinizeEFin nba hne).tr ((determinizeEFin nba hne).run' w n) (w n)
      = ⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w (n + 1),
          determinizeE_run_length_le nba hne htotal w (n + 1)⟩
    rw [ih]
    change (if h : (dtr (succImage nba) (acceptE nba)
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)).1.length
          ≤ Fintype.card Q
        then (⟨dtr (succImage nba) (acceptE nba)
            ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n), h⟩ :
              {c : DState Q // c.1.length ≤ Fintype.card Q})
        else (⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n,
          determinizeE_run_length_le nba hne htotal w n⟩ :
              {c : DState Q // c.1.length ≤ Fintype.card Q}))
      = ⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w (n + 1),
          determinizeE_run_length_le nba hne htotal w (n + 1)⟩
    have hb : (dtr (succImage nba) (acceptE nba)
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)).1.length
        ≤ Fintype.card Q :=
      determinizeE_run_length_le nba hne htotal w (n + 1)
    rw [dite_eq_left hb]
    rfl

/-- The finite and executable DPA have the same priority sequence. -/
lemma determinizeEFin_prioSeq [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    (determinizeEFin nba hne).prioSeq w
      = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  change (determinizeEFin nba hne).prio ((determinizeEFin nba hne).run' w n) (w n)
    = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prio
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)
  rw [determinizeEFin_run nba hne htotal w n]
  rfl


/-! ## Totalization (the degenerate-NBA wrapper)

A fresh non-accepting sink `none` loops on every letter; a state with no
successor on the letter moves to the sink.  The language is unchanged, and
every state has a successor. -/

/-- The totalized NBA over `Option Q`. -/
noncomputable def totalize (nba : NA.Buchi Q Symbol) : NA.Buchi (Option Q) Symbol where
  Tr a x b := match a, b with
    | some q, some q' => nba.Tr q x q'
    | some q, none => ∀ q', ¬ nba.Tr q x q'
    | none, none => True
    | none, some _ => False
  start := some '' nba.start
  accept := some '' nba.accept

/-- The totalized NBA is total. -/
theorem totalize_total (nba : NA.Buchi Q Symbol) :
    ∀ (a : Option Q) (x : Symbol), ∃ b, (totalize nba).Tr a x b := by
  intro a x
  match a with
  | none => exact ⟨none, trivial⟩
  | some q =>
    by_cases h : ∃ q', nba.Tr q x q'
    · obtain ⟨q', hq'⟩ := h
      exact ⟨some q', hq'⟩
    · exact ⟨none, fun q' hq' => h ⟨q', hq'⟩⟩

/-- The totalized start is nonempty iff the original one is. -/
theorem totalize_start_nonempty (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty) :
    (totalize nba).start.Nonempty := by
  obtain ⟨q, hq⟩ := hne
  exact ⟨some q, q, hq, rfl⟩

/-- **Totalization preserves the language.** -/
theorem totalize_accepts_iff (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol) :
    ωAcceptor.Accepts (totalize nba) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    have hnotmem : none ∉ (totalize nba).accept := by
      rintro ⟨q, -, heq⟩
      cases heq
    -- the sink is absorbing
    have habs : ∀ k, ss k = none → ∀ m ≥ k, ss m = none := by
      intro k hk m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => simpa using hk
      | succ d ih =>
        have ht := hrun.trans (k + d)
        rw [ih] at ht
        cases hnext : ss (k + d + 1) with
        | none => rfl
        | some q' =>
          rw [hnext] at ht
          exact absurd ht (by simp [totalize])
    have hsome : ∀ k, ∃ q, ss k = some q := by
      intro k
      cases hk : ss k with
      | some q => exact ⟨q, rfl⟩
      | none =>
        exfalso
        obtain ⟨n, hn_acc, hn_ge⟩ :=
          (hacc.and_eventually (Filter.eventually_atTop.mpr ⟨k, fun n hn => hn⟩)).exists
        rw [habs k hk n hn_ge] at hn_acc
        exact hnotmem hn_acc
    let qs : ℕ → Q := fun n => (hsome n).choose
    have hqs : ∀ n, ss n = some (qs n) := fun n => (hsome n).choose_spec
    refine ⟨qs, ⟨?_, ?_⟩, ?_⟩
    · have hs0 := hrun.start
      rw [hqs 0] at hs0
      obtain ⟨q0, hq0, heq⟩ := hs0
      obtain rfl := Option.some.inj heq
      exact hq0
    · intro n
      have ht := hrun.trans n
      rw [hqs n, hqs (n + 1)] at ht
      exact ht
    · refine hacc.mono ?_
      intro n hn
      rw [hqs n] at hn
      obtain ⟨q, hq, heq⟩ := hn
      obtain rfl := Option.some.inj heq
      exact hq
  · rintro ⟨ss, hrun, hacc⟩
    refine ⟨fun n => some (ss n), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨ss 0, hrun.start, rfl⟩
    · intro n
      exact hrun.trans n
    · refine hacc.mono ?_
      intro n hn
      exact ⟨ss n, hn, rfl⟩

/-- The one-state DPA with the constant odd priority `1` accepts nothing. -/
def emptyDPA (Symbol : Type*) : DPA PUnit Symbol where
  tr _ _ := ⟨⟩
  start := ⟨⟩
  prio _ _ := 1

/-- The empty DPA accepts nothing. -/
theorem emptyDPA_accepts_false (Symbol : Type*) (w : Cslib.ωSequence Symbol) :
    ¬ ωAcceptor.Accepts (emptyDPA Symbol) w := by
  rintro ⟨e, heven, hfreq, -⟩
  have h1 : (1 : ℕ) ≠ e := by
    rintro rfl
    obtain ⟨k, hk⟩ := heven
    omega
  have hconst : (emptyDPA Symbol).prioSeq w = fun _ => 1 := by
    funext n
    rfl
  rw [hconst] at hfreq
  exact h1 (Filter.Frequently.exists hfreq).choose_spec


/-- **Every state of an executable run is a valid slice:** the run corresponds
    to the abstract component sequence (`dpRun_corr`), whose sets are nonempty
    and pairwise disjoint, and `ComponentCorr` transfers both properties. -/
lemma run_sliceValid [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    SliceValid ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n).1 := by
  have hc := (dpRun_corr nba htotal (startSlice nba) (startSlice_rank_lt nba)
    (initialMacroState nba hne) (initialMacroState_poolSize nba hne)
    (initialMacroState_corr nba hne) w n).2
  constructor
  · intro i
    have h1 := ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
      w (htrans_of_total nba htotal w)) n).comp.nonempty
      (⟨i.1, by rw [hc.arity_eq]; exact i.isLt⟩ : Fin _)
    have h2 := hc.sets_eq i.1 (by rw [hc.arity_eq]; exact i.isLt) i.isLt
    rw [← h2] at h1
    exact Finset.coe_nonempty.mp h1
  · refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj hij
    have h1 := ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
      w (htrans_of_total nba htotal w)) n).comp.disjoint
      (⟨i, by rw [hc.arity_eq]; exact hi⟩ : Fin _)
      (⟨j, by rw [hc.arity_eq]; exact hj⟩ : Fin _) (by
        intro heq
        exact hij.ne (by simpa using congrArg Fin.val heq))
    have h2 := hc.sets_eq i (by rw [hc.arity_eq]; exact hi) hi
    have h3 := hc.sets_eq j (by rw [hc.arity_eq]; exact hj) hj
    rw [← h2, ← h3] at h1
    exact Finset.disjoint_coe.mp h1

/-- **The DPA's priority sequence is the pipeline's priority sequence**
    (`prioSeq_eq_pipeline_G` at the identity pair). -/
lemma prioSeq_eq_pipeline [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hne : nba.start.Nonempty) (w : Cslib.ωSequence Symbol) :
    ∀ n, (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n
      = (prune (step nba
          ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
            (htrans_of_total nba htotal w)) n).comp (w n))).priority := by
  have h := prioSeq_eq_pipeline_G nba (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    strategyCorr_identity htotal hne w
  have hdpa := determinizeG_identity nba (startSlice nba) (startSlice_rank_lt nba)
  have hq : ∀ n, (determinizeG nba (identityEMergeStrategy (Q := Q))
        (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n
      = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n :=
    fun n => congrArg (fun a => a.prioSeq w n) hdpa
  intro n
  exact (hq n).symm.trans (h n)

/-- **The executable identity DPA accepts the NBA's language**
    (`determinizeG_accepts` at the identity pair). -/
theorem determinizeE_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w := by
  have h := determinizeG_accepts nba (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    strategyCorr_identity htotal w haccept
  rw [determinizeG_identity nba (startSlice nba) (startSlice_rank_lt nba)] at h
  exact h

end LeanNbadet.Determinize.Packaging
