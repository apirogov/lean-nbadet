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
/-- The canonical start slice: one entry holding the NBA's start states
    with the fresh rank `0`. -/
noncomputable def startSlice [Fintype Q] (nba : NA.Buchi Q Symbol) : ESlice Q := [⟨nba.start.toFinset, 0⟩]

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
noncomputable def initialMacroState [Fintype Q] (nba : NA.Buchi Q Symbol)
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
      show (↑(((startSlice nba).get ⟨j, hjE⟩).s)) = nba.start
      rw [startSlice_get]
      exact Set.coe_toFinset nba.start
  , rank_eq := fun j _ hjE => by
      show (((startSlice nba).get ⟨j, hjE⟩).r) = 0
      rw [startSlice_get] }

lemma initialMacroState_hinit [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty) {q : Q} (hq : q ∈ nba.start) :
    q ∈ (initialMacroState nba hne).comp.Q_t :=
  Set.mem_iUnion.mpr ⟨⟨0, by simp [initialMacroState]⟩, hq⟩

/-- **The DPA's priority sequence is the pipeline's priority sequence** (the
    identity-strategy macro-state sequence): the run-state correspondence
    `dpRun_corr` plus `determinize_spec` at every step. -/
lemma prioSeq_eq_pipeline [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hne : nba.start.Nonempty) (w : Cslib.ωSequence Symbol) :
    ∀ n, (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n
      = (prune (step nba
          ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
            (htrans_of_total nba htotal w)) n).comp (w n))).priority := by
  intro n
  have hcorr := dpRun_corr nba htotal (startSlice nba) (startSlice_rank_lt nba)
    (initialMacroState nba hne) (initialMacroState_poolSize nba hne)
    (initialMacroState_corr nba hne) w
  exact (determinize_spec nba (startSlice nba) (startSlice_rank_lt nba)
    ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n)
    (fun s => Classical.propDecidable s.Nonempty)
    ((macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
      (htrans_of_total nba htotal w)) n).comp
    (hcorr n).1 (hcorr n).2 (w n) htotal).1

/-- **WP-EX (f): the executable DPA accepts the NBA's language.**  For a
    total NBA, `determinizeE` started at the canonical start slice is
    language-equivalent to the NBA — the capstone of the executable
    packaging: the run-state induction `dpRun_corr` transports the σ-suite's
    `nba_to_dpaσ` priority statement into `DPA.Accepts`. -/
theorem determinizeE_accepts [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w := by
  have hne : nba.start.Nonempty :=
    ⟨acceptingRun nba w haccept 0, acceptingRun_start nba w haccept⟩
  obtain ⟨m, hio, heven, hno⟩ :=
    nba_to_dpaσ nba (identityMergeStrategy Q) w haccept (initialMacroState nba hne)
      (initialMacroState_hinit nba hne (acceptingRun_start nba w haccept))
      (htrans_of_total nba htotal w)
  have hprio := prioSeq_eq_pipeline nba htotal hne w
  refine ⟨m, heven, ?_, ?_⟩
  · rw [Filter.frequently_atTop]
    intro j
    obtain ⟨i, hi, hpi⟩ := hio j
    exact ⟨i, hi, by rw [hprio i]; exact hpi⟩
  · intro p hp hfreq
    obtain ⟨i₀, hi₀⟩ := hno p hp
    obtain ⟨i, hi, hpi⟩ := (Filter.frequently_atTop.mp hfreq) i₀
    exact hi₀ i hi (by rw [← hprio i]; exact hpi)

/-! ## WP-EX (g): the generic language-level correctness (`determinizeG`) -/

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
  unfold msComponentTransition preSliceToComponent_normalize preSliceToComponent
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
              (componentOfE c.1 c.2) x)).domRank (pruneE (stepE (succImage nba) (acceptE nba) (componentOfE c.1 c.2) x)).green hposE)).1 := by
  dsimp only [determinizeG, dtrG, nextSliceGE, mergeSliceGEOpt, transitionGE]
  rw [dif_pos hposE]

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
    have hpb := prune_bridge (Q := Q) (fun s => Classical.propDecidable s.Nonempty)
      (stepE (succImage nba) (acceptE nba) (componentOfE psN hprN) (w n))
    have hsb := step_bridge (succImage nba) (fun q x q' => mem_succImage nba q x q')
      (acceptE nba) (coe_acceptE nba) cN (componentOfE psN hprN) hcorrN hpoolN (w n)
    rw [hsb] at hpb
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
          (componentOfE psN hprN) (w n))).domRank (pruneE (stepE (succImage nba) (acceptE nba) (componentOfE psN hprN) (w n))).green hposE with hσE
    have hb1 := (transition_bridge_gen (succImage nba)
      (fun q x q' => mem_succImage nba q x q') (acceptE nba) (coe_acceptE nba)
      cN (componentOfE psN hprN) hcorrN hpoolN (w n)
      (fun s => Classical.propDecidable s.Nonempty) σE).1
    set psS : ESlice Q := (transitionGE (succImage nba) (acceptE nba)
      (componentOfE psN hprN) (w n) σE).1 with hpsS
    have hsucc : ((determinizeG nba σs startSlice hstart).run' w (n + 1)).1 = psS := by
      show ((determinizeG nba σs startSlice hstart).tr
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
  have hpb := prune_bridge (Q := Q) (fun s => Classical.propDecidable s.Nonempty)
    (stepE (succImage nba) (acceptE nba) (componentOfE psN hprN) (w n))
  have hsb := step_bridge (succImage nba) (fun q x q' => mem_succImage nba q x q')
    (acceptE nba) (coe_acceptE nba) cN (componentOfE psN hprN) (hcorr n).2 (hcorr n).1 (w n)
  rw [hsb] at hpb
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
    show safraGrpFun (psE.map toPre) kA GA (i : ℕ) = safraGrpFunE psE kE GE (i : ℕ)
    rw [safraGrpFunE_eq, ← hk, ← hG]

/-- **WP-EX (g), language level: `determinizeG` accepts the NBA's language**
    for any compatible strategy pair.  The generic mirror of
    `determinizeE_accepts`. -/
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

end LeanNbadet.Determinize.Packaging
