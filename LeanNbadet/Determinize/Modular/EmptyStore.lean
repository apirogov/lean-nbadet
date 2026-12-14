/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.AdmissibleLanguage
public import LeanNbadet.Determinize.Modular.RejectingBridge
public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.Modular.BufferDag

/-!
# The empty-store (no-buffer) base family

The base Muller–Schupp construction is the instance of the per-tuple plugin
family with the standard component rule and the empty unmanaged store.  This
module discharges the obligations-based `AdmissibleFamily` interface for that
instance, so the base construction is a first-class member of the
store-parametric family rather than a special case outside it.

The empty store contributes no tracked states and no wall; initial tracking
therefore needs the SCC-preserving full responsibility coverage
(`initFam_tracked_emptyStore_of_coverage`), and one-step tracking is only
meaningful along the run, where the store field stays empty
(`baseFamily_run_store`).  The resulting language theorem
`modular_language_of_base` goes through the same generic heuristic engine as the
rejecting and background store instances, and the single-tuple regression gate
`mDPA_single_language` is derived from it.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

variable {Q Symbol : Type*}

/-- The no-buffer/base plugin family: the standard component rule at every tuple
    and the empty unmanaged store. -/
noncomputable def baseFamily (σ : ModularSetup Q) : PluginFamily Q Symbol σ :=
  PluginFamily.ofPlugin (basePlugin (Q := Q) (Symbol := Symbol))

@[simp] lemma baseFamily_store (σ : ModularSetup Q) :
    (baseFamily (Symbol := Symbol) σ).store = emptyStoreRule := rfl

@[simp] lemma baseFamily_ruleOf (σ : ModularSetup Q) (i : Fin σ.m) :
    (baseFamily (Symbol := Symbol) σ).component.ruleOf i = standardComponentRule := rfl

/-- Initial tracking of the empty store, with full responsibility coverage. -/
lemma initFam_tracked_emptyStore_of_coverage (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (hcov : ∀ q : Q, ∃ i : Fin σ.m, q ∈ σ.prt i) :
    (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ).Tracked
      = nba.start := by
  ext q
  rw [RawState.mem_tracked]
  constructor
  · rintro (hstore | ⟨i, hi⟩)
    · simp [RawState.initFam, emptyStoreRule] at hstore
    · have hh : q ∈ nba.start ∩ σ.prt i := by
        simpa [RawState.initFam, MComponent.Qt] using hi
      exact hh.1
  · intro hq
    obtain ⟨i, hi⟩ := hcov q
    exact Or.inr ⟨i, by simp [RawState.initFam, MComponent.Qt, hq, hi]⟩

/-- The empty-store base family's relocated store is empty. -/
lemma baseFamily_relocState_store (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : RawState Q σ) (x : Symbol) :
    (s.relocStateFam (baseFamily (Symbol := Symbol) σ) nba x).store = ∅ := by
  simp [RawState.relocStateFam, RawState.relocStoreOf, baseFamily,
    PluginFamily.ofPlugin, basePlugin, emptyStoreRule, RawState.relocCompStoreFam,
    RawState.relocCompStoreOf, standardComponentRule]

/-- The empty-store base family's post-step store is empty. -/
lemma baseFamily_finalStep_store [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.finalStepFam (baseFamily (Symbol := Symbol) σ) nba x dec σs).store = ∅ := by
  simp only [RawState.finalStepFam, RawState.finalStepOf]
  exact baseFamily_relocState_store nba σ s x

/-- The empty-store base family's run keeps its store empty. -/
lemma baseFamily_run_store [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∀ n, (RawState.runFam (baseFamily (Symbol := Symbol) σ) nba dec σs
      (RawState.initFam (baseFamily (Symbol := Symbol) σ).store nba σ) w n).store = ∅ := by
  intro n
  induction n with
  | zero =>
    simp [RawState.runFam_zero, RawState.initFam, baseFamily, PluginFamily.ofPlugin,
      basePlugin, emptyStoreRule]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact baseFamily_finalStep_store nba σ _ (w n) dec σs

/-- One-step tracking for the empty-store standard family, assuming the source
    state's store is empty. -/
lemma baseFamily_tracked_step_of_store_empty [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hcov : ∀ q : Q, ∃ i : Fin σ.m, q ∈ σ.prt i)
    (s : RawState Q σ) (hs : s.store = ∅) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam (baseFamily (Symbol := Symbol) σ) nba x dec σs).Tracked := by
  classical
  have hobl := GenericHeuristic.ruleObligationsOfStandard nba σ
    (baseFamily (Symbol := Symbol) σ) (fun _ => rfl)
  rw [RawState.mem_tracked] at hq ⊢
  rcases hq with hstore | ⟨i, hi⟩
  · rw [hs] at hstore
    exact absurd hstore (by simp)
  · have hstep : q' ∈ (s.stepCompFam (baseFamily (Symbol := Symbol) σ) nba x i).Qt :=
      stepCompFamQtOfMemCompOfObligations nba hobl s x i hi htr
    have hcomp : ∀ j : Fin σ.m, q' ∈ (s.stepCompFam (baseFamily (Symbol := Symbol) σ)
        nba x j).Qt → q' ∈ σ.prt j →
        q' ∈ ((s.finalStepFam (baseFamily (Symbol := Symbol) σ) nba x dec σs).comps j).Qt := by
      intro j hj hjprt
      exact RawState.relocCompFam_Qt_subset_finalCompCFam
        (baseFamily (Symbol := Symbol) σ) nba s x dec σs j
        ((hobl j).reloc_mem_of_mem_step_of_mem_prt s x hj hjprt)
    by_cases hprti : q' ∈ σ.prt i
    · exact Or.inr ⟨i, hcomp i hstep hprti⟩
    · obtain ⟨j, hjprt⟩ := hcov q'
      have hwall : q' ∈ s.WallFam (baseFamily (Symbol := Symbol) σ) nba x := by
        rw [RawState.WallFam]
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        rw [RawState.WiFam]
        exact ⟨hstep, hprti⟩
      by_cases hstepj : q' ∈ (s.stepCompFam (baseFamily (Symbol := Symbol) σ) nba x j).Qt
      · exact Or.inr ⟨j, hcomp j hstepj hjprt⟩
      · have hnew : q' ∈ s.SnewFam (baseFamily (Symbol := Symbol) σ) nba x j := by
          rw [RawState.SnewFam]
          exact ⟨⟨hwall, hjprt⟩, hstepj⟩
        rcases (hobl j).new_mem_reloc_or_store s x hnew with hrel | hstore
        · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam
            (baseFamily (Symbol := Symbol) σ) nba s x dec σs j hrel⟩
        · rw [baseFamily_relocState_store nba σ s x] at hstore
          exact absurd hstore (by simp)

/-- The empty-store base family satisfies the store facts. -/
lemma baseFamily_facts (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (hSCC : SCCPreserving nba σ) :
    FamilyFacts nba σ (baseFamily (Symbol := Symbol) σ) := by
  have hcov : ∀ q : Q, ∃ i : Fin σ.m, q ∈ σ.prt i := fun q =>
    exists_mem_prt_of_scc nba hSCC q
  have hU : Relocate.U σ = Set.univ := sccPreserving_U_eq_univ nba σ hSCC
  refine
    { init_tracked := initFam_tracked_emptyStore_of_coverage nba σ hcov
      tracked_step := ?_
      reach := ?_
      step_eq_image := ?_
      carrier_eq := ?_ }
  · intro _ dec σs w n q q' hq htr
    exact baseFamily_tracked_step_of_store_empty nba σ hcov _
      (baseFamily_run_store nba σ dec σs w n) (w n) dec σs hq htr
  · intro _ dec σs w n q hq
    have hbuf : (MacroState.mInit nba σ).buffer = ∅ := by
      simp only [MacroState.mInit]
      rw [show (⋃ i, σ.prt i) = Set.univ from by simpa [Relocate.U] using hU,
        Set.sdiff_univ]
    have hinit : RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ
        = RawState.ofMacroState (MacroState.mInit nba σ) :=
      base_init_eq_of_U_univ nba hU
    change q ∈ (RawState.runFam (PluginFamily.ofPlugin (basePlugin (Q := Q) (Symbol := Symbol)))
      nba dec σs
      (RawState.initFam (PluginFamily.ofPlugin (basePlugin (Q := Q) (Symbol := Symbol))).store
        nba σ) w n).Tracked at hq
    rw [RawState.runFam_ofPlugin] at hq
    change q ∈ (RawState.run (basePlugin (Q := Q) (Symbol := Symbol)) nba dec σs
      (RawState.init (basePlugin (Q := Q) (Symbol := Symbol)) nba σ) w n).Tracked at hq
    rw [show RawState.init (basePlugin (Q := Q) (Symbol := Symbol)) nba σ
      = RawState.ofMacroState (MacroState.mInit nba σ) from hinit] at hq
    rw [base_run_eq_ofMacroState nba σs dec (MacroState.mInit nba σ) w hbuf hU n] at hq
    change q ∈ (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).Qs at hq
    obtain ⟨p, hp, qs, h0, hqn, hstep⟩ :=
      mReachFromStart_of_Qs_mem nba σ σs dec w n hq
    exact ⟨qs, h0 ▸ hp, hstep, hqn⟩
  · intro _ dec σs w n
    rw [baseFamily_run_store nba σ dec σs w n]
    simp only [RawState.stepStoreFam, RawState.stepStoreOf, baseFamily, PluginFamily.ofPlugin,
      basePlugin, emptyStoreRule, LTS.setImage_empty]
  · intro _ dec σs w n
    rfl

/-- The empty-store base family satisfies the obligations-based admissibility
    interface. -/
lemma baseFamily_admissible (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (hSCC : SCCPreserving nba σ) :
    AdmissibleFamily nba σ (baseFamily (Symbol := Symbol) σ) := by
  have hfacts := baseFamily_facts nba σ hSCC
  have hobl := GenericHeuristic.ruleObligationsOfStandard nba σ
    (baseFamily (Symbol := Symbol) σ) (fun _ => rfl)
  exact
    { toFamilyFacts := hfacts
      rules := hobl
      analysis := GenericHeuristic.ruleAnalysisOfCases nba σ
        (baseFamily (Symbol := Symbol) σ) hSCC (by
          constructor
          intro i
          exact Or.inl rfl) hobl hfacts }

/-- **The base/no-buffer modular language theorem.**  The abstract modular DPA
    is language-equivalent to the NBA through the empty-store admissibility
    instance and the generic engine. -/
theorem modular_language_of_base [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts (MacroState.mDPA nba σ (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w := by
  have hU : Relocate.U σ = Set.univ := sccPreserving_U_eq_univ nba σ hSCC
  have hfam := heuristicDPAFam_language_of_admissible nba σ
    (baseFamily (Symbol := Symbol) σ) (ambientDec Q) σs w hne htotal hSCC
    (baseFamily_admissible nba σ hSCC)
  have hprio : (pluginDPAFamFaithful (baseFamily (Symbol := Symbol) σ) nba
      (ambientDec Q) σs).prioSeq w
      = (MacroState.mDPA nba σ (ambientDec Q) σs).prioSeq w := by
    funext n
    rw [baseFamily, pluginDPAFamFaithful_ofPlugin_prioSeq]
    exact pluginDPA_base_prioSeq_eq nba σs (ambientDec Q) w hU n
  exact (dpa_accepts_congr_prioSeq _ _ w hprio).symm.trans hfam

end LeanNbadet.Determinize
