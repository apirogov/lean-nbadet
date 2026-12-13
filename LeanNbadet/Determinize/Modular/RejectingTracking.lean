/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.StoreFacts
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure
public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.Modular.BufferDag

/-!
# Rejecting-store tracking

The rejecting plugin is the standard component rule with the rejecting buffer
store.  This module proves the step-tracking invariant on the constant family
`PluginFamily.ofPlugin rejectingPlugin`, using the generic
`StepState.relocate_tracks` lemma.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Rejecting-store wrong sets are the generic relocation wrong sets. -/
lemma rejecting_Wi_eq_raw {σ : ModularSetup Q} (s : RawState Q σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) :
    s.Wi (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i
      = Relocate.Wi σ (fun j => s.stepComp
          (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x j) i := rfl

/-- Rejecting-store wall is the generic relocation wall. -/
lemma rejecting_Wall_eq_raw {σ : ModularSetup Q} (s : RawState Q σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) :
    s.Wall (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
      = Relocate.Wall σ (fun j => s.stepComp
          (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x j)
          (s.stepStore (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x) := rfl

/-- Rejecting-store fresh sets are the generic fresh sets. -/
lemma rejecting_Snew_eq_raw {σ : ModularSetup Q} (s : RawState Q σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) :
    s.Snew (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i
      = Relocate.Snew σ (fun j => s.stepComp
          (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x j)
          (s.stepStore (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x) i := by
  simp only [RawState.Snew, RawState.SnewOf, Relocate.Snew, rejecting_Wall_eq_raw]

/-- The rejecting plugin's initial raw state is the abstract initial
    macro-state. -/
lemma rejecting_init_eq_ofMacroState {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) :
    RawState.init (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba σ
      = RawState.ofMacroState (MacroState.mInit nba σ) := by
  apply eq_of_data
  · rfl
  · change (RawState.init rejectingPlugin nba σ).store = (MacroState.mInit nba σ).buffer
    rfl
  · change σ.m + σ.m = (MacroState.mInit nba σ).stepPool
    rw [show (MacroState.mInit nba σ).stepPool
        = σ.m + (MacroState.mInit nba σ).totalArity from rfl, mInit_totalArity nba]
  · intro i
    rfl

/-- **Rejecting-store run reachability:** every tracked state of the rejecting
    family run is reachable by an NBA run prefix. -/
lemma rejecting_reach [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) {q : Q}
    (hq : q ∈ (RawState.runFam (PluginFamily.ofPlugin (σ := σ)
      (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba dec σs
      (RawState.initFam (rejectingStoreRule (Q := Q) (Symbol := Symbol))
        nba σ) w n).Tracked) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      (∀ k < n, nba.Tr (u k) (w k) (u (k + 1))) ∧ u n = q := by
  rw [RawState.runFam_ofPlugin] at hq
  change q ∈ (RawState.run rejectingPlugin nba dec σs
    (RawState.init rejectingPlugin nba σ) w n).Tracked at hq
  rw [rejecting_init_eq_ofMacroState] at hq
  rw [rejecting_run_eq_ofMacroState] at hq
  change q ∈ (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).Qs at hq
  obtain ⟨p, hp, qs, h0, hqn, hstep⟩ :=
    mReachFromStart_of_Qs_mem nba σ σs dec w n hq
  exact ⟨qs, h0 ▸ hp, hstep, hqn⟩

/-- The step state associated with the rejecting plugin at a raw state. -/
noncomputable def rejectingStepState {σ : ModularSetup Q} (s : RawState Q σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) : StepState Q σ where
  poolSize := s.stepPool
  comps := fun j => s.stepComp (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x j
  buffer := s.stepStore (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
  rank_disjoint := s.stepComp_rank_disjoint
    (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
    (fun i j hij => s.rank_disjoint i j hij)

/-- The rejecting plugin's relocated family component is the generic relocated
    component of the raw step state. -/
lemma rejecting_relocCompFam_eq_relocatedComp {σ : ModularSetup Q}
    (s : RawState Q σ) (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) :
    s.relocCompFam (PluginFamily.ofPlugin (σ := σ)
        (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba x i
      = (rejectingStepState s nba x).relocatedComp i := by
  rw [RawState.relocCompFam_ofPlugin, rejecting_relocComp_eq_standard]
  exact standardRelocate_eq_relocatedComp_of (rejectingStepState s nba x) i
    (by have := i.isLt; omega) (by omega) (by omega) (by
      simp only [rejectingStepState, Relocate.Snew]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq'))

/-- **Rejecting-store step tracking:** every successor of a tracked state is
    tracked by the rejecting family's final step. -/
lemma rejecting_tracked_step [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (s : RawState Q σ) (x : Symbol)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam (PluginFamily.ofPlugin (σ := σ)
      (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba x dec σs).Tracked := by
  classical
  let t := rejectingStepState s nba x
  have hq' : q' ∈ t.buffer ∪ ⋃ j, (t.comps j).Qt := by
    rw [RawState.mem_tracked] at hq
    rcases hq with hst | ⟨i, hi⟩
    · left
      change q' ∈ s.stepStore (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
      rw [RawState.stepStore, RawState.stepStoreOf]
      exact LTS.tr_setImage hst htr
    · right
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change q' ∈ (s.stepComp
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i).Qt
      have hbound : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
        simpa only [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
      have hstep : q' ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hbound).Qt := by
        rw [MComponent.step_Qt]
        exact LTS.tr_setImage hi htr
      simpa [RawState.stepComp, RawState.stepCompOf, rejectingPlugin,
        standardComponentRule] using hstep
  have htrack := StepState.relocate_tracks t hq'
  rw [RawState.mem_tracked]
  by_cases hU : q' ∈ Relocate.U σ
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    right
    refine ⟨j, ?_⟩
    have hrel : q' ∈ (s.relocCompFam (PluginFamily.ofPlugin (σ := σ)
        (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba x j).Qt := by
      rw [rejecting_relocCompFam_eq_relocatedComp]
      exact htrack.1 j hj
    exact RawState.relocCompFam_Qt_subset_finalCompCFam _ nba s x dec σs j hrel
  · left
    change q' ∈ (s.relocStateFam (PluginFamily.ofPlugin (σ := σ)
      (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba x).store
    have hbc : q' ∈ Relocate.Bcircle σ t.comps t.buffer := htrack.2 hU
    rw [RawState.relocStateFam_ofPlugin, RawState.relocState, RawState.relocStoreOf]
    simp only [rejectingPlugin, rejectingStoreRule, standardComponentRule,
      RawState.relocCompStore, RawState.relocCompStoreOf]
    simp only [Set.iUnion_empty, Set.sdiff_empty, Set.union_empty]
    change q' ∈ ((s.stepStore (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
        \ (s.stepStore (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x
          ∩ Relocate.U σ))
        ∪ ((⋃ i, s.Wi (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i)
          \ Relocate.U σ))
    exact hbc

end LeanNbadet.Determinize
