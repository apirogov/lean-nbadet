/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Plugin
public import LeanNbadet.Determinize.Modular.PluginCore
public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.Modular.PoolFrom
public import LeanNbadet.Determinize.Modular.ExecGate
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.SccSetup

/-!
# Sanity checks for the modular plugin instances

These lemmas record the local mechanics of the deterministic-SCC and
accepting-SCC rules.  They are the plugin-level counterpart of the base
`step`/relocation sanity checks.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

/-- The deterministic rule keeps the arity. -/
@[simp] lemma deterministicComponentRule_step_arity (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
      off poolSize' h).arity) = c.arity := rfl

/-- The deterministic rule uses reduced successors as its sets. -/
@[simp] lemma deterministicComponentRule_step_sets (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).sets i = c.reducedSucc nba i x := rfl

/-- The deterministic rule inherits the rank value. -/
@[simp] lemma deterministicComponentRule_step_rank (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).rank i).val = (c.rank i).val := rfl

/-- The breakpoint rule keeps the standard step. -/
@[simp] lemma breakpointComponentRule_step (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (breakpointComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off poolSize' h
      = MComponent.step nba c x off poolSize' h := rfl

/-- The rejecting store keeps its carrier unchanged. -/
@[simp] lemma rejectingStoreRule_absorb (st W : Set Q) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).absorb st W = st ∪ W := rfl


lemma breakpointRelocateStore_snd_of_empty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (∅, store) := by
  simp [breakpointRelocateStore, hQt]

lemma breakpointRelocateStore_snd_of_nonempty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (incoming, ∅) := by
  simp [breakpointRelocateStore, hQt]


/-- Standard relocation keeps the tuple inside any set that contains both the
    incoming set and the old tuple outside the wrong states. -/
lemma standardRelocate_Qt_subset {poolSize : ℕ} (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    {P : Set Q} (hwrong : c.Qt \ wrong ⊆ P) (hincoming : incoming ⊆ P) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).Qt ⊆ P := by
  intro q hq
  simp only [MComponent.Qt, Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  cases j using Fin.lastCases with
  | last =>
    simp only [standardRelocate, Fin.lastCases_last] at hj
    exact hincoming hj
  | cast j' =>
    simp only [standardRelocate, Fin.lastCases_castSucc] at hj
    exact hwrong ⟨Set.mem_iUnion.mpr ⟨j', hj.1⟩, hj.2⟩


/-- After relocation every active tuple contains only non-rejecting states. -/
lemma activeRejecting_relocComp_Qt_subset [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (activeSCCSetup
      (Q := Q) (Symbol := Symbol) nba)) (x : Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    ((s.relocState (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x).comps i).Qt
      ⊆ {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)} := by
  have hprt := activeSCCSetup_prt_subset_nonrejecting (Q := Q) (Symbol := Symbol) nba i
  change ((s.relocComp (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x i).Qt)
      ⊆ {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)}
  apply Set.Subset.trans ?_ hprt
  simp only [RawState.relocComp, RawState.relocCompOf, RawState.relocCompStoreOf,
    RawState.stepCompOf, RawState.stepStoreOf, RawState.Wi, RawState.Snew,
    rejectingPlugin, standardComponentRule]
  apply standardRelocate_Qt_subset
  · intro q hq
    by_contra hqprt
    exact hq.2 ⟨hq.1, hqprt⟩
  · intro q hq
    exact hq.1.2


/-- The rejecting store contains no accepting states. -/
lemma activeRejecting_relocState_store_not_mem_accept [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (activeSCCSetup
      (Q := Q) (Symbol := Symbol) nba)) (x : Symbol) {q : Q}
    (hq : q ∈ (s.relocState (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x).store) :
    q ∉ nba.accept :=
  rejectingStates_not_mem_accept nba
    (activeRejecting_relocState_store_subset (Q := Q) (Symbol := Symbol) nba s x hq)


lemma activeRejectingInit_store_subset [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (activeRejectingInit (Q := Q) (Symbol := Symbol) nba).store
      ⊆ rejectingStates nba := by
  rw [activeRejectingInit_store]
  exact Set.inter_subset_right


lemma activeRejectingInit_comps_Qt_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    ((activeRejectingInit (Q := Q) (Symbol := Symbol) nba).comps i).Qt
      ⊆ {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)} := by
  have hprt := activeSCCSetup_prt_subset_nonrejecting (Q := Q) (Symbol := Symbol) nba i
  intro q hq
  apply hprt
  simp only [activeRejectingInit, RawState.init, RawState.initFam, MComponent.Qt,
    Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  have hj0 : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hj0
  exact hj.2


/-- The rejecting-plugin state invariant: the buffer holds rejecting states and
    every active tuple holds only non-rejecting states. -/
def ActiveRejectingInvariant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) : Prop :=
  s.store ⊆ rejectingStates nba ∧
    ∀ i, (s.comps i).Qt ⊆ {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)}

lemma activeRejectingInit_invariant [Fintype Q] (nba : NA.Buchi Q Symbol) :
    ActiveRejectingInvariant (Q := Q) (Symbol := Symbol) nba
      (activeRejectingInit (Q := Q) (Symbol := Symbol) nba) :=
  ⟨activeRejectingInit_store_subset (Q := Q) (Symbol := Symbol) nba,
    activeRejectingInit_comps_Qt_subset (Q := Q) (Symbol := Symbol) nba⟩


lemma activeRejecting_relocState_invariant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) (x : Symbol) :
    ActiveRejectingInvariant (Q := Q) (Symbol := Symbol) nba
      (s.relocState (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x) :=
  ⟨activeRejecting_relocState_store_subset (Q := Q) (Symbol := Symbol) nba s x,
    activeRejecting_relocComp_Qt_subset (Q := Q) (Symbol := Symbol) nba s x⟩


/-- The generic rejecting-plugin transition keeps the output store rejecting. -/
lemma activeRejecting_transition_store_subset [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.transition (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x dec σs).store
      ⊆ rejectingStates nba := by
  simpa only [RawState.transition, RawState.transitionOf] using
    activeRejecting_relocState_store_subset (Q := Q) (Symbol := Symbol) nba s x


/-- An accepting run cannot stay in rejecting SCCs forever: its SCC sequence is
    eventually constant, and a constant rejecting SCC has no accepting state. -/
theorem accepting_run_eventually_not_rejecting [Finite Q] (nba : NA.Buchi Q Symbol)
    {u : ℕ → Q} (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in atTop, ¬ RejectingSCC nba (u n : NbaSCC nba) := by
  obtain ⟨N, hN⟩ := nba_scc_eventually_constant nba u hstep
  rw [eventually_atTop]
  refine ⟨N, ?_⟩
  intro n hn hrej
  have hnot : ∀ m ≥ N, u m ∉ nba.accept := by
    intro m hm hmacc
    have hsame : (u m : NbaSCC nba) = (u n : NbaSCC nba) := by
      rw [hN m hm, hN n hn]
    have hrejm : RejectingSCC nba (u m : NbaSCC nba) := by
      rwa [hsame]
    exact rejectingStates_not_mem_accept nba hrejm hmacc
  obtain ⟨k, hkN, hkacc⟩ := (frequently_atTop.1 hinf) N
  exact hnot (k + 1) (by omega) hkacc


theorem accepting_run_eventually_not_mem_rejectingStates [Finite Q]
    (nba : NA.Buchi Q Symbol) {u : ℕ → Q}
    (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in atTop, u n ∉ rejectingStates nba :=
  (accepting_run_eventually_not_rejecting nba hstep hinf).mono fun _ hn => by
    simpa [rejectingStates] using hn


/-- A run that eventually stays in accepting SCCs is accepting. -/
theorem accepting_run_eventually_accept (nba : NA.Buchi Q Symbol)
    {u : ℕ → Q}
    (hevent : ∀ᶠ n in atTop, AcceptingSCC nba (u n : NbaSCC nba)) :
    ∀ᶠ n in atTop, u (n + 1) ∈ nba.accept := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  rw [eventually_atTop]
  exact ⟨N, fun n hn => hN (n + 1) (by omega) (u (n + 1)) rfl⟩


/-- The deterministic rule still covers the full successor image. -/
@[simp] lemma deterministicComponentRule_step_Qt (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
        poolSize' h).Qt = nba.setImage c.Qt x := by
  simp only [MComponent.Qt, deterministicComponentRule,
    MComponent.reducedSucc_union_eq_image]


/-- The breakpoint rule keeps the standard successor coverage. -/
lemma breakpointComponentRule_step_Qt (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    ((breakpointComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
        poolSize' h).Qt = nba.setImage c.Qt x := by
  rw [breakpointComponentRule_step, MComponent.step_Qt]


/-- The standard rule never defers or releases store states. -/
@[simp] lemma standardComponentRule_relocateStore {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (standardComponentRule (Q := Q) (Symbol := Symbol)).relocateStore c wrong
        incoming store freshRank poolSize' hfresh hle hpoolFresh hin
      = (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin,
          ∅, ∅) := rfl


theorem accepting_run_eventually_not_mem_store_of_subset [Finite Q]
    (nba : NA.Buchi Q Symbol) {u : ℕ → Q} {store : Set Q}
    (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hstore : store ⊆ rejectingStates nba) :
    ∀ᶠ n in atTop, u n ∉ store :=
  (accepting_run_eventually_not_mem_rejectingStates nba hstep hinf).mono
    fun _ hn hmem => hn (hstore hmem)


lemma activeRejecting_finalStep_invariant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    ActiveRejectingInvariant (Q := Q) (Symbol := Symbol) nba
      (s.finalStep (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x dec σs) :=
  ⟨by
    simpa only [RawState.finalStep, RawState.finalStepOf] using
      activeRejecting_relocState_store_subset (Q := Q) (Symbol := Symbol) nba s x,
   fun i q hq =>
    activeRejecting_relocComp_Qt_subset (Q := Q) (Symbol := Symbol) nba s x i
      (RawState.finalCompC_Qt_subset s (rejectingPlugin (Q := Q) (Symbol := Symbol))
        nba x dec σs i hq)⟩


theorem activeRejecting_run_invariant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    ActiveRejectingInvariant (Q := Q) (Symbol := Symbol) nba
      (RawState.run (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba dec σs
        (activeRejectingInit (Q := Q) (Symbol := Symbol) nba) w n) := by
  induction n with
  | zero => simpa using activeRejectingInit_invariant (Q := Q) (Symbol := Symbol) nba
  | succ n ih =>
    rw [RawState.run_succ]
    exact activeRejecting_finalStep_invariant (Q := Q) (Symbol := Symbol) nba _ (w n) dec σs


theorem activeRejecting_run_store_not_mem_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q}
    (hq : q ∈ (RawState.run (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba dec σs
        (activeRejectingInit (Q := Q) (Symbol := Symbol) nba) w n).store) :
    q ∉ nba.accept :=
  rejectingStates_not_mem_accept nba
    ((activeRejecting_run_invariant (Q := Q) (Symbol := Symbol) nba dec σs w n).1 hq)


theorem accepting_run_eventually_not_mem_rejectingRunStore [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in atTop,
      u n ∉ (RawState.run (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba dec σs
        (activeRejectingInit (Q := Q) (Symbol := Symbol) nba) w n).store :=
  (accepting_run_eventually_not_mem_rejectingStates nba hstep hinf).mono
    fun n hn hmem =>
      hn ((activeRejecting_run_invariant (Q := Q) (Symbol := Symbol) nba dec σs w n).1 hmem)


/-- The all-SCC setup manages every state. -/
lemma sccSetup_U_eq_univ [Finite Q] (nba : NA.Buchi Q Symbol) :
    Relocate.U (sccSetup nba) = Set.univ := by
  rw [Relocate.U]
  ext q
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨Fintype.equivFin (NbaSCC nba) (q : NbaSCC nba), ?_⟩
  simp only [sccSetup, Set.mem_ofPred_eq]
  rw [Equiv.symm_apply_apply]


/-- End-to-end base-plugin language theorem for the all-SCC construction. -/
theorem pluginDPA_base_language_scc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba (sccSetup nba)
          (ambientDec Q) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_base_accepts_iff nba σs (ambientDec Q) w
    (sccSetup_U_eq_univ nba)).trans
  (modular_language_scc nba σs w hne htotal)


/-- Total-input version: totalize the NBA and use the all-SCC base plugin. -/
theorem pluginDPA_base_language_scc_total [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Option Q) (Symbol := Symbol))
          (Packaging.totalize nba) (sccSetup (Packaging.totalize nba))
          (ambientDec (Option Q)) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_base_language_scc (Packaging.totalize nba) σs w
    (Packaging.totalize_start_nonempty nba hne)
    (Packaging.totalize_total nba)).trans
  (Packaging.totalize_accepts_iff nba w)


/-- Empty-start-safe total version using the canonical `totalizeStart`. -/
theorem pluginDPA_base_language_total_any [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Option Q) (Symbol := Symbol))
          (totalizeStart nba) (sccSetup (totalizeStart nba))
          (ambientDec (Option Q)) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_base_language_scc (totalizeStart nba) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)).trans
  (totalizeStart_accepts_iff nba w)


/-- An SCC-preserving setup manages every state. -/
lemma sccPreserving_U_eq_univ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hSCC : SCCPreserving nba σ) : Relocate.U σ = Set.univ := by
  rw [Relocate.U]
  ext q
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact ⟨i, hi q rfl⟩


/-- General base-plugin language theorem for any SCC-preserving setup. -/
theorem pluginDPA_base_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba σ (ambientDec Q) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_base_accepts_iff nba σs (ambientDec Q) w
    (sccPreserving_U_eq_univ nba σ hSCC)).trans
  (modular_language_of_nonempty_total nba σ σs w hne htotal hSCC)


lemma activeRejectingInit_eq_mInit [Fintype Q] (nba : NA.Buchi Q Symbol) :
    activeRejectingInit (Q := Q) (Symbol := Symbol) nba
      = RawState.ofMacroState (MacroState.mInit nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) := by
  apply eq_of_data
  · rfl
  · change (activeRejectingInit (Q := Q) (Symbol := Symbol) nba).store
      = (nba.start \ ⋃ i, (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i)
    rw [activeRejectingInit_store, ← activeSCCSetup_start_sdiff]
  · change (activeRejectingInit (Q := Q) (Symbol := Symbol) nba).stepPool
      = (MacroState.mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)).stepPool
    rw [show (MacroState.mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)).stepPool
        = (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m
          + (MacroState.mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)).totalArity
        from rfl,
      mInit_totalArity]
    rfl
  · intro i
    rfl


theorem pluginDPA_rejecting_prioSeq_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
        (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) dec σs).prioSeq w n
      = (MacroState.mDPA nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          dec σs).prioSeq w n := by
  rw [pluginDPA_prioSeq, MacroState.mDPA_prioSeq]
  change (RawState.run (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba dec σs
      (activeRejectingInit (Q := Q) (Symbol := Symbol) nba) w n).prio
        (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba (w n) dec
    = MacroState.mPrio nba
        (MacroState.mRun nba σs dec
          (MacroState.mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n)
        (w n) dec
  rw [activeRejectingInit_eq_mInit nba]
  rw [rejecting_run_eq_ofMacroState nba σs dec
    (MacroState.mInit nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)) w n]
  exact rejecting_prio_eq nba _ (w n) dec


theorem pluginDPA_rejecting_accepts_iff [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs) w
      ↔ ωAcceptor.Accepts (MacroState.mDPA nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs) w := by
  change (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop,
        (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs).prioSeq w n = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop,
        (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs).prioSeq w n = p)
    ↔ (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop, (MacroState.mDPA nba
        (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
        (ambientDec Q) σs).prioSeq w n = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop,
        (MacroState.mDPA nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs).prioSeq w n = p)
  have h : (fun n => (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
      (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
      (ambientDec Q) σs).prioSeq w n)
      = fun n => (MacroState.mDPA nba
        (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
        (ambientDec Q) σs).prioSeq w n :=
    funext (pluginDPA_rejecting_prioSeq_eq nba σs (ambientDec Q) w)
  simp only [h]


/-- Rejecting-plugin language theorem in the no-rejecting-SCC specialization. -/
theorem pluginDPA_rejecting_language_of_no_rejecting [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hno : ∀ c : NbaSCC nba, ¬ RejectingSCC nba c) :
    ωAcceptor.Accepts
        (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_rejecting_accepts_iff nba σs w).trans
    (modular_language_of_nonempty_total nba
      (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) σs w hne htotal
      (activeSCCSetup_sccPreserving_of_no_rejecting nba hno))


/-- Under non-rejecting-SCC coverage, an accepting run eventually stays in one
    responsibility set. -/
theorem accepting_run_eventually_mem_prt_of_covers [Finite Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hCov : CoversNonRejecting nba σ) {u : ℕ → Q}
    (hstep : ∀ n, ∃ x : Symbol, nba.Tr (u n) x (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i := by
  obtain ⟨N, hN⟩ := nba_scc_eventually_constant nba u hstep
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (accepting_run_eventually_not_rejecting nba hstep hinf)
  let N' := max N M
  have hN' : ∀ n ≥ N', (u n : NbaSCC nba) = (u N' : NbaSCC nba) := by
    intro n hn
    rw [hN n (by omega), hN N' (by omega)]
  have hnon : ¬ RejectingSCC nba (u N' : NbaSCC nba) := hM N' (by omega)
  obtain ⟨i, hi⟩ := hCov (u N' : NbaSCC nba) hnon
  exact ⟨N', i, fun n hn => hi (u n) (hN' n hn)⟩


/-- `mRun_final_prt` under non-rejecting-SCC coverage, for an accepting run. -/
theorem mRun_final_prt_of_covers [Finite Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (hCov : CoversNonRejecting nba σ)
    {u : ℕ → Q} {w : ωSequence Symbol}
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i :=
  accepting_run_eventually_mem_prt_of_covers nba σ hCov
    (fun n => ⟨w n, hrun n⟩) hinf


/-- `mRun_final_tuple` under non-rejecting-SCC coverage, for an accepting run. -/
theorem mRun_final_tuple_of_covers [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hCov : CoversNonRejecting nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N,
      u n ∈ ((MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).comps i).Qt := by
  obtain ⟨N, i, hN⟩ := mRun_final_prt_of_covers nba σ hCov hrun hinf
  exact ⟨N, i, fun n hn =>
    (mRun_tracks nba σ σs dec hstart hrun).2 n i (hN n hn)⟩


/-- Soundness-analysis reduction under non-rejecting-SCC coverage. -/
lemma tailSound_of_event_of_covers [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hCov : CoversNonRejecting nba σ)
    (haccept : ωAcceptor.Accepts nba w)
    (hevent : ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop,
        k ≤ MacroState.mK nba (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n)
          (w n) dec) ∧
      (∃ᶠ n in atTop,
        MacroState.mK nba (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n)
          (w n) dec = k) ∧
      (∀ᶠ n in atTop,
        MacroState.mK nba (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n)
          (w n) dec = k →
          k ∈ MacroState.mGreen nba
            (MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n) (w n) dec)) :
    ∃ i : Fin σ.m, ∃ N : ℕ, TailSound nba σ dec σs w i N := by
  obtain ⟨N, i, htrack⟩ := mRun_final_tuple_of_covers nba σ σs dec hCov
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n)
    (acceptingRun_inf_accept_succ nba w haccept)
  exact ⟨i, N, ⟨⟨Soundness.acceptingRun nba w haccept,
    Soundness.acceptingRun_start nba w haccept,
    fun n => Soundness.acceptingRun_trans nba w haccept n,
    Soundness.acceptingRun_inf_accept nba w haccept, htrack⟩, hevent⟩⟩


theorem mRun_hEvent_of_mK_of_covers [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hCov : CoversNonRejecting nba σ) (haccept : ωAcceptor.Accepts nba w)
    (k : ℕ) (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q) = k) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
        (w n) (ambientDec Q)) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
        (w n) (ambientDec Q) = k) ∧
      (∀ᶠ n in atTop,
        mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
        k ∈ mGreen nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q)) := by
  obtain ⟨N, i, hN⟩ := mRun_final_prt_of_covers (u := Soundness.acceptingRun nba w haccept)
    (w := w) nba σ hCov (fun n => Soundness.acceptingRun_trans nba w haccept n)
    (acceptingRun_inf_accept_succ nba w haccept)
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w N
  let w' := ωSequence.drop N w
  let u' : ℕ → Q := fun n => Soundness.acceptingRun nba w haccept (N + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w
    (Soundness.acceptingRun nba w haccept) i N
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n) hN
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (Soundness.acceptingRun nba w haccept (N + n))
      ((ωSequence.drop N w) n) (Soundness.acceptingRun nba w haccept (N + (n + 1)))
    rw [show (ωSequence.drop N w) n = w (n + N) from rfl,
      show w (n + N) = w (N + n) from congrArg w (Nat.add_comm n N)]
    exact Soundness.acceptingRun_trans nba w haccept (N + n)
  have hinf' : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept := by
    have h := (run_accept_shift_iff nba (Soundness.acceptingRun nba w haccept) N).mp
      (acceptingRun_inf_accept_succ nba w haccept)
    simpa only [u', Nat.add_assoc] using h
  have hdom' := (mK_eventually_shift nba σ σs (ambientDec Q) w N k).mp hdom
  have hhits' := (mK_frequently_shift nba σ σs (ambientDec Q) w N k).mp hhits
  obtain ⟨N₀, hN₀⟩ := mRun_poolSize_ge_k_eventually_of_dom nba σ σs w
    (Soundness.acceptingRun nba w haccept) i k
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n)
    ⟨N, hN⟩ (acceptingRun_inf_accept_succ nba w haccept) hdom
  have hpool' : ∀ᶠ t in atTop,
      k ≤ (mRun nba σs (ambientDec Q) s0 w' t).poolSize := by
    have hshift : ∀ᶠ t in atTop,
        k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t)).poolSize :=
      Filter.eventually_atTop.mpr ⟨N₀, fun t ht =>
        hN₀ (N + t) (le_trans ht (Nat.le_add_left t N))⟩
    filter_upwards [hshift] with t ht
    rw [mRun_shift] at ht
    simpa only [s0, w'] using ht
  have hev' := mRun_hev_at_hits_of_pool_from nba σ σs w' s0 k N₀ (by
    intro t ht
    have h := hN₀ (N + t) (le_trans ht (Nat.le_add_left t N))
    rw [mRun_shift] at h
    simpa only [s0, w'] using h)
  have hnr' := mRun_hnred_shift_of_event_hits nba σ σs w' u' i s0 k hQs hinit hrun'
    hprt' hinf' hdom' hhits' hev'
  have hnrK : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      k ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    hnr'.mono fun n hn hmk => by simpa [hmk] using hn hmk
  have hnr := mRed_hits_shift nba σ σs (ambientDec Q) w N k (by
    simpa only [s0, w'] using hnrK)
  have hnrM : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) :=
    hnr.mono fun n hn hmk => by simpa [hmk] using hn
  have hevOrig := mRun_hev_at_hits_of_pool nba σ σs w k N₀ hN₀
  exact hEvent_of_eventually_not_mRed nba σ σs (ambientDec Q) w k hklt hdom hhits
    hnrM hevOrig


/-- NBA acceptance implies acceptance of the modular DPA under non-rejecting
    SCC coverage (no `htotal`/`hne`, no all-SCC preservation). -/
theorem mDPA_accepts_of_covers [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hCov : CoversNonRejecting nba σ)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (MacroState.mDPA nba σ (ambientDec Q) σs) w := by
  obtain ⟨k, hklt, hdom, hhits⟩ := exists_mK_event nba σ σs (ambientDec Q) w
  obtain ⟨i, N, hT⟩ := tailSound_of_event_of_covers nba σ σs (ambientDec Q) w hCov haccept
    (mRun_hEvent_of_mK_of_covers nba σ σs w hCov haccept k hklt hdom hhits)
  exact accepts_of_tailSound nba σ σs (ambientDec Q) w hT


/-- Every accepting NBA word is accepted by the rejecting plugin on the active
    setup (the buffer may hold rejecting states). -/
theorem pluginDPA_rejecting_accepts_of_nba_accepts [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
        (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs) w :=
  (pluginDPA_rejecting_accepts_iff nba σs w).mpr
    (mDPA_accepts_of_covers nba
      (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) σs w
      (activeSCCSetup_covers nba) haccept)


/-- Modular language equivalence under non-rejecting-SCC coverage, with the
    zero-red obligation exposed explicitly.  All other SCC-preservation uses
    have been removed. -/
theorem modular_language_of_covers [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hCov : CoversNonRejecting nba σ)
    (hzero_red : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (MacroState.mPruneOf nba
          (MacroState.mRun nba σs (ambientDec Q) (MacroState.mInit nba σ) w n)
          (w n) (ambientDec Q) i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (MacroState.mPruneOf nba
          (MacroState.mRun nba σs (ambientDec Q) (MacroState.mInit nba σ) w n)
          (w n) (ambientDec Q) i).red) :
    ωAcceptor.Accepts (MacroState.mDPA nba σ (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w := by
  refine modular_complete nba σ (ambientDec Q) σs w ?_ ?_ ?_ ?_
  · intro hacc
    obtain ⟨k, hklt, hdom, hhits⟩ := exists_mK_event nba σ σs (ambientDec Q) w
    exact tailSound_of_event_of_covers nba σ σs (ambientDec Q) w hCov hacc
      (mRun_hEvent_of_mK_of_covers nba σ σs w hCov hacc k hklt hdom hhits)
  · intro i N hT
    exact accepts_of_tailSound nba σ σs (ambientDec Q) w hT
  · intro hacc
    exact tailComplete_of_accepts_of_settled nba σ σs (ambientDec Q) w hne htotal hacc
      hzero_red
  · intro i j r hT
    exact tailComplete_transfer nba σ σs w hne i j r hT


/-- Rejecting-plugin language theorem, reduced to the zero-red obligation on
    the active setup.  This is a conditional reduction only: `hzero_red` is
    false in general for the unranked rejecting buffer in the 0-based rank
    model (see `Modular/ZeroRedBuffer.lean`).  The sound final construction is
    `pluginDPA_extSetup_language`, which uses one ranked buffer tuple. -/
theorem pluginDPA_rejecting_language_of_covers [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hzero_red : ∀ i : Fin (activeSCCSetup
        (Q := Q) (Symbol := Symbol) nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (MacroState.mPruneOf nba
          (MacroState.mRun nba σs (ambientDec Q)
            (MacroState.mInit nba (activeSCCSetup
              (Q := Q) (Symbol := Symbol) nba)) w n)
          (w n) (ambientDec Q) i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (MacroState.mPruneOf nba
          (MacroState.mRun nba σs (ambientDec Q)
            (MacroState.mInit nba (activeSCCSetup
              (Q := Q) (Symbol := Symbol) nba)) w n)
          (w n) (ambientDec Q) i).red) :
    ωAcceptor.Accepts
        (pluginDPA (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
          (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)
          (ambientDec Q) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_rejecting_accepts_iff nba σs w).trans
    (modular_language_of_covers nba
      (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) σs w
      hne htotal (activeSCCSetup_covers nba) hzero_red)


/-- Empty-start/total-input version of the rejecting-plugin theorem, reduced to
    the zero-red obligation on the totalized active setup.  Like
    `pluginDPA_rejecting_language_of_covers`, this is a conditional reduction
    for the unranked buffer; the sound construction is
    `pluginDPA_extSetup_language_total_any`. -/
theorem pluginDPA_rejecting_language_total_any_of_zeroRed [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy (Option Q))
    (w : ωSequence Symbol)
    (hzero_red : ∀ i : Fin (activeSCCSetup
        (Q := Option Q) (Symbol := Symbol) (totalizeStart nba)).m,
      (∃ᶠ n in atTop,
        0 ∈ (MacroState.mPruneOf (totalizeStart nba)
          (MacroState.mRun (totalizeStart nba) σs (ambientDec (Option Q))
            (MacroState.mInit (totalizeStart nba)
              (activeSCCSetup (Q := Option Q) (Symbol := Symbol)
                (totalizeStart nba))) w n)
          (w n) (ambientDec (Option Q)) i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (MacroState.mPruneOf (totalizeStart nba)
          (MacroState.mRun (totalizeStart nba) σs (ambientDec (Option Q))
            (MacroState.mInit (totalizeStart nba)
              (activeSCCSetup (Q := Option Q) (Symbol := Symbol)
                (totalizeStart nba))) w n)
          (w n) (ambientDec (Option Q)) i).red) :
    ωAcceptor.Accepts
        (pluginDPA (rejectingPlugin (Q := Option Q) (Symbol := Symbol))
          (totalizeStart nba)
          (activeSCCSetup (Q := Option Q) (Symbol := Symbol) (totalizeStart nba))
          (ambientDec (Option Q)) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_rejecting_language_of_covers (totalizeStart nba) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba) hzero_red).trans
  (totalizeStart_accepts_iff nba w)


/-- The sound one-buffer rejecting construction: active SCC tuples plus one
    managed tuple for all rejecting states, with the base (empty-store) plugin. -/
theorem pluginDPA_extSetup_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Q) (Symbol := Symbol)) nba (extSetup nba)
          (ambientDec Q) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  pluginDPA_base_language nba (extSetup nba) σs w hne htotal
    (extSetup_sccPreserving nba)

/-- Empty-start/total-input form of the sound one-buffer rejecting
    construction. -/
theorem pluginDPA_extSetup_language_total_any [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPA (basePlugin (Q := Option Q) (Symbol := Symbol))
          (totalizeStart nba) (extSetup (totalizeStart nba))
          (ambientDec (Option Q)) σs) w
      ↔ ωAcceptor.Accepts nba w :=
  (pluginDPA_base_language (totalizeStart nba) (extSetup (totalizeStart nba)) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)
    (extSetup_sccPreserving (totalizeStart nba))).trans
  (totalizeStart_accepts_iff nba w)

end LeanNbadet.Determinize
