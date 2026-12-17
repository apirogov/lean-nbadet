/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.HeuristicFamilyDefs
public import LeanNbadetExec.ExecutableFamily
public import LeanNbadet.Determinize.Modular.Admissibility
public import LeanNbadet.Determinize.Modular.AdmissibleLanguage

/-!
# Executable heuristic family over the extended setup

This file connects the executable kind-generic bridge to the thesis heuristic
family.  `extSetupE` is the executable version of the extended all-SCC setup
(`activeSCCSetup` plus one rejecting buffer tuple), `heuristicKinds` is the
per-tuple rule dispatch, and `heuristicFamilyE` is the resulting abstract
family over the executable setup.

The main result is the executable language theorem: the DPA
`familyDPAEFaithfulStrategy` over `extSetupE` accepts exactly the NBA's words,
for every executable merge strategy compatible with the abstract one.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- Executable version of the extended all-SCC setup.  Each responsibility is
represented by the finite set of states satisfying the abstract membership. -/
noncomputable def extSetupE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) : SetupE Q where
  m := (extSetup nba).m
  prtE i := by
    classical
    exact Finset.univ.filter (fun q => q ∈ (extSetup nba).prt i)
  prtE_pairwise := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
    exact Set.disjoint_left.mp ((extSetup nba).prt_disjoint i j hij) hqi hqj

/-- The executable extended setup represents the abstract one. -/
lemma extSetupE_toSetup [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol) :
    (extSetupE nba).toSetup = extSetup nba := by
  rw [ModularSetup.mk.injEq]
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  ext i q
  simp only [extSetupE, SetupE.toSetup, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The thesis heuristic family over an arbitrary setup and buffer index. -/
noncomputable def heuristicFamilyOf (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (buffer : Fin σ.m) :
    PluginFamily Q Symbol σ := by
  classical
  exact
    { component := ⟨fun j =>
        if (j : ℕ) = (buffer : ℕ) then standardComponentRule
        else if DeterministicOnIn nba (σ.prt j) then deterministicComponentRule
        else if σ.prt j ⊆ nba.accept then
          acceptingBreakpointComponentRule (σ.prt j)
        else standardComponentRule⟩
      store := backgroundStoreRule (Set.univ : Set Q) }

lemma heuristicFamilyOf_extSetup [Fintype Q] (nba : NA.Buchi Q Symbol) :
    heuristicFamilyOf (Q := Q) (Symbol := Symbol) nba (extSetup nba)
      (extBufferIndex nba) = heuristicFamily nba := by
  rw [PluginFamily.mk.injEq, ComponentRuleFamily.mk.injEq]
  constructor
  · funext j
    simp only [heuristicFamilyOf, heuristicFamily]
    by_cases h : j = extBufferIndex nba
    · have hv : (j : ℕ) = (extBufferIndex nba).val := by rw [h]
      rw [ite_eq_left hv]
      rw [ite_eq_left h]
    · have hv : ¬ ((j : ℕ) = (extBufferIndex nba).val) := fun hv => h (Fin.ext hv)
      rw [ite_eq_right hv]
      rw [ite_eq_right h]
  · rfl

/-- `heuristicFamilyOf` is stable under transporting the setup. -/
lemma heuristicFamilyOf_transport [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} (h : extSetup nba = σ) (buffer : Fin σ.m)
    (hb : buffer = Fin.cast (congrArg ModularSetup.m h) (extBufferIndex nba)) :
    heuristicFamilyOf (Q := Q) (Symbol := Symbol) nba σ buffer =
      h ▸ heuristicFamily nba := by
  subst h
  change buffer = extBufferIndex nba at hb
  subst hb
  change heuristicFamilyOf nba (extSetup nba) (extBufferIndex nba) = heuristicFamily nba
  exact heuristicFamilyOf_extSetup nba

/-- Canonical heuristic rule dispatch for an arbitrary executable setup and
buffer tuple: the buffer stays standard, deterministic responsibilities use the
no-split rule, all-accepting responsibilities use the corrected breakpoint
rule, and everything else uses the standard rule. -/
noncomputable def heuristicKindsOf [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (buffer : Fin σ.toSetup.m) : Fin σ.m → RuleKind := by
  classical
  exact fun i =>
    if (i : ℕ) = (buffer : ℕ) then .standardRule
    else if DeterministicOnIn nba (σ.toSetup.prt i) then .deterministicRule
    else if σ.toSetup.prt i ⊆ nba.accept then .acceptingBreakpointRule
    else .standardRule

/-- The canonical dispatch corresponds exactly to the abstract heuristic
family over the same setup and buffer tuple. -/
lemma kindFamily_heuristicFamilyOf [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q) (buffer : Fin σ.toSetup.m) :
    kindFamily σ (heuristicKindsOf nba σ buffer) =
      heuristicFamilyOf nba σ.toSetup buffer := by
  classical
  simp only [kindFamily, heuristicFamilyOf, heuristicKindsOf]
  rw [PluginFamily.mk.injEq, ComponentRuleFamily.mk.injEq]
  constructor
  · funext j
    by_cases hb : (j : ℕ) = (buffer : ℕ)
    · rw [ite_eq_left hb]
      simp [hb]
    · rw [ite_eq_right hb]
      simp only [hb, ite_false]
      by_cases hd : DeterministicOnIn nba (σ.toSetup.prt j)
      · rw [ite_eq_left hd]
        simp [hd]
      · rw [ite_eq_right hd]
        simp only [hd, ite_false]
        by_cases ha : σ.toSetup.prt j ⊆ nba.accept
        · rw [ite_eq_left ha]
          simp [ha]
        · rw [ite_eq_right ha]
          simp [ha]
  · rfl

/-- Admissibility of a per-tuple executable rule dispatch for the thesis SCC
heuristics.  The legacy breakpoint rule is excluded; the deterministic rule may
only be used on a deterministic responsibility, and the accepting breakpoint
rule only on an all-accepting responsibility.  The standard rule is always
permitted. -/
def AdmissibleKinds [DecidableEq Q] (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (kinds : Fin σ.m → RuleKind) : Prop :=
  ∀ i : Fin σ.m,
    (kinds i = .deterministicRule →
      DeterministicOnIn nba (σ.toSetup.prt i)) ∧
    (kinds i = .acceptingBreakpointRule →
      σ.toSetup.prt i ⊆ nba.accept)

/-- A setup/dispatch pair admissible for the thesis per-SCC heuristics: the
setup is SCC-preserving and the dispatch satisfies `AdmissibleKinds`. -/
def AdmissibleSCCDispatch [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) : Prop :=
  SCCPreserving nba σ.toSetup ∧ AdmissibleKinds nba σ kinds

/-- The abstract kind family generated by any admissible executable dispatch is
admissible. -/
lemma kindFamily_admissible [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind)
    (hSCC : SCCPreserving nba σ.toSetup)
    (h : AdmissibleKinds nba σ kinds) :
    AdmissibleFamily nba σ.toSetup (kindFamily σ kinds) :=
  GenericHeuristic.admissibleFamilyOfCases nba σ.toSetup (kindFamily σ kinds) hSCC
    ⟨by
      intro i
      rcases hki : kinds i with _ | _ | _
      · left
        simp [kindFamily, hki]
      · right
        left
        exact ⟨by simp [kindFamily, hki], (h i).1 hki⟩
      · right
        right
        exact ⟨by simp only [kindFamily, hki], (h i).2 hki⟩⟩
    (kindFamily_store (Q := Q) (Symbol := Symbol) σ kinds)

/-- The buffer index in the executable extended setup. -/
noncomputable abbrev heuristicBufferE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) : Fin (extSetupE nba).toSetup.m :=
  Fin.cast (congrArg ModularSetup.m (extSetupE_toSetup nba).symm) (extBufferIndex nba)

/-- The executable copy of the thesis heuristic family over the executable
extended setup. -/
noncomputable def heuristicFamilyE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) : PluginFamily Q Symbol (extSetupE nba).toSetup :=
  heuristicFamilyOf nba (extSetupE nba).toSetup (heuristicBufferE nba)

/-- The executable per-tuple rule kinds matching the thesis dispatch. -/
noncomputable def heuristicKinds [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) : Fin (extSetupE nba).m → RuleKind := by
  classical
  exact fun j =>
    if (j : ℕ) = (heuristicBufferE nba).val then .standardRule
    else if DeterministicOnIn nba ((extSetupE nba).toSetup.prt j) then
      .deterministicRule
    else if (extSetupE nba).toSetup.prt j ⊆ nba.accept then
      .acceptingBreakpointRule
    else .standardRule

/-- The canonical executable rule assignment is the generic dispatch for the
extended setup and its buffer index. -/
lemma heuristicKinds_eq_heuristicKindsOf [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    heuristicKinds nba =
      heuristicKindsOf nba (extSetupE nba) (heuristicBufferE nba) := rfl

/-- The kind-generic family is the executable copy of the heuristic family. -/
lemma kindFamily_heuristicFamilyE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    kindFamily (extSetupE nba) (heuristicKinds nba) = heuristicFamilyE nba := by
  rw [heuristicKinds_eq_heuristicKindsOf]
  exact kindFamily_heuristicFamilyOf nba (extSetupE nba) (heuristicBufferE nba)

/-- The executable family is the transport of the thesis heuristic family. -/
lemma heuristicFamilyE_eq_transport [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    heuristicFamilyE nba =
      (extSetupE_toSetup nba).symm ▸ heuristicFamily nba := by
  unfold heuristicFamilyE
  exact heuristicFamilyOf_transport nba (extSetupE_toSetup nba).symm
    (heuristicBufferE nba) rfl

/-- The initial states are covered by the executable extended responsibilities. -/
lemma extSetupE_covers_start [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol) :
    nba.start \ ⋃ i, (extSetupE nba).toSetup.prt i = ∅ := by
  rw [extSetupE_toSetup, extSetup_prt_union]
  simp

/-- The abstract and executable initial family states correspond for the
background store. -/
lemma init_corr_bg [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start) :
    FamStateE.Corr (extSetupE nba)
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba
        (extSetupE nba).toSetup)
      (FamStateE.init startE (extSetupE nba)) := by
  have h := FamStateE.init_corr nba (extSetupE nba) (startE := startE) hstart
  refine ⟨h.pool_eq, h.stepPool_eq, h.comps, ?_⟩
  simp only [FamStateE.init, RawState.initFam, backgroundStoreRule, Set.inter_univ]
  simpa [SetupE.toSetup_prt] using extSetupE_covers_start nba

/-- Initial-state correspondence for the thesis background store over an
arbitrary executable setup, assuming the initial states are covered by the
responsibilities. -/
lemma init_corr_bg_of_cover [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (hcover : nba.start \ ⋃ i, σ.toSetup.prt i = ∅) :
    FamStateE.Corr σ
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ.toSetup)
      (FamStateE.init startE σ) := by
  have h := FamStateE.init_corr nba σ (startE := startE) hstart
  refine ⟨h.pool_eq, h.stepPool_eq, h.comps, ?_⟩
  simp only [FamStateE.init, RawState.initFam, backgroundStoreRule, Set.inter_univ]
  simpa [SetupE.toSetup_prt] using hcover

/-- **Executable priority sequence for the thesis heuristic family.** -/
theorem executableHeuristic_prioSeq_eq [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ∀ n,
      (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
        δ F σsE).prioSeq w n =
      (RawState.runFam (heuristicFamilyE nba) nba dec σsAbs
        (RawState.initFam (heuristicFamilyE nba).store nba
          (extSetupE nba).toSetup) w n).prioFamFaithful
        (heuristicFamilyE nba) nba (w n) dec := by
  intro n
  rw [DPA.prioSeq, FamStateE.familyDPAEFaithfulStrategyRunEq]
  change (FamStateE.runStrategy (FamStateE.init startE (extSetupE nba))
      (heuristicKinds nba) δ F σsE w n).prioFaithful (heuristicKinds nba) δ F (w n) =
    (RawState.runFam (heuristicFamilyE nba) nba dec σsAbs
      (RawState.initFam (heuristicFamilyE nba).store nba
        (extSetupE nba).toSetup) w n).prioFamFaithful
      (heuristicFamilyE nba) nba (w n) dec
  have hprio := FamStateE.runStrategyPrio_corr_kindFamily (σ := extSetupE nba)
    δ hδ w (FamStateE.init startE (extSetupE nba))
    (RawState.initFam (kindFamily (extSetupE nba) (heuristicKinds nba)).store nba
      (extSetupE nba).toSetup)
    (init_corr_bg nba hstart) F hF (heuristicKinds nba) dec σsE σsAbs hσ n
  simpa [kindFamily_heuristicFamilyE] using hprio

/-- **Generic executable priority sequence.**  For an arbitrary executable
setup, arbitrary per-tuple rule dispatch without the legacy rule, and any
compatible merge strategy, the executable DPA has the same faithful priority
sequence as the abstract kind-generic family. -/
theorem executableHeuristic_prioSeq_eq_of_kinds [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (hcover : nba.start \ ⋃ i, σ.toSetup.prt i = ∅)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (kinds : Fin σ.m → RuleKind)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ∀ n,
      (familyDPAEFaithfulStrategy σ startE kinds δ F σsE).prioSeq w n =
      (RawState.runFam (kindFamily σ kinds) nba dec σsAbs
        (RawState.initFam (kindFamily σ kinds).store nba σ.toSetup) w n).prioFamFaithful
        (kindFamily σ kinds) nba (w n) dec := by
  intro n
  rw [DPA.prioSeq, FamStateE.familyDPAEFaithfulStrategyRunEq]
  change (FamStateE.runStrategy (FamStateE.init startE σ) kinds δ F σsE w n).prioFaithful
      kinds δ F (w n) =
    (RawState.runFam (kindFamily σ kinds) nba dec σsAbs
      (RawState.initFam (kindFamily σ kinds).store nba σ.toSetup) w n).prioFamFaithful
      (kindFamily σ kinds) nba (w n) dec
  have hprio := FamStateE.runStrategyPrio_corr_kindFamily (σ := σ) δ hδ w
    (FamStateE.init startE σ)
    (RawState.initFam (kindFamily σ kinds).store nba σ.toSetup)
    (by simpa [kindFamily_store] using init_corr_bg_of_cover nba σ hstart hcover)
    F hF kinds dec σsE σsAbs hσ n
  simpa using hprio

/-- **Generic executable language reduction.**  Once the abstract kind-generic
family is known to be language-equivalent, the executable DPA over an arbitrary
setup and admissible dispatch is language-equivalent as well, for every
compatible merge strategy. -/
theorem executableHeuristic_language_of_abstract [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (hcover : nba.start \ ⋃ i, σ.toSetup.prt i = ∅)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (kinds : Fin σ.m → RuleKind)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol)
    (habs : ωAcceptor.Accepts
        (pluginDPAFamFaithfulWithDec (kindFamily σ kinds) nba dec σsAbs) w ↔
      ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (familyDPAEFaithfulStrategy σ startE kinds δ F σsE) w ↔
      ωAcceptor.Accepts nba w := by
  have hprio : (familyDPAEFaithfulStrategy σ startE kinds δ F σsE).prioSeq w =
      (pluginDPAFamFaithfulWithDec (kindFamily σ kinds) nba dec σsAbs).prioSeq w := by
    funext n
    rw [pluginDPAFamFaithfulWithDec_prioSeq]
    exact executableHeuristic_prioSeq_eq_of_kinds nba σ δ hδ hstart hcover F hF
      dec kinds σsE σsAbs hσ w n
  exact (dpa_accepts_congr_prioSeq _ _ w hprio).trans habs

/-- **Admissibility-facing executable language theorem.**  For any
SCC-preserving executable setup and admissible rule dispatch, the executable
DPA is language-correct as soon as the corresponding abstract kind-generic
family is.  The initial-state coverage obligation is derived from
SCC preservation, so no setup-specific assumption remains on the executable
side. -/
theorem executableHeuristic_language_of_admissible [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (kinds : Fin σ.m → RuleKind)
    (hAdm : AdmissibleSCCDispatch nba σ kinds)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol)
    (habs : ωAcceptor.Accepts
        (pluginDPAFamFaithfulWithDec (kindFamily σ kinds) nba dec σsAbs) w ↔
      ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (familyDPAEFaithfulStrategy σ startE kinds δ F σsE) w ↔
      ωAcceptor.Accepts nba w := by
  have hU : Relocate.U σ.toSetup = (Set.univ : Set Q) :=
    sccPreserving_U_eq_univ nba σ.toSetup hAdm.1
  have hcover : nba.start \ ⋃ i, σ.toSetup.prt i = ∅ := by
    rw [← Relocate.U, hU]
    simp
  exact executableHeuristic_language_of_abstract nba σ δ hδ hstart hcover F hF
    dec kinds σsE σsAbs hσ w habs

/-- Transport of the thesis heuristic-family language theorem along a setup
equality, with an explicit set-nonemptiness decision procedure. -/
lemma pluginDPAFamFaithful_transport_language [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {σ : ModularSetup Q} (h : extSetup nba = σ)
    (p : PluginFamily Q Symbol σ) (hp : p = h ▸ heuristicFamily nba) :
    ωAcceptor.Accepts (pluginDPAFamFaithfulWithDec p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  cases h
  subst hp
  exact heuristicDPAFam_language_withDec nba dec σs w hne htotal

/-- Abstract language theorem for the executable heuristic family, obtained by
transporting the thesis heuristic-family theorem. -/
theorem heuristicFamilyE_language [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (pluginDPAFamFaithful (heuristicFamilyE nba) nba σs) w ↔
      ωAcceptor.Accepts nba w :=
  pluginDPAFamFaithful_transport_language nba (ambientDec Q) σs w hne htotal
    (σ := (extSetupE nba).toSetup) (p := heuristicFamilyE nba)
    (extSetupE_toSetup nba).symm (heuristicFamilyE_eq_transport nba)

/-- Abstract language theorem for the executable heuristic family with an
explicit set-nonemptiness decision procedure. -/
theorem heuristicFamilyE_language_withDec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithfulWithDec (heuristicFamilyE nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  pluginDPAFamFaithful_transport_language nba dec σs w hne htotal
    (σ := (extSetupE nba).toSetup) (p := heuristicFamilyE nba)
    (extSetupE_toSetup nba).symm (heuristicFamilyE_eq_transport nba)

/-- **Executable heuristic-family language theorem.**  The executable DPA over
the extended SCC setup accepts exactly the NBA language, for every executable
merge strategy compatible with the abstract one. -/
theorem executableHeuristic_language [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F σsE) w ↔
      ωAcceptor.Accepts nba w := by
  have hprio : (familyDPAEFaithfulStrategy (extSetupE nba) startE
        (heuristicKinds nba) δ F σsE).prioSeq w =
      (pluginDPAFamFaithful (heuristicFamilyE nba) nba σsAbs).prioSeq w := by
    funext n
    rw [pluginDPAFamFaithful_prioSeq]
    exact executableHeuristic_prioSeq_eq nba δ hδ hstart F hF (ambientDec Q)
      σsE σsAbs hσ w n
  exact (dpa_accepts_congr_prioSeq _ _ w hprio).trans
    (heuristicFamilyE_language nba σsAbs w hne htotal)

/-- Executable heuristic-family language theorem with an explicit
set-nonemptiness decision procedure. -/
theorem executableHeuristic_language_withDec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F σsE) w ↔
      ωAcceptor.Accepts nba w := by
  have hprio : (familyDPAEFaithfulStrategy (extSetupE nba) startE
        (heuristicKinds nba) δ F σsE).prioSeq w =
      (pluginDPAFamFaithfulWithDec (heuristicFamilyE nba) nba dec σsAbs).prioSeq w := by
    funext n
    rw [pluginDPAFamFaithfulWithDec_prioSeq]
    exact executableHeuristic_prioSeq_eq nba δ hδ hstart F hF dec σsE σsAbs hσ w n
  exact (dpa_accepts_congr_prioSeq _ _ w hprio).trans
    (heuristicFamilyE_language_withDec nba dec σsAbs w hne htotal)

/-- Executable successor table for `totalizeStart nba`. -/
noncomputable def totalizedSucc [Fintype Q]
    (nba : NA.Buchi Q Symbol) : Option Q → Symbol → Finset (Option Q) := by
  classical
  exact fun q x => Finset.univ.filter (fun q' => (totalizeStart nba).Tr q x q')

@[simp] lemma totalizedSucc_mem [Fintype Q]
    (nba : NA.Buchi Q Symbol) (q : Option Q) (x : Symbol) (q' : Option Q) :
    q' ∈ totalizedSucc nba q x ↔ (totalizeStart nba).Tr q x q' := by
  simp [totalizedSucc]

/-- Executable initial-state set for `totalizeStart nba`. -/
noncomputable def totalizedStartE [Fintype Q]
    (nba : NA.Buchi Q Symbol) : Finset (Option Q) := by
  classical
  exact Finset.univ.filter (fun q => q ∈ (totalizeStart nba).start)

@[simp] lemma totalizedStartE_coe [Fintype Q]
    (nba : NA.Buchi Q Symbol) :
    (↑(totalizedStartE nba) : Set (Option Q)) = (totalizeStart nba).start := by
  ext q
  simp [totalizedStartE]

/-- Executable accepting-state set for `totalizeStart nba`. -/
noncomputable def totalizedAcceptE [Fintype Q]
    (nba : NA.Buchi Q Symbol) : Finset (Option Q) := by
  classical
  exact Finset.univ.filter (fun q => q ∈ (totalizeStart nba).accept)

@[simp] lemma totalizedAcceptE_coe [Fintype Q]
    (nba : NA.Buchi Q Symbol) :
    (↑(totalizedAcceptE nba) : Set (Option Q)) = (totalizeStart nba).accept := by
  ext q
  simp [totalizedAcceptE]

/-- **Setup-generic executable heuristic language theorem.**  For every
SCC-preserving executable setup, every admissible per-tuple rule dispatch, and
every executable merge strategy compatible with the abstract strategy, the
executable DPA accepts exactly the NBA language. -/
theorem executableHeuristic_language_generic [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind)
    (hAdm : AdmissibleSCCDispatch nba σ kinds)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (familyDPAEFaithfulStrategy σ startE kinds δ F σsE) w ↔
      ωAcceptor.Accepts nba w := by
  refine executableHeuristic_language_of_admissible nba σ δ hδ hstart F hF
    (ambientDec Q) kinds hAdm σsE σsAbs hσ w ?_
  exact heuristicDPAFam_language_of_admissible_withDec nba σ.toSetup
    (kindFamily σ kinds) (ambientDec Q) σsAbs w hne htotal hAdm.1
    (kindFamily_admissible nba σ kinds hAdm.1 hAdm.2)

/-- Setup-generic executable heuristic language theorem with an explicit
set-nonemptiness decision procedure. -/
theorem executableHeuristic_language_generic_withDec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (kinds : Fin σ.m → RuleKind)
    (hAdm : AdmissibleSCCDispatch nba σ kinds)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (familyDPAEFaithfulStrategy σ startE kinds δ F σsE) w ↔
      ωAcceptor.Accepts nba w := by
  refine executableHeuristic_language_of_admissible nba σ δ hδ hstart F hF dec
    kinds hAdm σsE σsAbs hσ w ?_
  exact heuristicDPAFam_language_of_admissible_withDec nba σ.toSetup
    (kindFamily σ kinds) dec σsAbs w hne htotal hAdm.1
    (kindFamily_admissible nba σ kinds hAdm.1 hAdm.2)

/-- **Unconditional setup-generic executable heuristic language theorem.**
Every NBA, including empty starts and non-total transitions, is handled by
`totalizeStart`; the executable DPA over any admissible SCC-preserving
executable setup and compatible merge strategy is language-equivalent. -/
theorem executableHeuristic_language_generic_total_any [Fintype Q]
    [DecidableEq Q] (nba : NA.Buchi Q Symbol) (σ : SetupE (Option Q))
    (kinds : Fin σ.m → RuleKind)
    (hAdm : AdmissibleSCCDispatch (totalizeStart nba) σ kinds)
    (σsE : EMergeStrategy (Option Q)) (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy σ (totalizedStartE nba) kinds
          (totalizedSucc nba) (totalizedAcceptE nba) σsE) w ↔
      ωAcceptor.Accepts nba w :=
  (executableHeuristic_language_generic (totalizeStart nba) σ
    (totalizedSucc nba) (totalizedSucc_mem nba) (totalizedStartE_coe nba)
    (totalizedAcceptE nba) (totalizedAcceptE_coe nba)
    kinds hAdm σsE σsAbs hσ w (totalizeStart_start_nonempty nba)
    (totalizeStart_total nba)).trans (totalizeStart_accepts_iff nba w)

/-- The executable heuristic DPA is language-correct under the identity merge
strategy. -/
theorem executableHeuristic_language_identity [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F (identityEMergeStrategy (Q := Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language nba δ hδ hstart F hF
    (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    (Packaging.strategyCorr_identity) w hne htotal

/-- Identity-strategy executable heuristic theorem with an explicit
set-nonemptiness decision procedure. -/
theorem executableHeuristic_language_identity_withDec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F (identityEMergeStrategy (Q := Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language_withDec nba δ hδ hstart F hF dec
    (identityEMergeStrategy (Q := Q)) (identityMergeStrategy Q)
    (Packaging.strategyCorr_identity) w hne htotal

/-- The executable heuristic DPA is language-correct under the Safra merge
strategy. -/
theorem executableHeuristic_language_safra [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F (safraEMergeStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language nba δ hδ hstart F hF
    (safraEMergeStrategy Q) (safraStrategy Q) Packaging.strategyCorr_safra
    w hne htotal

/-- Safra-strategy executable heuristic theorem with an explicit
set-nonemptiness decision procedure. -/
theorem executableHeuristic_language_safra_withDec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F (safraEMergeStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language_withDec nba δ hδ hstart F hF dec
    (safraEMergeStrategy Q) (safraStrategy Q) Packaging.strategyCorr_safra
    w hne htotal

/-- The executable heuristic DPA is language-correct under the max-collapse
merge strategy. -/
theorem executableHeuristic_language_maxCollapse [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F (maxCollapseEMergeStrategy (Q := Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language nba δ hδ hstart F hF
    (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q)
    (Packaging.strategyCorr_maxCollapse) w hne htotal

/-- Max-collapse-strategy executable heuristic theorem with an explicit
set-nonemptiness decision procedure. -/
theorem executableHeuristic_language_maxCollapse_withDec [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE nba) startE (heuristicKinds nba)
          δ F (maxCollapseEMergeStrategy (Q := Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language_withDec nba δ hδ hstart F hF dec
    (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q)
    (Packaging.strategyCorr_maxCollapse) w hne htotal

/-- **Totalized executable heuristic-family theorem.**  Every NBA, including
empty start sets and non-total transitions, is handled by `totalizeStart`;
the executable DPA for that automaton accepts exactly the original NBA
language. -/
theorem executableHeuristic_language_total_any [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (σsE : EMergeStrategy (Option Q))
    (σsAbs : MergeStrategy (Option Q))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
          (totalizedStartE nba) (heuristicKinds (totalizeStart nba))
          (totalizedSucc nba) (totalizedAcceptE nba) σsE) w ↔
      ωAcceptor.Accepts nba w := by
  exact (executableHeuristic_language (totalizeStart nba)
    (totalizedSucc nba) (totalizedSucc_mem nba) (totalizedStartE_coe nba)
    (totalizedAcceptE nba) (totalizedAcceptE_coe nba)
    σsE σsAbs hσ w (totalizeStart_start_nonempty nba)
    (totalizeStart_total nba)).trans (totalizeStart_accepts_iff nba w)

/-- Totalized executable heuristic theorem under the identity merge. -/
theorem executableHeuristic_language_total_identity [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
          (totalizedStartE nba) (heuristicKinds (totalizeStart nba))
          (totalizedSucc nba) (totalizedAcceptE nba)
          (identityEMergeStrategy (Q := Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language_total_any nba
    (identityEMergeStrategy (Q := Option Q)) (identityMergeStrategy (Option Q))
    (Packaging.strategyCorr_identity) w

/-- Totalized executable heuristic theorem under the Safra merge. -/
theorem executableHeuristic_language_total_safra [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
          (totalizedStartE nba) (heuristicKinds (totalizeStart nba))
          (totalizedSucc nba) (totalizedAcceptE nba)
          (safraEMergeStrategy (Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language_total_any nba
    (safraEMergeStrategy (Option Q)) (safraStrategy (Option Q))
    Packaging.strategyCorr_safra w

/-- Totalized executable heuristic theorem under max-collapse merge. -/
theorem executableHeuristic_language_total_maxCollapse [Fintype Q]
    [DecidableEq Q] (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
          (totalizedStartE nba) (heuristicKinds (totalizeStart nba))
          (totalizedSucc nba) (totalizedAcceptE nba)
          (maxCollapseEMergeStrategy (Q := Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  executableHeuristic_language_total_any nba
    (maxCollapseEMergeStrategy (Q := Option Q))
    (maxCollapseStrategy (Option Q)) (Packaging.strategyCorr_maxCollapse) w

end LeanNbadet.Determinize
