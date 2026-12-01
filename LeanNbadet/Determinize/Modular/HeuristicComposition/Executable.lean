/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Soundness
public import LeanNbadet.Determinize.Modular.HeuristicSoundness

/-!
# Executable heuristic family over the extended setup

This file connects the executable kind-generic bridge to the thesis heuristic
family.  `extSetupE` is the executable version of the extended all-SCC setup
(`activeSCCSetup` plus one rejecting buffer tuple), `heuristicKinds` is the
per-tuple rule dispatch, and `heuristicFamilyE` is the resulting abstract
family over the executable setup.

The main result here is the priority-sequence theorem: the executable DPA
`familyDPAEFaithfulStrategy` over `extSetupE` emits the same faithful priority
sequence as the abstract family `heuristicFamilyE`, for every executable merge
strategy compatible with the abstract merge strategy.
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

/-- The executable copy of the thesis heuristic family over the executable
extended setup. -/
noncomputable def heuristicFamilyE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) : PluginFamily Q Symbol (extSetupE nba).toSetup := by
  classical
  exact
    { component := ⟨fun j =>
        if (j : ℕ) = (extBufferIndex nba).val then standardComponentRule
        else if DeterministicOnIn nba ((extSetupE nba).toSetup.prt j) then
          deterministicComponentRule
        else if (extSetupE nba).toSetup.prt j ⊆ nba.accept then
          acceptingBreakpointComponentRule ((extSetupE nba).toSetup.prt j)
        else standardComponentRule⟩
      store := backgroundStoreRule (Set.univ : Set Q) }

/-- The executable per-tuple rule kinds matching the thesis dispatch. -/
noncomputable def heuristicKinds [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) : Fin (extSetupE nba).m → RuleKind := by
  classical
  exact fun j =>
    if (j : ℕ) = (extBufferIndex nba).val then .standardRule
    else if DeterministicOnIn nba ((extSetupE nba).toSetup.prt j) then
      .deterministicRule
    else if (extSetupE nba).toSetup.prt j ⊆ nba.accept then
      .acceptingBreakpointRule
    else .standardRule

/-- The executable rule assignment never uses the legacy breakpoint rule. -/
lemma heuristicKinds_noLegacy [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (i : Fin (extSetupE nba).m) :
    heuristicKinds nba i ≠ .breakpointRule := by
  classical
  unfold heuristicKinds
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- The kind-generic family is the executable copy of the heuristic family. -/
lemma kindFamily_heuristicFamilyE [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    kindFamily (extSetupE nba) (heuristicKinds nba) = heuristicFamilyE nba := by
  classical
  simp only [kindFamily, heuristicFamilyE, heuristicKinds]
  rw [PluginFamily.mk.injEq, ComponentRuleFamily.mk.injEq]
  constructor
  · funext j
    by_cases hb : (j : ℕ) = (extBufferIndex nba).val
    · rw [ite_eq_left hb]
      simp [hb]
    · rw [ite_eq_right hb]
      simp only [hb, ite_false]
      by_cases hd : DeterministicOnIn nba ((extSetupE nba).toSetup.prt j)
      · rw [ite_eq_left hd]
        simp [hd]
      · rw [ite_eq_right hd]
        simp only [hd, ite_false]
        by_cases ha : (extSetupE nba).toSetup.prt j ⊆ nba.accept
        · rw [ite_eq_left ha]
          simp [ha]
        · rw [ite_eq_right ha]
          simp [ha]
  · rfl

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
    (init_corr_bg nba hstart) F hF (heuristicKinds nba) dec σsE σsAbs hσ
    (heuristicKinds_noLegacy nba) n
  simpa [kindFamily_heuristicFamilyE] using hprio

end LeanNbadet.Determinize
