/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.NbaToDpa
public import LeanNbadet.Determinize.Modular.AdmissibleLanguage
public import LeanNbadet.Determinize.Modular.ModularLanguage
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# Integration-preparation API regression checks

Small kernel-checked uses of the ergonomic wrappers introduced for the
integration package: dec-free abstract/executable language theorems, preserved
explicit-`dec` variants, and named identity/Safra/max-collapse strategy
corollaries for the base, modular, heuristic, and canonical `nbaToDpa` entry
points.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

/-- A one-state total accepting Büchi automaton over `Unit`. -/
def apiOneStateNBA : NA.Buchi Unit Unit where
  Tr _ _ _ := True
  start := Set.univ
  accept := Set.univ

noncomputable instance apiOneStateNBADecTr :
    ∀ (q : Unit) (x : Unit) (q' : Unit), Decidable (apiOneStateNBA.Tr q x q') :=
  fun _ _ _ => Classical.propDecidable _

noncomputable instance apiOneStateNBADecAcc :
    ∀ q : Unit, Decidable (q ∈ apiOneStateNBA.accept) :=
  fun _ => Classical.propDecidable _

lemma apiOneStateNBA_start_nonempty : apiOneStateNBA.start.Nonempty :=
  ⟨(), trivial⟩

lemma apiOneStateNBA_total :
    ∀ (q : Unit) (x : Unit), ∃ q', apiOneStateNBA.Tr q x q' :=
  fun _ _ => ⟨(), trivial⟩

/-- The concrete one-state successor/start/accept table matches `apiOneStateNBA`. -/
theorem api_executableHeuristic_language_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE apiOneStateNBA)
          ({()} : Finset Unit) (heuristicKinds apiOneStateNBA)
          (fun _ _ => ({()} : Finset Unit)) ({()} : Finset Unit)
          (safraEMergeStrategy Unit)) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  executableHeuristic_language_safra (nba := apiOneStateNBA)
    (δ := fun _ _ => ({()} : Finset Unit))
    (hδ := by intro q x q'; simp [apiOneStateNBA])
    (hstart := by ext q; simp [apiOneStateNBA])
    (F := ({()} : Finset Unit))
    (hF := by ext q; simp [apiOneStateNBA])
    (w := w)
    (hne := apiOneStateNBA_start_nonempty)
    (htotal := apiOneStateNBA_total)

/-- The dec-free setup-generic executable theorem works with canonical options. -/
theorem api_executableHeuristic_language_generic_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (familyDPAEFaithfulStrategy (extSetupE apiOneStateNBA)
          ({()} : Finset Unit)
          (heuristicKindsWith apiOneStateNBA
            { useBreakpointOptimization := true,
              useDeterministicSCCOptimization := true })
          (fun _ _ => ({()} : Finset Unit)) ({()} : Finset Unit)
          (maxCollapseEMergeStrategy (Q := Unit))) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  executableHeuristic_language_generic (nba := apiOneStateNBA)
    (σ := extSetupE apiOneStateNBA)
    (δ := fun _ _ => ({()} : Finset Unit))
    (hδ := by intro q x q'; simp [apiOneStateNBA])
    (startE := ({()} : Finset Unit))
    (hstart := by ext q; simp [apiOneStateNBA])
    (F := ({()} : Finset Unit))
    (hF := by ext q; simp [apiOneStateNBA])
    (kinds := heuristicKindsWith apiOneStateNBA
      { useBreakpointOptimization := true,
        useDeterministicSCCOptimization := true })
    (hAdm := extSetup_options_admissible apiOneStateNBA
      { useBreakpointOptimization := true,
        useDeterministicSCCOptimization := true })
    (σsE := maxCollapseEMergeStrategy (Q := Unit))
    (σsAbs := maxCollapseStrategy Unit)
    (hσ := Packaging.strategyCorr_maxCollapse)
    (w := w)
    (hne := apiOneStateNBA_start_nonempty)
    (htotal := apiOneStateNBA_total)

/-- Dec-free abstract heuristic-family theorem, identity merge. -/
theorem api_heuristicDPAFam_language_identity (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily apiOneStateNBA)
          apiOneStateNBA (identityMergeStrategy Unit)) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  heuristicDPAFam_language_identity apiOneStateNBA w
    apiOneStateNBA_start_nonempty apiOneStateNBA_total

/-- Dec-free abstract heuristic-family theorem, Safra merge. -/
theorem api_heuristicDPAFam_language_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily apiOneStateNBA)
          apiOneStateNBA (safraStrategy Unit)) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  heuristicDPAFam_language_safra apiOneStateNBA w
    apiOneStateNBA_start_nonempty apiOneStateNBA_total

/-- Explicit-`dec` refinement form remains available. -/
theorem api_heuristicDPAFam_language_withDec (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithfulWithDec (heuristicFamily apiOneStateNBA)
          apiOneStateNBA (ambientDec Unit) (maxCollapseStrategy Unit)) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  heuristicDPAFam_language_withDec apiOneStateNBA (ambientDec Unit)
    (maxCollapseStrategy Unit) w apiOneStateNBA_start_nonempty
    apiOneStateNBA_total

/-- Totalized abstract heuristic theorem, max-collapse merge. -/
theorem api_heuristicDPAFam_language_total_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart apiOneStateNBA))
          (totalizeStart apiOneStateNBA)
          (maxCollapseStrategy (Option Unit))) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  heuristicDPAFam_language_total_maxCollapse apiOneStateNBA w

/-- Named base strategy wrapper for Safra merge. -/
theorem api_determinizeG_language_safra :
    ωAcceptor.language
        (determinizeG apiOneStateNBA (safraEMergeStrategy Unit)
          (Packaging.startSlice apiOneStateNBA)
          (Packaging.startSlice_rank_lt apiOneStateNBA)) =
      ωAcceptor.language apiOneStateNBA := by
  classical
  exact Completeness.determinizeG_language_safra apiOneStateNBA
    apiOneStateNBA_start_nonempty apiOneStateNBA_total

/-- Named modular strategy wrapper for max-collapse merge. -/
theorem api_modular_language_scc_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroState.mDPA apiOneStateNBA (sccSetup apiOneStateNBA) (ambientDec Unit)
          (maxCollapseStrategy Unit)) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  modular_language_scc_maxCollapse apiOneStateNBA w
    apiOneStateNBA_start_nonempty apiOneStateNBA_total

/-- Named canonical `nbaToDpa` strategy wrapper for Safra merge. -/
theorem api_nbaToDpa_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpa apiOneStateNBA (safraEMergeStrategy (Option Unit))) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpa_safra apiOneStateNBA w

/-- Named canonical options wrapper for identity merge. -/
theorem api_nbaToDpaWithOptions_identity (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptions apiOneStateNBA
          { useBreakpointOptimization := true,
            useDeterministicSCCOptimization := true }
          (identityEMergeStrategy (Q := Option Unit))) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithOptions_identity apiOneStateNBA
    { useBreakpointOptimization := true,
      useDeterministicSCCOptimization := true } w

/-- Set-level canonical options wrapper for max-collapse merge. -/
theorem api_nbaToDpaWithOptions_language_eq_maxCollapse :
    ωAcceptor.language
        (nbaToDpaWithOptions apiOneStateNBA
          { useBreakpointOptimization := false,
            useDeterministicSCCOptimization := false }
          (maxCollapseEMergeStrategy (Q := Option Unit))) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithOptions_language_eq_maxCollapse apiOneStateNBA
    { useBreakpointOptimization := false,
      useDeterministicSCCOptimization := false }

/-- Canonical object entry point with the predefined identity choice. -/
theorem api_nbaToDpaWithMerge_identity (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithMerge apiOneStateNBA MergeChoice.identity) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithMerge_language apiOneStateNBA MergeChoice.identity w

/-- Canonical object entry point with the predefined Safra choice. -/
theorem api_nbaToDpaWithMerge_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithMerge apiOneStateNBA MergeChoice.safra) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithMerge_language apiOneStateNBA MergeChoice.safra w

/-- Canonical object entry point with the predefined max-collapse choice. -/
theorem api_nbaToDpaWithMerge_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithMerge apiOneStateNBA MergeChoice.maxCollapse) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithMerge_language apiOneStateNBA MergeChoice.maxCollapse w

/-- Set-level canonical object entry point, identity choice. -/
theorem api_nbaToDpaWithMerge_language_eq_identity :
    ωAcceptor.language
        (nbaToDpaWithMerge apiOneStateNBA MergeChoice.identity) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithMerge_language_eq apiOneStateNBA MergeChoice.identity

/-- Set-level canonical object entry point, Safra choice. -/
theorem api_nbaToDpaWithMerge_language_eq_safra :
    ωAcceptor.language (nbaToDpaWithMerge apiOneStateNBA .safra) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithMerge_language_eq apiOneStateNBA .safra

/-- Set-level canonical object entry point, max-collapse choice. -/
theorem api_nbaToDpaWithMerge_language_eq_maxCollapse :
    ωAcceptor.language (nbaToDpaWithMerge apiOneStateNBA .maxCollapse) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithMerge_language_eq apiOneStateNBA .maxCollapse

/-- Canonical object options entry point, identity choice. -/
theorem api_nbaToDpaWithOptionsAndMerge_identity (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptionsAndMerge apiOneStateNBA
          { useBreakpointOptimization := true,
            useDeterministicSCCOptimization := true }
          .identity) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithOptionsAndMerge_language apiOneStateNBA
    { useBreakpointOptimization := true,
      useDeterministicSCCOptimization := true } .identity w

/-- Canonical object options entry point, Safra choice. -/
theorem api_nbaToDpaWithOptionsAndMerge_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptionsAndMerge apiOneStateNBA
          { useBreakpointOptimization := true,
            useDeterministicSCCOptimization := false }
          .safra) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithOptionsAndMerge_language apiOneStateNBA
    { useBreakpointOptimization := true,
      useDeterministicSCCOptimization := false } .safra w

/-- Canonical object options entry point, max-collapse choice. -/
theorem api_nbaToDpaWithOptionsAndMerge_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (nbaToDpaWithOptionsAndMerge apiOneStateNBA
          { useBreakpointOptimization := false,
            useDeterministicSCCOptimization := true }
          .maxCollapse) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithOptionsAndMerge_language apiOneStateNBA
    { useBreakpointOptimization := false,
      useDeterministicSCCOptimization := true } .maxCollapse w

/-- Set-level canonical object options entry point, identity choice. -/
theorem api_nbaToDpaWithOptionsAndMerge_language_eq_identity :
    ωAcceptor.language
        (nbaToDpaWithOptionsAndMerge apiOneStateNBA
          { useBreakpointOptimization := false,
            useDeterministicSCCOptimization := false }
          .identity) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithOptionsAndMerge_language_eq apiOneStateNBA
    { useBreakpointOptimization := false,
      useDeterministicSCCOptimization := false } .identity

/-- Set-level canonical object options entry point, Safra choice. -/
theorem api_nbaToDpaWithOptionsAndMerge_language_eq_safra :
    ωAcceptor.language
        (nbaToDpaWithOptionsAndMerge apiOneStateNBA
          { useBreakpointOptimization := false,
            useDeterministicSCCOptimization := true }
          .safra) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithOptionsAndMerge_language_eq apiOneStateNBA
    { useBreakpointOptimization := false,
      useDeterministicSCCOptimization := true } .safra

/-- Set-level canonical object options entry point, max-collapse choice. -/
theorem api_nbaToDpaWithOptionsAndMerge_language_eq_maxCollapse :
    ωAcceptor.language
        (nbaToDpaWithOptionsAndMerge apiOneStateNBA
          { useBreakpointOptimization := true,
            useDeterministicSCCOptimization := true }
          .maxCollapse) =
      ωAcceptor.language apiOneStateNBA :=
  nbaToDpaWithOptionsAndMerge_language_eq apiOneStateNBA
    { useBreakpointOptimization := true,
      useDeterministicSCCOptimization := true } .maxCollapse

/-- The generic custom-strategy route remains available for arbitrary
    executable/abstract strategy pairs with a `StrategyCorr` proof. -/
theorem api_nbaToDpa_genericCustomStrategy
    (σsE : EMergeStrategy (Option Unit)) (σsAbs : MergeStrategy (Option Unit))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Unit) :
    ωAcceptor.Accepts (nbaToDpa apiOneStateNBA σsE) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpa_language apiOneStateNBA σsE σsAbs hσ w

/-- The generic custom-strategy options route remains available. -/
theorem api_nbaToDpaWithOptions_genericCustomStrategy
    (opts : HeuristicOptions)
    (σsE : EMergeStrategy (Option Unit)) (σsAbs : MergeStrategy (Option Unit))
    (hσ : Packaging.StrategyCorr σsE σsAbs) (w : ωSequence Unit) :
    ωAcceptor.Accepts (nbaToDpaWithOptions apiOneStateNBA opts σsE) w ↔
      ωAcceptor.Accepts apiOneStateNBA w :=
  nbaToDpaWithOptions_language apiOneStateNBA opts σsE σsAbs hσ w

end LeanNbadet.Determinize
