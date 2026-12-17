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

end LeanNbadet.Determinize
