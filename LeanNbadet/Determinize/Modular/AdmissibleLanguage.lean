/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.DetTransfer
public import LeanNbadet.Determinize.Modular.HeuristicComposition.AdmissibleConcrete
public import LeanNbadet.Determinize.Modular.TotalizeStart

/-!
# Setup-generic admissible heuristic language theorem

This module states the thesis per-SCC heuristic language theorem for an
arbitrary SCC-preserving modular setup and an arbitrary plugin family satisfying
the obligations-based `AdmissibleFamily` interface, and records the canonical
`extSetup` / `heuristicFamily` instance as a corollary.

The primary public forms hide the set-nonemptiness decision procedure by using
`ambientDec`; the `*_withDec` forms retain an explicit decision procedure for
refinement-level proofs.  Named identity, Safra, and max-collapse corollaries
select the standard merge strategies directly.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- **Setup-generic admissible heuristic language theorem.**  For every finite
    total NBA, every SCC-preserving modular setup, every plugin family satisfying
    the obligations-based admissibility interface, and every merge strategy, the
    faithful family DPA recognises exactly the NBA language. -/
theorem heuristicDPAFam_language_of_admissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
    (hadm : AdmissibleFamily nba σ p) :
    ωAcceptor.Accepts (pluginDPAFamFaithful p nba σs) w ↔
      ωAcceptor.Accepts nba w := by
  classical
  let hdata : GenericHeuristic.HeuristicData Q Symbol nba :=
    { σ := σ, p := p, scc := hSCC, obligations := hadm.rules, facts := hadm.toFamilyFacts }
  exact GenericHeuristic.heuristicDPAFam_language (heuristicData := hdata) nba
    hadm.analysis (ambientDec Q) σs w hne htotal

/-- Setup-generic admissible heuristic language theorem with an explicit
    set-nonemptiness decision procedure. -/
theorem heuristicDPAFam_language_of_admissible_withDec [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
    (hadm : AdmissibleFamily nba σ p) :
    ωAcceptor.Accepts (pluginDPAFamFaithfulWithDec p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  classical
  let hdata : GenericHeuristic.HeuristicData Q Symbol nba :=
    { σ := σ, p := p, scc := hSCC, obligations := hadm.rules, facts := hadm.toFamilyFacts }
  exact GenericHeuristic.heuristicDPAFam_language (heuristicData := hdata) nba
    hadm.analysis dec σs w hne htotal

/-- Canonical thesis heuristic-family language theorem. -/
theorem heuristicDPAFam_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_admissible nba (extSetup nba) (heuristicFamily nba)
    σs w hne htotal (extSetup_sccPreserving nba) (heuristicFamily_admissible nba)

/-- Canonical thesis heuristic-family language theorem with an explicit
    set-nonemptiness decision procedure. -/
theorem heuristicDPAFam_language_withDec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithfulWithDec (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_admissible_withDec nba (extSetup nba) (heuristicFamily nba)
    dec σs w hne htotal (extSetup_sccPreserving nba) (heuristicFamily_admissible nba)

/-- Identity-merge specialization of `heuristicDPAFam_language`. -/
theorem heuristicDPAFam_language_identity [Fintype Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba
          (identityMergeStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language nba (identityMergeStrategy Q) w hne htotal

/-- Safra-merge specialization of `heuristicDPAFam_language`. -/
theorem heuristicDPAFam_language_safra [Fintype Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba (safraStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language nba (safraStrategy Q) w hne htotal

/-- Max-collapse specialization of `heuristicDPAFam_language`. -/
theorem heuristicDPAFam_language_maxCollapse [Fintype Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba
          (maxCollapseStrategy Q)) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language nba (maxCollapseStrategy Q) w hne htotal

/-- Empty-start-safe canonical heuristic-family language theorem. -/
theorem heuristicDPAFam_language_total_any [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart nba))
          (totalizeStart nba) σs) w ↔
      ωAcceptor.Accepts nba w :=
  (heuristicDPAFam_language (totalizeStart nba) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)).trans
    (totalizeStart_accepts_iff nba w)

/-- Totalized identity-merge specialization of
    `heuristicDPAFam_language_total_any`. -/
theorem heuristicDPAFam_language_total_identity [Fintype Q]
    (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart nba))
          (totalizeStart nba) (identityMergeStrategy (Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_total_any nba (identityMergeStrategy (Option Q)) w

/-- Totalized Safra-merge specialization of
    `heuristicDPAFam_language_total_any`. -/
theorem heuristicDPAFam_language_total_safra [Fintype Q]
    (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart nba))
          (totalizeStart nba) (safraStrategy (Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_total_any nba (safraStrategy (Option Q)) w

/-- Totalized max-collapse specialization of
    `heuristicDPAFam_language_total_any`. -/
theorem heuristicDPAFam_language_total_maxCollapse [Fintype Q]
    (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart nba))
          (totalizeStart nba) (maxCollapseStrategy (Option Q))) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_total_any nba (maxCollapseStrategy (Option Q)) w

end LeanNbadet.Determinize
