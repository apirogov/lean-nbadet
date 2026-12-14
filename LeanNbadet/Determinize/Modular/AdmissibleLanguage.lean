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
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The store facts of an admissible family. -/
lemma backgroundFamilyFacts (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (hadm : AdmissibleFamily nba σ p) :
    FamilyFacts nba σ p :=
  hadm.toFamilyFacts

/-- A background-store family whose rule dispatch satisfies the concrete
three-rule obligations is admissible. -/
lemma backgroundFamilyAdmissible (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (hSCC : SCCPreserving nba σ)
    (hrules : AdmissibleRuleCases nba σ p)
    (hstore : p.store = backgroundStoreRule (Set.univ : Set Q)) :
    AdmissibleFamily nba σ p :=
  GenericHeuristic.admissibleFamilyOfCases nba σ p hSCC hrules hstore

/-- **Setup-generic admissible heuristic language theorem.**  For every finite
total NBA, every SCC-preserving modular setup, every plugin family satisfying the
obligations-based admissibility interface, and every merge strategy, the
faithful family DPA recognises exactly the NBA language. -/
theorem heuristicDPAFam_language_of_admissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
    (hadm : AdmissibleFamily nba σ p) :
    ωAcceptor.Accepts (pluginDPAFamFaithful p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  classical
  let hdata : GenericHeuristic.HeuristicData Q Symbol nba :=
    { σ := σ, p := p, scc := hSCC, obligations := hadm.rules, facts := hadm.toFamilyFacts }
  exact GenericHeuristic.heuristicDPAFam_language (heuristicData := hdata) nba
    hadm.analysis dec σs w hne htotal

/-- Canonical thesis heuristic-family language theorem. -/
theorem heuristicDPAFam_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_admissible nba (extSetup nba) (heuristicFamily nba)
    dec σs w hne htotal (extSetup_sccPreserving nba) (heuristicFamily_admissible nba)

/-- Empty-start-safe canonical heuristic-family language theorem. -/
theorem heuristicDPAFam_language_total_any [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart nba))
          (totalizeStart nba) (ambientDec (Option Q)) σs) w ↔
      ωAcceptor.Accepts nba w :=
  (heuristicDPAFam_language (totalizeStart nba) (ambientDec (Option Q)) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)).trans
    (totalizeStart_accepts_iff nba w)

end LeanNbadet.Determinize
