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
arbitrary SCC-preserving modular setup and an arbitrary admissible plugin
family, and records the canonical `extSetup` / `heuristicFamily` instance as a
corollary.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Background-store families supply all facts required by the generic engine. -/
lemma backgroundFamilyFacts (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (hSCC : SCCPreserving nba σ)
    (hadm : AdmissibleFamily nba σ p) : FamilyFacts nba σ p := by
  refine
    { init_tracked := initFam_tracked_of_admissible nba hadm
      tracked_step := ?_
      reach := ?_
      step_eq_image := ?_
      carrier_eq := ?_ }
  · intro _ s x dec σs q q' hq htr
    exact trackedStepOfAdmissible nba hSCC hadm s x dec σs hq htr
  · intro _ dec σs w n q hq
    exact GenericHeuristic.heuristicTrackedRunReach nba p ⟨hadm.ruleCases⟩ hadm.store
      dec σs w n hq
  · intro s x
    simp only [RawState.stepStoreFam, RawState.stepStoreOf, hadm.store,
      backgroundStoreRule_step, Set.inter_univ]
  · intro st
    rw [hadm.store]
    rfl

/-- **Setup-generic admissible heuristic language theorem.**  For every finite
total NBA, every SCC-preserving modular setup, every admissible per-tuple plugin
family, and every merge strategy, the faithful family DPA recognises exactly the
NBA language. -/
theorem heuristicDPAFam_language_of_admissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
    (hrules : AdmissibleRuleCases nba σ p)
    (hfacts : FamilyFacts nba σ p) :
    ωAcceptor.Accepts (pluginDPAFamFaithful p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  classical
  exact GenericHeuristic.heuristicDPAFam_language
    (heuristicData := { σ := σ, p := p, scc := hSCC, rules := hrules, facts := hfacts })
    nba dec σs w hne htotal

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
    (backgroundFamilyFacts nba (extSetup nba) (heuristicFamily nba)
      (extSetup_sccPreserving nba) (heuristicFamily_admissible nba))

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
