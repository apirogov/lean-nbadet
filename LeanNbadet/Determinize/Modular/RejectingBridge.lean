/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.AdmissibleLanguage
public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Automata.Acceptance

/-!
# Rejecting-store bridge

The rejecting plugin is a `PluginFamily` with the rejecting buffer store.  This
module proves the priority-sequence bridge from the generic family DPA to the
abstract modular DPA, and derives the modular language theorem from the
heuristic engine under the rejecting admissibility hypothesis.  The hypothesis
is discharged in the store-parametric pass; see `UNIFY.md`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The faithful family DPA of a constant plugin is the plugin DPA. -/
lemma pluginDPAFamFaithful_ofPlugin_prioSeq [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithful (PluginFamily.ofPlugin (σ := σ) p) nba dec σs).prioSeq w n
      = (pluginDPA p nba σ dec σs).prioSeq w n := by
  rw [pluginDPAFamFaithful_prioSeq, pluginDPA_prioSeq]
  simp only [PluginFamily.ofPlugin_store, RawState.initFam_ofPlugin,
    RawState.runFam_ofPlugin, RawState.prioFam_ofPlugin]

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

/-- The rejecting family's faithful priority sequence is the modular one. -/
lemma pluginDPAFamFaithful_rejecting_prioSeq_eq_mDPA [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithful
        (PluginFamily.ofPlugin (σ := σ)
          (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba dec σs).prioSeq w n
      = (MacroState.mDPA nba σ dec σs).prioSeq w n := by
  rw [pluginDPAFamFaithful_ofPlugin_prioSeq, pluginDPA_prioSeq, MacroState.mDPA_prioSeq]
  rw [rejecting_init_eq_ofMacroState]
  rw [rejecting_run_eq_ofMacroState]
  exact rejecting_prio_eq nba _ (w n) dec

/-- Conditional modular language theorem from the rejecting-store hypothesis. -/
theorem modular_language_of_admissible_rejecting [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
    (hadm : AdmissibleFamily nba σ
      (PluginFamily.ofPlugin (σ := σ)
        (rejectingPlugin (Q := Q) (Symbol := Symbol)))) :
    ωAcceptor.Accepts (MacroState.mDPA nba σ dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  have hfam := heuristicDPAFam_language_of_admissible nba σ
    (PluginFamily.ofPlugin (σ := σ)
      (rejectingPlugin (Q := Q) (Symbol := Symbol))) dec σs w hne htotal hSCC hadm
  have hprio : (pluginDPAFamFaithful
      (PluginFamily.ofPlugin (σ := σ)
        (rejectingPlugin (Q := Q) (Symbol := Symbol))) nba dec σs).prioSeq w
      = (MacroState.mDPA nba σ dec σs).prioSeq w :=
    funext (pluginDPAFamFaithful_rejecting_prioSeq_eq_mDPA nba σ dec σs w)
  exact (dpa_accepts_congr_prioSeq _ _ w hprio).symm.trans hfam

end LeanNbadet.Determinize
