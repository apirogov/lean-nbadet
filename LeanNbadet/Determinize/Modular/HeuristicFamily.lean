/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DeterministicCorrectness

/-!
# Faithful family DPA and heuristic-family interfaces

This file packages the per-tuple plugin family with the thesis-faithful parity
encoding and records the singleton-interface corollaries of the breakpoint and
deterministic component language theorems.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The family DPA with the thesis-faithful parity encoding. -/
noncomputable def pluginDPAFamFaithful [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) : DPA (RawState Q σ) Symbol where
  tr := fun s x => s.finalStepFam p nba x dec σs
  start := RawState.initFam p.store nba σ
  prio := fun s x => s.prioFamFaithful p nba x dec

@[simp] theorem pluginDPAFamFaithful_run_apply [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithful p nba dec σs).run w n
      = RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, RawState.runFam_succ, ih]; rfl

@[simp] theorem pluginDPAFamFaithful_prioSeq [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithful p nba dec σs).prioSeq w n
      = RawState.prioFamFaithful
          ((RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n))
          p nba (w n) dec := by
  rw [DPA.prioSeq, pluginDPAFamFaithful_run_apply]
  rfl

/-- The deterministic DPA is the faithful family DPA of the deterministic
    plugin family. -/
theorem deterministicDPA_eq_family [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    deterministicDPA nba σ dec σs
      = pluginDPAFamFaithful (deterministicPluginFamily σ) nba dec σs := rfl

/-- The breakpoint DPA is the faithful family DPA of the accepting-breakpoint
    family. -/
theorem breakpointDPA_eq_family [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    breakpointDPA nba σ A dec σs
      = pluginDPAFamFaithful (acceptingBreakpointFamily σ A) nba dec σs := rfl

/-- With one tuple, the intended breakpoint/standard dispatch is the
    accepting-breakpoint family. -/
lemma breakpointWithStandardFamily_eq_accepting_of_m_eq_one
    (hσ : σ.m = 1) (i0 : Fin σ.m) (A : Set Q) :
    breakpointWithStandardFamily (Symbol := Symbol) σ i0 A
      = acceptingBreakpointFamily (Symbol := Symbol) σ A := by
  rw [PluginFamily.mk.injEq]
  constructor
  · rw [ComponentRuleFamily.mk.injEq]
    funext j
    simp only [breakpointWithStandardFamily, acceptingBreakpointFamily]
    have hji : j = i0 := Fin.ext (by have := j.isLt; have := i0.isLt; omega)
    simp [hji]
  · rfl

/-- Singleton-interface breakpoint language theorem: the intended
    breakpoint/standard family recognises the NBA language on the all-accepting
    class when it has a single tuple. -/
theorem breakpointWithStandardFamily_language_all_accept_single [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (i0 : Fin σ.m) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hσ : σ.m = 1) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (breakpointWithStandardFamily σ i0 A) nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  rw [breakpointWithStandardFamily_eq_accepting_of_m_eq_one hσ i0 A,
    ← breakpointDPA_eq_family]
  exact breakpointDPA_language_all_accept nba σ A dec σs w i0 hσ hprt hacc

/-- Singleton-interface deterministic language theorem. -/
theorem deterministicFamily_language_all_accept_single [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (deterministicPluginFamily σ) nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  rw [← deterministicDPA_eq_family]
  exact deterministicDPA_language_all_accept nba σ dec σs w i hσ hprt hacc

end LeanNbadet.Determinize
