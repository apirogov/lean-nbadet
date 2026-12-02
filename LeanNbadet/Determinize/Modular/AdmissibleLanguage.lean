/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.DetTransfer
public import LeanNbadet.Determinize.Modular.HeuristicComposition.AdmissibleConcrete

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

/-- The all-standard plugin family over a fixed setup.  It is admissible for
every NBA and is used as a default outside the distinguished setup parameter. -/
noncomputable def standardPluginFamily (σ : ModularSetup Q) :
    PluginFamily Q Symbol σ where
  component := ⟨fun _ => standardComponentRule⟩
  store := backgroundStoreRule (Set.univ : Set Q)

/-- The all-standard family is admissible. -/
lemma standardPluginFamily_admissible (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) :
    AdmissibleFamily nba σ (standardPluginFamily (Symbol := Symbol) σ) := by
  constructor
  · rfl
  · intro i
    exact Or.inl rfl

/-- Extend data for one distinguished NBA to the whole type of NBAs.  The
generic composition interface bundles setup and admissibility data per NBA;
outside the distinguished `nba` this falls back to the canonical SCC setup and
the all-standard admissible family.  The fallback is never inspected by the
theorem proof for the distinguished NBA. -/
@[instance_reducible]
noncomputable def localizedHeuristicData [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (hSCC : SCCPreserving nba σ) (hadm : AdmissibleFamily nba σ p) :
    GenericHeuristic.HeuristicData Q Symbol := by
  classical
  exact
    { bundle := fun nba' =>
        if nba' = nba then ⟨σ, p⟩
        else ⟨sccSetup nba', standardPluginFamily (sccSetup nba')⟩
      scc := fun nba' => by
        by_cases h : nba' = nba
        · subst nba'
          rw [ite_eq_left rfl]
          exact hSCC
        · rw [ite_eq_right h]
          exact sccSetup_sccPreserving nba'
      adm := fun nba' => by
        by_cases h : nba' = nba
        · subst nba'
          rw [ite_eq_left rfl]
          exact hadm
        · rw [ite_eq_right h]
          exact standardPluginFamily_admissible nba' (sccSetup nba') }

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
    (hadm : AdmissibleFamily nba σ p) :
    ωAcceptor.Accepts (pluginDPAFamFaithful p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  classical
  let data := localizedHeuristicData nba σ p hSCC hadm
  have hgen := GenericHeuristic.heuristicDPAFam_language (heuristicData := data)
    nba dec σs w hne htotal
  have hbundle : data.bundle nba = ⟨σ, p⟩ := by
    change (localizedHeuristicData nba σ p hSCC hadm).bundle nba = ⟨σ, p⟩
    unfold localizedHeuristicData
    dsimp only
    rw [ite_eq_left rfl]
  exact Eq.ndrec
    (motive := fun b : Σ τ : ModularSetup Q, PluginFamily Q Symbol τ =>
      ωAcceptor.Accepts (pluginDPAFamFaithful b.2 nba dec σs) w ↔
        ωAcceptor.Accepts nba w)
    hgen hbundle

/-- The canonical thesis heuristic family theorem, obtained as the
`extSetup` / `heuristicFamily` instance of the setup-generic admissible
language theorem. -/
theorem heuristicDPAFam_language_viaAdmissible [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  let data : GenericHeuristic.HeuristicData Q Symbol :=
    { bundle := fun nba => ⟨extSetup nba, heuristicFamily nba⟩
      scc := extSetup_sccPreserving
      adm := heuristicFamily_admissible }
  have hgen := GenericHeuristic.heuristicDPAFam_language (heuristicData := data)
    nba dec σs w hne htotal
  have hbundle : data.bundle nba = ⟨extSetup nba, heuristicFamily nba⟩ := rfl
  exact Eq.ndrec
    (motive := fun b : Σ τ : ModularSetup Q, PluginFamily Q Symbol τ =>
      ωAcceptor.Accepts (pluginDPAFamFaithful b.2 nba dec σs) w ↔
        ωAcceptor.Accepts nba w)
    hgen hbundle

/-- Canonical thesis heuristic-family language theorem. -/
theorem heuristicDPAFam_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_viaAdmissible nba dec σs w hne htotal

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
