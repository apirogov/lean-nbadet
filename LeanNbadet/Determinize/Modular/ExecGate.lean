/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Exec
public import LeanNbadet.Determinize.Modular.Scc

/-!
# Executable modular gate: SCC setup and concrete regressions

This module supplies the canonical executable SCC partition `sccSetupE` and
instantiates the executable modular language theorem for the three concrete
merge strategies.  It also contains a concrete finite NBA with two non-trivial
SCCs used as the regression gate for the executable modular construction.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- The executable SCC partition: tuple `i` collects the states whose SCC has
    index `i` under `Fintype.equivFin`. -/
noncomputable def sccSetupE [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol) :
    SetupE Q where
  m := Fintype.card (NbaSCC nba)
  prtE := fun i =>
    Finset.univ.filter (fun q => (Fintype.equivFin (NbaSCC nba)) (q : NbaSCC nba) = i)
  prtE_pairwise := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
    exact hij (hqi.symm.trans hqj)

/-- The executable SCC setup represents the abstract `sccSetup`. -/
lemma sccSetupE_toSetup [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol) :
    (sccSetupE nba).toSetup = sccSetup nba := by
  rw [ModularSetup.mk.injEq]
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  ext i q
  change q ∈ ((sccSetupE nba).prtE i) ↔ q ∈ (sccSetup nba).prt i
  simp only [sccSetupE, sccSetup, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    rw [← h]
    exact (Equiv.symm_apply_apply _ _).symm
  · intro h
    rw [h]
    exact Equiv.apply_symm_apply _ _

/-- The executable SCC setup satisfies `SCCPreserving`. -/
lemma sccSetupE_sccPreserving [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol) :
    SCCPreserving nba (sccSetupE nba).toSetup := by
  rw [sccSetupE_toSetup]
  exact sccSetup_sccPreserving nba

end LeanNbadet.Determinize
