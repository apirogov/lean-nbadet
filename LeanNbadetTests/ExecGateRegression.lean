/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ExecGate

/-!
# Executable modular gate regressions

Concrete two-SCC regression automaton, its executable DPA language theorems for
the three merge strategies, and their comparison with the base construction.
The reusable SCC setup and generic executable theorems stay in
`Modular/ExecGate.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

/-! ## A concrete NBA with two non-trivial SCCs -/

/-- Transition graph of the gate example: two disjoint two-state SCCs. -/
def gateGraph : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 1), (1, 1), (2, 2), (2, 3), (3, 3)}

/-- The gate NBA: SCCs `{0,1}` and `{2,3}`, both non-trivial. -/
def gateNBA : NA.Buchi (Fin 4) Unit where
  Tr q _ q' := (q, q') ∈ gateGraph
  start := {0}
  accept := {1, 3}

/-- Executable transition table of the gate NBA. -/
def gateSucc (q : Fin 4) (_ : Unit) : Finset (Fin 4) :=
  Finset.univ.filter (fun q' => (q, q') ∈ gateGraph)

/-- The executable transition table is the NBA transition relation. -/
lemma gateSucc_corr (q : Fin 4) (x : Unit) (q' : Fin 4) :
    q' ∈ gateSucc q x ↔ gateNBA.Tr q x q' := by
  simp [gateSucc, gateNBA]

noncomputable instance gateDecTr : ∀ (q : Fin 4) (x : Unit) (q' : Fin 4),
    Decidable (gateNBA.Tr q x q') :=
  fun _ _ _ => Classical.propDecidable _

noncomputable instance gateDecAcc : ∀ q : Fin 4, Decidable (q ∈ gateNBA.accept) :=
  fun _ => Classical.propDecidable _

/-- Accepting states of the gate NBA as a finite set. -/
def gateF : Finset (Fin 4) := {1, 3}

lemma gateF_coe : (↑gateF : Set (Fin 4)) = gateNBA.accept := by
  ext q
  fin_cases q <;> simp [gateF, gateNBA]

/-- Initial states of the gate NBA as a finite set. -/
def gateStartE : Finset (Fin 4) := {0}

lemma gateStartE_coe : (↑gateStartE : Set (Fin 4)) = gateNBA.start := by
  ext q
  fin_cases q <;> simp [gateStartE, gateNBA]

lemma gate_start_nonempty : gateNBA.start.Nonempty := ⟨0, by simp [gateNBA]⟩

lemma gate_total : ∀ (q : Fin 4) (x : Unit), ∃ q', gateNBA.Tr q x q' := by
  intro q x
  fin_cases q
  · exact ⟨0, by simp [gateNBA, gateGraph]⟩
  · exact ⟨1, by simp [gateNBA, gateGraph]⟩
  · exact ⟨2, by simp [gateNBA, gateGraph]⟩
  · exact ⟨3, by simp [gateNBA, gateGraph]⟩

/-- Identity strategy on the concrete multi-SCC example. -/
theorem gate_language_identity (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (identityEMergeStrategy (Q := Fin 4)) (sccSetupE gateNBA)) w ↔
      ωAcceptor.Accepts gateNBA w :=
  mDPAE_language_identity gateStartE_coe gateSucc gateSucc_corr gateF gateF_coe
    gate_start_nonempty gate_total (sccSetupE_sccPreserving gateNBA) w

/-- Safra strategy on the concrete multi-SCC example. -/
theorem gate_language_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (safraEMergeStrategy (Fin 4)) (sccSetupE gateNBA)) w ↔
      ωAcceptor.Accepts gateNBA w :=
  mDPAE_language_safra gateStartE_coe gateSucc gateSucc_corr gateF gateF_coe
    gate_start_nonempty gate_total (sccSetupE_sccPreserving gateNBA) w

/-- Max-collapse strategy on the concrete multi-SCC example. -/
theorem gate_language_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (maxCollapseEMergeStrategy (Q := Fin 4)) (sccSetupE gateNBA)) w ↔
      ωAcceptor.Accepts gateNBA w :=
  mDPAE_language_maxCollapse gateStartE_coe gateSucc gateSucc_corr gateF gateF_coe
    gate_start_nonempty gate_total (sccSetupE_sccPreserving gateNBA) w

/-- **Base-vs-modular regression:** the executable modular identity DPA and the
    executable base `determinizeG` accept the same words on the multi-SCC NBA. -/
theorem gate_language_eq_determinizeG (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (identityEMergeStrategy (Q := Fin 4)) (sccSetupE gateNBA)) w ↔
      ωAcceptor.Accepts
        (determinizeG gateNBA (identityEMergeStrategy (Q := Fin 4))
          (Packaging.startSlice gateNBA) (Packaging.startSlice_rank_lt gateNBA)) w := by
  classical
  have hbase : ωAcceptor.Accepts
      (determinizeG gateNBA (identityEMergeStrategy (Q := Fin 4))
        (Packaging.startSlice gateNBA) (Packaging.startSlice_rank_lt gateNBA)) w ↔
      ωAcceptor.Accepts gateNBA w := by
    have h := congrArg (fun L => w ∈ L)
      (Completeness.determinizeG_language gateNBA
        (identityEMergeStrategy (Q := Fin 4)) (identityMergeStrategy (Fin 4))
        Packaging.strategyCorr_identity gate_start_nonempty gate_total)
    simpa only [ωAcceptor.mem_language] using Iff.of_eq h
  exact (gate_language_identity w).trans hbase.symm

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

/-- Base-vs-modular regression for the Safra strategy. -/
theorem gate_language_eq_determinizeG_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (safraEMergeStrategy (Fin 4)) (sccSetupE gateNBA)) w ↔
      ωAcceptor.Accepts
        (determinizeG gateNBA (safraEMergeStrategy (Fin 4))
          (Packaging.startSlice gateNBA) (Packaging.startSlice_rank_lt gateNBA)) w := by
  classical
  have hbase : ωAcceptor.Accepts
      (determinizeG gateNBA (safraEMergeStrategy (Fin 4))
        (Packaging.startSlice gateNBA) (Packaging.startSlice_rank_lt gateNBA)) w ↔
      ωAcceptor.Accepts gateNBA w := by
    have h := congrArg (fun L => w ∈ L)
      (Completeness.determinizeG_language gateNBA
        (safraEMergeStrategy (Fin 4)) (safraStrategy (Fin 4))
        Packaging.strategyCorr_safra gate_start_nonempty gate_total)
    simpa only [ωAcceptor.mem_language] using Iff.of_eq h
  exact (gate_language_safra w).trans hbase.symm

/-- Base-vs-modular regression for the max-collapse strategy. -/
theorem gate_language_eq_determinizeG_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (maxCollapseEMergeStrategy (Q := Fin 4)) (sccSetupE gateNBA)) w ↔
      ωAcceptor.Accepts
        (determinizeG gateNBA (maxCollapseEMergeStrategy (Q := Fin 4))
          (Packaging.startSlice gateNBA) (Packaging.startSlice_rank_lt gateNBA)) w := by
  classical
  have hbase : ωAcceptor.Accepts
      (determinizeG gateNBA (maxCollapseEMergeStrategy (Q := Fin 4))
        (Packaging.startSlice gateNBA) (Packaging.startSlice_rank_lt gateNBA)) w ↔
      ωAcceptor.Accepts gateNBA w := by
    have h := congrArg (fun L => w ∈ L)
      (Completeness.determinizeG_language gateNBA
        (maxCollapseEMergeStrategy (Q := Fin 4)) (maxCollapseStrategy (Fin 4))
        Packaging.strategyCorr_maxCollapse gate_start_nonempty gate_total)
    simpa only [ωAcceptor.mem_language] using Iff.of_eq h
  exact (gate_language_maxCollapse w).trans hbase.symm

end LeanNbadet.Determinize
