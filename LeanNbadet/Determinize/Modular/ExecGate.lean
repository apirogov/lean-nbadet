/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Exec
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.Completeness.Main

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

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- **Canonical executable SCC partition:** the executable modular DPA for
    `sccSetupE` is language-equivalent to the NBA, for any finite total NBA
    and any compatible strategy pair. -/
theorem mDPAE_language_sccE [DecidableEq Q] [Fintype Q]
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE startE δ F σs (sccSetupE nba)) w ↔
      ωAcceptor.Accepts nba w :=
  mDPAE_language hstart δ hδ F hF σs σsAbs hσ hne htotal
    (sccSetupE_sccPreserving nba) w

/-- **Base-vs-modular language comparison (general form):** the executable
    tuple-per-SCC modular DPA has the same language as the executable base
    `determinizeG`, for any finite total NBA and any compatible strategy. -/
theorem mDPAE_language_eq_determinizeG [DecidableEq Q] [Fintype Q]
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE startE δ F σs (sccSetupE nba)) w ↔
      ωAcceptor.Accepts
        (determinizeG nba σs (Packaging.startSlice nba)
          (Packaging.startSlice_rank_lt nba)) w := by
  have hbase : ωAcceptor.Accepts
      (determinizeG nba σs (Packaging.startSlice nba)
        (Packaging.startSlice_rank_lt nba)) w ↔
      ωAcceptor.Accepts nba w := by
    have h := congrArg (fun L => w ∈ L)
      (Completeness.determinizeG_language nba σs σsAbs hσ hne htotal)
    simpa only [ωAcceptor.mem_language] using Iff.of_eq h
  exact (mDPAE_language_sccE hstart δ hδ F hF σs σsAbs hσ hne htotal w).trans
    hbase.symm

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- **Totalized SCC regression:** the modular SCC DPA for the totalized NBA is
    language-equivalent to the original NBA.  No totality hypothesis remains. -/
theorem modular_language_scc_total [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) :
    ωAcceptor.Accepts
        (MacroState.mDPA (Packaging.totalize nba) (sccSetup (Packaging.totalize nba))
          (ambientDec (Option Q)) σs) w ↔
      ωAcceptor.Accepts nba w :=
  (modular_language_scc (Packaging.totalize nba) σs w
    (Packaging.totalize_start_nonempty nba hne) (Packaging.totalize_total nba)).trans
    (Packaging.totalize_accepts_iff nba w)

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- Totalization with a dummy start when the original start set is empty. -/
noncomputable def totalizeStart (nba : NA.Buchi Q Symbol) : NA.Buchi (Option Q) Symbol := by
  classical
  exact { Packaging.totalize nba with
    start := if h : nba.start.Nonempty then (Packaging.totalize nba).start else {none} }

lemma totalizeStart_start_nonempty (nba : NA.Buchi Q Symbol) :
    (totalizeStart nba).start.Nonempty := by
  by_cases h : nba.start.Nonempty
  · simpa [totalizeStart, h] using Packaging.totalize_start_nonempty nba h
  · simp [totalizeStart, h]

lemma totalizeStart_total (nba : NA.Buchi Q Symbol) :
    ∀ (a : Option Q) (x : Symbol), ∃ b, (totalizeStart nba).Tr a x b := by
  simpa [totalizeStart] using Packaging.totalize_total nba

/-- `totalizeStart` preserves the language, including the empty-start case. -/
theorem totalizeStart_accepts_iff (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (totalizeStart nba) w ↔ ωAcceptor.Accepts nba w := by
  by_cases h : nba.start.Nonempty
  · simpa [totalizeStart, h] using Packaging.totalize_accepts_iff nba w
  · have hstart : (totalizeStart nba).start = {none} := by simp [totalizeStart, h]
    have hempty : ¬ ωAcceptor.Accepts nba w := by
      rintro ⟨ss, hrun, _⟩
      exact h ⟨ss 0, hrun.start⟩
    constructor
    · rintro ⟨ss, hrun, hacc⟩
      exfalso
      have hs0 : ss 0 = none := by
        have := hrun.start
        simpa [hstart] using this
      have habs : ∀ n, ss n = none := by
        intro n
        induction n with
        | zero => exact hs0
        | succ n ih =>
          have ht := hrun.trans n
          rw [ih] at ht
          cases hnext : ss (n + 1) with
          | none => rfl
          | some q =>
            rw [hnext] at ht
            simp [totalizeStart, Packaging.totalize] at ht
      obtain ⟨n, hn⟩ := hacc.exists
      rw [habs n] at hn
      simp [totalizeStart, Packaging.totalize] at hn
    · exact fun hc => absurd hc hempty

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- **Unconditional SCC modular theorem (modulo choosing the totalized
    automaton):** every finite NBA, including empty start and non-total
    transitions, is handled by `totalizeStart`, and the modular SCC DPA for
    that automaton is language-equivalent to the original NBA. -/
theorem modular_language_scc_total_any [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (MacroState.mDPA (totalizeStart nba) (sccSetup (totalizeStart nba))
          (ambientDec (Option Q)) σs) w ↔
      ωAcceptor.Accepts nba w :=
  (modular_language_scc (totalizeStart nba) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)).trans
    (totalizeStart_accepts_iff nba w)

end LeanNbadet.Determinize
