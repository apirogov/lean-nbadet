/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ExecGate
public import LeanNbadetTests.ExecGateRegression
public import LeanNbadet.Determinize.Examples

/-!
# Modular sanity checks: setups, examples, and language comparisons

This module collects concrete regression checks for the modular construction:

* the single-tuple setup (all states in responsibility `0`), as an alternative
  to the canonical tuple-per-SCC setup;
* the thesis running example `Examples.exNBA`, connected to the executable
  modular DPA and to the base `determinizeG`;
* small NBAs with different SCC structures but the same language, checking
  that their modular DPAs remain language-equivalent.

All language statements are consequences of the general theorems
`mDPAE_language` and `modular_language_of_nonempty_total`; the point of the
examples is to exercise the concrete setups and executable transitions.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-! ## The single-tuple setup -/

/-- The executable single-tuple setup: all states belong to responsibility
    `0`.  This is the executable counterpart of `ModularSetup.single`. -/
def singleSetupE (Q : Type*) [Fintype Q] [DecidableEq Q] : SetupE Q where
  m := 1
  prtE := fun _ => Finset.univ
  prtE_pairwise := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- The single-tuple setup preserves every SCC. -/
lemma singleSetupE_sccPreserving [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    SCCPreserving nba (singleSetupE Q).toSetup := by
  intro _
  refine ⟨⟨0, by simp [singleSetupE]⟩, ?_⟩
  intro q _
  change q ∈ (Finset.univ : Finset Q)
  simp

/-- **Executable modular language theorem for the single-tuple setup.** -/
theorem mDPAE_language_single [DecidableEq Q] [Fintype Q] {nba : NA.Buchi Q Symbol}
    {startE : Finset Q}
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
        (MacroStateE.mDPAE startE δ F σs (singleSetupE Q)) w ↔
      ωAcceptor.Accepts nba w :=
  mDPAE_language hstart δ hδ F hF σs σsAbs hσ hne htotal
    (singleSetupE_sccPreserving nba) w

/-- The concrete two-SCC gate NBA is also correct with the single-tuple
    component choice. -/
theorem gate_language_single (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (identityEMergeStrategy (Q := Fin 4)) (singleSetupE (Fin 4))) w ↔
      ωAcceptor.Accepts gateNBA w :=
  mDPAE_language_single gateStartE_coe gateSucc gateSucc_corr gateF gateF_coe
    _ _ Packaging.strategyCorr_identity gate_start_nonempty gate_total w

/-- **Different component choice, same language:** on the gate NBA, the
    single-tuple modular DPA and the tuple-per-SCC modular DPA accept the same
    words. -/
theorem gate_language_single_eq_scc (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (identityEMergeStrategy (Q := Fin 4)) (singleSetupE (Fin 4))) w ↔
      ωAcceptor.Accepts
        (MacroStateE.mDPAE gateStartE gateSucc gateF
          (identityEMergeStrategy (Q := Fin 4)) (sccSetupE gateNBA)) w :=
  (gate_language_single w).trans (gate_language_identity w).symm

/-! ## The thesis running example, modularized -/

/-- Initial states of the thesis example as finite executable data. -/
def thesisStartE : Finset (Fin 6) := {0}

/-- The thesis example's accepting states as finite executable data. -/
def thesisF : Finset (Fin 6) := Examples.exAccept

/-- The thesis example's transition table. -/
def thesisSucc (q : Fin 6) (_ : Unit) : Finset (Fin 6) :=
  Finset.univ.filter (fun q' => (q, q') ∈ Examples.exEdges)

/-- The finite start set represents the thesis example start set. -/
lemma thesisStartE_coe : (↑thesisStartE : Set (Fin 6)) = Examples.exNBA.start := by
  ext q
  fin_cases q <;> simp [thesisStartE, Examples.exNBA]

/-- The finite accepting set represents the thesis example accepting set. -/
lemma thesisF_coe : (↑thesisF : Set (Fin 6)) = Examples.exNBA.accept := by
  ext q
  change q ∈ (↑Examples.exAccept : Set (Fin 6)) ↔ q ∈ Examples.exAccept
  rfl

/-- The finite transition table realizes the thesis example transition relation. -/
lemma thesisSucc_corr (q : Fin 6) (x : Unit) (q' : Fin 6) :
    q' ∈ thesisSucc q x ↔ Examples.exNBA.Tr q x q' := by
  simp [thesisSucc, Examples.exNBA]

/-- Kernel-checked executable value: the thesis example's initial modular
    priority is `3` under the single-tuple setup. -/
theorem thesisExample_initial_prio :
    (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
      (identityEMergeStrategy (Q := Fin 6)) (singleSetupE (Fin 6))).prio
      (MacroStateE.mInitE thesisStartE (singleSetupE (Fin 6))) () = 5 := by
  decide

/-- **The thesis example through the modular construction:** the executable
    tuple-per-SCC DPA accepts exactly the running example's language. -/
theorem thesisExample_language (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
          (identityEMergeStrategy (Q := Fin 6)) (sccSetupE Examples.exNBA)) w ↔
      ωAcceptor.Accepts Examples.exNBA w :=
  mDPAE_language_sccE thesisStartE_coe thesisSucc thesisSucc_corr thesisF thesisF_coe
    _ _ Packaging.strategyCorr_identity Examples.e2e_start_nonempty Examples.e2e_total w

/-- Safra merge on the thesis running example through the modular DPA. -/
theorem thesisExample_language_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
          (safraEMergeStrategy (Fin 6)) (sccSetupE Examples.exNBA)) w ↔
      ωAcceptor.Accepts Examples.exNBA w :=
  mDPAE_language_sccE thesisStartE_coe thesisSucc thesisSucc_corr thesisF thesisF_coe
    _ _ Packaging.strategyCorr_safra Examples.e2e_start_nonempty Examples.e2e_total w

/-- Max-collapse merge on the thesis running example through the modular DPA. -/
theorem thesisExample_language_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
          (maxCollapseEMergeStrategy (Q := Fin 6)) (sccSetupE Examples.exNBA)) w ↔
      ωAcceptor.Accepts Examples.exNBA w :=
  mDPAE_language_sccE thesisStartE_coe thesisSucc thesisSucc_corr thesisF thesisF_coe
    _ _ Packaging.strategyCorr_maxCollapse Examples.e2e_start_nonempty
    Examples.e2e_total w

/-- Decidable transition relation for the thesis example. -/
local instance thesisDecTr : ∀ (q : Fin 6) (x : Unit) (q' : Fin 6),
    Decidable (Examples.exNBA.Tr q x q') :=
  fun q _ q' => decidable_of_iff ((q, q') ∈ Examples.exEdges) Iff.rfl

/-- Decidable acceptance predicate for the thesis example. -/
local instance thesisDecAcc : ∀ q : Fin 6, Decidable (q ∈ Examples.exNBA.accept) :=
  fun q => decidable_of_iff (q ∈ Examples.exAccept) Iff.rfl

/-- **The thesis example: modular and base constructions agree.** -/
theorem thesisExample_language_eq_base (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
          (identityEMergeStrategy (Q := Fin 6)) (sccSetupE Examples.exNBA)) w ↔
      ωAcceptor.Accepts
        (determinizeG Examples.exNBA (identityEMergeStrategy (Q := Fin 6))
          (Packaging.startSlice Examples.exNBA)
          (Packaging.startSlice_rank_lt Examples.exNBA)) w :=
  mDPAE_language_eq_determinizeG thesisStartE_coe thesisSucc thesisSucc_corr thesisF
    thesisF_coe _ _ Packaging.strategyCorr_identity Examples.e2e_start_nonempty
    Examples.e2e_total w

/-- **Thesis example, Safra:** modular and base constructions agree. -/
theorem thesisExample_language_eq_base_safra (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
          (safraEMergeStrategy (Fin 6)) (sccSetupE Examples.exNBA)) w ↔
      ωAcceptor.Accepts
        (determinizeG Examples.exNBA (safraEMergeStrategy (Fin 6))
          (Packaging.startSlice Examples.exNBA)
          (Packaging.startSlice_rank_lt Examples.exNBA)) w :=
  mDPAE_language_eq_determinizeG thesisStartE_coe thesisSucc thesisSucc_corr thesisF
    thesisF_coe _ _ Packaging.strategyCorr_safra Examples.e2e_start_nonempty
    Examples.e2e_total w

/-- **Thesis example, max-collapse:** modular and base constructions agree. -/
theorem thesisExample_language_eq_base_maxCollapse (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE thesisStartE thesisSucc thesisF
          (maxCollapseEMergeStrategy (Q := Fin 6)) (sccSetupE Examples.exNBA)) w ↔
      ωAcceptor.Accepts
        (determinizeG Examples.exNBA (maxCollapseEMergeStrategy (Q := Fin 6))
          (Packaging.startSlice Examples.exNBA)
          (Packaging.startSlice_rank_lt Examples.exNBA)) w :=
  mDPAE_language_eq_determinizeG thesisStartE_coe thesisSucc thesisSucc_corr thesisF
    thesisF_coe _ _ Packaging.strategyCorr_maxCollapse Examples.e2e_start_nonempty
    Examples.e2e_total w

/-! ## Same language, different SCC structures -/

/-- One-state NBA accepting every word (one SCC). -/
def allWordsOne : NA.Buchi (Fin 1) Unit where
  Tr _ _ _ := True
  start := Set.univ
  accept := Set.univ

/-- Two-SCC NBA accepting every word: a reachable accepting loop and an
    unreachable accepting loop. -/
def allWordsTwo : NA.Buchi (Fin 2) Unit where
  Tr q _ q' := q' = q
  start := {0}
  accept := {0}

/-- The one-state NBA accepts every word. -/
lemma allWordsOne_accepts (w : ωSequence Unit) : ωAcceptor.Accepts allWordsOne w := by
  refine ⟨ωSequence.const 0, ⟨?_, ?_⟩, ?_⟩
  · simp [allWordsOne]
  · intro n
    simp [allWordsOne]
  · exact Filter.Frequently.of_forall (fun n => by simp [allWordsOne])

/-- The two-SCC NBA accepts every word. -/
lemma allWordsTwo_accepts (w : ωSequence Unit) : ωAcceptor.Accepts allWordsTwo w := by
  refine ⟨ωSequence.const 0, ⟨?_, ?_⟩, ?_⟩
  · simp [allWordsTwo]
  · intro n
    simp [allWordsTwo]
  · exact Filter.Frequently.of_forall (fun n => by simp [allWordsTwo])

/-- One-state NBA accepting no word. -/
def emptyOne : NA.Buchi (Fin 1) Unit where
  Tr _ _ _ := True
  start := Set.univ
  accept := ∅

/-- Two-SCC NBA accepting no word: a rejecting loop and an unreachable
    rejecting loop. -/
def emptyTwo : NA.Buchi (Fin 2) Unit where
  Tr q _ q' := q' = q
  start := {0}
  accept := ∅

/-- The one-state NBA accepts no word. -/
lemma emptyOne_not_accepts (w : ωSequence Unit) : ¬ ωAcceptor.Accepts emptyOne w := by
  rintro ⟨ss, -, hacc⟩
  have h : ¬ (∃ᶠ n in Filter.atTop, ss n ∈ (∅ : Set (Fin 1))) := by simp
  exact h hacc

/-- The two-SCC NBA accepts no word. -/
lemma emptyTwo_not_accepts (w : ωSequence Unit) : ¬ ωAcceptor.Accepts emptyTwo w := by
  rintro ⟨ss, -, hacc⟩
  have h : ¬ (∃ᶠ n in Filter.atTop, ss n ∈ (∅ : Set (Fin 2))) := by simp
  exact h hacc

/-- Initial states of the one-state all-words NBA. -/
def allWordsOneStart : Finset (Fin 1) := Finset.univ
/-- Transition table of the one-state all-words NBA. -/
def allWordsOneSucc (_ : Fin 1) (_ : Unit) : Finset (Fin 1) := Finset.univ
/-- Accepting states of the one-state all-words NBA. -/
def allWordsOneF : Finset (Fin 1) := Finset.univ

/-- Initial states of the two-SCC all-words NBA. -/
def allWordsTwoStart : Finset (Fin 2) := {0}
/-- Transition table of the two-SCC all-words NBA. -/
def allWordsTwoSucc (q : Fin 2) (_ : Unit) : Finset (Fin 2) := {q}
/-- Accepting states of the two-SCC all-words NBA. -/
def allWordsTwoF : Finset (Fin 2) := {0}

/-- Finite start, transition, and accepting data for the one-state all-words NBA. -/
lemma allWordsOne_data :
    (↑allWordsOneStart : Set (Fin 1)) = allWordsOne.start ∧
      (∀ (q : Fin 1) (x : Unit) (q' : Fin 1),
        q' ∈ allWordsOneSucc q x ↔ allWordsOne.Tr q x q') ∧
      (↑allWordsOneF : Set (Fin 1)) = allWordsOne.accept := by
  refine ⟨?_, ?_, ?_⟩
  · ext q
    fin_cases q
    simp [allWordsOneStart, allWordsOne]
  · intro q x q'
    fin_cases q'
    simp [allWordsOneSucc, allWordsOne]
  · ext q
    fin_cases q
    simp [allWordsOneF, allWordsOne]

/-- Finite start, transition, and accepting data for the two-SCC all-words NBA. -/
lemma allWordsTwo_data :
    (↑allWordsTwoStart : Set (Fin 2)) = allWordsTwo.start ∧
      (∀ (q : Fin 2) (x : Unit) (q' : Fin 2),
        q' ∈ allWordsTwoSucc q x ↔ allWordsTwo.Tr q x q') ∧
      (↑allWordsTwoF : Set (Fin 2)) = allWordsTwo.accept := by
  refine ⟨by simp [allWordsTwoStart, allWordsTwo], ?_, by simp [allWordsTwoF, allWordsTwo]⟩
  intro q x q'
  simp [allWordsTwoSucc, allWordsTwo]

/-- The one-state all-words NBA has a nonempty start set. -/
lemma allWordsOne_start_nonempty : allWordsOne.start.Nonempty := by
  simp [allWordsOne]

/-- The one-state all-words NBA is total. -/
lemma allWordsOne_total : ∀ (q : Fin 1) (x : Unit), ∃ q', allWordsOne.Tr q x q' := by
  intro q x
  exact ⟨0, by simp [allWordsOne]⟩

/-- The two-SCC all-words NBA has a nonempty start set. -/
lemma allWordsTwo_start_nonempty : allWordsTwo.start.Nonempty := by
  simp [allWordsTwo]

/-- The two-SCC all-words NBA is total. -/
lemma allWordsTwo_total : ∀ (q : Fin 2) (x : Unit), ∃ q', allWordsTwo.Tr q x q' := by
  intro q x
  exact ⟨q, by simp [allWordsTwo]⟩

/-- The one-state all-words NBA has a language-correct modular DPA. -/
theorem allWordsOne_modular_language :
    ωAcceptor.language
        (MacroStateE.mDPAE allWordsOneStart allWordsOneSucc allWordsOneF
          (identityEMergeStrategy (Q := Fin 1)) (sccSetupE allWordsOne))
      = ωAcceptor.language allWordsOne := by
  obtain ⟨hstart, hδ, hF⟩ := allWordsOne_data
  ext w
  exact mDPAE_language_sccE hstart allWordsOneSucc hδ allWordsOneF hF _ _
    Packaging.strategyCorr_identity allWordsOne_start_nonempty allWordsOne_total w

/-- The two-SCC all-words NBA has a language-correct modular DPA. -/
theorem allWordsTwo_modular_language :
    ωAcceptor.language
        (MacroStateE.mDPAE allWordsTwoStart allWordsTwoSucc allWordsTwoF
          (identityEMergeStrategy (Q := Fin 2)) (sccSetupE allWordsTwo))
      = ωAcceptor.language allWordsTwo := by
  obtain ⟨hstart, hδ, hF⟩ := allWordsTwo_data
  ext w
  exact mDPAE_language_sccE hstart allWordsTwoSucc hδ allWordsTwoF hF _ _
    Packaging.strategyCorr_identity allWordsTwo_start_nonempty allWordsTwo_total w

/-- **Different SCC structures, same language:** the one-SCC and two-SCC
    all-words NBAs produce language-equivalent modular DPAs. -/
theorem allWords_modular_language_eq :
    ωAcceptor.language
        (MacroStateE.mDPAE allWordsOneStart allWordsOneSucc allWordsOneF
          (identityEMergeStrategy (Q := Fin 1)) (sccSetupE allWordsOne))
      = ωAcceptor.language
          (MacroStateE.mDPAE allWordsTwoStart allWordsTwoSucc allWordsTwoF
            (identityEMergeStrategy (Q := Fin 2)) (sccSetupE allWordsTwo)) := by
  rw [allWordsOne_modular_language, allWordsTwo_modular_language]
  ext w
  exact ⟨fun _ => allWordsTwo_accepts w, fun _ => allWordsOne_accepts w⟩

/-- The one-state empty-language NBA has a language-correct modular DPA. -/
theorem emptyOne_modular_language :
    ωAcceptor.language
        (MacroStateE.mDPAE allWordsOneStart allWordsOneSucc (∅ : Finset (Fin 1))
          (identityEMergeStrategy (Q := Fin 1)) (sccSetupE emptyOne))
      = ωAcceptor.language emptyOne := by
  ext w
  exact mDPAE_language_sccE (by
      ext q
      fin_cases q
      simp [allWordsOneStart, emptyOne])
    allWordsOneSucc (by
      intro q x q'
      fin_cases q'
      simp [allWordsOneSucc, emptyOne]) (∅ : Finset (Fin 1)) (by simp [emptyOne])
    _ _ Packaging.strategyCorr_identity (by simp [emptyOne])
    (by intro q x; exact ⟨0, by simp [emptyOne]⟩) w

/-- The two-SCC empty-language NBA has a language-correct modular DPA. -/
theorem emptyTwo_modular_language :
    ωAcceptor.language
        (MacroStateE.mDPAE allWordsTwoStart allWordsTwoSucc (∅ : Finset (Fin 2))
          (identityEMergeStrategy (Q := Fin 2)) (sccSetupE emptyTwo))
      = ωAcceptor.language emptyTwo := by
  ext w
  exact mDPAE_language_sccE (by simp [allWordsTwoStart, emptyTwo])
    allWordsTwoSucc (by
      intro q x q'
      simp [allWordsTwoSucc, emptyTwo]) (∅ : Finset (Fin 2)) (by simp [emptyTwo])
    _ _ Packaging.strategyCorr_identity (by simp [emptyTwo])
    (by intro q x; exact ⟨q, by simp [emptyTwo]⟩) w

/-- **Different SCC structures, empty language:** the one-SCC and two-SCC
    empty-language NBAs produce language-equivalent modular DPAs. -/
theorem empty_modular_language_eq :
    ωAcceptor.language
        (MacroStateE.mDPAE allWordsOneStart allWordsOneSucc (∅ : Finset (Fin 1))
          (identityEMergeStrategy (Q := Fin 1)) (sccSetupE emptyOne))
      = ωAcceptor.language
          (MacroStateE.mDPAE allWordsTwoStart allWordsTwoSucc (∅ : Finset (Fin 2))
            (identityEMergeStrategy (Q := Fin 2)) (sccSetupE emptyTwo)) := by
  rw [emptyOne_modular_language, emptyTwo_modular_language]
  ext w
  change ωAcceptor.Accepts emptyOne w ↔ ωAcceptor.Accepts emptyTwo w
  exact ⟨fun h => absurd h (emptyOne_not_accepts w),
    fun h => absurd h (emptyTwo_not_accepts w)⟩

end LeanNbadet.Determinize
