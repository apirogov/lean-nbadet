/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.NbaToDpa
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# HOA fixture sanity checks for merge strategies and heuristics

Ports four original `nbautils` HOA fixtures (`scc_test.hoa`, `context.hoa`,
`accclasses.hoa`, and `simtest.hoa`) as finite-state Büchi automata and checks
the executable DPA constructions on them.

All four fixtures have one atomic proposition, encoded by `Bool`: `true` means
the proposition holds (`[0]` in HOA) and `false` means its negation (`[!0]`).
The start state is `0` in every fixture, and state acceptance is transcribed
from the HOA `{0}` annotations.  The HOA automata are partial (some states have
no outgoing transition for a letter); `nbaToDpa` totalizes them with the proved
language-preserving `totalizeStart` wrapper.

For each fixture we check the three executable merge strategies (identity,
Safra, max-collapse) under three executable dispatches:

* `sanityStandardDPA`: the standard executable modular construction (`nbaToDpa`);
* `sanityOptimizedDPA`: the optimized `heuristicKinds` dispatch;
* `sanityNoOptDPA`: the heuristic dispatch with both optimizations disabled.

Each check bundles determinism of the executable transition, existence of an
equivalent finite deterministic DPA for the same language, full language
preservation, and agreement on two small periodic words: the alternating word
`false, true, false, true, ...` is accepted and the constant-`true` word is
rejected by both the fixture NBA and every constructed executable DPA.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

/-! ## Shared periodic words -/

/-- The alternating periodic word `false, true, false, true, ...`. -/
def alternatingWord : ωSequence Bool :=
  ⟨fun n => n % 2 = 1⟩

/-- The constant-`true` word. -/
def trueWord : ωSequence Bool :=
  ωSequence.const true

/-! ## Generic checks -/

/-- The executable transition of a `DPA` is total and deterministic: every
    state and letter has a unique successor. -/
def DeterministicDPA {S X : Type} (A : DPA S X) : Prop :=
  ∀ (s : S) (x : X), ∃! s' : S, A.tr s x = s'

/-- The language of an executable DPA is finite-state: some finite deterministic
    parity automaton recognizes the same language.  We do not compare concrete
    state encodings or state counts. -/
def FiniteLanguageDPA {S X : Type} (A : DPA S X) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T),
    ∃ B : DPA T X, ωAcceptor.language B = ωAcceptor.language A

/-- Bundle of executable sanity checks for one NBA/DPA pair.  The two
    evaluation fields record the concrete outcome on the periodic words:
    `alternatingWord` is accepted and `trueWord` is rejected by both. -/
structure SanityCheck {Q : Type} [Fintype Q] (nba : NA.Buchi Q Bool)
    {S : Type} (A : DPA S Bool) : Prop where
  /-- The executable DPA transition is total and deterministic. -/
  deterministic : DeterministicDPA A
  /-- The recognized language is carried by a finite DPA. -/
  finiteLanguage : FiniteLanguageDPA A
  /-- The executable DPA and the NBA recognize the same ω-language. -/
  languagePreserved : ωAcceptor.language A = ωAcceptor.language nba
  /-- Both the executable DPA and the NBA accept `alternatingWord`. -/
  evalAlternating : ωAcceptor.Accepts A alternatingWord ∧
    ωAcceptor.Accepts nba alternatingWord
  /-- Both the executable DPA and the NBA reject `trueWord`. -/
  evalTrue : ¬ ωAcceptor.Accepts A trueWord ∧
    ¬ ωAcceptor.Accepts nba trueWord

/-- The executable standard-rule modular DPA (no per-tuple heuristic dispatch). -/
noncomputable def sanityStandardDPA [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) (σsE : EMergeStrategy (Option Q)) :=
  nbaToDpa nba σsE

/-- The executable optimized heuristic DPA, using `heuristicKinds`. -/
noncomputable def sanityOptimizedDPA [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) (σsE : EMergeStrategy (Option Q)) :=
  familyDPAEFaithfulStrategy (extSetupE (totalizeStart nba))
    (totalizedStartE nba) (heuristicKinds (totalizeStart nba))
    (totalizedSucc nba) (totalizedAcceptE nba) σsE

/-- Both optional heuristics disabled. -/
def noOptimizationOptions : HeuristicOptions where
  useBreakpointOptimization := false
  useDeterministicSCCOptimization := false

/-- The executable heuristic DPA with breakpoint and deterministic-SCC
    optimizations disabled. -/
noncomputable def sanityNoOptDPA [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) (σsE : EMergeStrategy (Option Q)) :=
  nbaToDpaWithOptions nba noOptimizationOptions σsE

/-- Every `DPA` has a total deterministic transition function. -/
theorem deterministicDPA_of_dpa {S X : Type} (A : DPA S X) :
    DeterministicDPA A := by
  intro s x
  exact ⟨A.tr s x, rfl, fun s' hs => hs.symm⟩

/-- Assemble all executable sanity checks from language preservation and the
    two concrete periodic-word outcomes of the NBA. -/
theorem sanityCheckOfLanguage {Q : Type} [Fintype Q] {S : Type}
    (nba : NA.Buchi Q Bool) (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language nba)
    (hAlt : ωAcceptor.Accepts nba alternatingWord)
    (hTrue : ¬ ωAcceptor.Accepts nba trueWord) :
    SanityCheck nba A where
  deterministic := deterministicDPA_of_dpa A
  finiteLanguage := by
    classical
    obtain ⟨T, hFin, hNe, B, hB⟩ := Completeness.exists_finite_dpa_all nba
    exact ⟨T, hFin, hNe, B, hB.trans hLang.symm⟩
  languagePreserved := hLang
  evalAlternating := by
    refine ⟨?_, hAlt⟩
    have hMem : alternatingWord ∈ ωAcceptor.language nba := by
      simpa only [ωAcceptor.mem_language] using hAlt
    have hMemA : alternatingWord ∈ ωAcceptor.language A := by
      rwa [hLang]
    simpa only [ωAcceptor.mem_language] using hMemA
  evalTrue := by
    refine ⟨?_, hTrue⟩
    intro hA
    apply hTrue
    have hMem : trueWord ∈ ωAcceptor.language A := by
      simpa only [ωAcceptor.mem_language] using hA
    have hMemN : trueWord ∈ ωAcceptor.language nba := by
      rwa [← hLang]
    simpa only [ωAcceptor.mem_language] using hMemN

/-- Standard executable modular DPA, identity merge: language preserving. -/
theorem sanityStandardDPA_language_identity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityStandardDPA nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ Packaging.strategyCorr_identity

/-- Standard executable modular DPA, Safra merge: language preserving. -/
theorem sanityStandardDPA_language_safra {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityStandardDPA nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ Packaging.strategyCorr_safra

/-- Standard executable modular DPA, max-collapse merge: language preserving. -/
theorem sanityStandardDPA_language_maxCollapse {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityStandardDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ Packaging.strategyCorr_maxCollapse

/-- Optimized `heuristicKinds` DPA, identity merge: language preserving. -/
theorem sanityOptimizedDPA_language_identity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityOptimizedDPA nba (identityEMergeStrategy (Q := Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityOptimizedDPA] using
    executableHeuristic_language_total_identity nba w

/-- Optimized `heuristicKinds` DPA, Safra merge: language preserving. -/
theorem sanityOptimizedDPA_language_safra {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityOptimizedDPA nba (safraEMergeStrategy (Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityOptimizedDPA] using
    executableHeuristic_language_total_safra nba w

/-- Optimized `heuristicKinds` DPA, max-collapse merge: language preserving. -/
theorem sanityOptimizedDPA_language_maxCollapse {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityOptimizedDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityOptimizedDPA] using
    executableHeuristic_language_total_maxCollapse nba w

/-- No-optimization heuristic DPA, identity merge: language preserving. -/
theorem sanityNoOptDPA_language_identity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityNoOptDPA nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityNoOptDPA nba (identityEMergeStrategy (Q := Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityNoOptDPA] using
    nbaToDpaWithOptions_language nba noOptimizationOptions
      (identityEMergeStrategy (Q := Option Q)) (identityMergeStrategy (Option Q))
      Packaging.strategyCorr_identity w

/-- No-optimization heuristic DPA, Safra merge: language preserving. -/
theorem sanityNoOptDPA_language_safra {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityNoOptDPA nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityNoOptDPA nba (safraEMergeStrategy (Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityNoOptDPA] using
    nbaToDpaWithOptions_language nba noOptimizationOptions
      (safraEMergeStrategy (Option Q)) (safraStrategy (Option Q))
      Packaging.strategyCorr_safra w

/-- No-optimization heuristic DPA, max-collapse merge: language preserving. -/
theorem sanityNoOptDPA_language_maxCollapse {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityNoOptDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityNoOptDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityNoOptDPA] using
    nbaToDpaWithOptions_language nba noOptimizationOptions
      (maxCollapseEMergeStrategy (Q := Option Q)) (maxCollapseStrategy (Option Q))
      Packaging.strategyCorr_maxCollapse w

/-- All nine executable DPA configurations (three merge strategies times the
    standard, optimized, and no-optimization dispatches) satisfy the sanity
    checks for one fixture NBA. -/
structure FixtureSanity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) : Prop where
  /-- Standard DPA with identity merge. -/
  standardIdentity : SanityCheck nba
    (sanityStandardDPA nba (identityEMergeStrategy (Q := Option Q)))
  /-- Standard DPA with Safra merge. -/
  standardSafra : SanityCheck nba
    (sanityStandardDPA nba (safraEMergeStrategy (Option Q)))
  /-- Standard DPA with max-collapse merge. -/
  standardMaxCollapse : SanityCheck nba
    (sanityStandardDPA nba (maxCollapseEMergeStrategy (Q := Option Q)))
  /-- Optimized `heuristicKinds` DPA with identity merge. -/
  optimizedIdentity : SanityCheck nba
    (sanityOptimizedDPA nba (identityEMergeStrategy (Q := Option Q)))
  /-- Optimized `heuristicKinds` DPA with Safra merge. -/
  optimizedSafra : SanityCheck nba
    (sanityOptimizedDPA nba (safraEMergeStrategy (Option Q)))
  /-- Optimized `heuristicKinds` DPA with max-collapse merge. -/
  optimizedMaxCollapse : SanityCheck nba
    (sanityOptimizedDPA nba (maxCollapseEMergeStrategy (Q := Option Q)))
  /-- No-optimization heuristic DPA with identity merge. -/
  noOptIdentity : SanityCheck nba
    (sanityNoOptDPA nba (identityEMergeStrategy (Q := Option Q)))
  /-- No-optimization heuristic DPA with Safra merge. -/
  noOptSafra : SanityCheck nba
    (sanityNoOptDPA nba (safraEMergeStrategy (Option Q)))
  /-- No-optimization heuristic DPA with max-collapse merge. -/
  noOptMaxCollapse : SanityCheck nba
    (sanityNoOptDPA nba (maxCollapseEMergeStrategy (Q := Option Q)))

/-! ## Fixture 1: `scc_test.hoa` (13 states) -/

/-- Transition relation of `scc_test.hoa`; `true` is AP `b`, `false` is `!b`. -/
def sccTestEdges : Finset (Fin 13 × Bool × Fin 13) :=
  {
    (0, false, 0), (0, false, 1), (0, false, 3),
    (1, false, 2),
    (2, false, 1),
    (3, false, 10), (3, true, 4), (3, true, 7),
    (4, false, 5),
    (5, true, 4), (5, false, 6),
    (7, false, 8),
    (8, true, 7), (8, false, 9),
    (10, false, 10), (10, true, 10),
    (11, false, 12), (11, true, 12)
  }

/-- Accepting states of `scc_test.hoa`. -/
def sccTestAccept : Finset (Fin 13) := {3, 4, 5, 8, 9, 10}

/-- The 13-state Büchi automaton encoded from `scc_test.hoa`. -/
def sccTestNBA : NA.Buchi (Fin 13) Bool where
  Tr q x q' := (q, x, q') ∈ sccTestEdges
  start := ↑({0} : Finset (Fin 13))
  accept := ↑sccTestAccept

/-- A periodic accepting run of `sccTestNBA` on `alternatingWord`:
    `0, 3, 4, 5, 4, 5, ...`. -/
def sccTestAltRun : ωSequence (Fin 13) :=
  ⟨fun n => if n = 0 then 0 else if n = 1 then 3
    else if n % 2 = 0 then 4 else 5⟩

/-- `scc_test.hoa` accepts the alternating periodic word. -/
theorem sccTest_accepts_alternating :
    ωAcceptor.Accepts sccTestNBA alternatingWord := by
  refine ⟨sccTestAltRun, ⟨?_, ?_⟩, ?_⟩
  · simp [sccTestNBA, sccTestAltRun]
  · intro n
    unfold sccTestNBA sccTestAltRun alternatingWord
    by_cases h0 : n = 0
    · subst h0
      decide
    · by_cases h1 : n = 1
      · subst h1
        decide
      · by_cases hp : n % 2 = 0
        · have hp' : (n + 1) % 2 ≠ 0 := by omega
          simp [h0, h1, hp, hp', sccTestEdges]
        · have hpar : n % 2 = 1 := by
            have := Nat.mod_two_eq_zero_or_one n
            omega
          have hp' : (n + 1) % 2 = 0 := by omega
          simp [h0, h1, hpar, hp', sccTestEdges]
  · rw [Filter.frequently_atTop]
    intro k
    refine ⟨max 2 k, le_max_right _ _, ?_⟩
    have h0 : max 2 k ≠ 0 := by omega
    have h1 : max 2 k ≠ 1 := by omega
    by_cases hp : max 2 k % 2 = 0
    · simp [sccTestNBA, sccTestAccept, sccTestAltRun, h0, h1, hp]
    · simp [sccTestNBA, sccTestAccept, sccTestAltRun, h0, h1, hp]

/-- `scc_test.hoa` rejects the constant-`true` word (state `0` has no
    `true` transition). -/
theorem sccTest_rejects_true :
    ¬ ωAcceptor.Accepts sccTestNBA trueWord := by
  rintro ⟨ss, hrun, _⟩
  have hs0 : ss 0 = 0 := by
    simpa [sccTestNBA] using hrun.start
  have ht := hrun.trans 0
  rw [hs0] at ht
  simp [sccTestNBA, trueWord, sccTestEdges] at ht

/-- Sanity checks for `scc_test.hoa` across every strategy and dispatch. -/
theorem sccTest_sanity : FixtureSanity sccTestNBA :=
  { standardIdentity :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityStandardDPA_language_identity sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    standardSafra :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityStandardDPA_language_safra sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    standardMaxCollapse :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityStandardDPA_language_maxCollapse sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    optimizedIdentity :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityOptimizedDPA_language_identity sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    optimizedSafra :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityOptimizedDPA_language_safra sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    optimizedMaxCollapse :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityOptimizedDPA_language_maxCollapse sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    noOptIdentity :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityNoOptDPA_language_identity sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    noOptSafra :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityNoOptDPA_language_safra sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true
    noOptMaxCollapse :=
      sanityCheckOfLanguage sccTestNBA _
        (sanityNoOptDPA_language_maxCollapse sccTestNBA)
        sccTest_accepts_alternating sccTest_rejects_true }

/-! ## Fixture 2: `context.hoa` (12 states) -/

/-- Transition relation of `context.hoa`; `true` is AP `p`, `false` is `!p`. -/
def contextEdges : Finset (Fin 12 × Bool × Fin 12) :=
  {
    (0, false, 1), (0, false, 4), (0, false, 5),
    (1, false, 1), (1, true, 2),
    (2, false, 1), (2, true, 3),
    (3, false, 2), (3, true, 4),
    (4, false, 4), (4, true, 3),
    (5, false, 5), (5, true, 6),
    (6, false, 7), (6, true, 8),
    (7, false, 7), (7, true, 9),
    (8, false, 8), (8, true, 10),
    (9, false, 7), (9, true, 11),
    (10, false, 11), (10, true, 8),
    (11, false, 11), (11, true, 11)
  }

/-- Accepting states of `context.hoa`. -/
def contextAccept : Finset (Fin 12) := {1, 2, 11}

/-- The 12-state Büchi automaton encoded from `context.hoa`. -/
def contextNBA : NA.Buchi (Fin 12) Bool where
  Tr q x q' := (q, x, q') ∈ contextEdges
  start := ↑({0} : Finset (Fin 12))
  accept := ↑contextAccept

/-- A periodic accepting run of `contextNBA` on `alternatingWord`:
    `0, 1, 2, 1, 2, ...`. -/
def contextAltRun : ωSequence (Fin 12) :=
  ⟨fun n => if n = 0 then 0 else if n % 2 = 0 then 2 else 1⟩

/-- `context.hoa` accepts the alternating periodic word. -/
theorem context_accepts_alternating :
    ωAcceptor.Accepts contextNBA alternatingWord := by
  refine ⟨contextAltRun, ⟨?_, ?_⟩, ?_⟩
  · simp [contextNBA, contextAltRun]
  · intro n
    unfold contextNBA contextAltRun alternatingWord
    by_cases h0 : n = 0
    · subst h0
      decide
    · by_cases hp : n % 2 = 0
      · have hp' : (n + 1) % 2 ≠ 0 := by omega
        simp [h0, hp, hp', contextEdges]
      · have hpar : n % 2 = 1 := by
          have := Nat.mod_two_eq_zero_or_one n
          omega
        have hp' : (n + 1) % 2 = 0 := by omega
        simp [h0, hpar, hp', contextEdges]
  · rw [Filter.frequently_atTop]
    intro k
    refine ⟨max 1 k, le_max_right _ _, ?_⟩
    have h0 : max 1 k ≠ 0 := by omega
    by_cases hp : max 1 k % 2 = 0
    · simp [contextNBA, contextAccept, contextAltRun, h0, hp]
    · simp [contextNBA, contextAccept, contextAltRun, h0, hp]

/-- `context.hoa` rejects the constant-`true` word (state `0` has no `true`
    transition). -/
theorem context_rejects_true :
    ¬ ωAcceptor.Accepts contextNBA trueWord := by
  rintro ⟨ss, hrun, _⟩
  have hs0 : ss 0 = 0 := by
    simpa [contextNBA] using hrun.start
  have ht := hrun.trans 0
  rw [hs0] at ht
  simp [contextNBA, trueWord, contextEdges] at ht

/-- Sanity checks for `context.hoa` across every strategy and dispatch. -/
theorem context_sanity : FixtureSanity contextNBA :=
  { standardIdentity :=
      sanityCheckOfLanguage contextNBA _
        (sanityStandardDPA_language_identity contextNBA)
        context_accepts_alternating context_rejects_true
    standardSafra :=
      sanityCheckOfLanguage contextNBA _
        (sanityStandardDPA_language_safra contextNBA)
        context_accepts_alternating context_rejects_true
    standardMaxCollapse :=
      sanityCheckOfLanguage contextNBA _
        (sanityStandardDPA_language_maxCollapse contextNBA)
        context_accepts_alternating context_rejects_true
    optimizedIdentity :=
      sanityCheckOfLanguage contextNBA _
        (sanityOptimizedDPA_language_identity contextNBA)
        context_accepts_alternating context_rejects_true
    optimizedSafra :=
      sanityCheckOfLanguage contextNBA _
        (sanityOptimizedDPA_language_safra contextNBA)
        context_accepts_alternating context_rejects_true
    optimizedMaxCollapse :=
      sanityCheckOfLanguage contextNBA _
        (sanityOptimizedDPA_language_maxCollapse contextNBA)
        context_accepts_alternating context_rejects_true
    noOptIdentity :=
      sanityCheckOfLanguage contextNBA _
        (sanityNoOptDPA_language_identity contextNBA)
        context_accepts_alternating context_rejects_true
    noOptSafra :=
      sanityCheckOfLanguage contextNBA _
        (sanityNoOptDPA_language_safra contextNBA)
        context_accepts_alternating context_rejects_true
    noOptMaxCollapse :=
      sanityCheckOfLanguage contextNBA _
        (sanityNoOptDPA_language_maxCollapse contextNBA)
        context_accepts_alternating context_rejects_true }

/-! ## Fixture 3: `accclasses.hoa` (11 states) -/

/-- Transition relation of `accclasses.hoa`; `true` is AP `p`, `false` is `!p`. -/
def accClassesEdges : Finset (Fin 11 × Bool × Fin 11) :=
  {
    (0, false, 0), (0, false, 1), (0, false, 2),
    (0, false, 5), (0, false, 8), (0, false, 10),
    (1, true, 1), (1, false, 1), (1, false, 7),
    (2, false, 3),
    (3, false, 9),
    (5, false, 5), (5, true, 6),
    (6, false, 5),
    (7, false, 1),
    (8, false, 8), (8, true, 5), (8, true, 6),
    (10, false, 10), (10, true, 10)
  }

/-- Accepting states of `accclasses.hoa`. -/
def accClassesAccept : Finset (Fin 11) := {1, 3, 4, 5, 8, 9, 10}

/-- The 11-state Büchi automaton encoded from `accclasses.hoa`. -/
def accClassesNBA : NA.Buchi (Fin 11) Bool where
  Tr q x q' := (q, x, q') ∈ accClassesEdges
  start := ↑({0} : Finset (Fin 11))
  accept := ↑accClassesAccept

/-- A periodic accepting run of `accClassesNBA` on `alternatingWord`:
    `0, 1, 1, 1, ...`. -/
def accClassesAltRun : ωSequence (Fin 11) :=
  ⟨fun n => if n = 0 then 0 else 1⟩

/-- `accclasses.hoa` accepts the alternating periodic word. -/
theorem accClasses_accepts_alternating :
    ωAcceptor.Accepts accClassesNBA alternatingWord := by
  refine ⟨accClassesAltRun, ⟨?_, ?_⟩, ?_⟩
  · simp [accClassesNBA, accClassesAltRun]
  · intro n
    unfold accClassesNBA accClassesAltRun alternatingWord
    by_cases h0 : n = 0
    · subst h0
      decide
    · by_cases hp : n % 2 = 0
      · simp [h0, hp, accClassesEdges]
      · have hpar : n % 2 = 1 := by
          have := Nat.mod_two_eq_zero_or_one n
          omega
        simp [h0, hpar, accClassesEdges]
  · rw [Filter.frequently_atTop]
    intro k
    refine ⟨max 1 k, le_max_right _ _, ?_⟩
    have h0 : max 1 k ≠ 0 := by omega
    simp [accClassesNBA, accClassesAccept, accClassesAltRun, h0]

/-- `accclasses.hoa` rejects the constant-`true` word (state `0` has no
    `true` transition). -/
theorem accClasses_rejects_true :
    ¬ ωAcceptor.Accepts accClassesNBA trueWord := by
  rintro ⟨ss, hrun, _⟩
  have hs0 : ss 0 = 0 := by
    simpa [accClassesNBA] using hrun.start
  have ht := hrun.trans 0
  rw [hs0] at ht
  simp [accClassesNBA, trueWord, accClassesEdges] at ht

/-- Sanity checks for `accclasses.hoa` across every strategy and dispatch. -/
theorem accClasses_sanity : FixtureSanity accClassesNBA :=
  { standardIdentity :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityStandardDPA_language_identity accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    standardSafra :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityStandardDPA_language_safra accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    standardMaxCollapse :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityStandardDPA_language_maxCollapse accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    optimizedIdentity :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityOptimizedDPA_language_identity accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    optimizedSafra :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityOptimizedDPA_language_safra accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    optimizedMaxCollapse :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityOptimizedDPA_language_maxCollapse accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    noOptIdentity :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityNoOptDPA_language_identity accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    noOptSafra :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityNoOptDPA_language_safra accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true
    noOptMaxCollapse :=
      sanityCheckOfLanguage accClassesNBA _
        (sanityNoOptDPA_language_maxCollapse accClassesNBA)
        accClasses_accepts_alternating accClasses_rejects_true }

/-! ## Fixture 4: `simtest.hoa` (7 states) -/

/-- Transition relation of `simtest.hoa`; `true` is AP `x`, `false` is `!x`. -/
def simTestEdges : Finset (Fin 7 × Bool × Fin 7) :=
  {
    (0, false, 0), (0, false, 1), (0, false, 4), (0, false, 6),
    (1, true, 2),
    (2, false, 3),
    (3, true, 0),
    (4, true, 0), (4, true, 5),
    (5, false, 4),
    (6, false, 6), (6, true, 6)
  }

/-- Accepting states of `simtest.hoa`. -/
def simTestAccept : Finset (Fin 7) := {0, 2, 5, 6}

/-- The 7-state Büchi automaton encoded from `simtest.hoa`. -/
def simTestNBA : NA.Buchi (Fin 7) Bool where
  Tr q x q' := (q, x, q') ∈ simTestEdges
  start := ↑({0} : Finset (Fin 7))
  accept := ↑simTestAccept

/-- A periodic accepting run of `simTestNBA` on `alternatingWord`:
    `0, 6, 6, 6, ...`. -/
def simTestAltRun : ωSequence (Fin 7) :=
  ⟨fun n => if n = 0 then 0 else 6⟩

/-- `simtest.hoa` accepts the alternating periodic word. -/
theorem simTest_accepts_alternating :
    ωAcceptor.Accepts simTestNBA alternatingWord := by
  refine ⟨simTestAltRun, ⟨?_, ?_⟩, ?_⟩
  · simp [simTestNBA, simTestAltRun]
  · intro n
    unfold simTestNBA simTestAltRun
    by_cases h0 : n = 0
    · subst h0
      decide
    · by_cases hp : n % 2 = 0
      · have hw : alternatingWord n = false := by simp [alternatingWord, hp]
        simp [h0, hw, simTestEdges]
      · have hpar : n % 2 = 1 := by
          have := Nat.mod_two_eq_zero_or_one n
          omega
        have hw : alternatingWord n = true := by simp [alternatingWord, hpar]
        simp [h0, hw, simTestEdges]
  · rw [Filter.frequently_atTop]
    intro k
    refine ⟨max 1 k, le_max_right _ _, ?_⟩
    have h0 : max 1 k ≠ 0 := by omega
    simp [simTestNBA, simTestAccept, simTestAltRun, h0]

/-- `simtest.hoa` rejects the constant-`true` word (state `0` has no `true`
    transition). -/
theorem simTest_rejects_true :
    ¬ ωAcceptor.Accepts simTestNBA trueWord := by
  rintro ⟨ss, hrun, _⟩
  have hs0 : ss 0 = 0 := by
    simpa [simTestNBA] using hrun.start
  have ht := hrun.trans 0
  rw [hs0] at ht
  simp [simTestNBA, trueWord, simTestEdges] at ht

/-- Sanity checks for `simtest.hoa` across every strategy and dispatch. -/
theorem simTest_sanity : FixtureSanity simTestNBA :=
  { standardIdentity :=
      sanityCheckOfLanguage simTestNBA _
        (sanityStandardDPA_language_identity simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    standardSafra :=
      sanityCheckOfLanguage simTestNBA _
        (sanityStandardDPA_language_safra simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    standardMaxCollapse :=
      sanityCheckOfLanguage simTestNBA _
        (sanityStandardDPA_language_maxCollapse simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    optimizedIdentity :=
      sanityCheckOfLanguage simTestNBA _
        (sanityOptimizedDPA_language_identity simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    optimizedSafra :=
      sanityCheckOfLanguage simTestNBA _
        (sanityOptimizedDPA_language_safra simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    optimizedMaxCollapse :=
      sanityCheckOfLanguage simTestNBA _
        (sanityOptimizedDPA_language_maxCollapse simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    noOptIdentity :=
      sanityCheckOfLanguage simTestNBA _
        (sanityNoOptDPA_language_identity simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    noOptSafra :=
      sanityCheckOfLanguage simTestNBA _
        (sanityNoOptDPA_language_safra simTestNBA)
        simTest_accepts_alternating simTest_rejects_true
    noOptMaxCollapse :=
      sanityCheckOfLanguage simTestNBA _
        (sanityNoOptDPA_language_maxCollapse simTestNBA)
        simTest_accepts_alternating simTest_rejects_true }

end LeanNbadet.Determinize
