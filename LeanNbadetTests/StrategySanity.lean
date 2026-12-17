/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.NbaToDpa
public import LeanNbadetExec.Concrete.Language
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

The checks are data-driven over the `MergeChoice` enum: for each fixture and each
merge choice, the standard, optimized, and no-optimization executable DPAs
preserve the NBA language and transfer the two periodic-word outcomes (the
alternating word is accepted and the constant-`true` word is rejected).  Actual
materialized finite-DPA table checks live in `ConcreteDriver.lean`; the old
indirect `FiniteLanguageDPA` existence witness and tautological determinism
field are gone.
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

/-- Bundle of language preservation and periodic-word outcomes for one
    executable DPA over a fixture NBA. -/
def SanityCheck {Q : Type} [Fintype Q] (nba : NA.Buchi Q Bool)
    {S : Type} (A : DPA S Bool) : Prop :=
  ωAcceptor.language A = ωAcceptor.language nba ∧
    ωAcceptor.Accepts A alternatingWord ∧
    ¬ ωAcceptor.Accepts A trueWord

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

/-- Transfer NBA acceptance of `alternatingWord` along language equality. -/
theorem accepts_alternating_of_language {Q : Type}
    (nba : NA.Buchi Q Bool) {S : Type} (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language nba)
    (hAlt : ωAcceptor.Accepts nba alternatingWord) :
    ωAcceptor.Accepts A alternatingWord := by
  have hMem : alternatingWord ∈ ωAcceptor.language nba := by
    simpa only [ωAcceptor.mem_language] using hAlt
  have hMemA : alternatingWord ∈ ωAcceptor.language A := by
    rwa [hLang]
  simpa only [ωAcceptor.mem_language] using hMemA

/-- Transfer NBA rejection of `trueWord` along language equality. -/
theorem rejects_true_of_language {Q : Type}
    (nba : NA.Buchi Q Bool) {S : Type} (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language nba)
    (hTrue : ¬ ωAcceptor.Accepts nba trueWord) :
    ¬ ωAcceptor.Accepts A trueWord := by
  intro hA
  apply hTrue
  have hMem : trueWord ∈ ωAcceptor.language A := by
    simpa only [ωAcceptor.mem_language] using hA
  have hMemN : trueWord ∈ ωAcceptor.language nba := by
    rwa [← hLang]
  simpa only [ωAcceptor.mem_language] using hMemN

/-- Assemble a `SanityCheck` from language preservation and the shared witness
    transfers. -/
theorem sanityCheck_of_language {Q : Type} [Fintype Q]
    (nba : NA.Buchi Q Bool) {S : Type} (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language nba)
    (hAlt : ωAcceptor.Accepts nba alternatingWord)
    (hTrue : ¬ ωAcceptor.Accepts nba trueWord) :
    SanityCheck nba A :=
  ⟨hLang, accepts_alternating_of_language nba A hLang hAlt,
    rejects_true_of_language nba A hLang hTrue⟩

/-- Standard executable modular DPA, any merge choice: language preserving. -/
theorem sanityStandardDPA_language_any {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) (mc : MergeChoice) :
    ωAcceptor.language
        (sanityStandardDPA nba (mc.toStrategy (Option Q))) =
      ωAcceptor.language nba :=
  nbaToDpa_language_eq nba _ _ (mc.strategyCorr (Option Q))

/-- Optimized `heuristicKinds` DPA, any merge choice: language preserving. -/
theorem sanityOptimizedDPA_language_any {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) (mc : MergeChoice) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (mc.toStrategy (Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityOptimizedDPA nba (mc.toStrategy (Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityOptimizedDPA] using
    executableHeuristic_language_total_any nba (mc.toStrategy (Option Q))
      (mc.toAbstract (Option Q)) (mc.strategyCorr (Option Q)) w

/-- No-optimization heuristic DPA, any merge choice: language preserving. -/
theorem sanityNoOptDPA_language_any {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) (mc : MergeChoice) :
    ωAcceptor.language
        (sanityNoOptDPA nba (mc.toStrategy (Option Q))) =
      ωAcceptor.language nba := by
  ext w
  change ωAcceptor.Accepts
      (sanityNoOptDPA nba (mc.toStrategy (Option Q))) w ↔
    ωAcceptor.Accepts nba w
  simpa only [sanityNoOptDPA] using
    nbaToDpaWithOptions_language nba noOptimizationOptions
      (mc.toStrategy (Option Q)) (mc.toAbstract (Option Q))
      (mc.strategyCorr (Option Q)) w

/-- Standard executable modular DPA, identity merge: language preserving. -/
theorem sanityStandardDPA_language_identity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityStandardDPA nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  sanityStandardDPA_language_any nba .identity

/-- Standard executable modular DPA, Safra merge: language preserving. -/
theorem sanityStandardDPA_language_safra {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityStandardDPA nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba :=
  sanityStandardDPA_language_any nba .safra

/-- Standard executable modular DPA, max-collapse merge: language preserving. -/
theorem sanityStandardDPA_language_maxCollapse {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityStandardDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  sanityStandardDPA_language_any nba .maxCollapse

/-- Optimized `heuristicKinds` DPA, identity merge: language preserving. -/
theorem sanityOptimizedDPA_language_identity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  sanityOptimizedDPA_language_any nba .identity

/-- Optimized `heuristicKinds` DPA, Safra merge: language preserving. -/
theorem sanityOptimizedDPA_language_safra {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba :=
  sanityOptimizedDPA_language_any nba .safra

/-- Optimized `heuristicKinds` DPA, max-collapse merge: language preserving. -/
theorem sanityOptimizedDPA_language_maxCollapse {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityOptimizedDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  sanityOptimizedDPA_language_any nba .maxCollapse

/-- No-optimization heuristic DPA, identity merge: language preserving. -/
theorem sanityNoOptDPA_language_identity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityNoOptDPA nba (identityEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  sanityNoOptDPA_language_any nba .identity

/-- No-optimization heuristic DPA, Safra merge: language preserving. -/
theorem sanityNoOptDPA_language_safra {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityNoOptDPA nba (safraEMergeStrategy (Option Q))) =
      ωAcceptor.language nba :=
  sanityNoOptDPA_language_any nba .safra

/-- No-optimization heuristic DPA, max-collapse merge: language preserving. -/
theorem sanityNoOptDPA_language_maxCollapse {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) :
    ωAcceptor.language
        (sanityNoOptDPA nba (maxCollapseEMergeStrategy (Q := Option Q))) =
      ωAcceptor.language nba :=
  sanityNoOptDPA_language_any nba .maxCollapse

/-- Data-driven sanity bundle: all three dispatches preserve the language for
    every merge choice, and the fixture NBA carries the two periodic-word
    outcomes. -/
structure FixtureSanity {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool) : Prop where
  /-- Standard dispatch with every merge choice. -/
  standard : ∀ mc : MergeChoice,
    SanityCheck nba (sanityStandardDPA nba (mc.toStrategy (Option Q)))
  /-- Optimized dispatch with every merge choice. -/
  optimized : ∀ mc : MergeChoice,
    SanityCheck nba (sanityOptimizedDPA nba (mc.toStrategy (Option Q)))
  /-- No-optimization dispatch with every merge choice. -/
  noOpt : ∀ mc : MergeChoice,
    SanityCheck nba (sanityNoOptDPA nba (mc.toStrategy (Option Q)))
  /-- The fixture NBA's own periodic-word outcomes. -/
  nbaWitness : ωAcceptor.Accepts nba alternatingWord ∧
    ¬ ωAcceptor.Accepts nba trueWord

/-- Build the data-driven fixture sanity bundle from one shared witness
    transfer. -/
theorem fixtureSanity_of {Q : Type} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Bool)
    (hAlt : ωAcceptor.Accepts nba alternatingWord)
    (hTrue : ¬ ωAcceptor.Accepts nba trueWord) :
    FixtureSanity nba where
  standard mc :=
    sanityCheck_of_language nba _ (sanityStandardDPA_language_any nba mc) hAlt hTrue
  optimized mc :=
    sanityCheck_of_language nba _ (sanityOptimizedDPA_language_any nba mc) hAlt hTrue
  noOpt mc :=
    sanityCheck_of_language nba _ (sanityNoOptDPA_language_any nba mc) hAlt hTrue
  nbaWitness := ⟨hAlt, hTrue⟩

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
  fixtureSanity_of sccTestNBA sccTest_accepts_alternating sccTest_rejects_true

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
  fixtureSanity_of contextNBA context_accepts_alternating context_rejects_true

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
  fixtureSanity_of accClassesNBA accClasses_accepts_alternating accClasses_rejects_true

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
  fixtureSanity_of simTestNBA simTest_accepts_alternating simTest_rejects_true

end LeanNbadet.Determinize
