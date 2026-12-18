/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Auto
public import LeanNbadetExec.Concrete.Certified
public import LeanNbadetExec.Concrete.HighLevel
public import LeanNbadetExec.Concrete.View

/-!
# Concrete driver regressions

Small kernel-checked regressions for the computable explicit-setup driver:

* two-state cycle fixtures covering all three merge choices and all three rule
  kinds, with exact materialized state/row checks;
* fuel exhaustion and an inadmissible configuration;
* certified materialization language theorems for representative configurations;
* a small ported two-SCC fixture materialized through the concrete driver.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

/-- The two-state alternating cycle successor table on `Unit`. -/
def concreteCycleSucc (q : Fin 2) (_ : Unit) : Finset (Fin 2) :=
  if q = 0 then {1} else {0}

/-- Two-state alternating cycle NBA accepting only state `0`. -/
def concreteTwoCycleMixedNBA : ConcreteNBA (Fin 2) Unit where
  start := {0}
  accept := {0}
  succ := concreteCycleSucc

/-- Two-state alternating cycle NBA accepting both states. -/
def concreteTwoCycleAllAcceptNBA : ConcreteNBA (Fin 2) Unit where
  start := {0}
  accept := {0, 1}
  succ := concreteCycleSucc

/-- Construction parameters with one supplied SCC containing both cycle states
    and one tuple carrying the supplied rule kind and merge choice. -/
def concreteCycleParams (k : RuleKind) (mc : MergeChoice) :
    ConstructionParams (Fin 2) Unit 1 where
  sccOf := fun _ => ()
  tupleOfScc := fun _ => 0
  kinds := fun _ => k
  merge := mc

/-- The two-state alternating cycle has a single strongly connected
    component. -/
lemma finTwo_scc_eq_of_edges (nba : NA.Buchi (Fin 2) Unit)
    (h01 : nba.Tr 0 () 1) (h10 : nba.Tr 1 () 0) :
    ∀ q q' : Fin 2, (q : NbaSCC nba) = (q' : NbaSCC nba) := by
  intro q q'
  have hp01 : Nonempty (@Quiver.Path (Fin 2) (nbaQuiver nba) 0 1) :=
    ⟨@Quiver.Path.cons (Fin 2) (nbaQuiver nba) 0 0 1
      (@Quiver.Path.nil (Fin 2) (nbaQuiver nba) 0)
      (⟨(), h01⟩ : (nbaQuiver nba).Hom 0 1)⟩
  have hp10 : Nonempty (@Quiver.Path (Fin 2) (nbaQuiver nba) 1 0) :=
    ⟨@Quiver.Path.cons (Fin 2) (nbaQuiver nba) 1 1 0
      (@Quiver.Path.nil (Fin 2) (nbaQuiver nba) 1)
      (⟨(), h10⟩ : (nbaQuiver nba).Hom 1 0)⟩
  fin_cases q <;> fin_cases q'
  · rfl
  · exact @Quiver.stronglyConnectedComponent_eq_of_path (Fin 2) (nbaQuiver nba)
      0 1 hp01 hp10
  · exact @Quiver.stronglyConnectedComponent_eq_of_path (Fin 2) (nbaQuiver nba)
      1 0 hp10 hp01
  · rfl

/-- The one-SCC supplied map is exact for any concrete NBA with the alternating
    cycle successor table. -/
lemma concreteCycle_exactSCCMap (nba : ConcreteNBA (Fin 2) Unit)
    (hsucc : ∀ q x, nba.succ q x = concreteCycleSucc q x)
    (k : RuleKind) (mc : MergeChoice) :
    (concreteCycleParams k mc).ExactSCCMap nba.toNBA := by
  intro q q'
  constructor
  · intro _
    apply finTwo_scc_eq_of_edges nba.toNBA
    · rw [ConcreteNBA.toNBA_Tr, hsucc]
      simp [concreteCycleSucc]
    · rw [ConcreteNBA.toNBA_Tr, hsucc]
      simp [concreteCycleSucc]
  · intro _
    rfl

/-- An alternating-cycle concrete NBA is total. -/
lemma concreteCycle_total (nba : ConcreteNBA (Fin 2) Unit)
    (hsucc : ∀ q x, nba.succ q x = concreteCycleSucc q x) :
    ∀ (q : Fin 2) (x : Unit), ∃ q', nba.toNBA.Tr q x q' := by
  intro q x
  fin_cases q
  · refine ⟨1, ?_⟩
    rw [ConcreteNBA.toNBA_Tr, hsucc]
    simp [concreteCycleSucc]
  · refine ⟨0, ?_⟩
    rw [ConcreteNBA.toNBA_Tr, hsucc]
    simp [concreteCycleSucc]

/-- The alternating-cycle concrete NBA is deterministic on every state. -/
lemma concreteCycle_deterministicOnIn (nba : ConcreteNBA (Fin 2) Unit)
    (hsucc : ∀ q x, nba.succ q x = concreteCycleSucc q x) :
    DeterministicOnIn nba.toNBA Set.univ := by
  intro q _ x q1 q2 _ _ h1 h2
  rw [ConcreteNBA.toNBA_Tr, hsucc] at h1 h2
  fin_cases q <;> fin_cases q1 <;> fin_cases q2 <;>
    simp [concreteCycleSucc] at h1 h2 ⊢

/-- On the all-accepting cycle every rule kind is admissible. -/
lemma concreteTwoCycleAllAccept_admissible (k : RuleKind) (mc : MergeChoice) :
    AdmissibleKinds concreteTwoCycleAllAcceptNBA.toNBA
      (concreteCycleParams k mc).toSetupE (concreteCycleParams k mc).kinds := by
  intro i
  cases k
  · constructor <;> intro h <;> simp [concreteCycleParams] at h
  · constructor
    · intro _ q _ x q1 q2 _ _ h1 h2
      exact concreteCycle_deterministicOnIn concreteTwoCycleAllAcceptNBA
        (by intro q x; rfl) q (Set.mem_univ q) x q1 q2
        (Set.mem_univ _) (Set.mem_univ _) h1 h2
    · intro h
      simp [concreteCycleParams] at h
  · constructor
    · intro h
      simp [concreteCycleParams] at h
    · intro _ q _
      fin_cases q <;> simp [concreteTwoCycleAllAcceptNBA, ConcreteNBA.toNBA]

/-- On the mixed cycle, standard and deterministic dispatch are admissible. -/
lemma concreteTwoCycleMixed_admissible (k : RuleKind) (mc : MergeChoice)
    (hk : k = .standardRule ∨ k = .deterministicRule) :
    AdmissibleKinds concreteTwoCycleMixedNBA.toNBA
      (concreteCycleParams k mc).toSetupE (concreteCycleParams k mc).kinds := by
  intro i
  rcases hk with rfl | rfl
  · constructor <;> intro h <;> simp [concreteCycleParams] at h
  · constructor
    · intro _ q _ x q1 q2 _ _ h1 h2
      exact concreteCycle_deterministicOnIn concreteTwoCycleMixedNBA
        (by intro q x; rfl) q (Set.mem_univ q) x q1 q2
        (Set.mem_univ _) (Set.mem_univ _) h1 h2
    · intro h
      simp [concreteCycleParams] at h

/-- Propositional check of a materialization result: success witnesses a table
    satisfying `P`, exhaustion is false. -/
def MatCheck (S X : Type*) (P : DpaTable S X → Prop) [∀ t, Decidable (P t)] :
    MaterializeResult S X → Prop
  | .ok t => P t
  | .fuelExhausted => False

/-- Convert a kernel-decided Boolean check into the corresponding `MatCheck`. -/
lemma matCheck_of_bool {S X : Type*} {res : MaterializeResult S X}
    {P : DpaTable S X → Prop} [∀ t, Decidable (P t)]
    (h : (match res with
      | .ok t => decide (P t)
      | .fuelExhausted => false) = true) :
    MatCheck S X P res := by
  cases res with
  | ok t =>
      change P t
      simpa using h
  | fuelExhausted =>
      change False
      simp at h

/-- On the all-accepting cycle every rule kind and merge choice materializes the
    same two-state table with exact rows and priorities. -/
theorem concreteTwoCycleAllAccept_tables :
    ∀ (k : RuleKind) (mc : MergeChoice),
      MatCheck (FamStateE (Fin 2) (concreteCycleParams k mc).toSetupE) Unit
        (fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 2), (1, (), 0, 2)])
        (materialize ((concreteCycleParams k mc).build concreteTwoCycleAllAcceptNBA) 2) := by
  intro k mc
  cases k <;> cases mc <;>
    exact matCheck_of_bool
      (P := fun table =>
        table.states.length = 2 ∧ table.startIndex = 0 ∧
          table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
            [(0, (), 1, 2), (1, (), 0, 2)])
      (by decide)

/-- On the mixed cycle, standard and deterministic dispatch materialize exact
    two-state tables with the expected priorities for every merge choice. -/
theorem concreteTwoCycleMixed_standard_deterministic_tables :
    ∀ mc : MergeChoice,
      MatCheck (FamStateE (Fin 2) (concreteCycleParams .standardRule mc).toSetupE) Unit
        (fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 3), (1, (), 0, 2)])
        (materialize
          ((concreteCycleParams .standardRule mc).build concreteTwoCycleMixedNBA) 2) ∧
      MatCheck
        (FamStateE (Fin 2) (concreteCycleParams .deterministicRule mc).toSetupE) Unit
        (fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 5), (1, (), 0, 2)])
        (materialize
          ((concreteCycleParams .deterministicRule mc).build concreteTwoCycleMixedNBA) 2) := by
  intro mc
  cases mc
  · constructor
    · exact matCheck_of_bool
        (P := fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 3), (1, (), 0, 2)])
        (by decide)
    · exact matCheck_of_bool
        (P := fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 5), (1, (), 0, 2)])
        (by decide)
  · constructor
    · exact matCheck_of_bool
        (P := fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 3), (1, (), 0, 2)])
        (by decide)
    · exact matCheck_of_bool
        (P := fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 5), (1, (), 0, 2)])
        (by decide)
  · constructor
    · exact matCheck_of_bool
        (P := fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 3), (1, (), 0, 2)])
        (by decide)
    · exact matCheck_of_bool
        (P := fun table =>
          table.states.length = 2 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 1, 5), (1, (), 0, 2)])
        (by decide)

/-- Insufficient fuel is reported explicitly instead of returning a truncated
    table. -/
theorem concreteTwoCycleMixed_fuel_exhausted :
    materialize
        ((concreteCycleParams .standardRule .identity).build concreteTwoCycleMixedNBA) 0 =
        .fuelExhausted ∧
      materialize
        ((concreteCycleParams .standardRule .identity).build concreteTwoCycleMixedNBA) 1 =
        .fuelExhausted := by
  decide

/-- The standard identity DPA of the mixed cycle fixture. -/
def concreteMixedStandardDPA :=
  (concreteCycleParams .standardRule .identity).build concreteTwoCycleMixedNBA

/-- A malformed table whose only row has an out-of-range source index. -/
def concreteBadRowTable :
    DpaTable (FamStateE (Fin 2) (concreteCycleParams .standardRule .identity).toSetupE) Unit where
  states := [concreteMixedStandardDPA.start]
  startIndex := 0
  rows := [DpaRow.mk 5 () 0 0]

/-- A table with an out-of-range row index is rejected by the validity
    specification. -/
theorem concreteBadRowTable_not_valid :
    ¬ concreteBadRowTable.Valid concreteMixedStandardDPA := by
  intro h
  have hr : DpaRow.mk 5 () 0 0 ∈ concreteBadRowTable.rows := by
    simp [concreteBadRowTable]
  have hlt := h.row_source_lt hr
  simp [concreteBadRowTable] at hlt

/-- The accepting-breakpoint rule is inadmissible on the mixed non-all-accepting
    responsibility. -/
theorem concreteTwoCycleMixed_breakpoint_not_admissible :
    ¬ AdmissibleKinds concreteTwoCycleMixedNBA.toNBA
        (concreteCycleParams .acceptingBreakpointRule .identity).toSetupE
        (concreteCycleParams .acceptingBreakpointRule .identity).kinds := by
  intro h
  let p := concreteCycleParams .acceptingBreakpointRule .identity
  let i : Fin p.toSetupE.m :=
    ⟨0, by simp [p, concreteCycleParams, ConstructionParams.toSetupE]⟩
  have hsub : p.toSetupE.toSetup.prt i ⊆ concreteTwoCycleMixedNBA.toNBA.accept :=
    (h i).2 rfl
  have h1mem : (1 : Fin 2) ∈ p.toSetupE.toSetup.prt i := by
    change (1 : Fin 2) ∈ p.toSetupE.prtE i
    simp only [ConstructionParams.toSetupE, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    simp [p, concreteCycleParams, i]
  have h1acc := hsub h1mem
  simp [concreteTwoCycleMixedNBA, ConcreteNBA.toNBA] at h1acc

/-- Generic certified-materialization wrapper for a concrete cycle fixture. -/
lemma concreteCycle_certified
    (t : ConcreteNBA (Fin 2) Unit)
    (hsucc : ∀ q x, t.succ q x = concreteCycleSucc q x)
    (hstart0 : (0 : Fin 2) ∈ t.start)
    (k : RuleKind) (mc : MergeChoice)
    (hAdm : AdmissibleKinds t.toNBA (concreteCycleParams k mc).toSetupE
      (concreteCycleParams k mc).kinds)
    (hok : (match materialize ((concreteCycleParams k mc).build t) 2 with
      | .ok _ => true
      | .fuelExhausted => false) = true) :
    ∃ table : DpaTable (FamStateE (Fin 2) (concreteCycleParams k mc).toSetupE) Unit,
      ∃ hmat : materialize ((concreteCycleParams k mc).build t) 2 = .ok table,
        ∀ w : ωSequence Unit,
          ωAcceptor.Accepts
              (table.toDPA ((concreteCycleParams k mc).build t)
                (materialize_ok_valid ((concreteCycleParams k mc).build t) 2 table hmat)) w ↔
            ωAcceptor.Accepts t.toNBA w := by
  have hexists : ∃ table : DpaTable
      (FamStateE (Fin 2) (concreteCycleParams k mc).toSetupE) Unit,
      materialize ((concreteCycleParams k mc).build t) 2 = .ok table := by
    cases h : materialize ((concreteCycleParams k mc).build t) 2 with
    | fuelExhausted => simp [h] at hok
    | ok table => exact ⟨table, rfl⟩
  obtain ⟨table, hmat⟩ := hexists
  refine ⟨table, hmat, ?_⟩
  intro w
  exact (concreteCycleParams k mc).materialize_build_language t 2 table hmat
    (rfl : (↑t.start : Set (Fin 2)) = t.toNBA.start)
    (fun _ _ _ => Iff.rfl) rfl
    ((concreteCycleParams k mc).exactSCCMap_sccPreserving t.toNBA
      (concreteCycle_exactSCCMap t hsucc k mc))
    hAdm
    ⟨0, by simpa [ConcreteNBA.toNBA] using hstart0⟩
    (concreteCycle_total t hsucc) w

/-- Certified materialized finite-DPA language theorem for the mixed cycle with
    standard dispatch and identity merge. -/
theorem concreteTwoCycleMixed_standard_identity_certified :
    ∃ table : DpaTable
        (FamStateE (Fin 2)
          (concreteCycleParams .standardRule .identity).toSetupE) Unit,
      ∃ hmat : materialize
          ((concreteCycleParams .standardRule .identity).build concreteTwoCycleMixedNBA) 2 =
          .ok table,
        ∀ w : ωSequence Unit,
          ωAcceptor.Accepts
              (table.toDPA
                ((concreteCycleParams .standardRule .identity).build concreteTwoCycleMixedNBA)
                (materialize_ok_valid _ 2 table hmat)) w ↔
            ωAcceptor.Accepts concreteTwoCycleMixedNBA.toNBA w :=
  concreteCycle_certified concreteTwoCycleMixedNBA (by intro q x; rfl)
    (by simp [concreteTwoCycleMixedNBA]) .standardRule .identity
    (concreteTwoCycleMixed_admissible .standardRule .identity (Or.inl rfl))
    (by decide)

/-- Certified materialized finite-DPA language theorem for the mixed cycle with
    deterministic-SCC dispatch and max-collapse merge. -/
theorem concreteTwoCycleMixed_deterministic_maxCollapse_certified :
    ∃ table : DpaTable
        (FamStateE (Fin 2)
          (concreteCycleParams .deterministicRule .maxCollapse).toSetupE) Unit,
      ∃ hmat : materialize
          ((concreteCycleParams .deterministicRule .maxCollapse).build
            concreteTwoCycleMixedNBA) 2 =
          .ok table,
        ∀ w : ωSequence Unit,
          ωAcceptor.Accepts
              (table.toDPA
                ((concreteCycleParams .deterministicRule .maxCollapse).build
                  concreteTwoCycleMixedNBA)
                (materialize_ok_valid _ 2 table hmat)) w ↔
            ωAcceptor.Accepts concreteTwoCycleMixedNBA.toNBA w :=
  concreteCycle_certified concreteTwoCycleMixedNBA (by intro q x; rfl)
    (by simp [concreteTwoCycleMixedNBA]) .deterministicRule .maxCollapse
    (concreteTwoCycleMixed_admissible .deterministicRule .maxCollapse (Or.inr rfl))
    (by decide)

/-- Certified materialized finite-DPA language theorem for the all-accepting
    cycle with accepting-breakpoint dispatch and Safra merge. -/
theorem concreteTwoCycleAllAccept_breakpoint_safra_certified :
    ∃ table : DpaTable
        (FamStateE (Fin 2)
          (concreteCycleParams .acceptingBreakpointRule .safra).toSetupE) Unit,
      ∃ hmat : materialize
          ((concreteCycleParams .acceptingBreakpointRule .safra).build
            concreteTwoCycleAllAcceptNBA) 2 =
          .ok table,
        ∀ w : ωSequence Unit,
          ωAcceptor.Accepts
              (table.toDPA
                ((concreteCycleParams .acceptingBreakpointRule .safra).build
                  concreteTwoCycleAllAcceptNBA)
                (materialize_ok_valid _ 2 table hmat)) w ↔
            ωAcceptor.Accepts concreteTwoCycleAllAcceptNBA.toNBA w :=
  concreteCycle_certified concreteTwoCycleAllAcceptNBA (by intro q x; rfl)
    (by simp [concreteTwoCycleAllAcceptNBA]) .acceptingBreakpointRule .safra
    (concreteTwoCycleAllAccept_admissible .acceptingBreakpointRule .safra)
    (by decide)

/-- Port of the one-state all-words fixture `allWordsOne` from `Sanity.lean`
    to explicit `ConcreteNBA` tables. -/
def concreteAllWordsOneNBA : ConcreteNBA (Fin 1) Unit where
  start := {0}
  accept := {0}
  succ := fun _ _ => {0}

/-- One-SCC construction parameters for the ported all-words fixture. -/
def concreteAllWordsOneParams (mc : MergeChoice) :
    ConstructionParams (Fin 1) Unit 1 where
  sccOf := fun _ => ()
  tupleOfScc := fun _ => 0
  kinds := fun _ => .standardRule
  merge := mc

/-- The ported all-words fixture materializes a closed one-state table for every
    merge choice. -/
theorem concreteAllWordsOne_materialize :
    ∀ mc : MergeChoice,
      MatCheck (FamStateE (Fin 1) (concreteAllWordsOneParams mc).toSetupE) Unit
        (fun table =>
          table.states.length = 1 ∧ table.startIndex = 0 ∧
            table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
              [(0, (), 0, 2)])
        (materialize ((concreteAllWordsOneParams mc).build concreteAllWordsOneNBA) 1) := by
  intro mc
  cases mc <;>
    exact matCheck_of_bool
      (P := fun table =>
        table.states.length = 1 ∧ table.startIndex = 0 ∧
          table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
            [(0, (), 0, 2)])
      (by decide)

/-- Explicit letter enumeration for the one-letter cycle fixtures. -/
def concreteCycleLetters : List Unit := [()]

/-- The one-letter enumeration contains every letter. -/
lemma concreteCycleLetters_complete : ∀ x : Unit, x ∈ concreteCycleLetters := by
  intro x
  cases x
  simp [concreteCycleLetters]

/-- A degenerate map that splits the single two-state cycle SCC. -/
def concreteSplitSCCMap : Fin 2 → Fin 2 := fun q => q

/-- A two-state NBA with no transitions, so its two states are distinct SCCs. -/
def concreteTwoIsolatedNBA : ConcreteNBA (Fin 2) Unit where
  start := {0}
  accept := {0}
  succ := fun _ _ => ∅

/-- A degenerate map that merges the two isolated SCCs. -/
def concreteMergedSCCMap : Fin 2 → Unit := fun _ => ()

/-- The supplied one-SCC map validates on the alternating cycle. -/
theorem concreteCycle_validSCCMap :
    concreteTwoCycleMixedNBA.validateSCCMap concreteCycleLetters
      (concreteCycleParams .standardRule .identity).sccOf = .ok () := by
  rfl

/-- The supplied one-SCC map is certified exact through the validation bridge. -/
theorem concreteCycle_validSCCMap_exact :
    (concreteCycleParams .standardRule .identity).ExactSCCMap
      concreteTwoCycleMixedNBA.toNBA :=
  concreteTwoCycleMixedNBA.validateSCCMap_ok_exact concreteCycleLetters
    concreteCycleLetters_complete _ concreteCycle_validSCCMap

/-- A map that splits one SCC is rejected with an `Except` error. -/
theorem concreteCycle_splitSCCMap_rejected :
    concreteTwoCycleMixedNBA.validateSCCMap concreteCycleLetters
      concreteSplitSCCMap = .error .notExact := by
  rfl

/-- A map that merges distinct SCCs is rejected with an `Except` error. -/
theorem concreteTwoIsolated_mergedSCCMap_rejected :
    concreteTwoIsolatedNBA.validateSCCMap concreteCycleLetters
      concreteMergedSCCMap = .error .notExact := by
  rfl

/-- Computable discovery produces a validated exact SCC map. -/
theorem concreteCycle_discover_valid :
    concreteTwoCycleMixedNBA.validateSCCMap concreteCycleLetters
      (concreteTwoCycleMixedNBA.discoverSCCMap concreteCycleLetters) = .ok () :=
  concreteTwoCycleMixedNBA.validateSCCMap_discover concreteCycleLetters
    concreteCycleLetters_complete

/-- The discovered map is exact for the abstract `NbaSCC` quotient. -/
theorem concreteCycle_discover_exact :
    ∀ q q', concreteTwoCycleMixedNBA.discoverSCCMap concreteCycleLetters q =
        concreteTwoCycleMixedNBA.discoverSCCMap concreteCycleLetters q' ↔
      (q : NbaSCC concreteTwoCycleMixedNBA.toNBA) =
        (q' : NbaSCC concreteTwoCycleMixedNBA.toNBA) :=
  concreteTwoCycleMixedNBA.discoverSCCMap_exact concreteCycleLetters
    concreteCycleLetters_complete

/-- A partial two-state NBA: `0` moves to `1`, while `1` has no transition. -/
def concretePartialNBA : ConcreteNBA (Fin 2) Unit where
  start := {0}
  accept := {0}
  succ q _ := if q = 0 then {1} else ∅

/-- Exact two-SCC parameters for the partial NBA. -/
def concretePartialParams : ConstructionParams (Fin 2) (Fin 2) 2 where
  sccOf := fun q => q
  tupleOfScc := fun c => c
  kinds := fun _ => .standardRule
  merge := .identity

/-- The partial NBA's supplied map validates on its two singleton SCCs. -/
theorem concretePartial_validSCCMap :
    concretePartialNBA.validateSCCMap concreteCycleLetters
      concretePartialParams.sccOf = .ok () := by
  rfl

/-- The partial NBA's validated map is exact for `NbaSCC`. -/
theorem concretePartial_exactSCCMap :
    concretePartialParams.ExactSCCMap concretePartialNBA.toNBA :=
  concretePartialNBA.validateSCCMap_ok_exact concreteCycleLetters
    concreteCycleLetters_complete _ concretePartial_validSCCMap

/-- The standard rule assignment is admissible for the partial NBA. -/
theorem concretePartial_admissible :
    AdmissibleKinds concretePartialNBA.toNBA concretePartialParams.toSetupE
      concretePartialParams.kinds := by
  intro i
  constructor <;> intro hk <;> simp [concretePartialParams] at hk

/-- Totalization gives a certified language theorem for the partial NBA. -/
theorem concretePartial_totalized_language (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (concretePartialParams.totalize.build concretePartialNBA.totalize) w ↔
      ωAcceptor.Accepts concretePartialNBA.toNBA w :=
  concretePartialParams.build_totalize_language concretePartialNBA
    concretePartial_exactSCCMap concretePartial_admissible w

/-- An NBA with an empty start set and no transitions. -/
def concreteEmptyStartNBA : ConcreteNBA (Fin 1) Unit where
  start := ∅
  accept := {0}
  succ := fun _ _ => ∅

/-- Exact one-SCC parameters for the empty-start NBA. -/
def concreteEmptyStartParams : ConstructionParams (Fin 1) Unit 1 where
  sccOf := fun _ => ()
  tupleOfScc := fun _ => 0
  kinds := fun _ => .standardRule
  merge := .identity

/-- The empty-start map validates. -/
theorem concreteEmptyStart_validSCCMap :
    concreteEmptyStartNBA.validateSCCMap concreteCycleLetters
      concreteEmptyStartParams.sccOf = .ok () := by
  rfl

/-- The empty-start map is exact for `NbaSCC`. -/
theorem concreteEmptyStart_exactSCCMap :
    concreteEmptyStartParams.ExactSCCMap concreteEmptyStartNBA.toNBA :=
  concreteEmptyStartNBA.validateSCCMap_ok_exact concreteCycleLetters
    concreteCycleLetters_complete _ concreteEmptyStart_validSCCMap

/-- The standard rule assignment is admissible for the empty-start NBA. -/
theorem concreteEmptyStart_admissible :
    AdmissibleKinds concreteEmptyStartNBA.toNBA concreteEmptyStartParams.toSetupE
      concreteEmptyStartParams.kinds := by
  intro i
  constructor <;> intro hk <;> simp [concreteEmptyStartParams] at hk

/-- The totalized empty-start NBA starts at the fresh rejecting sink. -/
theorem concreteEmptyStart_totalized_start :
    concreteEmptyStartNBA.totalize.start = {none} := by
  rfl

/-- Totalization gives a certified language theorem for the empty-start NBA. -/
theorem concreteEmptyStart_totalized_language (w : ωSequence Unit) :
    ωAcceptor.Accepts
        (concreteEmptyStartParams.totalize.build concreteEmptyStartNBA.totalize) w ↔
      ωAcceptor.Accepts concreteEmptyStartNBA.toNBA w :=
  concreteEmptyStartParams.build_totalize_language concreteEmptyStartNBA
    concreteEmptyStart_exactSCCMap concreteEmptyStart_admissible w

/-- A finite-state alternating cycle DPA for the generic termination wrapper. -/
def finiteCycleDPA : DPA (Fin 2) Unit where
  tr q _ := if q = 0 then 1 else 0
  start := 0
  prio _ _ := 2

/-- The generic no-manual-fuel wrapper succeeds on a finite-state DPA. -/
theorem finiteCycleDPA_materializeAutoFinite_ok :
    ∃ table : DpaTable (Fin 2) Unit,
      materializeAutoFinite finiteCycleDPA = .ok table :=
  materializeAutoFinite_ok finiteCycleDPA

/-- Automatic exploration succeeds on the concrete mixed cycle. -/
theorem concreteCycle_materializeAuto_ok :
    ∃ table,
      (concreteCycleParams .standardRule .identity).materializeAuto
        concreteTwoCycleMixedNBA = .ok table :=
  ConstructionParams.materializeAuto_ok concreteTwoCycleMixedNBA
    (concreteCycleParams .standardRule .identity)

/-- Automatic exploration succeeds on the totalized partial NBA. -/
theorem concretePartial_materializeAuto_ok :
    ∃ table,
      concretePartialParams.totalize.materializeAuto
        concretePartialNBA.totalize = .ok table :=
  ConstructionParams.materializeAuto_ok concretePartialNBA.totalize
    concretePartialParams.totalize

/-- Automatic exploration succeeds on the totalized empty-start NBA. -/
theorem concreteEmptyStart_materializeAuto_ok :
    ∃ table,
      concreteEmptyStartParams.totalize.materializeAuto
        concreteEmptyStartNBA.totalize = .ok table :=
  ConstructionParams.materializeAuto_ok concreteEmptyStartNBA.totalize
    concreteEmptyStartParams.totalize

/-- Propositional check of a high-level result: success witnesses `P`, and an
    error is rejected. -/
def ExceptMatCheck (S X : Type*) (P : DpaTable S X → Prop)
    [∀ t, Decidable (P t)] :
    Except ConcreteConfigError (DpaTable S X) → Prop
  | .ok t => P t
  | .error _ => False

/-- Convert a kernel-decided Boolean check on an `Except` result. -/
lemma exceptMatCheck_of_bool {S X : Type*}
    {res : Except ConcreteConfigError (DpaTable S X)}
    {P : DpaTable S X → Prop} [∀ t, Decidable (P t)]
    (h : (match res with
      | .ok t => decide (P t)
      | .error _ => false) = true) :
    ExceptMatCheck S X P res := by
  cases res with
  | ok table =>
      change P table
      simpa using h
  | error _ =>
      change False
      simp at h

/-- Boolean check that a high-level result reports a particular error. -/
def HighLevelErrorCheck {S X : Type*} (err : ConcreteConfigError)
    (res : Except ConcreteConfigError (DpaTable S X)) : Bool :=
  match res with
  | .ok _ => false
  | .error e => decide (e = err)

/-- End-to-end checked output for the total two-state cycle fixture. -/
theorem concreteCycle_highLevel_output :
    ExceptMatCheck
      (FamStateE (Option (Fin 2))
        (concreteCycleParams .standardRule .identity).totalizeReuse.toSetupE) Unit
      (fun table =>
        table.states.length = 2 ∧ table.startIndex = 0 ∧
          table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
            [(0, (), 1, 3), (1, (), 0, 2)])
      ((concreteCycleParams .standardRule .identity).checkAndMaterialize
        concreteTwoCycleMixedNBA) := by
  apply exceptMatCheck_of_bool
  decide

/-- End-to-end discovered-parameter output for the same cycle fixture. -/
theorem concreteCycle_discovered_highLevel_output :
    ExceptMatCheck
      (FamStateE (Option (Fin 2))
        (concreteTwoCycleMixedNBA.discoverParams .standardRule .identity).totalizeReuse.toSetupE)
      Unit
      (fun table =>
        table.states.length = 2 ∧ table.startIndex = 0 ∧
          table.rows.map (fun r => (r.source, r.letter, r.target, r.priority)) =
            [(0, (), 1, 3), (1, (), 0, 2)])
      (concreteTwoCycleMixedNBA.checkAndMaterialize .standardRule .identity) := by
  apply exceptMatCheck_of_bool
  decide

/-- High-level parameters carrying a split-SCC map. -/
def concreteBadSplitParams : ConstructionParams (Fin 2) (Fin 2) 2 where
  sccOf := concreteSplitSCCMap
  tupleOfScc := fun c => c
  kinds := fun _ => .standardRule
  merge := .identity

/-- The high-level API reports an invalid SCC map through `Except`. -/
theorem concreteSplitSCCMap_highLevel_error :
    HighLevelErrorCheck .invalidSCCMap
      (concreteBadSplitParams.checkAndMaterialize concreteTwoCycleMixedNBA) = true := by
  decide

/-- The high-level API reports an inadmissible rule assignment through
    `Except`. -/
theorem concreteCycle_breakpoint_highLevel_error :
    HighLevelErrorCheck .inadmissibleRule
      ((concreteCycleParams .acceptingBreakpointRule .identity).checkAndMaterialize
        concreteTwoCycleMixedNBA) = true := by
  decide

/-- The edge-case NBA configurations pass high-level configuration validation. -/
theorem concreteEdgeConfigs_checkConfig :
    concretePartialParams.checkConfig concretePartialNBA = .ok () ∧
      concreteEmptyStartParams.checkConfig concreteEmptyStartNBA = .ok () := by
  constructor <;> rfl

/-- High-level checked materialization succeeds for the partial NBA. -/
theorem concretePartial_highLevel_ok :
    ∃ table, concretePartialParams.checkAndMaterialize concretePartialNBA = .ok table :=
  concretePartialParams.checkAndMaterialize_exists_of_checkConfig concretePartialNBA
    concreteEdgeConfigs_checkConfig.1

/-- High-level checked materialization succeeds for the empty-start NBA. -/
theorem concreteEmptyStart_highLevel_ok :
    ∃ table, concreteEmptyStartParams.checkAndMaterialize concreteEmptyStartNBA = .ok table :=
  concreteEmptyStartParams.checkAndMaterialize_exists_of_checkConfig concreteEmptyStartNBA
    concreteEdgeConfigs_checkConfig.2

/-- Certified high-level language theorem for the partial NBA output. -/
theorem concretePartial_highLevel_certified :
    ∃ table : DpaTable
        (FamStateE (Option (Fin 2)) concretePartialParams.totalizeReuse.toSetupE) Unit,
      ∃ hres : concretePartialParams.checkAndMaterialize concretePartialNBA = .ok table,
        ∀ w : ωSequence Unit,
          ωAcceptor.Accepts
              (table.toDPA
                (concretePartialParams.totalizeReuse.build concretePartialNBA.totalize)
                (materialize_ok_valid
                  (concretePartialParams.totalizeReuse.build concretePartialNBA.totalize)
                  (FamStateE.autoFuel concretePartialParams.totalizeReuse.toSetupE)
                  table (by
                    have hmat := (concretePartialParams.checkAndMaterialize_ok_spec
                      concretePartialNBA hres).2
                    simpa [ConstructionParams.materializeAuto] using hmat))) w ↔
            ωAcceptor.Accepts concretePartialNBA.toNBA w := by
  obtain ⟨table, hres⟩ := concretePartial_highLevel_ok
  exact ⟨table, hres, fun w =>
    concretePartialParams.checkAndMaterialize_language
      concretePartialNBA table hres w⟩

end LeanNbadet.Determinize
