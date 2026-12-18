/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Auto
public import LeanNbadetExec.Concrete.TotalizeReuse

/-!
# High-level checked concrete interface

This module offers a small end-to-end interface for concrete users:

* `ConstructionParams.checkConfig` validates both an exact SCC map and rule
  admissibility, reporting `Except` errors;
* `ConstructionParams.checkAndMaterialize` validates the configuration, applies
  totalization (so partial transitions and empty starts are supported),
  builds the DPA, and materializes it with the automatic fuel bound;
* `ConcreteNBA.checkAndMaterialize` is the same convenience entry point using
  automatic SCC discovery;
* the language theorem for a successfully returned table follows from the
  existing totalized construction theorem and table-materialization theorem.

The explicit proof-carrying `build_language*`, `SCCPreserving`, and
`AdmissibleKinds` interfaces remain available for advanced users.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Errors reported by the checked concrete configuration interface. -/
inductive ConcreteConfigError where
  /-- The supplied SCC label map is not the exact mutual-reachability
      partition. -/
  | invalidSCCMap
  /-- A deterministic or accepting-breakpoint rule is assigned to an
      inadmissible responsibility. -/
  | inadmissibleRule
  /-- The automatic fuel bound was unexpectedly exhausted. -/
  | fuelExhausted
deriving DecidableEq, Repr

namespace ConstructionParams

variable [Fintype Q] [DecidableEq Q] {C : Type*} [DecidableEq C] {m : ℕ}

/-- Computable check that `D` is deterministic on every listed letter. -/
def deterministicCheck (t : ConcreteNBA Q Symbol) (letters : List Symbol)
    (D : Finset Q) : Bool :=
  letters.all fun x =>
    decide (∀ q : Q, q ∈ D → ∀ q1 : Q, q1 ∈ D → ∀ q2 : Q, q2 ∈ D →
      q1 ∈ t.succ q x → q2 ∈ t.succ q x → q1 = q2)

/-- Soundness of the deterministic responsibility check. -/
lemma deterministicCheck_sound (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) (D : Finset Q)
    (h : deterministicCheck t letters D = true) :
    DeterministicOnIn t.toNBA (↑D : Set Q) := by
  intro q hq x q1 q2 hq1 hq2 htr1 htr2
  have hx := (List.all_eq_true.mp h) x (hletters x)
  have hp := of_decide_eq_true hx
  have hq' : q ∈ D := by simpa using hq
  have hq1' : q1 ∈ D := by simpa using hq1
  have hq2' : q2 ∈ D := by simpa using hq2
  exact hp q hq' q1 hq1' q2 hq2' htr1 htr2

/-- Computable check that every state of `D` is accepting. -/
def subsetAcceptCheck (t : ConcreteNBA Q Symbol) (D : Finset Q) : Bool :=
  decide (D ⊆ t.accept)

omit [Fintype Q] in
/-- Soundness of the all-accepting responsibility check. -/
lemma subsetAcceptCheck_sound (t : ConcreteNBA Q Symbol) (D : Finset Q)
    (h : subsetAcceptCheck t D = true) :
    (↑D : Set Q) ⊆ t.toNBA.accept := by
  have hsub : D ⊆ t.accept := of_decide_eq_true h
  intro q hq
  exact hsub (by simpa using hq)

/-- Computable admissibility check for a per-tuple rule assignment. -/
def admissibleKindsCheck (t : ConcreteNBA Q Symbol) (letters : List Symbol)
    (p : ConstructionParams Q C m) : Bool :=
  (List.finRange m).all fun i =>
    match p.kinds i with
    | .standardRule => true
    | .deterministicRule => deterministicCheck t letters (p.toSetupE.prtE i)
    | .acceptingBreakpointRule => subsetAcceptCheck t (p.toSetupE.prtE i)

/-- Soundness of the computable admissibility check. -/
lemma admissibleKindsCheck_sound (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters)
    (p : ConstructionParams Q C m)
    (h : p.admissibleKindsCheck t letters = true) :
    AdmissibleKinds t.toNBA p.toSetupE p.kinds := by
  intro i
  have hmem : i ∈ List.finRange m := List.mem_finRange i
  have hcheck := (List.all_eq_true.mp h) i hmem
  rcases hk : p.kinds i with _ | _ | _
  · constructor
    · intro hk'
      cases hk'
    · intro hk'
      cases hk'
  · constructor
    · intro hk'
      have hkind : p.kinds i = .deterministicRule := hk
      have hd : deterministicCheck t letters (p.toSetupE.prtE i) = true := by
        simpa [hkind] using hcheck
      exact deterministicCheck_sound t letters hletters (p.toSetupE.prtE i) hd
    · intro hk'
      cases hk'
  · constructor
    · intro hk'
      cases hk'
    · intro hk'
      have hkind : p.kinds i = .acceptingBreakpointRule := hk
      have hsub : subsetAcceptCheck t (p.toSetupE.prtE i) = true := by
        simpa [hkind] using hcheck
      exact subsetAcceptCheck_sound t (p.toSetupE.prtE i) hsub

/-- Validate the configuration: exact SCC map and admissible rule kinds. -/
def checkConfig [FiniteAlphabet Symbol] (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m) : Except ConcreteConfigError Unit :=
  if t.checkSCCMap (allLetters Symbol) p.sccOf then
    if p.admissibleKindsCheck t (allLetters Symbol) then .ok ()
    else .error .inadmissibleRule
  else .error .invalidSCCMap

/-- A successful `checkConfig` yields the exact SCC map and admissible kinds. -/
theorem checkConfig_ok (t : ConcreteNBA Q Symbol) [FiniteAlphabet Symbol]
    (p : ConstructionParams Q C m) (h : p.checkConfig t = .ok ()) :
    p.ExactSCCMap t.toNBA ∧ AdmissibleKinds t.toNBA p.toSetupE p.kinds := by
  have hletters : ∀ x : Symbol, x ∈ allLetters Symbol := mem_allLetters
  unfold checkConfig at h
  by_cases hscc : t.checkSCCMap (allLetters Symbol) p.sccOf = true
  · by_cases hadm : p.admissibleKindsCheck t (allLetters Symbol) = true
    · refine ⟨?_, ?_⟩
      · have hval : t.validateSCCMap (allLetters Symbol) p.sccOf = .ok () := by
          simp [ConcreteNBA.validateSCCMap, hscc]
        exact t.validateSCCMap_ok_exact (allLetters Symbol) hletters p.sccOf hval
      · exact p.admissibleKindsCheck_sound t (allLetters Symbol) hletters hadm
    · have hfalse : p.admissibleKindsCheck t (allLetters Symbol) = false := by
        cases hv : p.admissibleKindsCheck t (allLetters Symbol) <;> simp_all
      simp [hscc, hfalse] at h
  · have hfalse : t.checkSCCMap (allLetters Symbol) p.sccOf = false := by
      cases hv : t.checkSCCMap (allLetters Symbol) p.sccOf <;> simp_all
    simp [hfalse] at h

/-- End-to-end checked concrete entry point: validate parameters, totalize,
    build the DPA, and materialize it automatically.  At least one
    responsibility is required so the fresh sink can share tuple `0`. -/
def checkAndMaterialize [NeZero m] [FiniteAlphabet Symbol]
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m) :
    Except ConcreteConfigError
      (DpaTable (FamStateE (Option Q) p.totalizeReuse.toSetupE) Symbol) :=
  match p.checkConfig t with
  | .error e => .error e
  | .ok () =>
      match p.totalizeReuse.materializeAuto t.totalize with
      | .ok table => .ok table
      | .fuelExhausted => .error .fuelExhausted

/-- A validated configuration always yields a successfully materialized table. -/
theorem checkAndMaterialize_exists_of_checkConfig [NeZero m]
    [FiniteAlphabet Symbol] (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m) (hconfig : p.checkConfig t = .ok ()) :
    ∃ table, p.checkAndMaterialize t = .ok table := by
  obtain ⟨table, hmat⟩ := p.totalizeReuse.materializeAuto_ok t.totalize
  refine ⟨table, ?_⟩
  unfold ConstructionParams.checkAndMaterialize
  rw [hconfig]
  dsimp only
  rw [hmat]

/-- Extracting the configuration and successful materialization from a
    successful `checkAndMaterialize` result. -/
theorem checkAndMaterialize_ok_spec [NeZero m] (t : ConcreteNBA Q Symbol)
    [FiniteAlphabet Symbol] (p : ConstructionParams Q C m)
    {table : DpaTable (FamStateE (Option Q) p.totalizeReuse.toSetupE) Symbol}
    (h : p.checkAndMaterialize t = .ok table) :
    p.checkConfig t = .ok () ∧
      p.totalizeReuse.materializeAuto t.totalize = .ok table := by
  unfold checkAndMaterialize at h
  generalize hc : p.checkConfig t = cfg at h
  cases cfg with
  | error e =>
      simp at h
  | ok u =>
      cases u
      dsimp only at h
      have hmat : p.totalizeReuse.materializeAuto t.totalize = .ok table := by
        cases hm : p.totalizeReuse.materializeAuto t.totalize with
        | ok table' =>
            have h' : (Except.ok table' : Except ConcreteConfigError
                (DpaTable (FamStateE (Option Q) p.totalizeReuse.toSetupE) Symbol)) =
                Except.ok table := by
              simpa [hm] using h
            simpa [hm] using h'
        | fuelExhausted =>
            simp [hm] at h
      refine ⟨?_, hmat⟩
      rfl

/-- **Checked concrete language theorem.**  Any table returned by
    `checkAndMaterialize` recognizes exactly the input NBA's language. -/
theorem checkAndMaterialize_language [NeZero m] [DecidableEq Symbol]
    [FiniteAlphabet Symbol]
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (table : DpaTable (FamStateE (Option Q) p.totalizeReuse.toSetupE) Symbol)
    (h : p.checkAndMaterialize t = .ok table) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (table.toDPA (p.totalizeReuse.build t.totalize)
          (materialize_ok_valid (p.totalizeReuse.build t.totalize)
            (FamStateE.autoFuel p.totalizeReuse.toSetupE) table (by
              have hmat := (p.checkAndMaterialize_ok_spec t h).2
              simpa [ConstructionParams.materializeAuto] using hmat))) w ↔
      ωAcceptor.Accepts t.toNBA w := by
  obtain ⟨hconfig, hmatAuto⟩ := p.checkAndMaterialize_ok_spec t h
  obtain ⟨hmap, hAdm⟩ := p.checkConfig_ok t hconfig
  have hmat : materialize (p.totalizeReuse.build t.totalize)
      (FamStateE.autoFuel p.totalizeReuse.toSetupE) = .ok table := by
    simpa [ConstructionParams.materializeAuto] using hmatAuto
  have hvalid := materialize_ok_valid (p.totalizeReuse.build t.totalize)
    (FamStateE.autoFuel p.totalizeReuse.toSetupE) table hmat
  have htab : ωAcceptor.Accepts
        (table.toDPA (p.totalizeReuse.build t.totalize) hvalid) w ↔
      ωAcceptor.Accepts (p.totalizeReuse.build t.totalize) w := by
    have hmem : w ∈ ωAcceptor.language
          (table.toDPA (p.totalizeReuse.build t.totalize) hvalid) ↔
        w ∈ ωAcceptor.language (p.totalizeReuse.build t.totalize) := by
      rw [table.toDPA_language (p.totalizeReuse.build t.totalize) hvalid]
    simpa only [ωAcceptor.mem_language] using hmem
  exact htab.trans (p.build_totalizeReuse_language t hmap hAdm w)

end ConstructionParams

namespace ConcreteNBA

variable [Fintype Q] [DecidableEq Q]

/-- Automatic default parameters using computable SCC discovery and one
    aggregate responsibility carrying the selected standard rule.  Advanced
    users can construct `ConstructionParams` directly with a custom tuple map
    and per-SCC rule kinds. -/
def discoverParams [FiniteAlphabet Symbol] (t : ConcreteNBA Q Symbol)
    (kind : RuleKind) (merge : MergeChoice) :
    ConstructionParams Q (Finset Q) 1 where
  sccOf := t.discoverSCCMap (allLetters Symbol)
  tupleOfScc := fun _ => 0
  kinds := fun _ => kind
  merge := merge

/-- Convenience end-to-end checked entry point using automatic SCC discovery
    and automatic totalization/materialization. -/
def checkAndMaterialize [FiniteAlphabet Symbol] (t : ConcreteNBA Q Symbol)
    (kind : RuleKind) (merge : MergeChoice) :
    Except ConcreteConfigError
      (DpaTable (FamStateE (Option Q)
        (t.discoverParams kind merge).totalizeReuse.toSetupE) Symbol) :=
  ConstructionParams.checkAndMaterialize t (t.discoverParams kind merge)

end ConcreteNBA

end LeanNbadet.Determinize
