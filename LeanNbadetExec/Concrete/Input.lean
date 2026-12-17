/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.ExecutableFamily.Correspondence

/-!
# Concrete computable input for the executable heuristic construction

This module provides the explicit finite-table input and computable
explicit-setup driver:

* `ConcreteNBA` stores finite start/accept/successor tables and supplies the
  abstract `NA.Buchi` view used for correctness certification;
* `MergeChoice` selects one of the three executable merge strategies;
* `ConstructionParams` stores a user-supplied SCC map, a map from SCCs to
  responsibility tuples, one `RuleKind` per tuple, and a merge choice.  Exactness
  of that map is a separate certification hypothesis, not a computation check.

The construction `ConstructionParams.build` computes the induced `SetupE` and
uses `familyDPAEFaithfulStrategy` for every configuration.  This module imports
only the computable executable-family definitions needed for computation;
abstract strategy correspondence, SCC-map certification, and concrete language
theorems live in `LeanNbadetExec/Concrete/Language.lean` and are re-exported by
the certified interface.  Computation never depends on the SCC or admissibility
proofs.

The explicit construction assumes a nonempty start set and a total transition
relation; `totalizeStart`/sink totalization is intentionally not folded into the
computable driver here.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

/-- Explicit finite NBA data: start, accepting, and successor tables. -/
structure ConcreteNBA (Q Symbol : Type*) where
  /-- Finite set of initial states. -/
  start : Finset Q
  /-- Finite set of accepting states. -/
  accept : Finset Q
  /-- Finite successor table. -/
  succ : Q → Symbol → Finset Q

namespace ConcreteNBA

/-- The abstract Büchi automaton represented by a `ConcreteNBA`. -/
def toNBA (nba : ConcreteNBA Q Symbol) : NA.Buchi Q Symbol where
  Tr q x q' := q' ∈ nba.succ q x
  start := ↑nba.start
  accept := ↑nba.accept

@[simp] lemma toNBA_Tr (nba : ConcreteNBA Q Symbol) (q : Q) (x : Symbol) (q' : Q) :
    nba.toNBA.Tr q x q' ↔ q' ∈ nba.succ q x := Iff.rfl

@[simp] lemma toNBA_start (nba : ConcreteNBA Q Symbol) :
    nba.toNBA.start = (↑nba.start : Set Q) := rfl

@[simp] lemma toNBA_accept (nba : ConcreteNBA Q Symbol) :
    nba.toNBA.accept = (↑nba.accept : Set Q) := rfl

end ConcreteNBA

/-- The three supported merge-strategy choices. -/
inductive MergeChoice where
  /-- Identity (Muller–Schupp) merge. -/
  | identity
  /-- Safra-emulation merge. -/
  | safra
  /-- Coarsest max-collapse merge. -/
  | maxCollapse
deriving DecidableEq, Repr

namespace MergeChoice

/-- The executable merge strategy selected by a `MergeChoice`. -/
def toStrategy (Q : Type*) : MergeChoice → EMergeStrategy Q
  | .identity => identityEMergeStrategy (Q := Q)
  | .safra => safraEMergeStrategy Q
  | .maxCollapse => maxCollapseEMergeStrategy (Q := Q)

end MergeChoice

/-- User-supplied construction parameters: an SCC label map with exact SCC
    fibers, a map from SCC labels to tuple indices, one rule kind per tuple,
    and a merge choice. -/
structure ConstructionParams (Q : Type*) [DecidableEq Q]
    (C : Type*) [DecidableEq C] (m : ℕ) where
  /-- The supplied SCC label of each state. -/
  sccOf : Q → C
  /-- Assignment of each SCC label to a responsibility tuple. -/
  tupleOfScc : C → Fin m
  /-- Per-tuple heuristic rule dispatch. -/
  kinds : Fin m → RuleKind
  /-- Merge strategy choice. -/
  merge : MergeChoice

namespace ConstructionParams

variable {Q Symbol : Type*} [DecidableEq Q] {C : Type*} [DecidableEq C] {m : ℕ}

/-- The executable setup induced by the SCC/responsibility mapping:
    `prtE i = {q | tupleOfScc (sccOf q) = i}`. -/
def toSetupE [Fintype Q] (p : ConstructionParams Q C m) : SetupE Q where
  m := m
  prtE i := Finset.univ.filter (fun q => p.tupleOfScc (p.sccOf q) = i)
  prtE_pairwise := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
    exact hij (hqi.symm.trans hqj)

@[simp] lemma toSetupE_m [Fintype Q] (p : ConstructionParams Q C m) :
    p.toSetupE.m = m := rfl

@[simp] lemma mem_prtE_iff [Fintype Q] (p : ConstructionParams Q C m)
    (i : Fin m) (q : Q) :
    q ∈ p.toSetupE.prtE i ↔ p.tupleOfScc (p.sccOf q) = i := by
  simp [toSetupE]

/-- The computable explicit-setup construction: compute the induced setup and
    use `familyDPAEFaithfulStrategy` with the supplied rule kinds and merge
    choice.  This definition depends on no correctness or admissibility proof. -/
def build [Fintype Q] (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m) :
    DPA (FamStateE Q p.toSetupE) Symbol :=
  familyDPAEFaithfulStrategy p.toSetupE t.start p.kinds t.succ t.accept
    (p.merge.toStrategy Q)

end ConstructionParams

end LeanNbadet.Determinize
