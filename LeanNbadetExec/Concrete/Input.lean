/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.ExecutableFamily.Correspondence
public import LeanNbadetExec.MergeChoice

/-!
# Concrete computable input for the executable heuristic construction

This module provides the explicit finite-table input and computable
explicit-setup driver:

* `ConcreteNBA` stores finite start/accept/successor tables and supplies the
  abstract `NA.Buchi` view used for correctness certification;
* the shared `MergeChoice` object selects one of the three executable merge
  strategies;
* `ConstructionParams` stores a user-supplied SCC map, a map from SCCs to
  responsibility tuples, one `RuleKind` per tuple, and a merge choice.  Exactness
  of that map is a separate certification hypothesis, not a computation check.

The construction `ConstructionParams.build` computes the induced `SetupE` and
uses `familyDPAEFaithfulStrategy` for every configuration.  This module uses the
shared `MergeChoice` object from `LeanNbadetExec/MergeChoice.lean`; SCC-map
certification and concrete language theorems live in
`LeanNbadetExec/Concrete/Language.lean` and are re-exported by the certified
interface.  Computation never depends on the SCC or admissibility proofs.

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

/-- Computable totalized successor table: missing transitions move to the
    fresh rejecting sink `none`, which loops on every letter. -/
def totalizeSucc [DecidableEq Q] (t : ConcreteNBA Q Symbol) :
    Option Q → Symbol → Finset (Option Q)
  | none, _ => {none}
  | some q, x =>
      if t.succ q x = ∅ then {none} else (t.succ q x).image some

/-- Computable totalized start set: use the dummy sink start exactly when the
    original start set is empty. -/
def totalizeStartSet [DecidableEq Q] (t : ConcreteNBA Q Symbol) : Finset (Option Q) :=
  if t.start = ∅ then {none} else t.start.image some

/-- Computable totalized accepting set; the fresh sink is rejecting. -/
def totalizeAccept [DecidableEq Q] (t : ConcreteNBA Q Symbol) : Finset (Option Q) :=
  t.accept.image some

/-- Computable totalization of a concrete NBA, matching `totalizeStart`. -/
def totalize [DecidableEq Q] (t : ConcreteNBA Q Symbol) :
    ConcreteNBA (Option Q) Symbol where
  start := t.totalizeStartSet
  accept := t.totalizeAccept
  succ := t.totalizeSucc

end ConcreteNBA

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

/-- Extend construction parameters to `Option Q` for totalization.  The fresh
    rejecting sink receives its own SCC label and responsibility tuple with the
    standard rule; existing tuples keep their indices and rule kinds. -/
def totalize (p : ConstructionParams Q C m) :
    ConstructionParams (Option Q) (Option C) (m + 1) where
  sccOf
    | none => none
    | some q => some (p.sccOf q)
  tupleOfScc
    | none => Fin.last m
    | some c => Fin.castLE (Nat.le_succ m) (p.tupleOfScc c)
  kinds i :=
    if h : i.val < m then p.kinds ⟨i.val, h⟩ else .standardRule
  merge := p.merge

/-- Reuse an existing tuple (index `0`) for the fresh rejecting sink, making
    that tuple standard-rule and keeping the tuple count fixed.  This requires
    at least one responsibility. -/
def totalizeReuse [NeZero m] (p : ConstructionParams Q C m) :
    ConstructionParams (Option Q) (Option C) m where
  sccOf
    | none => none
    | some q => some (p.sccOf q)
  tupleOfScc
    | none => ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    | some c => p.tupleOfScc c
  kinds i :=
    if i.val = 0 then .standardRule else p.kinds i
  merge := p.merge

end ConstructionParams

end LeanNbadet.Determinize
