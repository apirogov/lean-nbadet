/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.HeuristicComposition.Executable

/-!
# Concrete computable input for the executable heuristic construction

This module provides the explicit finite-table input for the computable
explicit-setup driver:

* `ConcreteNBA` stores finite start/accept/successor tables and supplies the
  abstract `NA.Buchi` view used for correctness certification;
* `MergeChoice` selects one of the three executable merge strategies together
  with its abstract counterpart and `StrategyCorr` proof;
* `ConstructionParams` stores a user-supplied exact SCC map, a map from SCCs to
  responsibility tuples, one `RuleKind` per tuple, and a merge choice.

The construction `ConstructionParams.build` computes the induced `SetupE` and
uses `familyDPAEFaithfulStrategy` for every configuration.  Correctness is
proved separately by `ConstructionParams.build_language` (and its exact-SCC
corollary), so computation never depends on the SCC or admissibility proofs.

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

/-- The abstract merge strategy selected by a `MergeChoice`. -/
noncomputable def toAbstract (Q : Type*) : MergeChoice → MergeStrategy Q
  | .identity => identityMergeStrategy Q
  | .safra => safraStrategy Q
  | .maxCollapse => maxCollapseStrategy Q

/-- The selected executable strategy corresponds to the selected abstract one. -/
theorem strategyCorr (Q : Type*) [DecidableEq Q] (m : MergeChoice) :
    Packaging.StrategyCorr (m.toStrategy Q) (m.toAbstract Q) := by
  cases m
  · exact Packaging.strategyCorr_identity
  · exact Packaging.strategyCorr_safra
  · exact Packaging.strategyCorr_maxCollapse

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

/-- The supplied SCC map is exact: two states have the same supplied SCC label
    exactly when they are in the same strongly connected component of `nba`. -/
def ExactSCCMap (nba : NA.Buchi Q Symbol)
    (p : ConstructionParams Q C m) : Prop :=
  ∀ q q' : Q, p.sccOf q = p.sccOf q' ↔
    (q : NbaSCC nba) = (q' : NbaSCC nba)

/-- An exact supplied SCC map induces an `SCCPreserving` setup. -/
theorem exactSCCMap_sccPreserving [Fintype Q] (nba : NA.Buchi Q Symbol)
    (p : ConstructionParams Q C m) (hmap : p.ExactSCCMap nba) :
    SCCPreserving nba p.toSetupE.toSetup := by
  intro c
  refine Quotient.inductionOn c ?_
  intro q0
  refine ⟨p.tupleOfScc (p.sccOf q0), ?_⟩
  intro q hq
  change q ∈ (↑(p.toSetupE.prtE (p.tupleOfScc (p.sccOf q0))) : Set Q)
  rw [Finset.mem_coe, mem_prtE_iff]
  have hlabel : p.sccOf q = p.sccOf q0 :=
    (hmap q q0).mpr hq
  rw [hlabel]

/-- The computable explicit-setup construction: compute the induced setup and
    use `familyDPAEFaithfulStrategy` with the supplied rule kinds and merge
    choice.  This definition depends on no correctness or admissibility proof. -/
def build [Fintype Q] (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m) :
    DPA (FamStateE Q p.toSetupE) Symbol :=
  familyDPAEFaithfulStrategy p.toSetupE t.start p.kinds t.succ t.accept
    (p.merge.toStrategy Q)

/-- **Certified concrete construction theorem.**  Given correspondence between
    the explicit tables and an abstract NBA, an SCC-preserving induced setup,
    an admissible dispatch, and nonempty/total hypotheses, the computed DPA
    recognises exactly the abstract NBA's language. -/
theorem build_language [Fintype Q]
    {nba : NA.Buchi Q Symbol} {C : Type*} [DecidableEq C] {m : ℕ}
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (hstart : (↑t.start : Set Q) = nba.start)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ t.succ q x ↔ nba.Tr q x q')
    (hF : (↑t.accept : Set Q) = nba.accept)
    (hSCC : SCCPreserving nba p.toSetupE.toSetup)
    (hAdm : AdmissibleKinds nba p.toSetupE p.kinds)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (p.build t) w ↔ ωAcceptor.Accepts nba w :=
  executableHeuristic_language_generic nba p.toSetupE t.succ hδ hstart t.accept hF
    (ambientDec Q) p.kinds ⟨hSCC, hAdm⟩ (p.merge.toStrategy Q) (p.merge.toAbstract Q)
    (p.merge.strategyCorr Q) w hne htotal

/-- Certified concrete construction from an exact supplied SCC map. -/
theorem build_language_of_exact [Fintype Q]
    {nba : NA.Buchi Q Symbol} {C : Type*} [DecidableEq C] {m : ℕ}
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (hstart : (↑t.start : Set Q) = nba.start)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ t.succ q x ↔ nba.Tr q x q')
    (hF : (↑t.accept : Set Q) = nba.accept)
    (hmap : p.ExactSCCMap nba)
    (hAdm : AdmissibleKinds nba p.toSetupE p.kinds)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (p.build t) w ↔ ωAcceptor.Accepts nba w :=
  p.build_language t hstart hδ hF (p.exactSCCMap_sccPreserving nba hmap) hAdm
    hne htotal w

/-- Certified concrete construction against the table's own abstract NBA view. -/
theorem build_toNBA_language [Fintype Q]
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (hSCC : SCCPreserving t.toNBA p.toSetupE.toSetup)
    (hAdm : AdmissibleKinds t.toNBA p.toSetupE p.kinds)
    (hne : t.toNBA.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', t.toNBA.Tr q x q')
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (p.build t) w ↔ ωAcceptor.Accepts t.toNBA w :=
  p.build_language t (nba := t.toNBA) rfl (fun _ _ _ => Iff.rfl) rfl hSCC hAdm
    hne htotal w

end ConstructionParams

end LeanNbadet.Determinize
