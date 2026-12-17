/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Input
public import LeanNbadetExec.HeuristicComposition.Executable

/-!
# Certification layer for the concrete computable driver

This module separates certification-only material from the computable concrete
input and build definitions in `LeanNbadetExec/Concrete/Input.lean`:

* the abstract counter-strategy and `StrategyCorr` proof for `MergeChoice`;
* exact-SCC-map certification and its induced `SCCPreserving` setup;
* the concrete language theorems `ConstructionParams.build_language*`.

Computation (`Concrete/Input.lean`) depends on none of these proof layers.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

namespace MergeChoice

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

namespace ConstructionParams

variable {Q Symbol : Type*} [DecidableEq Q] {C : Type*} [DecidableEq C] {m : ℕ}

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
    p.kinds ⟨hSCC, hAdm⟩ (p.merge.toStrategy Q) (p.merge.toAbstract Q)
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
