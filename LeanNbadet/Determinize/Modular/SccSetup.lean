/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.PluginFinal

/-!
# Rejecting- and accepting-SCC setup data

The light setup layer for the heuristic composition: rejecting/accepting SCC
predicates, the active SCC setup, the active-rejecting initial state and its
basic invariants, and the ranked extended setup with one final buffer tuple for
all rejecting states.  This module deliberately does not import the
completeness or executable regression layers.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- An SCC is rejecting when it contains no accepting state. -/
def RejectingSCC (nba : NA.Buchi Q Symbol) (c : NbaSCC nba) : Prop :=
  ∀ q : Q, (q : NbaSCC nba) = c → q ∉ nba.accept

/-- The states belonging to rejecting SCCs. -/
def rejectingStates (nba : NA.Buchi Q Symbol) : Set Q :=
  {q : Q | RejectingSCC nba (q : NbaSCC nba)}

/-- Coverage of the non-rejecting SCCs (the thesis's `Q \ R` condition). -/
def CoversNonRejecting (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) : Prop :=
  ∀ c : NbaSCC nba, ¬ RejectingSCC nba c → ∃ i : Fin σ.m,
    ∀ q : Q, (q : NbaSCC nba) = c → q ∈ σ.prt i

/-- The setup that assigns one tuple to every non-rejecting SCC and leaves
    rejecting SCCs unmanaged (to be handled by the rejecting store). -/
noncomputable def activeSCCSetup [Fintype Q] (nba : NA.Buchi Q Symbol) :
    ModularSetup Q := by
  classical
  exact
    { m := Fintype.card {c : NbaSCC nba // ¬ RejectingSCC nba c}
      prt i :=
        {q : Q | ∃ h : ¬ RejectingSCC nba (q : NbaSCC nba),
          (Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c})
            ⟨(q : NbaSCC nba), h⟩ = i}
      prt_disjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        intro q hqi hqj
        rcases hqi with ⟨hi, hieq⟩
        rcases hqj with ⟨hj, hjeq⟩
        exact hij (hieq.symm.trans hjeq) }

lemma activeSCCSetup_covers [Fintype Q] (nba : NA.Buchi Q Symbol) :
    CoversNonRejecting nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) := by
  classical
  intro c hc
  let s : {c : NbaSCC nba // ¬ RejectingSCC nba c} := ⟨c, hc⟩
  refine ⟨(Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c}) s, ?_⟩
  intro q hq
  refine ⟨?_, ?_⟩
  · simpa [hq] using hc
  · apply congrArg (Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c})
    apply Subtype.ext
    exact hq


/-- The initial raw state of the rejecting-SCC plugin: active SCC tuples plus
    the initial rejecting states in the buffer. -/
noncomputable def activeRejectingInit [Fintype Q] (nba : NA.Buchi Q Symbol) :
    RawState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) :=
  RawState.init (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
    (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)


/-- The deterministic rule marks a rank green exactly when its pruned set
    contains an accepting state. -/
@[simp] lemma deterministicComponentRule_signals (nba : NA.Buchi Q Symbol)
    (pr : PruneResult Q) :
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).signals nba pr
      = ({r : ℕ | ∃ e ∈ pr.slice, e.r = r ∧ ∃ q ∈ e.s, q ∈ nba.accept}, pr.red) := rfl


/-- The breakpoint rule marks every surviving pruned rank green. -/
@[simp] lemma deterministicComponentRule_relocate {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).relocate c wrong incoming
        freshRank poolSize' hfresh hle hpoolFresh hin
      = standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin := rfl


/-- The breakpoint rule uses the standard relocation on the managed tuple. -/
@[simp] lemma deterministicComponentRule_relocateStore {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).relocateStore c wrong
        incoming store freshRank poolSize' hfresh hle hpoolFresh hin
      = (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin,
          ∅, ∅) := rfl


/-- An active responsibility contains only non-rejecting SCC states. -/
lemma activeSCCSetup_prt_subset_nonrejecting [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i
      ⊆ {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)} := by
  intro q hq
  exact hq.1



/-- An SCC is accepting when all its states are accepting. -/
def AcceptingSCC (nba : NA.Buchi Q Symbol) (c : NbaSCC nba) : Prop :=
  ∀ q : Q, (q : NbaSCC nba) = c → q ∈ nba.accept

/-- The states belonging to accepting SCCs. -/
def acceptingStates (nba : NA.Buchi Q Symbol) : Set Q :=
  {q : Q | AcceptingSCC nba (q : NbaSCC nba)}


/-- Non-rejecting SCCs as a subtype. -/
abbrev ActiveSCC (nba : NA.Buchi Q Symbol) := {c : NbaSCC nba // ¬ RejectingSCC nba c}

/-- Rejecting SCCs as a subtype. -/
abbrev RejectingSCCSubtype (nba : NA.Buchi Q Symbol) :=
  {c : NbaSCC nba // RejectingSCC nba c}

/-- Embed an active-tuple index into the extended (active-first) index type. -/
noncomputable def extActiveIndex [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba))) :
    Fin (Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) + 1) :=
  ⟨i.val, by omega⟩

/-- The single buffer-tuple index at the end of the extended setup. -/
noncomputable def extBufferIndex [Fintype Q] (nba : NA.Buchi Q Symbol) :
    Fin (Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) + 1) :=
  ⟨Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba), by omega⟩

@[simp] lemma extActiveIndex_val [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba))) :
    (extActiveIndex nba i).val = i.val := rfl

@[simp] lemma extBufferIndex_val [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (extBufferIndex nba).val = Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) := rfl



/-- The extended all-SCC setup with the active tuples first and one final buffer
    tuple containing all rejecting states. -/
noncomputable def extSetup [Fintype Q] (nba : NA.Buchi Q Symbol) : ModularSetup Q where
  m := Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) + 1
  prt i :=
    if h : i.val < Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba) then
      (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt ⟨i.val, h⟩
    else rejectingStates nba
  prt_disjoint := by
    classical
    let mA := Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba)
    let A := activeSCCSetup (Q := Q) (Symbol := Symbol) nba
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    change q ∈ (if h : i.val < mA then A.prt ⟨i.val, h⟩ else rejectingStates nba) at hqi
    change q ∈ (if h : j.val < mA then A.prt ⟨j.val, h⟩ else rejectingStates nba) at hqj
    by_cases hi : i.val < mA <;> by_cases hj : j.val < mA
    · simp only [dite_eq_left hi, dite_eq_left hj] at hqi hqj
      have hne : (⟨i.val, hi⟩ : Fin mA) ≠ ⟨j.val, hj⟩ := by
        intro heq
        exact hij (Fin.ext (by simpa using congrArg Fin.val heq))
      have hd := A.prt_disjoint ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
      rw [Set.disjoint_left] at hd
      exact hd hqi hqj
    · simp only [dite_eq_left hi, dite_eq_right hj] at hqi hqj
      exact (activeSCCSetup_prt_subset_nonrejecting nba ⟨i.val, hi⟩ hqi) hqj
    · simp only [dite_eq_right hi, dite_eq_left hj] at hqi hqj
      exact (activeSCCSetup_prt_subset_nonrejecting nba ⟨j.val, hj⟩ hqj) hqi
    · simp only [dite_eq_right hi, dite_eq_right hj] at hqi hqj
      exact hij (Fin.ext (by omega))

lemma extSetup_active_prt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba))) :
    (extSetup nba).prt (extActiveIndex nba i)
      = (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i := by
  classical
  simp only [extSetup, extActiveIndex, dite_eq_left i.isLt]
  congr 1

lemma extSetup_buffer_prt [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (extSetup nba).prt (extBufferIndex nba) = rejectingStates nba := by
  classical
  simp only [extSetup, extBufferIndex,
    dite_eq_right (by omega : ¬ Fintype.card
      (ActiveSCC (Q := Q) (Symbol := Symbol) nba)
        < Fintype.card (ActiveSCC (Q := Q) (Symbol := Symbol) nba))]


/-- The extended active-first setup preserves all SCCs. -/
lemma extSetup_sccPreserving [Fintype Q] (nba : NA.Buchi Q Symbol) :
    SCCPreserving nba (extSetup nba) := by
  intro c
  by_cases h : RejectingSCC nba c
  · refine ⟨extBufferIndex nba, ?_⟩
    intro q hq
    rw [extSetup_buffer_prt]
    change RejectingSCC nba (q : NbaSCC nba)
    simpa [hq] using h
  · obtain ⟨i, hi⟩ := activeSCCSetup_covers (Q := Q) (Symbol := Symbol) nba c h
    refine ⟨extActiveIndex nba i, ?_⟩
    intro q hq
    simpa only [extSetup_active_prt nba i] using hi q hq

/-- An SCC-preserving setup manages every state. -/
lemma sccPreserving_U_eq_univ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hSCC : SCCPreserving nba σ) : Relocate.U σ = Set.univ := by
  rw [Relocate.U]
  ext q
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact ⟨i, hi q rfl⟩

end LeanNbadet.Determinize
