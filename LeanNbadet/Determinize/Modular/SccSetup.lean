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

lemma sccPreserving_coversNonRejecting (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (h : SCCPreserving nba σ) :
    CoversNonRejecting nba σ := by
  intro c _hc
  exact h c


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


/-- The active responsibilities cover exactly the non-rejecting SCC states. -/
lemma activeSCCSetup_prt_union [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (⋃ i, (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i)
      = {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)} := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact hi.1
  · intro hq
    obtain ⟨i, hi⟩ := activeSCCSetup_covers (Q := Q) (Symbol := Symbol) nba
      (q : NbaSCC nba) hq
    exact Set.mem_iUnion.mpr ⟨i, hi q rfl⟩


/-- Rejecting SCC states are not assigned to any active tuple. -/
lemma activeSCCSetup_not_mem_prt [Fintype Q] (nba : NA.Buchi Q Symbol) {q : Q}
    (hq : RejectingSCC nba (q : NbaSCC nba)) (i : Fin (activeSCCSetup
      (Q := Q) (Symbol := Symbol) nba).m) :
    q ∉ (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i := by
  intro hmem
  have hunion : q ∈ ⋃ i, (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i :=
    Set.mem_iUnion.mpr ⟨i, hmem⟩
  rw [activeSCCSetup_prt_union] at hunion
  exact hunion hq


/-- The unmanaged initial states of the active setup are exactly the initial
    rejecting-SCC states. -/
lemma activeSCCSetup_start_sdiff [Fintype Q] (nba : NA.Buchi Q Symbol) :
    nba.start \ ⋃ i, (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i
      = nba.start ∩ rejectingStates nba := by
  rw [activeSCCSetup_prt_union]
  ext q
  simp [rejectingStates]


/-- Every active responsibility is nonempty. -/
lemma activeSCCSetup_prt_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    ((activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i).Nonempty := by
  classical
  let c : {c : NbaSCC nba // ¬ RejectingSCC nba c} :=
    (Fintype.equivFin {c : NbaSCC nba // ¬ RejectingSCC nba c}).symm i
  obtain ⟨q, hq⟩ := Quot.exists_rep c.1
  have hq' : (Quot.mk _ q : NbaSCC nba) = c.1 := hq
  have hqprop : ¬ RejectingSCC nba (q : NbaSCC nba) := by
    change ¬ RejectingSCC nba (Quot.mk _ q)
    rw [hq']
    exact c.2
  refine ⟨q, hqprop, ?_⟩
  have hc : (⟨(q : NbaSCC nba), hqprop⟩ :
      {c : NbaSCC nba // ¬ RejectingSCC nba c}) = c := by
    apply Subtype.ext
    change (Quot.mk _ q : NbaSCC nba) = c.1
    exact hq
  rw [hc]
  exact Equiv.apply_symm_apply _ _


/-- The initial raw state of the rejecting-SCC plugin: active SCC tuples plus
    the initial rejecting states in the buffer. -/
noncomputable def activeRejectingInit [Fintype Q] (nba : NA.Buchi Q Symbol) :
    RawState Q (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) :=
  RawState.init (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba
    (activeSCCSetup (Q := Q) (Symbol := Symbol) nba)


lemma activeRejectingInit_store [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (activeRejectingInit (Q := Q) (Symbol := Symbol) nba).store
      = nba.start ∩ rejectingStates nba := by
  simp [activeRejectingInit, RawState.init, RawState.initFam, rejectingPlugin, rejectingStoreRule,
    activeSCCSetup_start_sdiff]


/-- The deterministic rule marks a rank green exactly when its pruned set
    contains an accepting state. -/
@[simp] lemma deterministicComponentRule_signals (nba : NA.Buchi Q Symbol)
    (pr : PruneResult Q) :
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).signals nba pr
      = ({r : ℕ | ∃ e ∈ pr.slice, e.r = r ∧ ∃ q ∈ e.s, q ∈ nba.accept}, pr.red) := rfl


/-- The breakpoint rule marks every surviving pruned rank green. -/
@[simp] lemma breakpointComponentRule_signals (nba : NA.Buchi Q Symbol)
    (pr : PruneResult Q) :
    (breakpointComponentRule (Q := Q) (Symbol := Symbol)).signals nba pr
      = ({r : ℕ | ∃ e ∈ pr.slice, e.r = r}, pr.red) := rfl


/-- The deterministic rule relocates exactly like the standard rule. -/
@[simp] lemma deterministicComponentRule_relocate {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).relocate c wrong incoming
        freshRank poolSize' hfresh hle hpoolFresh hin
      = standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin := rfl


/-- The breakpoint rule uses the standard relocation on the managed tuple. -/
@[simp] lemma breakpointComponentRule_relocate {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (breakpointComponentRule (Q := Q) (Symbol := Symbol)).relocate c wrong incoming
        freshRank poolSize' hfresh hle hpoolFresh hin
      = standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin := rfl


/-- The deterministic rule neither defers nor releases store states. -/
@[simp] lemma deterministicComponentRule_relocateStore {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).relocateStore c wrong
        incoming store freshRank poolSize' hfresh hle hpoolFresh hin
      = (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin,
          ∅, ∅) := rfl


/-- The breakpoint rule's store-aware relocation is `breakpointRelocateStore`. -/
@[simp] lemma breakpointComponentRule_relocateStore {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    (breakpointComponentRule (Q := Q) (Symbol := Symbol)).relocateStore c wrong
        incoming store freshRank poolSize' hfresh hle hpoolFresh hin
      = breakpointRelocateStore c wrong incoming store freshRank poolSize'
          hfresh hle hpoolFresh hin := rfl


/-- The rejecting states together with the active responsibilities cover all
    states. -/
lemma rejectingStates_union_activeSCCSetup [Fintype Q] (nba : NA.Buchi Q Symbol) :
    rejectingStates nba ∪ ⋃ i, (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i
      = univ := by
  rw [activeSCCSetup_prt_union]
  ext q
  by_cases h : RejectingSCC nba (q : NbaSCC nba)
  · simp [rejectingStates, h]
  · simp [rejectingStates, h]


/-- Set algebra for the rejecting-store relocation: states outside the
    managed union are rejecting, and deferred states stay rejecting. -/
lemma rejecting_reloc_store_subset {R U st Wi released deferred : Set Q}
    (hRU : R ∪ U = univ) (hdeferred : deferred ⊆ R) :
    (((st \ (st ∩ U)) ∪ (Wi \ U)) \ released) ∪ deferred ⊆ R := by
  intro q hq
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at hq
  rcases hq with ⟨hleft, _hreleased⟩ | hdeferred'
  · have hqRU : q ∈ R ∪ U := by
      rw [hRU]
      exact Set.mem_univ q
    rcases hleft with ⟨hst, hnotU⟩ | ⟨hWi, hnotU⟩
    · rcases hqRU with hR | hU
      · exact hR
      · exact absurd ⟨hst, hU⟩ hnotU
    · rcases hqRU with hR | hU
      · exact hR
      · exact absurd hU hnotU
  · exact hdeferred hdeferred'


/-- The rejecting plugin stores only rejecting states after every relocation. -/
lemma activeRejecting_relocState_store_subset [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (activeSCCSetup
      (Q := Q) (Symbol := Symbol) nba)) (x : Symbol) :
    (s.relocState (rejectingPlugin (Q := Q) (Symbol := Symbol)) nba x).store
      ⊆ rejectingStates nba := by
  classical
  have hRU := rejectingStates_union_activeSCCSetup (Q := Q) (Symbol := Symbol) nba
  intro q hq
  simp only [RawState.relocState, RawState.relocStoreOf, RawState.relocCompStore,
    RawState.relocCompStoreOf,
    RawState.stepStore, RawState.stepStoreOf, RawState.Wi, RawState.Snew,
    Relocate.U, rejectingPlugin, standardComponentRule, rejectingStoreRule] at hq ⊢
  exact rejecting_reloc_store_subset hRU (by simp) hq


/-- An active responsibility contains only non-rejecting SCC states. -/
lemma activeSCCSetup_prt_subset_nonrejecting [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i
      ⊆ {q : Q | ¬ RejectingSCC nba (q : NbaSCC nba)} := by
  intro q hq
  exact hq.1



/-- No state in a rejecting SCC is accepting. -/
lemma rejectingStates_not_mem_accept (nba : NA.Buchi Q Symbol) {q : Q}
    (hq : q ∈ rejectingStates nba) : q ∉ nba.accept := by
  have h : RejectingSCC nba (q : NbaSCC nba) := hq
  exact h q rfl



/-- An SCC is accepting when all its states are accepting. -/
def AcceptingSCC (nba : NA.Buchi Q Symbol) (c : NbaSCC nba) : Prop :=
  ∀ q : Q, (q : NbaSCC nba) = c → q ∈ nba.accept

/-- The states belonging to accepting SCCs. -/
def acceptingStates (nba : NA.Buchi Q Symbol) : Set Q :=
  {q : Q | AcceptingSCC nba (q : NbaSCC nba)}


lemma acceptingStates_subset_accept (nba : NA.Buchi Q Symbol) :
    acceptingStates nba ⊆ nba.accept := by
  intro q hq
  exact hq q rfl



/-- The rejecting-SCC setup uses no more tuples than the all-SCC setup. -/
lemma activeSCCSetup_m_le_sccSetup_m [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m ≤ (sccSetup nba).m := by
  classical
  simp only [activeSCCSetup, sccSetup]
  exact Fintype.card_subtype_le _


/-- If there are no rejecting SCCs, the active setup is SCC-preserving. -/
lemma activeSCCSetup_sccPreserving_of_no_rejecting [Fintype Q]
    (nba : NA.Buchi Q Symbol) (h : ∀ c : NbaSCC nba, ¬ RejectingSCC nba c) :
    SCCPreserving nba (activeSCCSetup (Q := Q) (Symbol := Symbol) nba) := by
  intro c
  exact activeSCCSetup_covers (Q := Q) (Symbol := Symbol) nba c (h c)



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
