/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.NbaToDpa
public import LeanNbadet.Determinize.Modular.SccSetup
public import LeanNbadetTests.StrategySanity

/-!
# Canonical optimized-dispatch coverage fixture

This module adds a small purpose-built finite Büchi automaton that exercises the
canonical optimized rule dispatch `heuristicKinds` used by
`sanityOptimizedDPA` / `nbaToDpaWithOptions`.  Its reachable part has three
multi-state SCCs branching from the initial state:

* an all-accepting, nondeterministic two-state SCC `{1, 2}`, which must select
  `.acceptingBreakpointRule`;
* a mixed accepting/non-accepting, `DeterministicOnIn` two-state SCC `{3, 4}`,
  which must select `.deterministicRule`;
* a rejecting two-state SCC `{5, 6}`, which lies in the canonical rejecting
  buffer and must select `.standardRule`.

The module proves kernel-checked dispatch assertions for the actual canonical
extending setup `extSetupE (totalizeStart fixture)` (not a hand-built setup):
the breakpoint and deterministic active responsibilities are identified and
`heuristicKinds` (equivalently the all-enabled `heuristicKindsWith`) is proved
to return the corresponding rules, while the rejecting buffer returns the
standard rule.  The both-off `noOptimizationOptions` controls are proved to
fall back to the standard rule on the target responsibilities and buffer.
These are existential/equality proofs over the noncomputable canonical SCC
setup, not computational evaluations of that setup.

For all three merge strategies under both optimized and both-off executable
dispatch, the module proves language preservation and records the outcomes on
two ultimately-periodic witnesses: an accepting word whose run enters and
alternates in the two-state breakpoint SCC, and a rejecting word whose run
enters and alternates in the rejecting SCC.  DPA accept/reject outcomes are
derived from language preservation; no DPA state counts or concrete encodings
are compared.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

/-! ## The dispatch-coverage fixture -/

/-- Transition relation of the dispatch-coverage NBA.  State `0` is the start
    and branches on `false` into the breakpoint SCC `{1, 2}` and the mixed
    deterministic SCC `{3, 4}`, while `true` enters the rejecting SCC `{5, 6}`.
    Every state has a transition for both letters. -/
def dispatchEdges : Finset (Fin 7 × Bool × Fin 7) :=
  {
    (0, false, 1), (0, false, 3), (0, true, 5),
    (1, false, 1), (1, false, 2), (1, true, 2),
    (2, false, 1), (2, true, 1), (2, true, 2),
    (3, false, 4), (3, true, 4),
    (4, false, 3), (4, true, 4),
    (5, false, 6), (5, true, 6),
    (6, false, 5), (6, true, 5)
  }

/-- Accepting states of the dispatch-coverage NBA: both states of the
    breakpoint SCC and the accepting state of the mixed deterministic SCC. -/
def dispatchAccept : Finset (Fin 7) := {1, 2, 3}

/-- The seven-state dispatch-coverage Büchi automaton. -/
def dispatchNBA : NA.Buchi (Fin 7) Bool where
  Tr q x q' := (q, x, q') ∈ dispatchEdges
  start := ↑({0} : Finset (Fin 7))
  accept := ↑dispatchAccept

/-- The target breakpoint SCC state set in the totalized automaton. -/
def dispatchBpStates : Set (Option (Fin 7)) := {some 1, some 2}

/-- The target mixed deterministic SCC state set in the totalized automaton. -/
def dispatchDetStates : Set (Option (Fin 7)) := {some 3, some 4}

/-- The target rejecting SCC state set in the totalized automaton. -/
def dispatchRejStates : Set (Option (Fin 7)) := {some 5, some 6}

/-- The dispatch-coverage NBA is total. -/
lemma dispatchNBA_total (q : Fin 7) (x : Bool) :
    ∃ q' : Fin 7, dispatchNBA.Tr q x q' := by
  fin_cases q <;> cases x <;> simp [dispatchNBA, dispatchEdges]

/-- The totalized dispatch fixture starts at `some 0`. -/
lemma dispatchTotalizeStart_start :
    (totalizeStart dispatchNBA).start = {some 0} := by
  simp [totalizeStart, Packaging.totalize, dispatchNBA]

/-- Membership in the totalized accepting set for lifted states. -/
lemma dispatchTotalizeStart_accept {q : Fin 7} :
    some q ∈ (totalizeStart dispatchNBA).accept ↔ q ∈ dispatchAccept := by
  simp [totalizeStart, Packaging.totalize, dispatchNBA]

/-- Transition relation of the totalized dispatch fixture.  Since the fixture is
    total and has a nonempty start, no lifted state transitions to `none`. -/
lemma dispatchTotalizeStart_Tr (a b : Option (Fin 7)) (x : Bool) :
    (totalizeStart dispatchNBA).Tr a x b ↔
      match a, b with
      | some q, some q' => (q, x, q') ∈ dispatchEdges
      | none, none => True
      | _, _ => False := by
  unfold totalizeStart
  have h : dispatchNBA.start.Nonempty := ⟨0, by simp [dispatchNBA]⟩
  rw [dite_eq_left h]
  change (Packaging.totalize dispatchNBA).Tr a x b ↔ _
  cases a with
  | none => cases b <;> simp [Packaging.totalize]
  | some q =>
    cases b with
    | none =>
      change (∀ q', ¬ dispatchNBA.Tr q x q') ↔ False
      constructor
      · intro hno
        obtain ⟨q', hq'⟩ := dispatchNBA_total q x
        exact absurd hq' (hno q')
      · intro hf
        exact hf.elim
    | some q' =>
      change dispatchNBA.Tr q x q' ↔ (q, x, q') ∈ dispatchEdges
      rfl

/-- Lifted-to-lifted transitions in the totalized fixture are the original
    edges. -/
lemma dispatchT_some_some_iff (q q' : Fin 7) (x : Bool) :
    (totalizeStart dispatchNBA).Tr (some q) x (some q') ↔
      (q, x, q') ∈ dispatchEdges := by
  simpa using dispatchTotalizeStart_Tr (some q) (some q') x

/-- No lifted state in the totalized fixture transitions to `none`. -/
lemma dispatchT_some_none_false (q : Fin 7) (x : Bool) :
    ¬ (totalizeStart dispatchNBA).Tr (some q) x none := by
  rw [dispatchTotalizeStart_Tr]
  simp

/-- The `none` sink only loops to itself. -/
lemma dispatchT_none_iff (b : Option (Fin 7)) (x : Bool) :
    (totalizeStart dispatchNBA).Tr none x b ↔ b = none := by
  cases b <;> simp [dispatchTotalizeStart_Tr]

/-- A path starting inside a forward-closed set stays inside it. -/
lemma dispatch_path_mem_of_closed {A : Type*} [Quiver A] {S : Set A}
    (hclosed : ∀ a ∈ S, ∀ b : A, (a ⟶ b) → b ∈ S) {a b : A}
    (p : Quiver.Path a b) (ha : a ∈ S) : b ∈ S := by
  induction p with
  | nil => exact ha
  | cons p e ih => exact hclosed _ ih _ e

/-- The breakpoint SCC state set `{some 1, some 2}` is forward closed. -/
lemma dispatchT_bp_closed :
    ∀ a ∈ dispatchBpStates, ∀ b : Option (Fin 7),
      (nbaQuiver (totalizeStart dispatchNBA)).Hom a b → b ∈ dispatchBpStates := by
  intro a ha b e
  rcases ha with rfl | rfl
  · cases b with
    | none => exact absurd e.property (dispatchT_some_none_false 1 e.val)
    | some q' =>
      have h := (dispatchT_some_some_iff 1 q' e.val).mp e.property
      cases hx : e.val <;> fin_cases q' <;>
        simp [dispatchEdges, hx, dispatchBpStates] at h ⊢
  · cases b with
    | none => exact absurd e.property (dispatchT_some_none_false 2 e.val)
    | some q' =>
      have h := (dispatchT_some_some_iff 2 q' e.val).mp e.property
      cases hx : e.val <;> fin_cases q' <;>
        simp [dispatchEdges, hx, dispatchBpStates] at h ⊢

/-- The mixed deterministic SCC state set `{some 3, some 4}` is forward closed. -/
lemma dispatchT_det_closed :
    ∀ a ∈ dispatchDetStates, ∀ b : Option (Fin 7),
      (nbaQuiver (totalizeStart dispatchNBA)).Hom a b → b ∈ dispatchDetStates := by
  intro a ha b e
  rcases ha with rfl | rfl
  · cases b with
    | none => exact absurd e.property (dispatchT_some_none_false 3 e.val)
    | some q' =>
      have h := (dispatchT_some_some_iff 3 q' e.val).mp e.property
      cases hx : e.val <;> fin_cases q' <;>
        simp [dispatchEdges, hx, dispatchDetStates] at h ⊢
  · cases b with
    | none => exact absurd e.property (dispatchT_some_none_false 4 e.val)
    | some q' =>
      have h := (dispatchT_some_some_iff 4 q' e.val).mp e.property
      cases hx : e.val <;> fin_cases q' <;>
        simp [dispatchEdges, hx, dispatchDetStates] at h ⊢

/-- The rejecting SCC state set `{some 5, some 6}` is forward closed. -/
lemma dispatchT_rej_closed :
    ∀ a ∈ dispatchRejStates, ∀ b : Option (Fin 7),
      (nbaQuiver (totalizeStart dispatchNBA)).Hom a b → b ∈ dispatchRejStates := by
  intro a ha b e
  rcases ha with rfl | rfl
  · cases b with
    | none => exact absurd e.property (dispatchT_some_none_false 5 e.val)
    | some q' =>
      have h := (dispatchT_some_some_iff 5 q' e.val).mp e.property
      cases hx : e.val <;> fin_cases q' <;>
        simp [dispatchEdges, hx, dispatchRejStates] at h ⊢
  · cases b with
    | none => exact absurd e.property (dispatchT_some_none_false 6 e.val)
    | some q' =>
      have h := (dispatchT_some_some_iff 6 q' e.val).mp e.property
      cases hx : e.val <;> fin_cases q' <;>
        simp [dispatchEdges, hx, dispatchRejStates] at h ⊢

/-- A single transition yields a path between its endpoints in the NBA quiver. -/
lemma dispatchHomPath {A : Type*} [Quiver A] {a b : A} (e : a ⟶ b) :
    Nonempty (Quiver.Path a b) :=
  ⟨Quiver.Path.nil.cons e⟩

/-- The breakpoint SCC of `some 1` consists exactly of `some 1` and `some 2`. -/
lemma dispatchScc_bp_iff (q : Option (Fin 7)) :
    (q : NbaSCC (totalizeStart dispatchNBA)) =
        ((some 1 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) ↔
      q = some 1 ∨ q = some 2 := by
  constructor
  · intro hq
    obtain ⟨p, _⟩ := @Quiver.exists_path_of_stronglyConnectedComponent_eq
      (Option (Fin 7)) (nbaQuiver (totalizeStart dispatchNBA))
      (some (1 : Fin 7)) q hq.symm
    have hmem : (some (1 : Fin 7) : Option (Fin 7)) ∈ dispatchBpStates := by
      simp [dispatchBpStates]
    have hqmem : q ∈ dispatchBpStates :=
      @dispatch_path_mem_of_closed (Option (Fin 7))
        (nbaQuiver (totalizeStart dispatchNBA)) dispatchBpStates
        dispatchT_bp_closed (some (1 : Fin 7)) q p.some hmem
    simpa [dispatchBpStates] using hqmem
  · rintro (rfl | rfl)
    · rfl
    · have h12 : (totalizeStart dispatchNBA).Tr (some (1 : Fin 7)) false
          (some (2 : Fin 7)) :=
        (dispatchT_some_some_iff 1 2 false).mpr (by simp [dispatchEdges])
      have h21 : (totalizeStart dispatchNBA).Tr (some (2 : Fin 7)) false
          (some (1 : Fin 7)) :=
        (dispatchT_some_some_iff 2 1 false).mpr (by simp [dispatchEdges])
      have hp12 : Nonempty (@Quiver.Path (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA))
          (some (1 : Fin 7)) (some (2 : Fin 7))) :=
        @dispatchHomPath (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA)) _ _ ⟨false, h12⟩
      have hp21 : Nonempty (@Quiver.Path (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA))
          (some (2 : Fin 7)) (some (1 : Fin 7))) :=
        @dispatchHomPath (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA)) _ _ ⟨false, h21⟩
      exact @Quiver.stronglyConnectedComponent_eq_of_path (Option (Fin 7))
        (nbaQuiver (totalizeStart dispatchNBA))
        (some (2 : Fin 7)) (some (1 : Fin 7)) hp21 hp12

/-- The mixed deterministic SCC of `some 3` consists exactly of `some 3` and
    `some 4`. -/
lemma dispatchScc_det_iff (q : Option (Fin 7)) :
    (q : NbaSCC (totalizeStart dispatchNBA)) =
        ((some 3 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) ↔
      q = some 3 ∨ q = some 4 := by
  constructor
  · intro hq
    obtain ⟨p, _⟩ := @Quiver.exists_path_of_stronglyConnectedComponent_eq
      (Option (Fin 7)) (nbaQuiver (totalizeStart dispatchNBA))
      (some (3 : Fin 7)) q hq.symm
    have hmem : (some (3 : Fin 7) : Option (Fin 7)) ∈ dispatchDetStates := by
      simp [dispatchDetStates]
    have hqmem : q ∈ dispatchDetStates :=
      @dispatch_path_mem_of_closed (Option (Fin 7))
        (nbaQuiver (totalizeStart dispatchNBA)) dispatchDetStates
        dispatchT_det_closed (some (3 : Fin 7)) q p.some hmem
    simpa [dispatchDetStates] using hqmem
  · rintro (rfl | rfl)
    · rfl
    · have h34 : (totalizeStart dispatchNBA).Tr (some (3 : Fin 7)) false
          (some (4 : Fin 7)) :=
        (dispatchT_some_some_iff 3 4 false).mpr (by simp [dispatchEdges])
      have h43 : (totalizeStart dispatchNBA).Tr (some (4 : Fin 7)) false
          (some (3 : Fin 7)) :=
        (dispatchT_some_some_iff 4 3 false).mpr (by simp [dispatchEdges])
      have hp34 : Nonempty (@Quiver.Path (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA))
          (some (3 : Fin 7)) (some (4 : Fin 7))) :=
        @dispatchHomPath (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA)) _ _ ⟨false, h34⟩
      have hp43 : Nonempty (@Quiver.Path (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA))
          (some (4 : Fin 7)) (some (3 : Fin 7))) :=
        @dispatchHomPath (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA)) _ _ ⟨false, h43⟩
      exact @Quiver.stronglyConnectedComponent_eq_of_path (Option (Fin 7))
        (nbaQuiver (totalizeStart dispatchNBA))
        (some (4 : Fin 7)) (some (3 : Fin 7)) hp43 hp34

/-- The rejecting SCC of `some 5` consists exactly of `some 5` and `some 6`. -/
lemma dispatchScc_rej_iff (q : Option (Fin 7)) :
    (q : NbaSCC (totalizeStart dispatchNBA)) =
        ((some 5 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) ↔
      q = some 5 ∨ q = some 6 := by
  constructor
  · intro hq
    obtain ⟨p, _⟩ := @Quiver.exists_path_of_stronglyConnectedComponent_eq
      (Option (Fin 7)) (nbaQuiver (totalizeStart dispatchNBA))
      (some (5 : Fin 7)) q hq.symm
    have hmem : (some (5 : Fin 7) : Option (Fin 7)) ∈ dispatchRejStates := by
      simp [dispatchRejStates]
    have hqmem : q ∈ dispatchRejStates :=
      @dispatch_path_mem_of_closed (Option (Fin 7))
        (nbaQuiver (totalizeStart dispatchNBA)) dispatchRejStates
        dispatchT_rej_closed (some (5 : Fin 7)) q p.some hmem
    simpa [dispatchRejStates] using hqmem
  · rintro (rfl | rfl)
    · rfl
    · have h56 : (totalizeStart dispatchNBA).Tr (some (5 : Fin 7)) false
          (some (6 : Fin 7)) :=
        (dispatchT_some_some_iff 5 6 false).mpr (by simp [dispatchEdges])
      have h65 : (totalizeStart dispatchNBA).Tr (some (6 : Fin 7)) false
          (some (5 : Fin 7)) :=
        (dispatchT_some_some_iff 6 5 false).mpr (by simp [dispatchEdges])
      have hp56 : Nonempty (@Quiver.Path (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA))
          (some (5 : Fin 7)) (some (6 : Fin 7))) :=
        @dispatchHomPath (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA)) _ _ ⟨false, h56⟩
      have hp65 : Nonempty (@Quiver.Path (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA))
          (some (6 : Fin 7)) (some (5 : Fin 7))) :=
        @dispatchHomPath (Option (Fin 7))
          (nbaQuiver (totalizeStart dispatchNBA)) _ _ ⟨false, h65⟩
      exact @Quiver.stronglyConnectedComponent_eq_of_path (Option (Fin 7))
        (nbaQuiver (totalizeStart dispatchNBA))
        (some (6 : Fin 7)) (some (5 : Fin 7)) hp65 hp56

/-- The breakpoint SCC is nondeterministic: `some 1` has two distinct `false`
    successors inside `{some 1, some 2}`. -/
lemma dispatchBp_not_deterministic :
    ¬ DeterministicOnIn (totalizeStart dispatchNBA) dispatchBpStates := by
  intro hdet
  have h1 : (totalizeStart dispatchNBA).Tr (some (1 : Fin 7)) false
      (some (1 : Fin 7)) :=
    (dispatchT_some_some_iff 1 1 false).mpr (by simp [dispatchEdges])
  have h2 : (totalizeStart dispatchNBA).Tr (some (1 : Fin 7)) false
      (some (2 : Fin 7)) :=
    (dispatchT_some_some_iff 1 2 false).mpr (by simp [dispatchEdges])
  have heq : (some (1 : Fin 7) : Option (Fin 7)) = some (2 : Fin 7) :=
    hdet (some (1 : Fin 7)) (by simp [dispatchBpStates]) false
      (some (1 : Fin 7)) (some (2 : Fin 7))
      (by simp [dispatchBpStates]) (by simp [dispatchBpStates]) h1 h2
  simp at heq

/-- The mixed SCC `{some 3, some 4}` is deterministic in the `DeterministicOnIn`
    sense for the totalized fixture. -/
lemma dispatchDet_deterministic :
    DeterministicOnIn (totalizeStart dispatchNBA) dispatchDetStates := by
  intro q hq x q1 q2 hq1 hq2 h1 h2
  simp only [dispatchDetStates, Set.mem_insert_iff, Set.mem_singleton_iff] at hq hq1 hq2
  rcases hq with rfl | rfl <;> rcases hq1 with rfl | rfl <;>
    rcases hq2 with rfl | rfl <;> cases x <;>
    simp [dispatchT_some_some_iff, dispatchEdges] at h1 h2 ⊢

/-- Every state of the breakpoint SCC is accepting. -/
lemma dispatchBp_subset_accept :
    dispatchBpStates ⊆ (totalizeStart dispatchNBA).accept := by
  intro q hq
  simp only [dispatchBpStates, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl <;>
    simp [dispatchTotalizeStart_accept, dispatchAccept]

/-- The mixed deterministic SCC is not all-accepting: `some 4` is rejecting. -/
lemma dispatchDet_not_subset_accept :
    ¬ dispatchDetStates ⊆ (totalizeStart dispatchNBA).accept := by
  intro hsub
  have h4 : (some (4 : Fin 7) : Option (Fin 7)) ∈
      (totalizeStart dispatchNBA).accept :=
    hsub (by simp [dispatchDetStates])
  have h4' : (4 : Fin 7) ∈ dispatchAccept :=
    dispatchTotalizeStart_accept.mp h4
  simp [dispatchAccept] at h4'

/-- The breakpoint SCC is non-rejecting. -/
lemma dispatchScc_bp_not_rejecting :
    ¬ RejectingSCC (totalizeStart dispatchNBA)
      ((some 1 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) := by
  intro hrej
  exact hrej (some (1 : Fin 7)) rfl
    (by simp [dispatchTotalizeStart_accept, dispatchAccept])

/-- The mixed deterministic SCC is non-rejecting (it contains accepting
    `some 3`). -/
lemma dispatchScc_det_not_rejecting :
    ¬ RejectingSCC (totalizeStart dispatchNBA)
      ((some 3 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) := by
  intro hrej
  exact hrej (some (3 : Fin 7)) rfl
    (by simp [dispatchTotalizeStart_accept, dispatchAccept])

/-- The rejecting SCC `{some 5, some 6}` is rejecting: it contains no accepting
    state. -/
lemma dispatchScc_rej_rejecting :
    RejectingSCC (totalizeStart dispatchNBA)
      ((some 5 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) := by
  intro q hq hacc
  have hqmem : q = some 5 ∨ q = some 6 :=
    (dispatchScc_rej_iff q).mp hq
  rcases hqmem with rfl | rfl <;>
    simp [dispatchTotalizeStart_accept, dispatchAccept] at hacc

/-- The SCC selected by an active index of `activeSCCSetup` (noncomputable via
    the classical finite enumeration). -/
noncomputable def dispatchActiveSccAt {Q Symbol : Type*} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) : NbaSCC nba := by
  classical
  exact ((Fintype.equivFin (ActiveSCC nba)).symm i).val

/-- Each active responsibility of `activeSCCSetup` is exactly the state set of
    one non-rejecting SCC (the SCC indexed by `Fintype.equivFin`). -/
lemma dispatchActiveSccSetup_prt_eq {Q Symbol : Type*} [Fintype Q]
    (nba : NA.Buchi Q Symbol)
    (i : Fin (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).m) :
    (activeSCCSetup (Q := Q) (Symbol := Symbol) nba).prt i =
      {q : Q | (q : NbaSCC nba) = dispatchActiveSccAt nba i} := by
  classical
  ext q
  unfold dispatchActiveSccAt
  change (∃ h : ¬ RejectingSCC nba (q : NbaSCC nba),
      (Fintype.equivFin (ActiveSCC nba)) ⟨(q : NbaSCC nba), h⟩ = i) ↔
    (q : NbaSCC nba) = ((Fintype.equivFin (ActiveSCC nba)).symm i).val
  constructor
  · rintro ⟨h, he⟩
    have hsymm : (⟨(q : NbaSCC nba), h⟩ : ActiveSCC nba) =
        (Fintype.equivFin (ActiveSCC nba)).symm i := by
      have := congrArg (Fintype.equivFin (ActiveSCC nba)).symm he
      simpa using this
    exact congrArg Subtype.val hsymm
  · intro hq
    have hproof : ¬ RejectingSCC nba (q : NbaSCC nba) := by
      rw [hq]
      exact ((Fintype.equivFin (ActiveSCC nba)).symm i).property
    refine ⟨hproof, ?_⟩
    let a : ActiveSCC nba := ⟨(q : NbaSCC nba), hproof⟩
    change (Fintype.equivFin (ActiveSCC nba)) a = i
    have ha : a = (Fintype.equivFin (ActiveSCC nba)).symm i := Subtype.ext hq
    rw [ha]
    exact (Fintype.equivFin (ActiveSCC nba)).apply_symm_apply i

/-- The executable extended setup has the same responsibility sets as the
    abstract extended setup. -/
lemma dispatchExtSetupE_toSetup_prt_eq {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (j : Fin (extSetupE nba).m) :
    (extSetupE nba).toSetup.prt j = (extSetup nba).prt j := by
  rw [SetupE.toSetup_prt]
  ext q
  simp [extSetupE]

/-- The executable buffer index has the same numeric value as the abstract
    extended buffer index. -/
lemma dispatchHeuristicBufferE_val {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    (heuristicBufferE nba).val = (extBufferIndex nba).val := by
  simpa [heuristicBufferE] using
    (Fin.val_cast (congrArg ModularSetup.m (extSetupE_toSetup nba).symm)
      (extBufferIndex nba))

/-- The executable buffer tuple is exactly the abstract rejecting-state
    buffer. -/
lemma dispatchHeuristicBufferE_prt {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    (extSetupE nba).toSetup.prt (heuristicBufferE nba) = rejectingStates nba := by
  let j : Fin (extSetupE nba).m := heuristicBufferE nba
  have hj : j = heuristicBufferE nba := rfl
  change (extSetupE nba).toSetup.prt j = rejectingStates nba
  rw [dispatchExtSetupE_toSetup_prt_eq]
  have hfin : j = extBufferIndex nba := by
    apply Fin.ext
    exact dispatchHeuristicBufferE_val nba
  rw [hfin, extSetup_buffer_prt]

/-- A non-rejecting SCC with known exact state set appears as an active
    responsibility of the canonical executable extended setup. -/
lemma dispatchExistsExtActivePrt {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (anchor : Q) (S : Set Q)
    (hclass : ∀ q : Q, (q : NbaSCC nba) = (anchor : NbaSCC nba) ↔ q ∈ S)
    (hnonrej : ¬ RejectingSCC nba (anchor : NbaSCC nba)) :
    ∃ j : Fin (extSetupE nba).m, (extSetupE nba).toSetup.prt j = S := by
  obtain ⟨i, hi⟩ := activeSCCSetup_covers nba (anchor : NbaSCC nba) hnonrej
  have hanchorAct : anchor ∈ (activeSCCSetup nba).prt i := hi anchor rfl
  have hanchorScc : (anchor : NbaSCC nba) = dispatchActiveSccAt nba i := by
    have hset := dispatchActiveSccSetup_prt_eq nba i
    have h' := hanchorAct
    rw [hset] at h'
    exact h'
  have hprtAct : (activeSCCSetup nba).prt i = S := by
    ext q
    constructor
    · intro hq
      have hqScc : (q : NbaSCC nba) = dispatchActiveSccAt nba i := by
        have hset := dispatchActiveSccSetup_prt_eq nba i
        have h' := hq
        rw [hset] at h'
        exact h'
      exact (hclass q).mp (hqScc.trans hanchorScc.symm)
    · intro hqS
      exact hi q ((hclass q).mpr hqS)
  let j0 : Fin (extSetup nba).m := extActiveIndex nba i
  have hprtExt : (extSetup nba).prt j0 = S :=
    (extSetup_active_prt nba i).trans hprtAct
  let jE : Fin (extSetupE nba).m := j0
  refine ⟨jE, ?_⟩
  rw [dispatchExtSetupE_toSetup_prt_eq]
  exact hprtExt

/-- A non-buffer deterministic responsibility gets the deterministic rule from
    the canonical `heuristicKinds` dispatch. -/
lemma dispatchHeuristicKinds_of_det {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (j : Fin (extSetupE nba).m)
    (hb : (j : ℕ) ≠ (heuristicBufferE nba).val)
    (hd : DeterministicOnIn nba ((extSetupE nba).toSetup.prt j)) :
    heuristicKinds nba j = .deterministicRule := by
  unfold heuristicKinds
  simp only [hb, ite_false]
  have hd' : DeterministicOnIn nba ((extSetupE nba).prtE j : Set Q) := by
    simpa using hd
  simp [hd']

/-- A non-buffer, nondeterministic, all-accepting responsibility gets the
    accepting-breakpoint rule from the canonical `heuristicKinds` dispatch. -/
lemma dispatchHeuristicKinds_of_acc {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (j : Fin (extSetupE nba).m)
    (hb : (j : ℕ) ≠ (heuristicBufferE nba).val)
    (hd : ¬ DeterministicOnIn nba ((extSetupE nba).toSetup.prt j))
    (ha : (extSetupE nba).toSetup.prt j ⊆ nba.accept) :
    heuristicKinds nba j = .acceptingBreakpointRule := by
  unfold heuristicKinds
  simp only [hb, ite_false]
  have hd' : ¬ DeterministicOnIn nba ((extSetupE nba).prtE j : Set Q) := by
    simpa using hd
  have ha' : ((extSetupE nba).prtE j : Set Q) ⊆ nba.accept := by
    simpa using ha
  simp [hd', ha']

/-- The rejecting buffer responsibility always gets the standard rule from the
    canonical `heuristicKinds` dispatch. -/
lemma dispatchHeuristicKinds_buffer {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    heuristicKinds nba (heuristicBufferE nba) = .standardRule := by
  unfold heuristicKinds
  simp [heuristicBufferE]

/-- With both heuristic toggles disabled, `heuristicKindsWith` selects the
    standard rule on every responsibility. -/
lemma dispatchHeuristicKindsWith_noOpt {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) (j : Fin (extSetupE nba).m) :
    heuristicKindsWith nba noOptimizationOptions j = .standardRule := by
  unfold heuristicKindsWith noOptimizationOptions
  simp

/-! ## Canonical optimized dispatch assertions -/

/-- The canonical optimized dispatch selects `.acceptingBreakpointRule` on the
    actual `extSetupE (totalizeStart dispatchNBA)` responsibility carrying the
    two-state nondeterministic all-accepting SCC `{some 1, some 2}`. -/
theorem dispatch_breakpointRule_selected :
    ∃ j : Fin (extSetupE (totalizeStart dispatchNBA)).m,
      (extSetupE (totalizeStart dispatchNBA)).toSetup.prt j = dispatchBpStates ∧
      ((extSetupE (totalizeStart dispatchNBA)).prtE j).card = 2 ∧
      ¬ DeterministicOnIn (totalizeStart dispatchNBA)
        ((extSetupE (totalizeStart dispatchNBA)).toSetup.prt j) ∧
      (extSetupE (totalizeStart dispatchNBA)).toSetup.prt j ⊆
        (totalizeStart dispatchNBA).accept ∧
      heuristicKinds (totalizeStart dispatchNBA) j = .acceptingBreakpointRule := by
  let T := totalizeStart dispatchNBA
  obtain ⟨j, hj⟩ := dispatchExistsExtActivePrt T (some (1 : Fin 7))
    dispatchBpStates
    (by intro q; simpa [dispatchBpStates] using dispatchScc_bp_iff q)
    dispatchScc_bp_not_rejecting
  have hcard : ((extSetupE T).prtE j).card = 2 := by
    have hfin : (extSetupE T).prtE j = {some (1 : Fin 7), some (2 : Fin 7)} := by
      ext q
      have hq := Set.ext_iff.mp hj q
      simpa [dispatchBpStates, SetupE.toSetup_prt] using hq
    rw [hfin]
    decide
  have hnd : ¬ DeterministicOnIn T ((extSetupE T).toSetup.prt j) := by
    rw [hj]
    exact dispatchBp_not_deterministic
  have hacc : (extSetupE T).toSetup.prt j ⊆ T.accept := by
    rw [hj]
    exact dispatchBp_subset_accept
  have hb : (j : ℕ) ≠ (heuristicBufferE T).val := by
    intro hjeq
    have hjeqFin : j = (heuristicBufferE T : Fin (extSetupE T).m) := Fin.ext hjeq
    have hbuffer : (extSetupE T).toSetup.prt j = rejectingStates T := by
      rw [hjeqFin]
      exact dispatchHeuristicBufferE_prt T
    have h1 : (some (1 : Fin 7) : Option (Fin 7)) ∈ dispatchBpStates := by
      simp [dispatchBpStates]
    rw [← hj, hbuffer] at h1
    exact dispatchScc_bp_not_rejecting h1
  exact ⟨j, hj, hcard, hnd, hacc,
    dispatchHeuristicKinds_of_acc T j hb hnd hacc⟩

/-- The canonical optimized dispatch selects `.deterministicRule` on the actual
    `extSetupE (totalizeStart dispatchNBA)` responsibility carrying the
    two-state mixed deterministic SCC `{some 3, some 4}`. -/
theorem dispatch_deterministicRule_selected :
    ∃ j : Fin (extSetupE (totalizeStart dispatchNBA)).m,
      (extSetupE (totalizeStart dispatchNBA)).toSetup.prt j = dispatchDetStates ∧
      ((extSetupE (totalizeStart dispatchNBA)).prtE j).card = 2 ∧
      DeterministicOnIn (totalizeStart dispatchNBA)
        ((extSetupE (totalizeStart dispatchNBA)).toSetup.prt j) ∧
      ¬ ((extSetupE (totalizeStart dispatchNBA)).toSetup.prt j ⊆
        (totalizeStart dispatchNBA).accept) ∧
      heuristicKinds (totalizeStart dispatchNBA) j = .deterministicRule := by
  let T := totalizeStart dispatchNBA
  obtain ⟨j, hj⟩ := dispatchExistsExtActivePrt T (some (3 : Fin 7))
    dispatchDetStates
    (by intro q; simpa [dispatchDetStates] using dispatchScc_det_iff q)
    dispatchScc_det_not_rejecting
  have hcard : ((extSetupE T).prtE j).card = 2 := by
    have hfin : (extSetupE T).prtE j = {some (3 : Fin 7), some (4 : Fin 7)} := by
      ext q
      have hq := Set.ext_iff.mp hj q
      simpa [dispatchDetStates, SetupE.toSetup_prt] using hq
    rw [hfin]
    decide
  have hdet : DeterministicOnIn T ((extSetupE T).toSetup.prt j) := by
    rw [hj]
    exact dispatchDet_deterministic
  have hnotacc : ¬ ((extSetupE T).toSetup.prt j ⊆ T.accept) := by
    rw [hj]
    exact dispatchDet_not_subset_accept
  have hb : (j : ℕ) ≠ (heuristicBufferE T).val := by
    intro hjeq
    have hjeqFin : j = (heuristicBufferE T : Fin (extSetupE T).m) := Fin.ext hjeq
    have hbuffer : (extSetupE T).toSetup.prt j = rejectingStates T := by
      rw [hjeqFin]
      exact dispatchHeuristicBufferE_prt T
    have h3 : (some (3 : Fin 7) : Option (Fin 7)) ∈ dispatchDetStates := by
      simp [dispatchDetStates]
    rw [← hj, hbuffer] at h3
    exact dispatchScc_det_not_rejecting h3
  exact ⟨j, hj, hcard, hdet, hnotacc,
    dispatchHeuristicKinds_of_det T j hb hdet⟩

/-- The canonical rejecting buffer responsibility of
    `extSetupE (totalizeStart dispatchNBA)` contains the multi-state rejecting
    SCC `{some 5, some 6}` and always selects `.standardRule`. -/
theorem dispatch_rejectingBuffer_standard :
    (extSetupE (totalizeStart dispatchNBA)).toSetup.prt
        (heuristicBufferE (totalizeStart dispatchNBA)) =
      rejectingStates (totalizeStart dispatchNBA) ∧
      (some (5 : Fin 7) : Option (Fin 7)) ∈
        (extSetupE (totalizeStart dispatchNBA)).toSetup.prt
          (heuristicBufferE (totalizeStart dispatchNBA)) ∧
      (some (6 : Fin 7) : Option (Fin 7)) ∈
        (extSetupE (totalizeStart dispatchNBA)).toSetup.prt
          (heuristicBufferE (totalizeStart dispatchNBA)) ∧
      RejectingSCC (totalizeStart dispatchNBA)
        ((some 5 : Option (Fin 7)) : NbaSCC (totalizeStart dispatchNBA)) ∧
      2 ≤ ((extSetupE (totalizeStart dispatchNBA)).prtE
        (heuristicBufferE (totalizeStart dispatchNBA))).card ∧
      heuristicKinds (totalizeStart dispatchNBA)
          (heuristicBufferE (totalizeStart dispatchNBA)) = .standardRule := by
  let T := totalizeStart dispatchNBA
  have hbuf : (extSetupE T).toSetup.prt (heuristicBufferE T) = rejectingStates T :=
    dispatchHeuristicBufferE_prt T
  have h5 : (some (5 : Fin 7) : Option (Fin 7)) ∈
      (extSetupE T).toSetup.prt (heuristicBufferE T) := by
    rw [hbuf]
    exact dispatchScc_rej_rejecting
  have h6rej : RejectingSCC T ((some 6 : Option (Fin 7)) : NbaSCC T) := by
    intro q hq
    apply dispatchScc_rej_rejecting q
    rw [hq]
    exact (dispatchScc_rej_iff (some (6 : Fin 7))).mpr (Or.inr rfl)
  have h6 : (some (6 : Fin 7) : Option (Fin 7)) ∈
      (extSetupE T).toSetup.prt (heuristicBufferE T) := by
    rw [hbuf]
    exact h6rej
  have h5E : (some (5 : Fin 7) : Option (Fin 7)) ∈
      (extSetupE T).prtE (heuristicBufferE T) := h5
  have h6E : (some (6 : Fin 7) : Option (Fin 7)) ∈
      (extSetupE T).prtE (heuristicBufferE T) := h6
  have hcard2 : 2 ≤ ((extSetupE T).prtE (heuristicBufferE T)).card := by
    have hsub : ({some (5 : Fin 7), some (6 : Fin 7)} : Finset (Option (Fin 7)))
        ⊆ (extSetupE T).prtE (heuristicBufferE T) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact h5E
      · exact h6E
    have hc := Finset.card_le_card hsub
    have hc2 : ({some (5 : Fin 7), some (6 : Fin 7)} :
        Finset (Option (Fin 7))).card = 2 := by decide
    omega
  exact ⟨hbuf, h5, h6, dispatchScc_rej_rejecting, hcard2,
    dispatchHeuristicKinds_buffer T⟩

/-- With both optional heuristics disabled via `noOptimizationOptions`, the
    breakpoint-SCC and deterministic-SCC responsibilities both fall back to the
    standard rule, and the rejecting buffer stays standard. -/
theorem dispatch_noOptimization_fallback :
    ∃ jbp jdet : Fin (extSetupE (totalizeStart dispatchNBA)).m,
      (extSetupE (totalizeStart dispatchNBA)).toSetup.prt jbp = dispatchBpStates ∧
      (extSetupE (totalizeStart dispatchNBA)).toSetup.prt jdet = dispatchDetStates ∧
      jbp ≠ jdet ∧
      heuristicKindsWith (totalizeStart dispatchNBA) noOptimizationOptions jbp =
        .standardRule ∧
      heuristicKindsWith (totalizeStart dispatchNBA) noOptimizationOptions jdet =
        .standardRule ∧
      heuristicKindsWith (totalizeStart dispatchNBA) noOptimizationOptions
          (heuristicBufferE (totalizeStart dispatchNBA)) = .standardRule := by
  let T := totalizeStart dispatchNBA
  obtain ⟨jbp, hbp⟩ := dispatchExistsExtActivePrt T (some (1 : Fin 7))
    dispatchBpStates
    (by intro q; simpa [dispatchBpStates] using dispatchScc_bp_iff q)
    dispatchScc_bp_not_rejecting
  obtain ⟨jdet, hdet⟩ := dispatchExistsExtActivePrt T (some (3 : Fin 7))
    dispatchDetStates
    (by intro q; simpa [dispatchDetStates] using dispatchScc_det_iff q)
    dispatchScc_det_not_rejecting
  have hne : jbp ≠ jdet := by
    intro h
    have h1 : (some (1 : Fin 7) : Option (Fin 7)) ∈
        (extSetupE T).toSetup.prt jbp := by
      rw [hbp]
      simp [dispatchBpStates]
    rw [h, hdet] at h1
    simp [dispatchDetStates] at h1
  exact ⟨jbp, jdet, hbp, hdet, hne,
    dispatchHeuristicKindsWith_noOpt T jbp,
    dispatchHeuristicKindsWith_noOpt T jdet,
    dispatchHeuristicKindsWith_noOpt T (heuristicBufferE T)⟩

/-- Both heuristic toggles enabled. -/
def allOptimizationOptions : HeuristicOptions where
  useBreakpointOptimization := true
  useDeterministicSCCOptimization := true

/-- The all-enabled option dispatch is exactly the canonical optimized
    `heuristicKinds` dispatch. -/
lemma dispatchHeuristicKindsWith_all {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    heuristicKindsWith nba allOptimizationOptions = heuristicKinds nba := by
  funext j
  unfold heuristicKindsWith heuristicKinds allOptimizationOptions
  by_cases hb : (j : ℕ) = (heuristicBufferE nba).val
  · simp [hb]
  · have hb' : ¬ ((j : ℕ) = (heuristicBufferE nba).val) := hb
    by_cases hd : DeterministicOnIn nba ((extSetupE nba).toSetup.prt j)
    · have hd' : DeterministicOnIn nba ((extSetupE nba).prtE j : Set Q) := by
        simpa using hd
      simp [hb', hd']
    · have hd' : ¬ DeterministicOnIn nba ((extSetupE nba).prtE j : Set Q) := by
        simpa using hd
      by_cases ha : (extSetupE nba).toSetup.prt j ⊆ nba.accept
      · have ha' : ((extSetupE nba).prtE j : Set Q) ⊆ nba.accept := by
          simpa using ha
        simp [hb', hd', ha']
      · have ha' : ¬ (((extSetupE nba).prtE j : Set Q) ⊆ nba.accept) := by
          simpa using ha
        simp [hb', hd', ha']

/-! ## Ultimately-periodic witness words -/

/-- An ultimately-periodic accepting word: `false, false, true, false, true,
    ...`.  Its breakpoint run enters `some 1` and then alternates between the
    two states of the optimized breakpoint SCC `{some 1, some 2}`. -/
def dispatchAcceptWord : ωSequence Bool :=
  ⟨fun n => if n = 0 then false else n % 2 = 0⟩

/-- Witness run of `dispatchNBA` on `dispatchAcceptWord`. -/
def dispatchAcceptRun : ωSequence (Fin 7) :=
  ⟨fun n => if n = 0 then 0 else if n = 1 then 1
    else if n % 2 = 0 then 2 else 1⟩

/-- An ultimately-periodic rejecting word: `true, false, false, ...`.  Its run
    enters the rejecting SCC `{some 5, some 6}` at the first step and then
    alternates there forever. -/
def dispatchRejectWord : ωSequence Bool :=
  ⟨fun n => n = 0⟩

/-- The run of `dispatchNBA` on `dispatchRejectWord`. -/
def dispatchRejectRun : ωSequence (Fin 7) :=
  ⟨fun n => if n = 0 then 0 else if n % 2 = 1 then 5 else 6⟩

/-- `dispatchNBA` accepts the ultimately-periodic word `dispatchAcceptWord`. -/
theorem dispatchNBA_accepts_acceptWord :
    ωAcceptor.Accepts dispatchNBA dispatchAcceptWord := by
  refine ⟨dispatchAcceptRun, ⟨?_, ?_⟩, ?_⟩
  · simp [dispatchNBA, dispatchAcceptRun]
  · intro n
    unfold dispatchNBA dispatchAcceptRun dispatchAcceptWord
    by_cases h0 : n = 0
    · subst h0
      decide
    · by_cases h1 : n = 1
      · subst h1
        decide
      · by_cases hp : n % 2 = 0
        · have hp' : (n + 1) % 2 ≠ 0 := by omega
          simp [h0, h1, hp, hp', dispatchEdges]
        · have hpar : n % 2 = 1 := by
            have := Nat.mod_two_eq_zero_or_one n
            omega
          have hp' : (n + 1) % 2 = 0 := by omega
          simp [h0, h1, hpar, hp', dispatchEdges]
  · rw [Filter.frequently_atTop]
    intro k
    refine ⟨max 1 k, le_max_right _ _, ?_⟩
    have h0 : max 1 k ≠ 0 := by omega
    by_cases h1 : max 1 k = 1
    · rw [h1]
      simp [dispatchNBA, dispatchAccept, dispatchAcceptRun]
    · by_cases hp : max 1 k % 2 = 0
      · have hr : dispatchAcceptRun (max 1 k) = 2 := by
          simp [dispatchAcceptRun, h0, h1, hp]
        rw [hr]
        simp [dispatchNBA, dispatchAccept]
      · have hr : dispatchAcceptRun (max 1 k) = 1 := by
          simp [dispatchAcceptRun, h0, h1, hp]
        rw [hr]
        simp [dispatchNBA, dispatchAccept]

/-- `dispatchNBA` rejects the ultimately-periodic word `dispatchRejectWord`;
    its unique run enters the rejecting SCC `{some 5, some 6}` immediately. -/
theorem dispatchNBA_rejects_rejectWord :
    ¬ ωAcceptor.Accepts dispatchNBA dispatchRejectWord := by
  rintro ⟨ss, hrun, hfreq⟩
  have hforced : ∀ n, ss n = dispatchRejectRun n := by
    intro n
    induction n with
    | zero => simpa [dispatchNBA, dispatchRejectRun] using hrun.start
    | succ n ih =>
      have ht := hrun.trans n
      rw [ih] at ht
      by_cases h0 : n = 0
      · subst h0
        simpa [dispatchNBA, dispatchRejectRun, dispatchRejectWord,
          dispatchEdges] using ht
      · by_cases hp : n % 2 = 1
        · have hp' : (n + 1) % 2 = 0 := by omega
          have hn1 : n + 1 ≠ 0 := by omega
          simpa [dispatchNBA, dispatchRejectRun, dispatchRejectWord,
            dispatchEdges, h0, hp, hp', hn1] using ht
        · have hp' : (n + 1) % 2 = 1 := by
            have := Nat.mod_two_eq_zero_or_one n
            omega
          have hn1 : n + 1 ≠ 0 := by omega
          simpa [dispatchNBA, dispatchRejectRun, dispatchRejectWord,
            dispatchEdges, h0, hp, hp', hn1] using ht
  have hnever : ∀ n, ss n ∉ dispatchNBA.accept := by
    intro n
    rw [hforced n]
    unfold dispatchNBA dispatchAccept dispatchRejectRun
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases hp : n % 2 = 1 <;> simp [h0, hp]
  obtain ⟨n, hn⟩ := hfreq.exists
  exact hnever n hn

/-- The accepting witness run enters the breakpoint SCC at step `1` and then
    alternates between its two states `some 1` and `some 2`. -/
theorem dispatchAcceptRun_enters_bpScc :
    dispatchAcceptRun 1 = 1 ∧ dispatchAcceptRun 2 = 2 ∧
      ∀ n, 1 ≤ n →
        (some (dispatchAcceptRun n) : Option (Fin 7)) ∈ dispatchBpStates := by
  constructor
  · simp [dispatchAcceptRun]
  constructor
  · simp [dispatchAcceptRun]
  intro n hn
  have h0 : n ≠ 0 := by omega
  unfold dispatchAcceptRun
  by_cases h1 : n = 1
  · subst h1
    simp [dispatchBpStates]
  · by_cases hp : n % 2 = 0
    · simp [dispatchBpStates, h0, h1, hp]
    · simp [dispatchBpStates, h0, h1, hp]

/-- The rejecting witness run leaves the initial state at step `0` and then
    alternates forever inside the rejecting SCC `{some 5, some 6}`. -/
theorem dispatchRejectRun_enters_rejScc :
    dispatchRejectRun 0 = 0 ∧ dispatchRejectRun 1 = 5 ∧
      ∀ n, 1 ≤ n →
        (some (dispatchRejectRun n) : Option (Fin 7)) ∈ dispatchRejStates := by
  constructor
  · simp [dispatchRejectRun]
  constructor
  · simp [dispatchRejectRun]
  intro n hn
  have h0 : n ≠ 0 := by omega
  unfold dispatchRejectRun
  by_cases hp : n % 2 = 1 <;> simp [dispatchRejStates, h0, hp]

/-! ## Executable DPA outcomes for the witness words -/

/-- An executable DPA preserving the fixture language accepts any word the
    fixture NBA accepts. -/
theorem dispatchAccepts_of_language_eq {S : Type} (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language dispatchNBA)
    {w : ωSequence Bool} (h : ωAcceptor.Accepts dispatchNBA w) :
    ωAcceptor.Accepts A w := by
  have hMem : w ∈ ωAcceptor.language dispatchNBA := by
    simpa only [ωAcceptor.mem_language] using h
  have hMemA : w ∈ ωAcceptor.language A := by
    rwa [hLang]
  simpa only [ωAcceptor.mem_language] using hMemA

/-- An executable DPA preserving the fixture language rejects any word the
    fixture NBA rejects. -/
theorem dispatchNotAccepts_of_language_eq {S : Type} (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language dispatchNBA)
    {w : ωSequence Bool} (h : ¬ ωAcceptor.Accepts dispatchNBA w) :
    ¬ ωAcceptor.Accepts A w := by
  intro hA
  apply h
  have hMemA : w ∈ ωAcceptor.language A := by
    simpa only [ωAcceptor.mem_language] using hA
  have hMemN : w ∈ ωAcceptor.language dispatchNBA := by
    rwa [← hLang]
  simpa only [ωAcceptor.mem_language] using hMemN

/-- Language preservation and the two ultimately-periodic witness outcomes for
    one executable DPA over the dispatch-coverage fixture. -/
structure DispatchDPAOutcome {S : Type} (A : DPA S Bool) : Prop where
  /-- The executable DPA recognizes the fixture NBA language. -/
  languagePreserved : ωAcceptor.language A = ωAcceptor.language dispatchNBA
  /-- The executable DPA accepts the breakpoint-SCC witness word. -/
  acceptsAcceptWord : ωAcceptor.Accepts A dispatchAcceptWord
  /-- The executable DPA rejects the rejecting-SCC witness word. -/
  rejectsRejectWord : ¬ ωAcceptor.Accepts A dispatchRejectWord

/-- Assemble the fixture DPA outcome record from language preservation. -/
theorem dispatchOutcome_of_language {S : Type} (A : DPA S Bool)
    (hLang : ωAcceptor.language A = ωAcceptor.language dispatchNBA) :
    DispatchDPAOutcome A where
  languagePreserved := hLang
  acceptsAcceptWord :=
    dispatchAccepts_of_language_eq A hLang dispatchNBA_accepts_acceptWord
  rejectsRejectWord :=
    dispatchNotAccepts_of_language_eq A hLang dispatchNBA_rejects_rejectWord

/-- Focused executable-DPA outcome bundle for the dispatch-coverage fixture:
    optimized (`heuristicKinds`) and both-off (`noOptimizationOptions`) dispatch
    under identity, Safra, and max-collapse merge strategies. -/
structure DispatchCoverageBundle : Prop where
  /-- Optimized dispatch with identity merge. -/
  optimizedIdentity : DispatchDPAOutcome
    (sanityOptimizedDPA dispatchNBA (identityEMergeStrategy (Q := Option (Fin 7))))
  /-- Optimized dispatch with Safra merge. -/
  optimizedSafra : DispatchDPAOutcome
    (sanityOptimizedDPA dispatchNBA (safraEMergeStrategy (Option (Fin 7))))
  /-- Optimized dispatch with max-collapse merge. -/
  optimizedMaxCollapse : DispatchDPAOutcome
    (sanityOptimizedDPA dispatchNBA
      (maxCollapseEMergeStrategy (Q := Option (Fin 7))))
  /-- Both-off dispatch with identity merge. -/
  noOptIdentity : DispatchDPAOutcome
    (sanityNoOptDPA dispatchNBA (identityEMergeStrategy (Q := Option (Fin 7))))
  /-- Both-off dispatch with Safra merge. -/
  noOptSafra : DispatchDPAOutcome
    (sanityNoOptDPA dispatchNBA (safraEMergeStrategy (Option (Fin 7))))
  /-- Both-off dispatch with max-collapse merge. -/
  noOptMaxCollapse : DispatchDPAOutcome
    (sanityNoOptDPA dispatchNBA
      (maxCollapseEMergeStrategy (Q := Option (Fin 7))))

/-- All six optimized / both-off executable DPA configurations preserve the
    fixture language and accept/reject the two ultimately-periodic witness
    words. -/
theorem dispatchCoverage_bundle : DispatchCoverageBundle where
  optimizedIdentity :=
    dispatchOutcome_of_language _
      (sanityOptimizedDPA_language_identity dispatchNBA)
  optimizedSafra :=
    dispatchOutcome_of_language _
      (sanityOptimizedDPA_language_safra dispatchNBA)
  optimizedMaxCollapse :=
    dispatchOutcome_of_language _
      (sanityOptimizedDPA_language_maxCollapse dispatchNBA)
  noOptIdentity :=
    dispatchOutcome_of_language _
      (sanityNoOptDPA_language_identity dispatchNBA)
  noOptSafra :=
    dispatchOutcome_of_language _
      (sanityNoOptDPA_language_safra dispatchNBA)
  noOptMaxCollapse :=
    dispatchOutcome_of_language _
      (sanityNoOptDPA_language_maxCollapse dispatchNBA)

end LeanNbadet.Determinize
