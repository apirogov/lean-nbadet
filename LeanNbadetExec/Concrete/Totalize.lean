/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Language
public import LeanNbadet.Determinize.Modular.TotalizeStart

/-!
# Totalization certification for the concrete driver

The computable totalization definitions live in `Concrete/Input.lean`.  This
module proves that they agree with the abstract `totalizeStart` construction,
lifts exact SCC maps and admissibility to the totalized state space, and derives
the language theorem for the totalized concrete driver from the existing
`ConstructionParams.build_toNBA_language` theorem and
`totalizeStart_accepts_iff` (no new determinization proof).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

namespace ConcreteNBA

/-- Membership in the totalized concrete successor table. -/
lemma totalizeSucc_mem [DecidableEq Q] (t : ConcreteNBA Q Symbol)
    (q : Option Q) (x : Symbol) (q' : Option Q) :
    q' ∈ t.totalizeSucc q x ↔ (totalizeStart t.toNBA).Tr q x q' := by
  cases q with
  | none =>
      cases q' <;> simp [ConcreteNBA.totalizeSucc, totalizeStart, Packaging.totalize]
  | some q =>
      cases q' with
      | none =>
          have hempty : t.succ q x = ∅ ↔ ∀ r : Q, ¬ t.toNBA.Tr q x r := by
            constructor
            · intro h r hr
              have hmem : r ∈ (∅ : Finset Q) := h ▸ hr
              simp at hmem
            · intro hall
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro r hr
              exact hall r hr
          have htr_iff : (totalizeStart t.toNBA).Tr (some q) x none ↔ t.succ q x = ∅ := by
            simp [totalizeStart, Packaging.totalize, hempty]
          by_cases h : t.succ q x = ∅
          · have hl : none ∈ t.totalizeSucc (some q) x := by
              simp [ConcreteNBA.totalizeSucc, h]
            have hr : (totalizeStart t.toNBA).Tr (some q) x none := htr_iff.mpr h
            simp [hl, hr]
          · have hl : none ∉ t.totalizeSucc (some q) x := by
              simp [ConcreteNBA.totalizeSucc, h]
            have hr : ¬ (totalizeStart t.toNBA).Tr (some q) x none :=
              fun hh => h (htr_iff.mp hh)
            simp [hl, hr]
      | some q' =>
          have htr_iff : (totalizeStart t.toNBA).Tr (some q) x (some q') ↔
              q' ∈ t.succ q x := by
            simp [totalizeStart, Packaging.totalize]
          by_cases h : t.succ q x = ∅
          · have hl : some q' ∉ t.totalizeSucc (some q) x := by
              simp [ConcreteNBA.totalizeSucc, h]
            have hr : ¬ (totalizeStart t.toNBA).Tr (some q) x (some q') := by
              rw [htr_iff]
              simp [h]
            simp [hl, hr]
          · have hl : some q' ∈ t.totalizeSucc (some q) x ↔ q' ∈ t.succ q x := by
              simp [ConcreteNBA.totalizeSucc, h]
            exact hl.trans htr_iff.symm

/-- The computable totalization agrees with abstract `totalizeStart`. -/
theorem totalize_toNBA [DecidableEq Q] (t : ConcreteNBA Q Symbol) :
    t.totalize.toNBA = totalizeStart t.toNBA := by
  rw [NA.Buchi.mk.injEq]
  constructor
  · rw [NA.mk.injEq]
    constructor
    · rw [LTS.mk.injEq]
      funext q x q'
      exact propext (t.totalizeSucc_mem q x q')
    · ext q
      by_cases h : t.start.Nonempty
      · have hne : t.start ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr h
        simp [ConcreteNBA.toNBA, ConcreteNBA.totalize, ConcreteNBA.totalizeStartSet,
          totalizeStart, Packaging.totalize, h, hne]
      · have hzero : t.start = ∅ := by
          simpa [Finset.ne_empty_iff_nonempty] using h
        simp [ConcreteNBA.toNBA, ConcreteNBA.totalize, ConcreteNBA.totalizeStartSet,
          totalizeStart, Packaging.totalize, hzero]
  · ext q
    cases q <;> simp [ConcreteNBA.toNBA, ConcreteNBA.totalize, ConcreteNBA.totalizeAccept,
      totalizeStart, Packaging.totalize]

/-- Totalized same-side transitions on original states are the original
    transitions. -/
lemma totalizeStart_Tr_some_some (nba : NA.Buchi Q Symbol) (a b : Q) (x : Symbol) :
    (totalizeStart nba).Tr (some a) x (some b) ↔ nba.Tr a x b := by
  simp [totalizeStart, Packaging.totalize]

/-- From the fresh sink the totalized NBA can only stay at the sink. -/
lemma totalizeStart_Tr_none_iff (nba : NA.Buchi Q Symbol) (x : Symbol) (c : Option Q) :
    (totalizeStart nba).Tr none x c ↔ c = none := by
  cases c <;> simp [totalizeStart, Packaging.totalize]

/-- The totalized accepting set contains an original accepting state iff the
    original does. -/
lemma totalizeStart_accept_some (nba : NA.Buchi Q Symbol) (q : Q) :
    some q ∈ (totalizeStart nba).accept ↔ q ∈ nba.accept := by
  simp [totalizeStart, Packaging.totalize]

/-- Original quiver paths lift to totalized quiver paths between `some`
    states. -/
lemma totalize_path_of_orig_path (nba : NA.Buchi Q Symbol) {a b : Q}
    (p : @Quiver.Path Q (nbaQuiver nba) a b) :
    Nonempty (@Quiver.Path (Option Q) (nbaQuiver (totalizeStart nba)) (some a) (some b)) := by
  induction p with
  | nil => exact ⟨@Quiver.Path.nil (Option Q) (nbaQuiver (totalizeStart nba)) (some a)⟩
  | @cons x y _p e ih =>
      obtain ⟨pE⟩ := ih
      exact ⟨@Quiver.Path.cons (Option Q) (nbaQuiver (totalizeStart nba))
        (some a) (some x) (some y) pE
        ⟨e.val, (totalizeStart_Tr_some_some nba x y e.val).mpr e.property⟩⟩

/-- Every totalized path starting at the fresh sink ends at the sink. -/
lemma totalize_path_from_none_eq_none (nba : NA.Buchi Q Symbol) :
    ∀ {c : Option Q},
      @Quiver.Path (Option Q) (nbaQuiver (totalizeStart nba)) none c → c = none := by
  intro c p
  induction p with
  | nil => rfl
  | @cons c d _p e ih =>
      subst ih
      exact (totalizeStart_Tr_none_iff nba e.val d).mp e.property

/-- A totalized path between `some` states lifts back to an original path. -/
lemma orig_path_of_totalize_path (nba : NA.Buchi Q Symbol) {a : Q} :
    ∀ {c : Option Q},
      @Quiver.Path (Option Q) (nbaQuiver (totalizeStart nba)) (some a) c →
      ∀ {b : Q}, c = some b → Nonempty (@Quiver.Path Q (nbaQuiver nba) a b) := by
  intro c p
  induction p with
  | nil =>
      intro b hb
      have hab : a = b := Option.some.inj hb
      subst b
      exact ⟨@Quiver.Path.nil Q (nbaQuiver nba) a⟩
  | @cons c d _p e ih =>
      intro b hd
      cases c with
      | none =>
          exfalso
          have htr : (totalizeStart nba).Tr none e.val (some b) := by
            simpa [hd] using e.property
          have hnone := (totalizeStart_Tr_none_iff nba e.val (some b)).mp htr
          simp at hnone
      | some c' =>
          have htr : nba.Tr c' e.val b := by
            have htrE : (totalizeStart nba).Tr (some c') e.val (some b) := by
              simpa [hd] using e.property
            exact (totalizeStart_Tr_some_some nba c' b e.val).mp htrE
          obtain ⟨p0⟩ := ih (b := c') rfl
          exact ⟨@Quiver.Path.cons Q (nbaQuiver nba) a c' b p0 ⟨e.val, htr⟩⟩

/-- Totalization preserves SCC equality on original states. -/
theorem totalize_some_scc_eq_iff (nba : NA.Buchi Q Symbol) (a b : Q) :
    ((some a : Option Q) : NbaSCC (totalizeStart nba)) =
        ((some b : Option Q) : NbaSCC (totalizeStart nba)) ↔
      (a : NbaSCC nba) = (b : NbaSCC nba) := by
  rw [@Quiver.StronglyConnectedComponent.eq (Option Q)
      (nbaQuiver (totalizeStart nba)) (some a) (some b),
    @Quiver.StronglyConnectedComponent.eq Q (nbaQuiver nba) a b]
  constructor
  · rintro ⟨⟨p1⟩, ⟨p2⟩⟩
    exact ⟨orig_path_of_totalize_path nba p1 rfl,
      orig_path_of_totalize_path nba p2 rfl⟩
  · rintro ⟨⟨p1⟩, ⟨p2⟩⟩
    exact ⟨totalize_path_of_orig_path nba p1, totalize_path_of_orig_path nba p2⟩

/-- The fresh sink is not in the same SCC as any original state. -/
theorem totalize_none_scc_ne_some (nba : NA.Buchi Q Symbol) (a : Q) :
    ((none : Option Q) : NbaSCC (totalizeStart nba)) ≠
      ((some a : Option Q) : NbaSCC (totalizeStart nba)) := by
  intro heq
  have h := (@Quiver.StronglyConnectedComponent.eq (Option Q)
    (nbaQuiver (totalizeStart nba)) none (some a)).mp heq
  obtain ⟨⟨p⟩, _⟩ := h
  have hnone := totalize_path_from_none_eq_none nba p
  simp at hnone

end ConcreteNBA

namespace ConstructionParams

variable [Fintype Q] [DecidableEq Q] [DecidableEq C] {m : ℕ}

/-- Membership in an old responsibility after parameter totalization is the
    image of the corresponding original responsibility under `some`. -/
lemma totalize_mem_prtE_some_castLE (p : ConstructionParams Q C m)
    (i : Fin m) (q : Q) :
    some q ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) i) ↔
      q ∈ p.toSetupE.prtE i := by
  simp only [ConstructionParams.toSetupE, Finset.mem_filter, Finset.mem_univ, true_and,
    ConstructionParams.totalize]
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa using hv
  · intro h
    rw [h]

/-- The fresh sink is not in any old responsibility after totalization. -/
lemma totalize_mem_prtE_none_castLE (p : ConstructionParams Q C m)
    (i : Fin m) :
    none ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) i) ↔ False := by
  simp only [ConstructionParams.toSetupE, Finset.mem_filter, Finset.mem_univ, true_and,
    ConstructionParams.totalize]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    have hlt := i.isLt
    simp [Fin.last] at hv
    omega
  · intro h
    exact h.elim

/-- The fresh sink belongs to the new last responsibility. -/
lemma totalize_mem_prtE_none_last (p : ConstructionParams Q C m) :
    none ∈ p.totalize.toSetupE.prtE (Fin.last m) := by
  simp [ConstructionParams.toSetupE, ConstructionParams.totalize]

/-- No original state belongs to the new last responsibility. -/
lemma totalize_mem_prtE_some_last (p : ConstructionParams Q C m) (q : Q) :
    some q ∈ p.totalize.toSetupE.prtE (Fin.last m) ↔ False := by
  simp only [ConstructionParams.toSetupE, Finset.mem_filter, Finset.mem_univ, true_and,
    ConstructionParams.totalize]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    have hlt := (p.tupleOfScc (p.sccOf q)).isLt
    simp [Fin.last] at hv
    omega
  · intro h
    exact h.elim

/-- Every state in an old responsibility after totalization is `some` of an
    original state in the corresponding old responsibility. -/
lemma totalize_mem_prtE_castLE_exists (p : ConstructionParams Q C m)
    (i : Fin m) (o : Option Q) :
    o ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) i) ↔
      ∃ q : Q, o = some q ∧ q ∈ p.toSetupE.prtE i := by
  cases o with
  | none =>
      constructor
      · intro h
        exact False.elim ((p.totalize_mem_prtE_none_castLE i).mp h)
      · rintro ⟨q, ho, _⟩
        simp at ho
  | some q =>
      constructor
      · intro h
        exact ⟨q, rfl, (p.totalize_mem_prtE_some_castLE i q).mp h⟩
      · rintro ⟨r, hr, hmem⟩
        have hqr : q = r := Option.some.inj hr
        rw [hqr]
        exact (p.totalize_mem_prtE_some_castLE i r).mpr hmem

omit [Fintype Q] in
/-- The totalized parameter extension preserves SCC exactness. -/
theorem totalize_exactSCCMap (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (hmap : p.ExactSCCMap t.toNBA) :
    p.totalize.ExactSCCMap (totalizeStart t.toNBA) := by
  intro a b
  cases a with
  | none =>
      cases b with
      | none => simp [ConstructionParams.totalize]
      | some b =>
          constructor
          · intro h
            simp [ConstructionParams.totalize] at h
          · intro hSCC
            exact absurd hSCC (ConcreteNBA.totalize_none_scc_ne_some t.toNBA b)
  | some a =>
      cases b with
      | none =>
          constructor
          · intro h
            simp [ConstructionParams.totalize] at h
          · intro hSCC
            exact absurd hSCC.symm (ConcreteNBA.totalize_none_scc_ne_some t.toNBA a)
      | some b =>
          change some (p.sccOf a) = some (p.sccOf b) ↔
            ((some a : Option Q) : NbaSCC (totalizeStart t.toNBA)) =
              ((some b : Option Q) : NbaSCC (totalizeStart t.toNBA))
          rw [Option.some.injEq, ConcreteNBA.totalize_some_scc_eq_iff t.toNBA a b]
          exact hmap a b

/-- The totalized parameter extension preserves rule admissibility. -/
theorem totalize_admissible (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (hAdm : AdmissibleKinds t.toNBA p.toSetupE p.kinds) :
    AdmissibleKinds (totalizeStart t.toNBA) p.totalize.toSetupE p.totalize.kinds := by
  intro i
  by_cases hi : i.val < m
  · let j : Fin m := ⟨i.val, hi⟩
    have hi_eq : i = Fin.castLE (Nat.le_succ m) j := Fin.ext rfl
    rw [hi_eq]
    have hk_eq : p.totalize.kinds (Fin.castLE (Nat.le_succ m) j) = p.kinds j := by
      simp [ConstructionParams.totalize, j, hi]
    constructor
    · intro hkind
      have hk : p.kinds j = .deterministicRule := by
        rw [← hk_eq]
        exact hkind
      have hdet := (hAdm j).1 hk
      intro q hq x q1 q2 hq1 hq2 htr1 htr2
      have hqF : q ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) j) := hq
      have hq1F : q1 ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) j) := hq1
      have hq2F : q2 ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) j) := hq2
      obtain ⟨q0, rfl, hq0mem⟩ :=
        (p.totalize_mem_prtE_castLE_exists j q).mp hqF
      obtain ⟨q10, rfl, hq10mem⟩ :=
        (p.totalize_mem_prtE_castLE_exists j q1).mp hq1F
      obtain ⟨q20, rfl, hq20mem⟩ :=
        (p.totalize_mem_prtE_castLE_exists j q2).mp hq2F
      have hq0 : q0 ∈ p.toSetupE.toSetup.prt j := hq0mem
      have hq10 : q10 ∈ p.toSetupE.toSetup.prt j := hq10mem
      have hq20 : q20 ∈ p.toSetupE.toSetup.prt j := hq20mem
      have htr1' : t.toNBA.Tr q0 x q10 :=
        (ConcreteNBA.totalizeStart_Tr_some_some t.toNBA q0 q10 x).mp htr1
      have htr2' : t.toNBA.Tr q0 x q20 :=
        (ConcreteNBA.totalizeStart_Tr_some_some t.toNBA q0 q20 x).mp htr2
      have hsame := hdet q0 hq0 x q10 q20 hq10 hq20 htr1' htr2'
      rw [hsame]
    · intro hkind
      have hk : p.kinds j = .acceptingBreakpointRule := by
        rw [← hk_eq]
        exact hkind
      have hsub := (hAdm j).2 hk
      intro q hq
      have hqF : q ∈ p.totalize.toSetupE.prtE (Fin.castLE (Nat.le_succ m) j) := hq
      obtain ⟨q0, rfl, hq0mem⟩ :=
        (p.totalize_mem_prtE_castLE_exists j q).mp hqF
      have hq0 : q0 ∈ p.toSetupE.toSetup.prt j := hq0mem
      exact (ConcreteNBA.totalizeStart_accept_some t.toNBA q0).mpr (hsub hq0)
  · have hi_last : i = Fin.last m := by
      apply Fin.ext
      have hilt : i.val < m + 1 := by simpa using i.isLt
      change i.val = m
      omega
    have hkstd : p.totalize.kinds i = .standardRule := by
      rw [hi_last]
      simp [ConstructionParams.totalize]
    constructor
    · intro hkind
      rw [hkstd] at hkind
      cases hkind
    · intro hkind
      rw [hkstd] at hkind
      cases hkind

/-- **Totalized concrete construction language theorem.**  For any finite
    concrete NBA, including partial transitions and an empty start, the
    totalized construction with lifted SCC map and rules preserves the original
    NBA language. -/
theorem build_totalize_language
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (hmap : p.ExactSCCMap t.toNBA)
    (hAdm : AdmissibleKinds t.toNBA p.toSetupE p.kinds)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (p.totalize.build t.totalize) w ↔
      ωAcceptor.Accepts t.toNBA w := by
  have hto : t.totalize.toNBA = totalizeStart t.toNBA := t.totalize_toNBA
  have hmapT : p.totalize.ExactSCCMap t.totalize.toNBA := by
    rw [hto]
    exact p.totalize_exactSCCMap t hmap
  have hAdmT : AdmissibleKinds t.totalize.toNBA p.totalize.toSetupE p.totalize.kinds := by
    rw [hto]
    exact p.totalize_admissible t hAdm
  have hSCC := p.totalize.exactSCCMap_sccPreserving t.totalize.toNBA hmapT
  have hne : t.totalize.toNBA.start.Nonempty := by
    rw [hto]
    exact totalizeStart_start_nonempty t.toNBA
  have htotal : ∀ (q : Option Q) (x : Symbol), ∃ q', t.totalize.toNBA.Tr q x q' := by
    intro q x
    rw [hto]
    exact totalizeStart_total t.toNBA q x
  have hbuilt := p.totalize.build_toNBA_language t.totalize hSCC hAdmT hne htotal w
  rw [hto] at hbuilt
  exact hbuilt.trans (totalizeStart_accepts_iff t.toNBA w)

end ConstructionParams

end LeanNbadet.Determinize
