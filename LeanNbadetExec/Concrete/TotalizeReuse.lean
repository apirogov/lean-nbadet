/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Totalize

/-!
# Tuple-reusing totalization certification

`ConstructionParams.totalizeReuse` keeps the tuple count fixed (when at least
one responsibility exists), assigns the fresh rejecting sink to tuple `0`, and
makes tuple `0` use the standard rule.  This preserves SCC exactness and
admissibility while avoiding an extra initially-empty tuple in the state space.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

namespace ConstructionParams

variable [DecidableEq Q] {C : Type*} [DecidableEq C] {m : ℕ} [NeZero m]

/-- Membership in an old tuple after tuple-reusing totalization. -/
lemma totalizeReuse_mem_prtE_some [Fintype Q] (p : ConstructionParams Q C m)
    (i : Fin m) (q : Q) :
    some q ∈ p.totalizeReuse.toSetupE.prtE i ↔ q ∈ p.toSetupE.prtE i := by
  simp [ConstructionParams.toSetupE, ConstructionParams.totalizeReuse]

/-- The fresh sink belongs only to tuple `0` after tuple-reusing
    totalization. -/
lemma totalizeReuse_mem_prtE_none [Fintype Q] (p : ConstructionParams Q C m)
    (i : Fin m) :
    none ∈ p.totalizeReuse.toSetupE.prtE i ↔ i.val = 0 := by
  simp only [ConstructionParams.toSetupE, Finset.mem_filter, Finset.mem_univ, true_and,
    ConstructionParams.totalizeReuse]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simpa using hv.symm
  · intro hi
    apply Fin.ext
    simpa using hi.symm

/-- Tuple-reusing totalization preserves SCC exactness. -/
theorem totalizeReuse_exactSCCMap (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m) (hmap : p.ExactSCCMap t.toNBA) :
    p.totalizeReuse.ExactSCCMap (totalizeStart t.toNBA) := by
  intro a b
  cases a with
  | none =>
      cases b with
      | none => simp [ConstructionParams.totalizeReuse]
      | some b =>
          constructor
          · intro h
            simp [ConstructionParams.totalizeReuse] at h
          · intro hSCC
            exact absurd hSCC
              (ConcreteNBA.totalize_none_scc_ne_some t.toNBA b)
  | some a =>
      cases b with
      | none =>
          constructor
          · intro h
            simp [ConstructionParams.totalizeReuse] at h
          · intro hSCC
            exact absurd hSCC.symm
              (ConcreteNBA.totalize_none_scc_ne_some t.toNBA a)
      | some b =>
          change some (p.sccOf a) = some (p.sccOf b) ↔
            ((some a : Option Q) : NbaSCC (totalizeStart t.toNBA)) =
              ((some b : Option Q) : NbaSCC (totalizeStart t.toNBA))
          rw [Option.some.injEq, ConcreteNBA.totalize_some_scc_eq_iff t.toNBA a b]
          exact hmap a b

/-- Tuple-reusing totalization preserves rule admissibility: the fresh sink is
    in the standard-rule tuple `0`, and all other tuples keep their rules on
    the image of their original responsibility. -/
theorem totalizeReuse_admissible [Fintype Q] (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m)
    (hAdm : AdmissibleKinds t.toNBA p.toSetupE p.kinds) :
    AdmissibleKinds (totalizeStart t.toNBA) p.totalizeReuse.toSetupE
      p.totalizeReuse.kinds := by
  intro i
  by_cases hi : i.val = 0
  · have hk : p.totalizeReuse.kinds i = .standardRule := by
      simp only [ConstructionParams.totalizeReuse]
      rw [ite_eq_left (show i.val = 0 from hi)]
    constructor
    · intro hkind
      rw [hk] at hkind
      cases hkind
    · intro hkind
      rw [hk] at hkind
      cases hkind
  · have hk : p.totalizeReuse.kinds i = p.kinds i := by
      simp only [ConstructionParams.totalizeReuse]
      rw [ite_eq_right (show ¬ i.val = 0 from hi)]
    have memSome : ∀ {o : Option Q},
        o ∈ p.totalizeReuse.toSetupE.prtE i →
          ∃ a : Q, o = some a ∧ a ∈ p.toSetupE.prtE i := by
      intro o ho
      cases o with
      | none => exact absurd ((p.totalizeReuse_mem_prtE_none i).mp ho) hi
      | some a => exact ⟨a, rfl, (p.totalizeReuse_mem_prtE_some i a).mp ho⟩
    constructor
    · intro hkind
      have hkind' : p.kinds i = .deterministicRule := by
        rw [← hk]
        exact hkind
      have hdet := (hAdm i).1 hkind'
      intro q hq x q1 q2 hq1 hq2 htr1 htr2
      obtain ⟨q0, rfl, hq0mem⟩ := memSome hq
      obtain ⟨q10, rfl, hq10mem⟩ := memSome hq1
      obtain ⟨q20, rfl, hq20mem⟩ := memSome hq2
      have hq0 : q0 ∈ p.toSetupE.toSetup.prt i := hq0mem
      have hq10 : q10 ∈ p.toSetupE.toSetup.prt i := hq10mem
      have hq20 : q20 ∈ p.toSetupE.toSetup.prt i := hq20mem
      have htr1' : t.toNBA.Tr q0 x q10 :=
        (ConcreteNBA.totalizeStart_Tr_some_some t.toNBA q0 q10 x).mp htr1
      have htr2' : t.toNBA.Tr q0 x q20 :=
        (ConcreteNBA.totalizeStart_Tr_some_some t.toNBA q0 q20 x).mp htr2
      have hsame := hdet q0 hq0 x q10 q20 hq10 hq20 htr1' htr2'
      rw [hsame]
    · intro hkind
      have hkind' : p.kinds i = .acceptingBreakpointRule := by
        rw [← hk]
        exact hkind
      have hsub := (hAdm i).2 hkind'
      intro q hq
      obtain ⟨q0, rfl, hq0mem⟩ := memSome hq
      have hq0 : q0 ∈ p.toSetupE.toSetup.prt i := hq0mem
      exact (ConcreteNBA.totalizeStart_accept_some t.toNBA q0).mpr (hsub hq0)

/-- Tuple-reusing totalized concrete language theorem. -/
theorem build_totalizeReuse_language [Fintype Q] (t : ConcreteNBA Q Symbol)
    (p : ConstructionParams Q C m) (hmap : p.ExactSCCMap t.toNBA)
    (hAdm : AdmissibleKinds t.toNBA p.toSetupE p.kinds)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (p.totalizeReuse.build t.totalize) w ↔
      ωAcceptor.Accepts t.toNBA w := by
  have hto : t.totalize.toNBA = totalizeStart t.toNBA := t.totalize_toNBA
  have hmapT : p.totalizeReuse.ExactSCCMap t.totalize.toNBA := by
    rw [hto]
    exact p.totalizeReuse_exactSCCMap t hmap
  have hAdmT : AdmissibleKinds t.totalize.toNBA p.totalizeReuse.toSetupE
      p.totalizeReuse.kinds := by
    rw [hto]
    exact p.totalizeReuse_admissible t hAdm
  have hSCC := p.totalizeReuse.exactSCCMap_sccPreserving t.totalize.toNBA hmapT
  have hne : t.totalize.toNBA.start.Nonempty := by
    rw [hto]
    exact totalizeStart_start_nonempty t.toNBA
  have htotal : ∀ (q : Option Q) (x : Symbol), ∃ q', t.totalize.toNBA.Tr q x q' := by
    intro q x
    rw [hto]
    exact totalizeStart_total t.toNBA q x
  have hbuilt := p.totalizeReuse.build_toNBA_language t.totalize hSCC hAdmT hne htotal w
  rw [hto] at hbuilt
  exact hbuilt.trans (totalizeStart_accepts_iff t.toNBA w)

end ConstructionParams

end LeanNbadet.Determinize
