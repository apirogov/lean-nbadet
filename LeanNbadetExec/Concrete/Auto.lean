/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Certified
public import LeanNbadet.Determinize.Modular.FamilyBounds
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# Bounded finite view and automatic exploration for concrete family states

Reachable `FamStateE` states have bounded pool sizes, slice lengths, and rank
values.  This module packages that bound as a finite code (`FamStateCode`),
proves injectivity on the bounded transition-closed invariant, and hence derives
an explicit automatic fuel and a no-manual-fuel `materializeAuto` entry point.

The bounds mirror the abstract family bounds from
`LeanNbadet/Determinize/Modular/FamilyBounds.lean`: each tuple has at most
`|Q|` positions, each pooled rank is below the pool size, and the pool size is
at most `m * |Q|`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*}

namespace FamStateE

/-- Maximum number of positions in one executable slice. -/
def sliceBound (Q : Type*) [Fintype Q] : ℕ :=
  max 1 (Fintype.card Q)

/-- Maximum pool-size/rank bound for an executable setup. -/
def poolBound [Fintype Q] [DecidableEq Q] (σ : SetupE Q) : ℕ :=
  σ.m * sliceBound Q

/-- Finite code for a bounded executable family state: the pool size, each
    bounded slice as a list of membership functions and ranks, and the store. -/
structure FamStateCode (Q : Type*) (m N B : ℕ) where
  /-- Pool size, encoded below `B + 1`. -/
  pool : Fin (B + 1)
  /-- Per-tuple slices encoded as `N` optional entries. -/
  comps : Fin m → Fin N → Option ((Q → Bool) × Fin B)
  /-- Store membership function. -/
  store : Q → Bool

/-- The finite code is equivalent to a nested finite product. -/
def FamStateCode.equivProd (Q : Type*) (m N B : ℕ) :
    FamStateCode Q m N B ≃
      (Fin (B + 1) × (Fin m → Fin N → Option ((Q → Bool) × Fin B))) ×
        (Q → Bool) where
  toFun c := ((c.pool, c.comps), c.store)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv c := rfl
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    rcases p1 with ⟨p1a, p1b⟩
    rfl

/-- Finiteness of the bounded state code. -/
instance FamStateCode.instFintype [Fintype Q] [DecidableEq Q] (m N B : ℕ) :
    Fintype (FamStateCode Q m N B) :=
  Fintype.ofEquiv
    ((Fin (B + 1) × (Fin m → Fin N → Option ((Q → Bool) × Fin B))) ×
      (Q → Bool))
    (FamStateCode.equivProd Q m N B).symm

/-- Cardinality of the bounded state code. -/
theorem card_famStateCode [Fintype Q] [DecidableEq Q] (m N B : ℕ) :
    Fintype.card (FamStateCode Q m N B) =
      (B + 1) * ((1 + 2 ^ Fintype.card Q * B) ^ N) ^ m *
        2 ^ Fintype.card Q := by
  rw [Fintype.card_congr (FamStateCode.equivProd Q m N B)]
  simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]

/-- Boundedness predicate used by the finite code injection. -/
def CodeBounded [DecidableEq Q] {σ : SetupE Q} (N B : ℕ) (s : FamStateE Q σ) : Prop :=
  s.poolSize ≤ B ∧
    ∀ i : Fin σ.m,
      (s.comps i).length ≤ N ∧
        ∀ j : Fin (s.comps i).length, ((s.comps i).get j).r < B

/-- Bounded code entry for one slice entry with a certified rank bound. -/
def boundedEntry (Q : Type*) [DecidableEq Q] (B : ℕ) (e : EEntry Q)
    (h : e.r < B) : (Q → Bool) × Fin B :=
  ((fun q => decide (q ∈ e.s)), ⟨e.r, h⟩)

/-- Encode an executable family state into the bounded finite code. -/
def boundedCode [DecidableEq Q] (σ : SetupE Q) (N B : ℕ) (s : FamStateE Q σ) :
    FamStateCode Q σ.m N B where
  pool :=
    if h : s.poolSize < B + 1 then ⟨s.poolSize, h⟩ else ⟨0, Nat.zero_lt_succ B⟩
  comps i j :=
    if h : j.val < (s.comps i).length then
      let e := (s.comps i).get ⟨j.val, h⟩
      if hr : e.r < B then
        some (boundedEntry Q B e hr)
      else none
    else none
  store := fun q => decide (q ∈ s.store)

/-- The bounded code is injective on states satisfying `CodeBounded`. -/
theorem boundedCode_injective [DecidableEq Q] {σ : SetupE Q} (N B : ℕ)
    {s t : FamStateE Q σ}
    (hs : CodeBounded N B s) (ht : CodeBounded N B t)
    (hcode : s.boundedCode σ N B = t.boundedCode σ N B) : s = t := by
  have hs' : s.poolSize < B + 1 := Nat.lt_succ_of_le hs.1
  have ht' : t.poolSize < B + 1 := Nat.lt_succ_of_le ht.1
  have hpool : s.poolSize = t.poolSize := by
    have hv := congrArg (fun c : FamStateCode Q σ.m N B => c.pool.val) hcode
    simpa [boundedCode, hs', ht'] using hv
  have hstore : s.store = t.store := by
    apply Finset.ext
    intro q
    have hv := congrFun (congrArg (fun c : FamStateCode Q σ.m N B => c.store) hcode) q
    simp only [boundedCode] at hv
    have hiff : q ∈ s.store ↔ q ∈ t.store := by
      by_cases hsm : q ∈ s.store <;> by_cases htm : q ∈ t.store <;> simp_all
    exact hiff
  have hcomps_eq :
      (s.boundedCode σ N B).comps = (t.boundedCode σ N B).comps :=
    congrArg (fun c : FamStateCode Q σ.m N B => c.comps) hcode
  have hcomp : ∀ i : Fin σ.m, s.comps i = t.comps i := by
    intro i
    have hlen : (s.comps i).length = (t.comps i).length := by
      apply le_antisymm
      · by_contra hle
        have hlt : (t.comps i).length < (s.comps i).length := by omega
        let k : Fin N :=
          ⟨(t.comps i).length, lt_of_lt_of_le hlt (hs.2 i).1⟩
        have hkT : ¬ k.val < (t.comps i).length := by simp [k]
        have hkS : k.val < (s.comps i).length := hlt
        have hEq := congrFun (congrFun hcomps_eq i) k
        have hrS : ((s.comps i).get ⟨k.val, hkS⟩).r < B :=
          (hs.2 i).2 ⟨k.val, hkS⟩
        have hSval : (s.boundedCode σ N B).comps i k =
            some (boundedEntry Q B ((s.comps i).get ⟨k.val, hkS⟩) hrS) := by
          simp only [boundedCode]
          rw [dite_eq_left hkS, dite_eq_left hrS]
        have hTval : (t.boundedCode σ N B).comps i k = none := by
          simp [boundedCode, hkT]
        rw [hSval, hTval] at hEq
        simp at hEq
      · by_contra hle
        have hlt : (s.comps i).length < (t.comps i).length := by omega
        let k : Fin N :=
          ⟨(s.comps i).length, lt_of_lt_of_le hlt (ht.2 i).1⟩
        have hkS : ¬ k.val < (s.comps i).length := by simp [k]
        have hkT : k.val < (t.comps i).length := hlt
        have hEq := congrFun (congrFun hcomps_eq i) k
        have hSval : (s.boundedCode σ N B).comps i k = none := by
          simp [boundedCode, hkS]
        have hrT : ((t.comps i).get ⟨k.val, hkT⟩).r < B :=
          (ht.2 i).2 ⟨k.val, hkT⟩
        have hTval : (t.boundedCode σ N B).comps i k =
            some (boundedEntry Q B ((t.comps i).get ⟨k.val, hkT⟩) hrT) := by
          simp only [boundedCode]
          rw [dite_eq_left hkT, dite_eq_left hrT]
        rw [hSval, hTval] at hEq
        simp at hEq
    apply List.ext_getElem
    · exact hlen
    · intro k hks hkt
      let j : Fin N := ⟨k, by have := (hs.2 i).1; omega⟩
      have hEq := congrFun (congrFun hcomps_eq i) j
      have hrankS : ((s.comps i).get ⟨k, hks⟩).r < B :=
        (hs.2 i).2 ⟨k, hks⟩
      have hrankT : ((t.comps i).get ⟨k, hkt⟩).r < B :=
        (ht.2 i).2 ⟨k, hkt⟩
      have hScomp : (s.boundedCode σ N B).comps i j =
          some (boundedEntry Q B ((s.comps i).get ⟨k, hks⟩) hrankS) := by
        simp only [boundedCode]
        rw [dite_eq_left (show j.val < (s.comps i).length from hks), dite_eq_left hrankS]
      have hTcomp : (t.boundedCode σ N B).comps i j =
          some (boundedEntry Q B ((t.comps i).get ⟨k, hkt⟩) hrankT) := by
        simp only [boundedCode]
        rw [dite_eq_left (show j.val < (t.comps i).length from hkt), dite_eq_left hrankT]
      rw [hScomp, hTcomp] at hEq
      have hpairs := Option.some.inj hEq
      have hfun := congrArg Prod.fst hpairs
      have hrankFin := congrArg Prod.snd hpairs
      have hset : ((s.comps i).get ⟨k, hks⟩).s =
          ((t.comps i).get ⟨k, hkt⟩).s := by
        apply Finset.ext
        intro q
        exact decide_eq_decide.mp (congrFun hfun q)
      have hrank : ((s.comps i).get ⟨k, hks⟩).r =
          ((t.comps i).get ⟨k, hkt⟩).r := by
        have hv := congrArg Fin.val hrankFin
        simpa [boundedEntry] using hv
      have hentry : (s.comps i).get ⟨k, hks⟩ =
          (t.comps i).get ⟨k, hkt⟩ := by
        rcases hE : (s.comps i).get ⟨k, hks⟩ with ⟨sSet, sRank⟩
        rcases hF : (t.comps i).get ⟨k, hkt⟩ with ⟨tSet, tRank⟩
        simp only [hE, hF] at hset hrank ⊢
        rw [hset, hrank]
      simpa [List.get_eq_getElem] using hentry
  rcases s with ⟨sp, sc, ss⟩
  rcases t with ⟨tp, tc, ts⟩
  have hc : sc = tc := funext hcomp
  have hp : sp = tp := hpool
  have hsst : ss = ts := hstore
  subst hc
  subst hp
  subst hsst
  rfl

/-- Automatic fuel bound for bounded executable family states. -/
def autoFuel [Fintype Q] [DecidableEq Q] (σ : SetupE Q) : ℕ :=
  let N := sliceBound Q
  let B := poolBound σ
  (B + 1) * ((1 + 2 ^ Fintype.card Q * B) ^ N) ^ σ.m * 2 ^ Fintype.card Q

/-- The finite code cardinality is at most the automatic fuel. -/
lemma card_code_le_autoFuel [Fintype Q] [DecidableEq Q] (σ : SetupE Q) :
    Fintype.card (FamStateCode Q σ.m (sliceBound Q) (poolBound σ)) ≤ autoFuel σ := by
  rw [card_famStateCode]
  rfl

/-- Transition-closed invariant for reachable executable family states:
    abstract correspondence plus bounded slice/pool/rank data. -/
def AutoInvariant [Fintype Q] [DecidableEq Q] (σ : SetupE Q)
    (s : FamStateE Q σ) : Prop :=
  (∃ sAbs : RawState Q σ.toSetup, Corr σ sAbs s) ∧
    CodeBounded (sliceBound Q) (poolBound σ) s

end FamStateE

namespace ConstructionParams

variable {Q Symbol : Type*} [Fintype Q] [DecidableEq Q]

/-- Every state of the concrete setup is covered by some responsibility. -/
lemma setupUniv_toSetupE {C : Type*} [DecidableEq C] {m : ℕ}
    (p : ConstructionParams Q C m) :
    FamStateE.setupUniv p.toSetupE = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro q
  rw [FamStateE.setupUniv]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨p.tupleOfScc (p.sccOf q), by simp [ConstructionParams.toSetupE]⟩

/-- Initial concrete drivers satisfy the bounded transition-closed invariant. -/
theorem init_autoInvariant {C : Type*} [DecidableEq C] {m : ℕ}
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m) :
    FamStateE.AutoInvariant p.toSetupE (FamStateE.init t.start p.toSetupE) := by
  have hU : Relocate.U p.toSetupE.toSetup = Set.univ := by
    rw [← FamStateE.coe_setupUniv, p.setupUniv_toSetupE]
    simp
  have hcover : t.toNBA.start \ ⋃ i, p.toSetupE.toSetup.prt i = ∅ := by
    change t.toNBA.start \ Relocate.U p.toSetupE.toSetup = ∅
    rw [hU]
    simp
  have hcorr : FamStateE.Corr p.toSetupE
      (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) t.toNBA
        p.toSetupE.toSetup)
      (FamStateE.init t.start p.toSetupE) :=
    init_corr_bg_of_cover t.toNBA p.toSetupE (startE := t.start) rfl hcover
  refine ⟨⟨_, hcorr⟩, ?_⟩
  have hpool_le : p.toSetupE.m ≤ FamStateE.poolBound p.toSetupE := by
    change p.toSetupE.m ≤ p.toSetupE.m * FamStateE.sliceBound Q
    calc
      p.toSetupE.m = p.toSetupE.m * 1 := (Nat.mul_one _).symm
      _ ≤ p.toSetupE.m * FamStateE.sliceBound Q :=
        Nat.mul_le_mul_left _ (le_max_left 1 (Fintype.card Q))
  constructor
  · simpa [FamStateE.init] using hpool_le
  · intro i
    constructor
    · simp only [FamStateE.init, List.length_cons, List.length_nil]
      exact le_max_left 1 (Fintype.card Q)
    · intro j
      have hlen1 : ((FamStateE.init t.start p.toSetupE).comps i).length = 1 := rfl
      have hj0 : j = ⟨0, by simp [FamStateE.init]⟩ := Fin.ext (by
        have hlt' : j.val < ((FamStateE.init t.start p.toSetupE).comps i).length :=
          j.isLt
        have hlt1 : j.val < 1 := by omega
        omega)
      subst hj0
      simp only [FamStateE.init, List.get_eq_getElem, List.getElem_cons_zero]
      exact Nat.lt_of_lt_of_le i.isLt hpool_le

/-- One concrete driver transition preserves the bounded transition-closed
    invariant. -/
theorem autoInvariant_step {C : Type*} [DecidableEq C] {m : ℕ}
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    {s : FamStateE Q p.toSetupE} (hs : FamStateE.AutoInvariant p.toSetupE s)
    (x : Symbol) :
    FamStateE.AutoInvariant p.toSetupE ((p.build t).tr s x) := by
  obtain ⟨⟨sAbs, hcorr⟩, _⟩ := hs
  let sAbsNew := sAbs.finalStepFam (kindFamily p.toSetupE p.kinds) t.toNBA x
    (ambientDec Q) (p.merge.toAbstract Q)
  have hcorrNew : FamStateE.Corr p.toSetupE sAbsNew
      ((p.build t).tr s x) := by
    change FamStateE.Corr p.toSetupE
      (sAbs.finalStepFam (kindFamily p.toSetupE p.kinds) t.toNBA x
        (ambientDec Q) (p.merge.toAbstract Q))
      (s.transitionStrategy p.kinds t.succ t.accept (p.merge.toStrategy Q) x)
    exact FamStateE.transitionStrategy_corr_kindFamily
      (nba := t.toNBA) t.succ (fun _ _ _ => Iff.rfl) s sAbs hcorr t.accept rfl
      p.kinds x (ambientDec Q) (p.merge.toStrategy Q) (p.merge.toAbstract Q)
      (p.merge.strategyCorr Q)
  have hpool_abs : sAbsNew.poolSize ≤ p.toSetupE.m * Fintype.card Q :=
    finalStepFam_poolSize_le_card (kindFamily p.toSetupE p.kinds)
      t.toNBA sAbs x (ambientDec Q) (p.merge.toAbstract Q)
  have hpool_new : sAbsNew.poolSize ≤ FamStateE.poolBound p.toSetupE := by
    calc
      sAbsNew.poolSize ≤ p.toSetupE.m * Fintype.card Q := hpool_abs
      _ ≤ p.toSetupE.m * FamStateE.sliceBound Q :=
        Nat.mul_le_mul_left _ (le_max_right 1 (Fintype.card Q))
      _ = FamStateE.poolBound p.toSetupE := rfl
  have hpool_s' : ((p.build t).tr s x).poolSize ≤ FamStateE.poolBound p.toSetupE := by
    rw [← hcorrNew.pool_eq]
    exact hpool_new
  refine ⟨⟨_, hcorrNew⟩, ?_⟩
  constructor
  · exact hpool_s'
  · intro i
    constructor
    · have hlen : (((p.build t).tr s x).comps i).length =
          (sAbsNew.comps i).arity := (hcorrNew.comps i).length_eq.symm
      rw [hlen]
      have harity : (sAbsNew.comps i).arity ≤ Fintype.card Q := by
        simpa [sAbsNew, RawState.finalStepFam, RawState.finalStepOf,
          RawState.finalCompCFam] using
          finalCompCFam_arity_le_card (kindFamily p.toSetupE p.kinds)
            t.toNBA sAbs x (ambientDec Q) (p.merge.toAbstract Q) i
      exact harity.trans (le_max_right 1 (Fintype.card Q))
    · intro j
      have hrank_eq := (hcorrNew.comps i).rank_eq j
      have hrank_abs : ((((p.build t).tr s x).comps i).get j).r < sAbsNew.poolSize := by
        rw [hrank_eq]
        exact ((sAbsNew.comps i).rank _).isLt
      have hrank_s' : ((((p.build t).tr s x).comps i).get j).r <
          ((p.build t).tr s x).poolSize := by
        rwa [hcorrNew.pool_eq] at hrank_abs
      exact Nat.lt_of_lt_of_le hrank_s' hpool_s'

/-- Automatic materialization for concrete drivers; no user fuel is needed. -/
def materializeAuto [FiniteAlphabet Symbol] {C : Type*} [DecidableEq C]
    {m : ℕ} (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m) :
    MaterializeResult (FamStateE Q p.toSetupE) Symbol :=
  materialize (p.build t) (FamStateE.autoFuel p.toSetupE)

/-- Automatic concrete materialization always returns a complete table. -/
theorem materializeAuto_ok [FiniteAlphabet Symbol]
    {C : Type*} [DecidableEq C] {m : ℕ}
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m) :
    ∃ table, p.materializeAuto t = .ok table := by
  apply materialize_succeeds_of_code (p.build t)
    (FamStateE.AutoInvariant p.toSetupE)
    (FamStateE.boundedCode p.toSetupE (FamStateE.sliceBound Q)
      (FamStateE.poolBound p.toSetupE))
  · exact p.init_autoInvariant t
  · intro s x hs
    exact p.autoInvariant_step t hs x
  · intro s t hs ht hcode
    exact FamStateE.boundedCode_injective _ _ hs.2 ht.2 hcode
  · exact FamStateE.card_code_le_autoFuel p.toSetupE

end ConstructionParams

end LeanNbadet.Determinize
