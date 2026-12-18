/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Input
public import LeanNbadet.Determinize.Modular.Scc
public import Aesop

/-!
# Computable SCC validation and discovery for concrete NBAs

The abstract certification of the concrete driver uses `NbaSCC`, i.e. the
mathlib `Quiver.StronglyConnectedComponent` quotient of the NBA transition
quiver.  This module supplies the *computable* counterpart:

* finite-graph reachability by fixed-point expansion over the supplied letter
  list;
* `checkSCCMap`/`validateSCCMap`, which validate a supplied label map by
  checking that its fibers are exactly the mutual-reachability classes;
* `discoverSCCMap`, which groups states into mutual-reachability classes.

The bridge theorems relate the computable reachability to `Quiver.Reachable`
and `NbaSCC`; computation itself only uses `Finset` and the successor table.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The supplied SCC map is exact: two states have the same supplied SCC label
    exactly when they are in the same strongly connected component of `nba`. -/
def ConstructionParams.ExactSCCMap {C : Type*} [DecidableEq Q] [DecidableEq C]
    {m : ℕ} (nba : NA.Buchi Q Symbol) (p : ConstructionParams Q C m) : Prop :=
  ∀ q q' : Q, p.sccOf q = p.sccOf q' ↔
    (q : NbaSCC nba) = (q' : NbaSCC nba)

namespace ConcreteNBA

variable [DecidableEq Q]

/-- Collect the successors of `q` over all letters in `letters`. -/
def collectSucc (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q) : Finset Q :=
  letters.foldr (fun x acc => t.succ q x ∪ acc) ∅

/-- Membership in the collected successor set. -/
lemma mem_collectSucc (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q q' : Q) :
    q' ∈ t.collectSucc letters q ↔ ∃ x ∈ letters, q' ∈ t.succ q x := by
  induction letters with
  | nil => simp [collectSucc]
  | cons x xs ih =>
      change q' ∈ (t.succ q x ∪ t.collectSucc xs q) ↔
        ∃ y ∈ x :: xs, q' ∈ t.succ q y
      rw [Finset.mem_union, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨y, hy, hq⟩)
        · exact ⟨x, Or.inl rfl, h⟩
        · exact ⟨y, Or.inr hy, hq⟩
      · rintro ⟨y, rfl | hy, hq⟩
        · exact Or.inl hq
        · exact Or.inr ⟨y, hy, hq⟩

/-- One fixed-point expansion step of a state set. -/
def expand (t : ConcreteNBA Q Symbol) (letters : List Symbol) (S : Finset Q) : Finset Q :=
  S ∪ S.biUnion (fun q => t.collectSucc letters q)

/-- Membership in one expansion step. -/
lemma mem_expand (t : ConcreteNBA Q Symbol) (letters : List Symbol) (S : Finset Q) (q' : Q) :
    q' ∈ t.expand letters S ↔
      q' ∈ S ∨ ∃ q ∈ S, ∃ x ∈ letters, q' ∈ t.succ q x := by
  simp [expand, Finset.mem_union, Finset.mem_biUnion, t.mem_collectSucc]

/-- Fueled reachability iteration from a single state. -/
def reachFuel (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q) : ℕ → Finset Q
  | 0 => {q}
  | n + 1 => t.expand letters (t.reachFuel letters q n)

@[simp] lemma reachFuel_zero (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q) :
    t.reachFuel letters q 0 = {q} := rfl

@[simp] lemma reachFuel_succ (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q)
    (n : ℕ) :
    t.reachFuel letters q (n + 1) = t.expand letters (t.reachFuel letters q n) := rfl

/-- Every set is contained in its expansion. -/
lemma subset_expand (t : ConcreteNBA Q Symbol) (letters : List Symbol) (S : Finset Q) :
    S ⊆ t.expand letters S := by
  intro q hq
  rw [t.mem_expand]
  exact Or.inl hq

/-- Reachability iteration grows monotonically by one step. -/
lemma reachFuel_mono_succ (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q) (n : ℕ) :
    t.reachFuel letters q n ⊆ t.reachFuel letters q (n + 1) :=
  t.subset_expand letters _

/-- Reachability iteration is monotone in the fuel. -/
lemma reachFuel_mono (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q)
    {n m : ℕ} (h : n ≤ m) :
    t.reachFuel letters q n ⊆ t.reachFuel letters q m := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun x hx => t.reachFuel_mono_succ letters q _ (ih hx)

/-- The finite-state iteration reaches a fixed point within `|Q|` expansions. -/
lemma reachFuel_card_fixed [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (q : Q) :
    t.expand letters (t.reachFuel letters q (Fintype.card Q)) =
      t.reachFuel letters q (Fintype.card Q) := by
  let f : ℕ → Finset Q := fun n => t.reachFuel letters q n
  by_contra hne
  have hcard_lt : ∀ n ≤ Fintype.card Q, f n ⊂ f (n + 1) := by
    intro n hn
    have hsubset : f n ⊆ f (n + 1) := t.reachFuel_mono_succ letters q n
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ?_⟩
    intro heq
    have hfix : ∀ k, f (n + k) = f n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          calc
            f (n + (k + 1)) = f (n + k + 1) := by rw [Nat.add_assoc]
            _ = t.expand letters (f (n + k)) := rfl
            _ = t.expand letters (f n) := by rw [ih]
            _ = f (n + 1) := rfl
            _ = f n := heq.symm
    let c := Fintype.card Q
    have h1 : f c = f n := by
      have hk := hfix (c - n)
      have hadd : n + (c - n) = c := Nat.add_sub_of_le hn
      rwa [hadd] at hk
    have h2 : f (c + 1) = f n := by
      have hk := hfix (c - n + 1)
      have hadd : n + (c - n + 1) = c + 1 := by omega
      rwa [hadd] at hk
    have hfixc : t.expand letters (f c) = f c := by
      calc
        t.expand letters (f c) = f (c + 1) := rfl
        _ = f n := h2
        _ = f c := h1.symm
    exact hne hfixc
  have hge : ∀ n ≤ Fintype.card Q, n + 1 ≤ (f n).card := by
    intro n hn
    induction n with
    | zero => simp [f]
    | succ n ih =>
        have hlt := Finset.card_lt_card (hcard_lt n (Nat.le_of_succ_le hn))
        have hih := ih (Nat.le_of_succ_le hn)
        omega
  have hle : (f (Fintype.card Q)).card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ (f (Fintype.card Q))
  have h := hge (Fintype.card Q) le_rfl
  omega

/-- Computable reachability: states reachable within `|Q|` expansion steps. -/
def reachable [Fintype Q] (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q) :
    Finset Q :=
  t.reachFuel letters q (Fintype.card Q)

/-- Every state found by the computable iteration has a quiver path from `q`. -/
lemma path_of_mem_reachFuel (t : ConcreteNBA Q Symbol) (letters : List Symbol)
    (q : Q) :
    ∀ (n : ℕ) {b : Q}, b ∈ t.reachFuel letters q n →
      @Quiver.Reachable Q (nbaQuiver t.toNBA) q b := by
  intro n
  induction n with
  | zero =>
      intro b hb
      simp only [reachFuel, Finset.mem_singleton] at hb
      subst b
      exact @Quiver.Reachable.refl Q (nbaQuiver t.toNBA) q
  | succ n ih =>
      intro b hb
      rw [reachFuel_succ, t.mem_expand] at hb
      rcases hb with hb | ⟨a, ha, x, _hx, hb⟩
      · exact ih hb
      · have hhom : (nbaQuiver t.toNBA).Hom a b :=
          ⟨x, by simpa [ConcreteNBA.toNBA] using hb⟩
        exact @Quiver.Reachable.trans Q (nbaQuiver t.toNBA) q a b
          (ih ha) (@Quiver.Hom.reachable Q (nbaQuiver t.toNBA) a b hhom)

/-- Every quiver path uses only collected successor edges. -/
lemma mem_reachable_of_path [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) (q : Q) :
    ∀ {b : Q}, @Quiver.Reachable Q (nbaQuiver t.toNBA) q b →
      b ∈ t.reachable letters q := by
  intro b hreach
  obtain ⟨p⟩ := hreach
  have hself : q ∈ t.reachable letters q := by
    unfold reachable
    exact t.reachFuel_mono letters q (n := 0) (m := Fintype.card Q) (Nat.zero_le _)
      (by simp [reachFuel])
  have hclosed : t.expand letters (t.reachable letters q) = t.reachable letters q :=
    t.reachFuel_card_fixed letters q
  induction p with
  | nil => exact hself
  | @cons b c p e ih =>
      have hc : c ∈ t.expand letters (t.reachable letters q) := by
        rw [t.mem_expand]
        refine Or.inr ⟨b, ih, e.val, hletters e.val, ?_⟩
        exact e.property
      simpa [hclosed] using hc

/-- Computable reachability agrees with quiver reachability. -/
theorem mem_reachable_iff_path [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) (q b : Q) :
    b ∈ t.reachable letters q ↔ @Quiver.Reachable Q (nbaQuiver t.toNBA) q b :=
  ⟨fun hb => t.path_of_mem_reachFuel letters q (Fintype.card Q) hb,
    fun h => t.mem_reachable_of_path letters hletters q h⟩

/-- The mutual-reachability class of `q`. -/
def sccClass [Fintype Q] (t : ConcreteNBA Q Symbol) (letters : List Symbol) (q : Q) :
    Finset Q :=
  (t.reachable letters q).filter (fun q' => decide (q ∈ t.reachable letters q'))

/-- Membership in the mutual-reachability class. -/
lemma mem_sccClass [Fintype Q] (t : ConcreteNBA Q Symbol) (letters : List Symbol)
    (hletters : ∀ x, x ∈ letters) (q q' : Q) :
    q' ∈ t.sccClass letters q ↔
      @Quiver.Reachable Q (nbaQuiver t.toNBA) q q' ∧
        @Quiver.Reachable Q (nbaQuiver t.toNBA) q' q := by
  rw [sccClass, Finset.mem_filter]
  simp only [t.mem_reachable_iff_path letters hletters, decide_eq_true_eq]

/-- Two states have the same reachability class iff they are in the same
    abstract `NbaSCC`. -/
theorem sccClass_eq_iff [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) (q q' : Q) :
    t.sccClass letters q = t.sccClass letters q' ↔
      (q : NbaSCC t.toNBA) = (q' : NbaSCC t.toNBA) := by
  rw [show (q : NbaSCC t.toNBA) = (q' : NbaSCC t.toNBA) ↔
      @Quiver.Reachable Q (nbaQuiver t.toNBA) q q' ∧
        @Quiver.Reachable Q (nbaQuiver t.toNBA) q' q from
    @Quiver.StronglyConnectedComponent.eq Q (nbaQuiver t.toNBA) q q']
  constructor
  · intro hcls
    have hq' : q' ∈ t.sccClass letters q := by
      rw [hcls]
      exact (t.mem_sccClass letters hletters q' q').mpr
        ⟨@Quiver.Reachable.refl Q (nbaQuiver t.toNBA) q',
          @Quiver.Reachable.refl Q (nbaQuiver t.toNBA) q'⟩
    exact (t.mem_sccClass letters hletters q q').mp hq'
  · intro hreach
    apply Finset.ext
    intro r
    rw [t.mem_sccClass letters hletters, t.mem_sccClass letters hletters]
    constructor
    · rintro ⟨hqr, hrq⟩
      exact ⟨@Quiver.Reachable.trans Q (nbaQuiver t.toNBA) q' q r hreach.2 hqr,
        @Quiver.Reachable.trans Q (nbaQuiver t.toNBA) r q q' hrq hreach.1⟩
    · rintro ⟨hq'r, hrq'⟩
      exact ⟨@Quiver.Reachable.trans Q (nbaQuiver t.toNBA) q q' r hreach.1 hq'r,
        @Quiver.Reachable.trans Q (nbaQuiver t.toNBA) r q' q hrq' hreach.2⟩

/-- Naive computable SCC discovery: use each state's mutual-reachability
    class as its SCC label. -/
def discoverSCCMap [Fintype Q] (t : ConcreteNBA Q Symbol) (letters : List Symbol) :
    Q → Finset Q :=
  fun q => t.sccClass letters q

/-- The discovered SCC map is exact for the abstract `NbaSCC` quotient. -/
theorem discoverSCCMap_exact [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) :
    ∀ q q', t.discoverSCCMap letters q = t.discoverSCCMap letters q' ↔
      (q : NbaSCC t.toNBA) = (q' : NbaSCC t.toNBA) :=
  fun q q' => t.sccClass_eq_iff letters hletters q q'

/-- The proposition checked by `checkSCCMap`. -/
def SCCMapExactProp [Fintype Q] {C : Type*} (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (sccOf : Q → C) : Prop :=
  ∀ q q', sccOf q = sccOf q' ↔
    q' ∈ t.reachable letters q ∧ q ∈ t.reachable letters q'

/-- Computable validation of a supplied SCC map against mutual reachability. -/
def checkSCCMap [Fintype Q] [DecidableEq C]
    (t : ConcreteNBA Q Symbol) (letters : List Symbol) (sccOf : Q → C) : Bool :=
  decide (∀ q q', sccOf q = sccOf q' ↔
    q' ∈ t.reachable letters q ∧ q ∈ t.reachable letters q')

/-- Boolean success of `checkSCCMap` is the mutual-reachability fiber condition. -/
theorem checkSCCMap_true_iff [Fintype Q] [DecidableEq C]
    (t : ConcreteNBA Q Symbol) (letters : List Symbol) (sccOf : Q → C) :
    t.checkSCCMap letters sccOf = true ↔
      ∀ q q', sccOf q = sccOf q' ↔
        q' ∈ t.reachable letters q ∧ q ∈ t.reachable letters q' := by
  simp [checkSCCMap]

/-- Validation error for a supplied SCC map. -/
inductive SCCValidationError where
  /-- The supplied labels are not exactly the mutual-reachability fibers. -/
  | notExact
deriving DecidableEq, Repr

/-- Validate a supplied SCC map, returning an `Except` error rather than
    exposing a partial check. -/
def validateSCCMap [Fintype Q] [DecidableEq C]
    (t : ConcreteNBA Q Symbol) (letters : List Symbol) (sccOf : Q → C) :
    Except SCCValidationError Unit :=
  if t.checkSCCMap letters sccOf then .ok () else .error .notExact

/-- `validateSCCMap` succeeds exactly when the labels are the mutual-reachability
    fibers. -/
theorem validateSCCMap_ok_iff [Fintype Q] [DecidableEq C]
    (t : ConcreteNBA Q Symbol) (letters : List Symbol) (sccOf : Q → C) :
    t.validateSCCMap letters sccOf = .ok () ↔
      ∀ q q', sccOf q = sccOf q' ↔
        q' ∈ t.reachable letters q ∧ q ∈ t.reachable letters q' := by
  by_cases h : t.checkSCCMap letters sccOf = true
  · have hprop := (t.checkSCCMap_true_iff letters sccOf).mp h
    simp [validateSCCMap, h, hprop]
  · have hprop : ¬ (∀ q q', sccOf q = sccOf q' ↔
        q' ∈ t.reachable letters q ∧ q ∈ t.reachable letters q') :=
      fun hc => h ((t.checkSCCMap_true_iff letters sccOf).mpr hc)
    have hb : t.checkSCCMap letters sccOf = false := by
      cases hv : t.checkSCCMap letters sccOf <;> simp_all
    simp [validateSCCMap, hb, hprop]

/-- A validated SCC map is exact for the abstract `NbaSCC` quotient. -/
theorem validateSCCMap_ok_exact [Fintype Q] [DecidableEq C]
    (t : ConcreteNBA Q Symbol) (letters : List Symbol)
    (hletters : ∀ x, x ∈ letters) (sccOf : Q → C)
    (h : t.validateSCCMap letters sccOf = .ok ()) :
    ∀ q q', sccOf q = sccOf q' ↔
      (q : NbaSCC t.toNBA) = (q' : NbaSCC t.toNBA) := by
  have hprop := (t.validateSCCMap_ok_iff letters sccOf).mp h
  intro q q'
  rw [show (q : NbaSCC t.toNBA) = (q' : NbaSCC t.toNBA) ↔
      @Quiver.Reachable Q (nbaQuiver t.toNBA) q q' ∧
        @Quiver.Reachable Q (nbaQuiver t.toNBA) q' q from
    @Quiver.StronglyConnectedComponent.eq Q (nbaQuiver t.toNBA) q q']
  constructor
  · intro hs
    obtain ⟨h1, h2⟩ := hprop q q' |>.mp hs
    exact ⟨(t.mem_reachable_iff_path letters hletters q q').mp h1,
      (t.mem_reachable_iff_path letters hletters q' q).mp h2⟩
  · intro hreach
    exact hprop q q' |>.mpr
      ⟨(t.mem_reachable_iff_path letters hletters q q').mpr hreach.1,
        (t.mem_reachable_iff_path letters hletters q' q).mpr hreach.2⟩

/-- The discovered map passes the computable validation check. -/
theorem checkSCCMap_discover [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) :
    t.checkSCCMap letters (t.discoverSCCMap letters) = true := by
  rw [t.checkSCCMap_true_iff]
  intro q q'
  have h := t.sccClass_eq_iff letters hletters q q'
  rw [show (q : NbaSCC t.toNBA) = (q' : NbaSCC t.toNBA) ↔
      @Quiver.Reachable Q (nbaQuiver t.toNBA) q q' ∧
        @Quiver.Reachable Q (nbaQuiver t.toNBA) q' q from
    @Quiver.StronglyConnectedComponent.eq Q (nbaQuiver t.toNBA) q q'] at h
  simpa [discoverSCCMap, t.mem_reachable_iff_path letters hletters] using h

/-- The discovered map passes `validateSCCMap`. -/
theorem validateSCCMap_discover [Fintype Q] (t : ConcreteNBA Q Symbol)
    (letters : List Symbol) (hletters : ∀ x, x ∈ letters) :
    t.validateSCCMap letters (t.discoverSCCMap letters) = .ok () := by
  simpa [validateSCCMap] using t.checkSCCMap_discover letters hletters

/-- A validated concrete SCC map is exact for the abstract NBA view. -/
theorem ConstructionParams.validateSCCMap_ok_exact [Fintype Q] [DecidableEq C]
    (t : ConcreteNBA Q Symbol) (letters : List Symbol)
    (hletters : ∀ x, x ∈ letters) {m : ℕ} (p : ConstructionParams Q C m)
    (h : t.validateSCCMap letters p.sccOf = .ok ()) :
    p.ExactSCCMap t.toNBA := by
  intro q q'
  exact t.validateSCCMap_ok_exact letters hletters p.sccOf h q q'

end ConcreteNBA

end LeanNbadet.Determinize
