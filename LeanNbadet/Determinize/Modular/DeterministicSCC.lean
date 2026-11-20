/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Scc
public import Mathlib.Data.Set.Card
public import LeanNbadet.Prelim.Konig

/-!
# Deterministic SCCs: tracked sets do not grow

The deterministic-SCC heuristic tracks the set of states occupied by a fixed
family of runs.  Inside a deterministic SCC, every tracked state has at most one
successor in the SCC, so the tracked set can only shrink on a transition (new
runs can enter only through relocation).  This file records that combinatorial
fact, which is the local core of the thesis deterministic-SCC argument.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- At most one successor in `D` for every state of `D`. -/
def DeterministicOn (nba : NA.Buchi Q Symbol) (D : Set Q) : Prop :=
  ∀ q ∈ D, ∀ x q1 q2, nba.Tr q x q1 → nba.Tr q x q2 → q1 = q2

/-- Inside a deterministic region, the successor set of a tracked subset does
    not increase in cardinality. -/
theorem setImage_inter_ncard_le_of_deterministicOn [Finite Q]
    (nba : NA.Buchi Q Symbol) {D S : Set Q}
    (hD : DeterministicOn nba D) (hS : S ⊆ D) (x : Symbol) :
    (nba.setImage S x ∩ D).ncard ≤ S.ncard := by
  classical
  let T : Set Q := nba.setImage S x ∩ D
  let f : Q → Q := fun q' =>
    if h : ∃ q ∈ S, nba.Tr q x q' then Classical.choose h else q'
  have hf : ∀ q' ∈ T, f q' ∈ S := by
    intro q' hq'
    have hpre : ∃ q ∈ S, nba.Tr q x q' := by
      simpa only [LTS.setImage, Set.mem_iUnion, exists_prop, LTS.image,
        Set.mem_ofPred_eq] using hq'.1
    simp only [f, dite_eq_left hpre]
    exact (Classical.choose_spec hpre).1
  have hinj : Set.InjOn f T := by
    intro q1 hq1 q2 hq2 heq
    have hpre1 : ∃ q ∈ S, nba.Tr q x q1 := by
      simpa only [LTS.setImage, Set.mem_iUnion, exists_prop, LTS.image,
        Set.mem_ofPred_eq] using hq1.1
    have hpre2 : ∃ q ∈ S, nba.Tr q x q2 := by
      simpa only [LTS.setImage, Set.mem_iUnion, exists_prop, LTS.image,
        Set.mem_ofPred_eq] using hq2.1
    have hf1 : f q1 = Classical.choose hpre1 := by simp only [f, dite_eq_left hpre1]
    have hf2 : f q2 = Classical.choose hpre2 := by simp only [f, dite_eq_left hpre2]
    have hsame : Classical.choose hpre1 = Classical.choose hpre2 := by
      rw [← hf1, ← hf2]
      exact heq
    have hc1 := Classical.choose_spec hpre1
    have hc2 := Classical.choose_spec hpre2
    have htr2 : nba.Tr (Classical.choose hpre1) x q2 := by
      simpa [hsame] using hc2.2
    exact hD (Classical.choose hpre1) (hS hc1.1) x q1 q2 hc1.2 htr2
  exact Set.ncard_le_ncard_of_injOn f hf hinj


/-- Iterated successor set inside `D` under a fixed letter. -/
def iterImage (nba : NA.Buchi Q Symbol) (D S : Set Q) (x : Symbol) : ℕ → Set Q
  | 0 => S
  | n + 1 => nba.setImage (iterImage nba D S x n) x ∩ D

/-- If all iterated successor sets are nonempty, there is an infinite run using
    the fixed letter and staying in `D`.  This is the König extraction used by
    the deterministic-SCC argument. -/
theorem exists_run_of_iterImage_nonempty [Finite Q]
    (nba : NA.Buchi Q Symbol) {D S : Set Q} (hS : S ⊆ D) (x : Symbol)
    (hne : ∀ n, (iterImage nba D S x n).Nonempty) :
    ∃ u : ℕ → Q, u 0 ∈ S ∧ (∀ n, u n ∈ D) ∧
      ∀ n, nba.Tr (u n) x (u (n + 1)) := by
  classical
  obtain ⟨u, huS, huR⟩ := konig_finite (iterImage nba D S x)
    (fun _ q q' => nba.Tr q x q') hne (fun _ => Set.toFinite _) (by
      intro n q' hq'
      have himg : q' ∈ nba.setImage (iterImage nba D S x n) x := hq'.1
      rw [LTS.mem_setImage] at himg
      exact himg)
  refine ⟨u, ?_, ?_, huR⟩
  · simpa only [iterImage] using huS 0
  · intro n
    cases n with
    | zero => exact hS (by simpa only [iterImage] using huS 0)
    | succ n =>
      have h := huS (n + 1)
      simpa only [iterImage] using h.2


lemma iterImage_subset_of_subset (nba : NA.Buchi Q Symbol)
    {D S : Set Q} (hS : S ⊆ D) (x : Symbol) :
    ∀ n, iterImage nba D S x n ⊆ D := by
  intro n
  induction n with
  | zero => simpa [iterImage] using hS
  | succ n ih =>
    intro q hq
    simpa only [iterImage] using hq.2

lemma iterImage_ncard_antitone [Finite Q] (nba : NA.Buchi Q Symbol)
    {D S : Set Q} (hD : DeterministicOn nba D) (hS : S ⊆ D) (x : Symbol)
    (n : ℕ) :
    (iterImage nba D S x (n + 1)).ncard ≤ (iterImage nba D S x n).ncard :=
  setImage_inter_ncard_le_of_deterministicOn nba hD
    (iterImage_subset_of_subset nba hS x n) x


/-- In a deterministic region, two runs with the same start and the same letters
    are equal at every time. -/
theorem eq_of_deterministicOn_runs (nba : NA.Buchi Q Symbol) {D : Set Q}
    (hD : DeterministicOn nba D) {u v : ℕ → Q} {xs ys : ℕ → Symbol}
    (huD : ∀ n, u n ∈ D)
    (hletter : ∀ n, xs n = ys n) (hstart : u 0 = v 0)
    (hu : ∀ n, nba.Tr (u n) (xs n) (u (n + 1)))
    (hv : ∀ n, nba.Tr (v n) (ys n) (v (n + 1))) :
    u = v := by
  funext n
  induction n with
  | zero => exact hstart
  | succ n ih =>
    have htrv : nba.Tr (u n) (xs n) (v (n + 1)) := by
      simpa [ih, hletter n] using hv n
    exact hD (u n) (huD n) (xs n) (u (n + 1)) (v (n + 1)) (hu n) htrv


/-- At most one successor **inside `D`** per state of `D` (the thesis notion for
    a deterministic SCC; successors outside `D` are not tracked). -/
def DeterministicOnIn (nba : NA.Buchi Q Symbol) (D : Set Q) : Prop :=
  ∀ q ∈ D, ∀ x q1 q2, q1 ∈ D → q2 ∈ D →
    nba.Tr q x q1 → nba.Tr q x q2 → q1 = q2

lemma deterministicOnIn_of_deterministicOn (nba : NA.Buchi Q Symbol) {D : Set Q}
    (hD : DeterministicOn nba D) : DeterministicOnIn nba D :=
  fun q hq x q1 q2 _ _ h1 h2 => hD q hq x q1 q2 h1 h2

/-- Inside a deterministic region (successors restricted to `D`), the successor
    set of a tracked subset does not increase in cardinality. -/
theorem setImage_inter_ncard_le_of_deterministicOnIn [Finite Q]
    (nba : NA.Buchi Q Symbol) {D S : Set Q}
    (hD : DeterministicOnIn nba D) (hS : S ⊆ D) (x : Symbol) :
    (nba.setImage S x ∩ D).ncard ≤ S.ncard := by
  classical
  let T : Set Q := nba.setImage S x ∩ D
  let f : Q → Q := fun q' =>
    if h : ∃ q ∈ S, nba.Tr q x q' then Classical.choose h else q'
  have hf : ∀ q' ∈ T, f q' ∈ S := by
    intro q' hq'
    have hpre : ∃ q ∈ S, nba.Tr q x q' := by
      simpa only [LTS.setImage, Set.mem_iUnion, exists_prop, LTS.image,
        Set.mem_ofPred_eq] using hq'.1
    simp only [f, dite_eq_left hpre]
    exact (Classical.choose_spec hpre).1
  have hinj : Set.InjOn f T := by
    intro q1 hq1 q2 hq2 heq
    have hpre1 : ∃ q ∈ S, nba.Tr q x q1 := by
      simpa only [LTS.setImage, Set.mem_iUnion, exists_prop, LTS.image,
        Set.mem_ofPred_eq] using hq1.1
    have hpre2 : ∃ q ∈ S, nba.Tr q x q2 := by
      simpa only [LTS.setImage, Set.mem_iUnion, exists_prop, LTS.image,
        Set.mem_ofPred_eq] using hq2.1
    have hf1 : f q1 = Classical.choose hpre1 := by simp only [f, dite_eq_left hpre1]
    have hf2 : f q2 = Classical.choose hpre2 := by simp only [f, dite_eq_left hpre2]
    have hsame : Classical.choose hpre1 = Classical.choose hpre2 := by
      rw [← hf1, ← hf2]
      exact heq
    have hc1 := Classical.choose_spec hpre1
    have hc2 := Classical.choose_spec hpre2
    have htr2 : nba.Tr (Classical.choose hpre1) x q2 := by
      simpa [hsame] using hc2.2
    exact hD (Classical.choose hpre1) (hS hc1.1) x q1 q2 hq1.2 hq2.2 hc1.2 htr2
  exact Set.ncard_le_ncard_of_injOn f hf hinj

/-- Word-dependent iterated successor set inside `D`. -/
def iterImageSeq (nba : NA.Buchi Q Symbol) (D S : Set Q) (w : ℕ → Symbol) :
    ℕ → Set Q
  | 0 => S
  | n + 1 => nba.setImage (iterImageSeq nba D S w n) (w n) ∩ D

lemma iterImageSeq_subset_of_subset (nba : NA.Buchi Q Symbol) {D S : Set Q}
    (hS : S ⊆ D) (w : ℕ → Symbol) : ∀ n, iterImageSeq nba D S w n ⊆ D := by
  intro n
  induction n with
  | zero => simpa [iterImageSeq] using hS
  | succ n ih =>
    intro q hq
    simpa only [iterImageSeq] using hq.2

lemma iterImageSeq_ncard_antitone [Finite Q] (nba : NA.Buchi Q Symbol)
    {D S : Set Q} (hD : DeterministicOnIn nba D) (hS : S ⊆ D)
    (w : ℕ → Symbol) (n : ℕ) :
    (iterImageSeq nba D S w (n + 1)).ncard ≤
      (iterImageSeq nba D S w n).ncard :=
  setImage_inter_ncard_le_of_deterministicOnIn nba hD
    (iterImageSeq_subset_of_subset nba hS w n) (w n)

theorem exists_run_of_iterImageSeq_nonempty [Finite Q]
    (nba : NA.Buchi Q Symbol) {D S : Set Q} (hS : S ⊆ D)
    (w : ℕ → Symbol) (hne : ∀ n, (iterImageSeq nba D S w n).Nonempty) :
    ∃ u : ℕ → Q, u 0 ∈ S ∧ (∀ n, u n ∈ D) ∧
      ∀ n, nba.Tr (u n) (w n) (u (n + 1)) := by
  classical
  obtain ⟨u, huS, huR⟩ := konig_finite (iterImageSeq nba D S w)
    (fun n q q' => nba.Tr q (w n) q') hne (fun _ => Set.toFinite _) (by
      intro n q' hq'
      have himg : q' ∈ nba.setImage (iterImageSeq nba D S w n) (w n) := hq'.1
      rw [LTS.mem_setImage] at himg
      exact himg)
  refine ⟨u, ?_, ?_, huR⟩
  · simpa only [iterImageSeq] using huS 0
  · intro n
    cases n with
    | zero => exact hS (by simpa only [iterImageSeq] using huS 0)
    | succ n =>
      have h := huS (n + 1)
      simpa only [iterImageSeq] using h.2

end LeanNbadet.Determinize
