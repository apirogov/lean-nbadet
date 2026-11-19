/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Scc
public import Mathlib.Data.Set.Card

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

end LeanNbadet.Determinize
