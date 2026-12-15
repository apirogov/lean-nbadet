/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import LeanNbadet.Determinize.Pipeline

/-!
# Soundness step 3: the room bound (det:1508–1516)

## Contents
- `arity_doubles_of_red_emptyσ`, `red_ne_empty_ioσ`.
- The bounded-minimum argument (`exists_smallest_io_of_bounded`) and
  `exists_domRank_kσ`.
- `active_below_k_finiteσ`, `frozen_of_arity_geσ`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **Smallest infinitely-occurring value of a bounded sequence** (thesis
    det:1441: `k` is the smallest dominating rank appearing infinitely
    often). From `f i < B ∀i`: pigeonhole gives one value occurring i.o.;
    taking the smallest kills every smaller value eventually. -/
lemma exists_smallest_io_of_bounded (f : ℕ → ℕ) (B : ℕ) (hB : ∀ i, f i < B) :
    ∃ k, (∃ N, ∀ i ≥ N, k ≤ f i) ∧ (∀ d, ∃ i ≥ d, f i = k) := by
  classical
  have h_inf : ∃ v, {i | f i = v}.Infinite := by
    obtain ⟨⟨v, hv⟩, hinf⟩ := Finite.exists_infinite_fiber
      (fun i : ℕ => (⟨f i, hB i⟩ : Fin B))
    refine ⟨v, ?_⟩
    have heq : {i | f i = v} =
        (fun i : ℕ => (⟨f i, hB i⟩ : Fin B)) ⁻¹' {⟨v, hv⟩} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Fin.mk.injEq]
    rw [heq]
    exact Set.infinite_coe_iff.mp hinf
  obtain ⟨v, hv⟩ := h_inf
  set S : Set ℕ := { v | {i | f i = v}.Infinite } with hS
  have hne : S.Nonempty := ⟨v, hv⟩
  set k := sInf S with hk
  have hk_mem : {i | f i = k}.Infinite := Nat.sInf_mem hne
  refine ⟨k, ?_, ?_⟩
  · have hfin_below : ∀ j < k, {i | f i = j}.Finite := by
      intro j hj
      by_contra hn
      have hinf_j : {i | f i = j}.Infinite := Set.not_finite.mp hn
      have hjS : j ∈ S := hinf_j
      have hjk : j < sInf S := hk ▸ hj
      exact Nat.notMem_of_lt_sInf hjk hjS
    have hunion : (⋃ j ∈ Finset.range k, {i | f i = j}).Finite :=
      Set.Finite.biUnion (Set.toFinite _)
        (fun j hj => hfin_below j (Finset.mem_range.mp (Finset.mem_coe.mp hj)))
    obtain ⟨N, hN⟩ := hunion.bddAbove
    refine ⟨N + 1, fun i hi => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmemU : i ∈ (⋃ j ∈ Finset.range k, {i | f i = j}) := by
      rw [Set.mem_iUnion]
      refine ⟨f i, ?_⟩
      rw [Set.mem_iUnion]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
    have : i ≤ N := hN hmemU
    omega
  · intro d
    obtain ⟨i, hi_mem, hi_gt⟩ := hk_mem.exists_gt d
    exact ⟨i, Nat.le_of_lt hi_gt, hi_mem⟩

end LeanNbadet.Determinize.Soundness
