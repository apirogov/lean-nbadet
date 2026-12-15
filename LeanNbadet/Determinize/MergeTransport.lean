/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.RankShift
public import LeanNbadet.Determinize.Data.RankTuple
public import LeanNbadet.Determinize.Correctness.RankTreeCore

/-!
# Merge/normalize transport

Generic append, restriction, relabel, and normalization facts for pre-slices and
merged slices, shared by the base and modular constructions.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Extensionality for `PreEntry` (no global `@[ext]`). -/
private lemma preEntry_ext {a b : PreEntry Q} (hs : a.s = b.s) (hr : a.r = b.r) : a = b := by
  cases a; cases b; simp_all

namespace RankTuple

end RankTuple

namespace MergeSpec

end MergeSpec

/-- **Singleton-group merged entry:** if `last` is the only position of its group,
    the merged entry of that group is `last` itself. -/
lemma mergedEntry_eq_of_single_group {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    (last : Fin ps.length) (j : Fin (σ.grpMax + 1))
    (hj : (j : ℕ) = σ.grp last)
    (hsingle : ∀ i : Fin ps.length, σ.grp i = σ.grp last → i = last) :
    mergedEntry ps σ j = ps[last] := by
  refine preEntry_ext ?_ ?_
  · simp only [mergedEntry]
    rw [hj]
    ext q
    simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
    constructor
    · rintro ⟨i, hi, hq⟩
      rw [hsingle i hi] at hq
      exact hq
    · intro hq
      exact ⟨last, rfl, hq⟩
  · simp only [mergedEntry]
    rw [hj]
    have hset : {x | ∃ i : Fin ps.length, σ.grp i = σ.grp last ∧ (ps[i]'i.isLt).r = x}
        = {(ps[last]'last.isLt).r} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [hsingle i hi]
      · rintro rfl
        exact ⟨last, rfl, rfl⟩
    rw [hset, csInf_singleton]

/-- If every rank is below the merge key, condition C1 forces every group to be
a singleton, so merging does not change the slice. -/
lemma mergeSlice_eq_self_of_forall_lt {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    (hlt : ∀ i : Fin ps.length, (ps[i]'i.isLt).r < K) :
    mergeSlice ps σ = ps := by
  have hinj : ∀ i j : Fin ps.length, σ.grp i = σ.grp j → i = j := by
    intro i j hij
    apply Fin.ext
    exact (σ.lt_k_single i (hlt i) j hij.symm).symm
  have hstrict : ∀ i j : Fin ps.length, i < j → σ.grp i < σ.grp j := by
    intro i j hij
    have hle := σ.mono i j (Nat.le_of_lt hij)
    have hne : σ.grp i ≠ σ.grp j := by
      intro heq
      have := hinj i j heq
      exact (Fin.ne_of_lt hij) this
    omega
  have hlower : ∀ n (hn : n < ps.length), n ≤ σ.grp ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hn' : n < ps.length := by omega
      have hstep : σ.grp ⟨n, hn'⟩ < σ.grp ⟨n + 1, hn⟩ :=
        hstrict ⟨n, hn'⟩ ⟨n + 1, hn⟩ (by simp)
      have hprev := ih hn'
      have hidx : σ.grp ⟨(⟨n, hn'⟩ : Fin ps.length).val + 1, hn⟩
          = σ.grp ⟨n + 1, hn⟩ := congrArg σ.grp (Fin.ext rfl)
      rw [hidx] at hstep
      omega
  have hupper : ∀ n (hn : n < ps.length), σ.grp ⟨n, hn⟩ ≤ n := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := σ.start0
      simpa using h0
    | succ n ih =>
      intro hn
      have hn' : n < ps.length := by omega
      have hskip := σ.noSkip ⟨n, hn'⟩ hn
      have hprev := ih hn'
      have hidx : σ.grp ⟨(⟨n, hn'⟩ : Fin ps.length).val + 1, hn⟩
          = σ.grp ⟨n + 1, hn⟩ := congrArg σ.grp (Fin.ext rfl)
      rw [hidx] at hskip
      omega
  have hgrp : ∀ i : Fin ps.length, σ.grp i = (i : ℕ) := by
    intro i
    exact le_antisymm (hupper i i.isLt) (hlower i i.isLt)
  apply List.ext_getElem
  · rw [mergeSlice_length, σ.grpMax_eq_of_injective hinj]
  · intro n hn1 hn2
    have hn1' : n < σ.grpMax + 1 := by
      rwa [σ.grpMax_eq_of_injective hinj]
    let j : Fin (σ.grpMax + 1) := ⟨n, hn1'⟩
    let i : Fin ps.length := ⟨n, hn2⟩
    rw [mergeSlice_getElem σ j hn1]
    have hme := mergedEntry_eq_of_single_group σ i j (by simp [j, i, hgrp]) (by
      intro l hl
      exact hinj l i (by simpa [hgrp] using hl))
    simpa [i] using hme

end LeanNbadet.Determinize
