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



/-- At most one successor **inside `D`** per state of `D` (the thesis notion for
    a deterministic SCC; successors outside `D` are not tracked). -/
def DeterministicOnIn (nba : NA.Buchi Q Symbol) (D : Set Q) : Prop :=
  ∀ q ∈ D, ∀ x q1 q2, q1 ∈ D → q2 ∈ D →
    nba.Tr q x q1 → nba.Tr q x q2 → q1 = q2

/-- Word-dependent iterated successor set inside `D`. -/
def iterImageSeq (nba : NA.Buchi Q Symbol) (D S : Set Q) (w : ℕ → Symbol) :
    ℕ → Set Q
  | 0 => S
  | n + 1 => nba.setImage (iterImageSeq nba D S w n) (w n) ∩ D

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
