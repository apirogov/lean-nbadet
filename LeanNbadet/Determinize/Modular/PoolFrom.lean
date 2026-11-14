/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.EventFrom

/-!
# Eventual pool domination from the stabilized run profile

This file derives the thesis Step-3 fact that the rank pool along the terminal
tuple of an accepting run is eventually at least the minimal infinitely-often
dominating rank `k` (`det:1441–1536`).  The pool comparison is an internal
proof device: the final capstone `accepts_mDPA_of_eventual_mK` has no pool
hypothesis and discharges `accepts_mDPA_of_pool`'s `hpool` from the stabilized
global profile.

The argument has three layers, all at the arbitrary-start scale of
`Language.mRun`:

1. `step_profile_mono_succ_from_mK`: one-step `k`-cut monotonicity using only
   the event bound `k ≤ mK`.  If a position has rank `≥ k` the pool is already
   `≥ k`, which supplies the rank density below `k` needed by the `≥ k` seam;
   positions of rank `< k` use only the `domRank` bound.
2. `profileAtGlobalFrom_stabilizes_mK` / `mRun_kcutLast_ge_k_eventually_from`:
   the thesis Steps 2 and 3/4.  A late step with `poolSize < k` is handled at
   the smaller profile level `poolSize`, so no global density below `k` is
   assumed.
3. `mRun_poolSize_ge_k_eventually_from`: `kcutLast ≥ k` is a state rank, hence
   strictly below `poolSize`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- **Longer profiles are better:** if `x` is a proper prefix of `y`, then `y`
    is strictly `profileLT`-smaller than `x` (the common prefix is `x` and `y`
    is longer). -/
lemma profileLT_of_prefix {x y : List ℕ} (h : x <+: y) (hne : x ≠ y) :
    profileLT y x := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ [] := by
    intro hnil
    exact hne (by rw [hnil, List.append_nil])
  unfold profileLT
  have hmin : min (x ++ t).length x.length = x.length := by
    rw [List.length_append]
    omega
  rw [hmin]
  right
  refine ⟨by simp, ?_⟩
  rw [List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff_ne_nil.mpr ht)

/-- **Cut-level monotonicity transfer:** if the second profile is entirely below
    `pool ≤ k`, then `pool`-cut ordering implies `k`-cut ordering.  The `pool`-cut
    of `b` is `b` itself, and `k`-cuts are prefix extensions of `pool`-cuts. -/
lemma profileLEk_of_forall_lt_of_le {pool k : ℕ} (hpk : pool ≤ k) {a b : List ℕ}
    (hb : ∀ x ∈ b, x < pool) (h : profileLEk pool a b) : profileLEk k a b := by
  have hbpool : kcut pool b = b := kcut_of_all_lt hb
  have hbk : kcut k b = b := kcut_of_all_lt (fun x hx => lt_of_lt_of_le (hb x hx) hpk)
  have hpre : kcut pool a <+: kcut k a := kcut_prefix_of_le pool k a hpk
  change profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b
  rw [hbk]
  rcases h with hlt | heq
  · rw [hbpool] at hlt
    by_cases hxy : kcut pool a = kcut k a
    · rw [← hxy]
      exact Or.inl hlt
    · exact Or.inl (profileLT_trans (profileLT_of_prefix hpre hxy) hlt)
  · rw [hbpool] at heq
    by_cases hxy : kcut pool a = kcut k a
    · exact Or.inr (hxy.symm.trans heq)
    · exact Or.inl (by rw [← heq]; exact profileLT_of_prefix hpre hxy)

/-- **Arbitrary-start pool cardinality bound:** from step `1` on, the rank pool
    of the modular run is at most `|Q|`. -/
lemma mRun_poolSize_le_card_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) :
    (mRun nba σs dec s0 w n).poolSize ≤ Fintype.card Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact mTransition_poolSize_le_card nba _ (w m) dec σs

/-- **Arbitrary-start component arity bound:** from step `1` on, every tuple of
    the modular run has at most `|Q|` positions. -/
lemma mRun_arity_le_card_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (i : Fin σ.m) {n : ℕ} (hn : 0 < n) :
    ((mRun nba σs dec s0 w n).comps i).arity ≤ Fintype.card Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact finalComp_arity_le_card nba _ (w m) dec σs i


end LeanNbadet.Determinize
