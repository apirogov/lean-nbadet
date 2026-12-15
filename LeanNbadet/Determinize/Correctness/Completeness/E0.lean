/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Prelim.Konig

/-!
# completeness E0 — witness extraction (def:dpanbadefs, det:1691–1707)

The rank-`k` witness and its regime: from an accepting NBA run, extract the
stage `i₀` and rank bound `k` at which the deterministic pipeline becomes
non-trivial.

## Contents
- The canonical pipeline sequence (`pipeSeq`, `pipePrune`) built from the
  σ-general macro-state sequence.
- `exists_rank_witness` / the E0 regime (def:dpanbadefs, det:1691–1707).
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **Pigeonhole:** if no fixed value `p < e` occurs infinitely often, then
    eventually the sequence is `≥ e`. -/
lemma eventually_ge_of_no_iio (f : ℕ → ℕ) (e : ℕ)
    (h : ∀ p < e, ¬ ∃ᶠ n in atTop, f n = p) :
    ∀ᶠ n in atTop, e ≤ f n := by
  have key : ∀ m, (∀ p < m, ¬ ∃ᶠ n in atTop, f n = p) →
      ∀ᶠ n in atTop, m ≤ f n := by
    intro m
    induction m with
    | zero => intro _; exact Filter.Eventually.of_forall (fun n => Nat.zero_le _)
    | succ m ih =>
      intro hm
      have hprev := ih (fun p hp => hm p (Nat.lt_succ_of_lt hp))
      have hm' : ∀ᶠ n in atTop, f n ≠ m :=
        Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
      exact (hprev.and hm').mono (fun n hn => by omega)
  exact key e h

end LeanNbadet.Determinize.Completeness
