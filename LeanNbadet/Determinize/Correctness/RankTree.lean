/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Component
public import LeanNbadet.Determinize.RankTuple
public import LeanNbadet.Determinize.Correctness.RankTreeCore
public import LeanNbadet.Determinize.Correctness.ProfileTheory

/-!
# Rank-tree theory for `Component` (wrappers over `RankTuple`)

The generic rank-tree / rank-profile theory lives in `RankTreeCore.lean` over
the shared `RankTuple` structure.  This module re-exposes it with the
`Component` binder so the basic-construction proofs and call sites are
unchanged.  Most lemmas delegate to `RankTuple`; the `walkUp`-consuming ones
are re-proved because `RankTuple.walkUp`'s recursive `match` does not reduce
under the `Component`/`RankTuple` projection.

Thesis references: `det:494–516`, `det:1348–1372`.
-/
@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize RankTuple
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- Walk from position `i` up to the root via `parent`, collecting ranks. -/
noncomputable def walkUp {poolSize : ℕ} (c : Component Q poolSize) :
    ℕ → Fin c.arity → List ℕ
  | 0, _ => []
  | fuel + 1, j =>
    (c.rank j : ℕ) :: match c.parent j with
                | none => []
                | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else []

/-- `walkUp` on `fuel + 1` unfolds. -/
@[simp] theorem walkUp_succ {poolSize : ℕ} (c : Component Q poolSize) (fuel : ℕ)
    (j : Fin c.arity) :
    walkUp c (fuel + 1) j = (c.rank j : ℕ) :: match c.parent j with
                | none => ([] : List ℕ)
                | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else [] :=
  rfl

/-- The **rank-profile** of position `i` (thesis det:1348–1350). -/
noncomputable def rankProfile {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : List ℕ := (walkUp c c.arity i).reverse

/-- The rank-profile of a state `q` (requires `q ∈ Qt`). -/
noncomputable def rankProfileOf {poolSize : ℕ} (c : Component Q poolSize)
    (q : Q) (_hq : q ∈ c.Qt) : List ℕ :=
  match c.idxOf q with
  | some i => rankProfile c i
  | none => []

/-- The profile-of-state equals the profile at its (unique) position. -/
lemma rankProfileOf_eq_of_mem {poolSize : ℕ} (c : Component Q poolSize)
    (q : Q) (hq : q ∈ c.Qt) (i : Fin c.arity) (hi : q ∈ c.sets i) :
    rankProfileOf c q hq = rankProfile c i := by
  have hidx : c.idxOf q = some i := c.idxOf_eq_some_of_mem hi
  unfold rankProfileOf
  rw [hidx]

/-- `Soundness.walkUp` agrees pointwise with the canonical `RankTuple.walkUp`. -/
lemma walkUp_eq {poolSize : ℕ} (c : Component Q poolSize) (fuel : ℕ) (i : Fin c.arity) :
    walkUp c fuel i = RankTuple.walkUp (c : RankTuple Q poolSize) fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [walkUp_succ, RankTuple.walkUp_succ]
    split <;> simp_all

/-- `Soundness.rankProfile` agrees with the canonical `RankTuple.rankProfile`. -/
lemma rankProfile_eq {poolSize : ℕ} (c : Component Q poolSize) (i : Fin c.arity) :
    rankProfile c i = RankTuple.rankProfile (c : RankTuple Q poolSize) i := by
  unfold rankProfile RankTuple.rankProfile
  rw [walkUp_eq]

/-- `Soundness.rankProfileOf` agrees with the canonical `RankTuple.rankProfileOf`. -/
lemma rankProfileOf_eq {poolSize : ℕ} (c : Component Q poolSize) (q : Q) (hq : q ∈ c.Qt) :
    rankProfileOf c q hq = RankTuple.rankProfileOf (c : RankTuple Q poolSize) q hq := by
  unfold rankProfileOf RankTuple.rankProfileOf
  split <;> simp_all [rankProfile_eq]


lemma parent_right_of {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j) :
    (i : ℕ) < j := by
  exact
    RankTuple.parent_right_of (c := (c : RankTuple Q poolSize)) h

/-- If `parent i = some j`, then `rank j < rank i` (parent has smaller rank). -/
lemma parent_rank_lt {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j) :
    c.rank j < c.rank i := by
  exact
    RankTuple.parent_rank_lt (c := (c : RankTuple Q poolSize)) h

lemma parent_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j)
    {k : Fin c.arity} (hki : (i : ℕ) < k) (hkj : (k : ℕ) < j) :
    c.rank i ≤ c.rank k := by
  exact
    RankTuple.parent_interval (c := (c : RankTuple Q poolSize)) h hki hkj

lemma parent_eq_some {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity}
    (hij : (i : ℕ) < j) (hr : c.rank j < c.rank i)
    (hmin : ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j → c.rank i ≤ c.rank k') :
    c.parent i = some j := by
  exact
    RankTuple.parent_eq_some (c := (c : RankTuple Q poolSize)) hij hr hmin

lemma parent_none_no_smaller {poolSize : ℕ} (c : Component Q poolSize)
    {i : Fin c.arity} (h : c.parent i = none)
    {j : Fin c.arity} (hij : (i : ℕ) < j) :
    c.rank i ≤ c.rank j := by
  exact
    RankTuple.parent_none_no_smaller (c := (c : RankTuple Q poolSize)) h hij

lemma parent_strict_rank {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (hpi : c.parent i = none) (hij : (i : ℕ) < (j : ℕ)) :
    (c.rank i : ℕ) < c.rank j := by
  exact
    RankTuple.parent_strict_rank (c := (c : RankTuple Q poolSize)) hpi hij

lemma parent_interval_strict {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    (c.rank i : ℕ) < c.rank k := by
  exact
    RankTuple.parent_interval_strict (c := (c : RankTuple Q poolSize)) hpar hik hkp

lemma rankProfile_nonempty {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).length ≥ 1 := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_nonempty (c := (c : RankTuple Q poolSize)) i

lemma rankProfile_last {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).getLast? = some (c.rank i) := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_last (c := (c : RankTuple Q poolSize)) i

lemma rankProfile_kcutLast_ge_of_rank_ge {k poolSize : ℕ} {c : Component Q poolSize}
    (i : Fin c.arity) (hri : k ≤ (c.rank i : ℕ)) :
    k ≤ kcutLast k (rankProfile c i) := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_kcutLast_ge_of_rank_ge (c := (c : RankTuple Q poolSize)) i hri

lemma walkUp_mem_rank_pos {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (fuel : ℕ) (i : Fin c.arity) (r : ℕ), r ∈ walkUp c fuel i →
      ∃ u : Fin c.arity, (c.rank u : ℕ) = r ∧ (i : ℕ) ≤ (u : ℕ) := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_mem_rank_pos (c := (c : RankTuple Q poolSize))

lemma rankProfile_mem_pos {poolSize : ℕ} (c : Component Q poolSize) (i : Fin c.arity)
    (r : ℕ) (hr : r ∈ rankProfile c i) :
    ∃ u : Fin c.arity, (c.rank u : ℕ) = r ∧ (i : ℕ) ≤ (u : ℕ) := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_mem_pos (c := (c : RankTuple Q poolSize))
      i r (by simpa only [rankProfile_eq] using hr)

lemma walkUp_stable {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (n : ℕ) (j : Fin c.arity), c.arity ≤ (j : ℕ) + n →
      walkUp c n j = walkUp c (n + 1) j := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_stable (c := (c : RankTuple Q poolSize))

lemma walkUp_stable_ge {poolSize : ℕ} (c : Component Q poolSize)
    {j : Fin c.arity} {d : ℕ} (hd : c.arity ≤ (j : ℕ) + d) (n : ℕ) :
    walkUp c d j = walkUp c (d + n) j := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_stable_ge (c := (c : RankTuple Q poolSize)) hd n

lemma rankProfile_prefix_of_mem {poolSize : ℕ} (c : Component Q poolSize)
    {i u : Fin c.arity} (h : (c.rank u : ℕ) ∈ rankProfile c i) :
    ∃ rest, rankProfile c i = rankProfile c u ++ rest := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_prefix_of_mem (c := (c : RankTuple Q poolSize))
      (by simpa only [rankProfile_eq] using h)

lemma walkUp_rank_le_head {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (fuel : ℕ) (j : Fin c.arity), ∀ y ∈ walkUp c fuel j, y ≤ (c.rank j : ℕ) := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_rank_le_head (c := (c : RankTuple Q poolSize))

lemma walkUp_landing {poolSize : ℕ} (c : Component Q poolSize) (v : Fin c.arity) :
    ∀ (fuel : ℕ) (i : Fin c.arity), (i : ℕ) < (v : ℕ) → c.rank v < c.rank i →
      (v : ℕ) ≤ (i : ℕ) + fuel →
      ∃ w : Fin c.arity, (c.rank w : ℕ) ∈ walkUp c (fuel + 1) i ∧
        (w : ℕ) ≤ (v : ℕ) ∧ c.rank w ≤ c.rank v := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_landing (c := (c : RankTuple Q poolSize)) v

lemma rankProfile_elements_lt_poolSize {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : ∀ x ∈ rankProfile c i, x < poolSize := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_elements_lt_poolSize (c := (c : RankTuple Q poolSize)) i

lemma rankProfile_strictly_increasing {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : List.Pairwise (· < ·) (rankProfile c i) := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_strictly_increasing (c := (c : RankTuple Q poolSize)) i

lemma rankProfile_elems_le {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : ∀ x ∈ rankProfile c i, x ≤ (c.rank i : ℕ) := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_elems_le (c := (c : RankTuple Q poolSize)) i

lemma rankProfile_kcutLast_lt_of_rank_lt {k poolSize : ℕ} {c : Component Q poolSize}
    (i : Fin c.arity) (hri : (c.rank i : ℕ) < k) :
    kcutLast k (rankProfile c i) < k :=
  lt_of_le_of_lt (kcutLast_le_of_forall_le (c.rank i) (rankProfile_elems_le c i)) hri
/-- **k-cut prefix engine** (persistence route, ≥k sub-case): on a rank
    profile (strictly increasing), every element *below* the boundary rank
    `kcutLast k` is itself `< k` — the boundary is the FIRST `≥ k` rank on
    the path.  Hence a path element with `k ≤ r < kcutLast k` cannot exist. -/
lemma rankProfile_lt_kcutLast_lt_k {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) (k r : ℕ)
    (hr_mem : r ∈ rankProfile c i) (hr_lt : r < kcutLast k (rankProfile c i)) :
    r < k := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_lt_kcutLast_lt_k (c := (c : RankTuple Q poolSize))
      i k r (by simpa only [rankProfile_eq] using hr_mem)
      (by simpa only [rankProfile_eq] using hr_lt)

lemma parent_in_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i p j : Fin c.arity} (hpar : c.parent i = some p) (hij : (i : ℕ) < j)
    (hjp : (j : ℕ) < (p : ℕ)) :
    ∃ r : Fin c.arity, c.parent j = some r ∧ (j : ℕ) < (r : ℕ) ∧ (r : ℕ) ≤ (p : ℕ) := by
  exact
    RankTuple.parent_in_interval (c := (c : RankTuple Q poolSize)) hpar hij hjp

lemma walkUp_cons {poolSize : ℕ} (c : Component Q poolSize)
    (fuel : ℕ) (j : Fin c.arity) (p : Fin c.arity)
    (hpar : c.parent j = some p) :
    walkUp c (fuel + 1) j = (c.rank j : ℕ) :: walkUp c fuel p := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_cons (c := (c : RankTuple Q poolSize)) fuel j p hpar

lemma walkUp_cons_none {poolSize : ℕ} (c : Component Q poolSize)
    (fuel : ℕ) (j : Fin c.arity)
    (hpar : c.parent j = none) :
    walkUp c (fuel + 1) j = [(c.rank j : ℕ)] := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_cons_none (c := (c : RankTuple Q poolSize)) fuel j hpar

lemma walkUp_extra_left {poolSize : ℕ} (c : Component Q poolSize)
    (extra : ℕ) (k : Fin c.arity) :
    walkUp c (c.arity + extra - (k : ℕ)) k = walkUp c (c.arity - (k : ℕ)) k := by
  simpa only [walkUp_eq] using
    RankTuple.walkUp_extra_left (c := (c : RankTuple Q poolSize)) extra k

lemma rankProfile_cons_parent {poolSize : ℕ} (c : Component Q poolSize)
    {j p : Fin c.arity} (hpar : c.parent j = some p) :
    rankProfile c j = (rankProfile c p) ++ [(c.rank j : ℕ)] := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_cons_parent (c := (c : RankTuple Q poolSize)) hpar

lemma chain_split_of_bounded_candidate {poolSize : ℕ} (c : Component Q poolSize)
    (K : ℕ) (z w : Fin c.arity)
    (hz : K ≤ (c.rank z : ℕ)) (hw : (c.rank w : ℕ) < K)
    (hzw : (z : ℕ) ≤ (w : ℕ))
    (hexcl : ∀ j' : Fin c.arity, (z : ℕ) < (j' : ℕ) → (j' : ℕ) < (w : ℕ) →
      K ≤ (c.rank j' : ℕ)) :
    ∃ tail : List ℕ, rankProfile c z = rankProfile c w ++ tail ∧ ∀ x ∈ tail, K ≤ x := by
  simpa only [rankProfile_eq] using
    RankTuple.chain_split_of_bounded_candidate (c := (c : RankTuple Q poolSize))
      K z w hz hw hzw hexcl

lemma rankProfile_prefix_of_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ suffix : List ℕ, suffix ≠ [] ∧ rankProfile c k = rankProfile c p ++ suffix := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_prefix_of_interval (c := (c : RankTuple Q poolSize)) hpar hik hkp

/-- If `parent i = none`, then `rp i = [rank i]` (single-element profile). -/
lemma rankProfile_root {poolSize : ℕ} (c : Component Q poolSize)
    {i : Fin c.arity} (hpar : c.parent i = none) :
    rankProfile c i = [(c.rank i : ℕ)] := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_root (c := (c : RankTuple Q poolSize)) hpar

lemma rankProfile_head_le {poolSize : ℕ} (c : Component Q poolSize)
    (u : Fin c.arity) :
    ∃ (h : ℕ) (t : List ℕ) (j₀ : Fin c.arity),
      rankProfile c u = h :: t ∧ (u : ℕ) ≤ (j₀ : ℕ) ∧
      h = (c.rank j₀ : ℕ) ∧
      ∀ z : Fin c.arity, (u : ℕ) ≤ (z : ℕ) → h ≤ (c.rank z : ℕ) := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_head_le (c := (c : RankTuple Q poolSize)) u

lemma chain_descent_lt_split {poolSize : ℕ} (c : Component Q poolSize) (K : ℕ)
    (j : Fin c.arity) (hj : K ≤ (c.rank j : ℕ)) :
    (∃ t₀ child : Fin c.arity, (j : ℕ) ≤ (t₀ : ℕ) ∧ (c.rank t₀ : ℕ) < K ∧
        (∀ j' : Fin c.arity, (j : ℕ) < (j' : ℕ) → (j' : ℕ) < (t₀ : ℕ) →
          K ≤ (c.rank j' : ℕ)) ∧
        (j : ℕ) ≤ (child : ℕ) ∧ (child : ℕ) < (t₀ : ℕ) ∧
        c.parent child = some t₀ ∧ K ≤ (c.rank child : ℕ) ∧
        (∃ rest : List ℕ, rankProfile c j = rankProfile c child ++ rest)) ∨
    (∀ x ∈ rankProfile c j, K ≤ x) := by
  simpa only [rankProfile_eq] using
    RankTuple.chain_descent_lt_split (c := (c : RankTuple Q poolSize)) K j hj

lemma rankProfile_elements_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i m : Fin c.arity} (hpi : c.parent i = none) (him : (i : ℕ) < (m : ℕ))
    (x : ℕ) (hx : x ∈ rankProfile c m) : (c.rank i : ℕ) ≤ x := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_elements_bound (c := (c : RankTuple Q poolSize))
      hpi him x (by simpa only [rankProfile_eq] using hx)

lemma rankProfile_elements_strict_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i m : Fin c.arity} (hpi : c.parent i = none) (him : (i : ℕ) < (m : ℕ))
    (x : ℕ) (hx : x ∈ rankProfile c m) : (c.rank i : ℕ) < x := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_elements_strict_bound (c := (c : RankTuple Q poolSize))
      hpi him x (by simpa only [rankProfile_eq] using hx)

lemma rankProfile_extends {poolSize : ℕ} (c : Component Q poolSize)
    {i p : Fin c.arity} (hpar : c.parent i = some p)
    {k : Fin c.arity} (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ middle : List ℕ, rankProfile c k = rankProfile c p ++ middle ∧
      ∀ x ∈ middle, (c.rank i : ℕ) < x := by
  simpa only [rankProfile_eq] using
    RankTuple.rankProfile_extends (c := (c : RankTuple Q poolSize)) hpar hik hkp

lemma rp_idx {poolSize : ℕ} (c : Component Q poolSize)
    {p q : Fin c.arity} :
    (p : ℕ) < q ↔ profileLT (rankProfile c p) (rankProfile c q) := by
  simpa only [rankProfile_eq] using
    RankTuple.rp_idx (c := (c : RankTuple Q poolSize))

lemma profile_monotone {poolSize : ℕ}
    (c : Component Q poolSize) (ki : ℕ)
    {q q' : Q} (hq : q ∈ c.Qt) (hq' : q' ∈ c.Qt)
    (i : Fin c.arity) (hi : q ∈ c.sets i)
    (j : Fin c.arity) (hj : q' ∈ c.sets j)
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    profileLEk ki (rankProfileOf c q' hq') (rankProfileOf c q hq) := by
  simpa only [rankProfileOf_eq, rankProfile_eq] using
    RankTuple.profile_monotone (c := (c : RankTuple Q poolSize)) ki hq hq' i hi j hj hji

lemma cross_component_profileLEk_chain {poolSize_o poolSize_n : ℕ}
    (c_orig : Component Q poolSize_o) (c_norm : Component Q poolSize_n)
    (ψ : Fin c_orig.arity → Fin c_norm.arity)
    (P : Fin c_orig.arity → Prop)
    (h_rank_le : ∀ j : Fin c_orig.arity, P j →
      (c_norm.rank (ψ j) : ℕ) ≤ (c_orig.rank j : ℕ))
    (h_parent : ∀ j : Fin c_orig.arity, P j →
      c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j))
    (h_parent_stays : ∀ j : Fin c_orig.arity, P j →
      ∀ q : Fin c_orig.arity, c_orig.parent j = some q → P q)
    (k : ℕ) (p : Fin c_orig.arity) (hP_p : P p) :
    profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p) := by
  simpa only [rankProfile_eq] using
    RankTuple.cross_component_profileLEk_chain
      (c_orig := (c_orig : RankTuple Q poolSize_o))
      (c_norm := (c_norm : RankTuple Q poolSize_n)) ψ P h_rank_le h_parent h_parent_stays k p hP_p

lemma chain_split_head_le {poolSize : ℕ} (c : Component Q poolSize)
    (K : ℕ) (z w : Fin c.arity)
    (hz : K ≤ (c.rank z : ℕ)) (hw : (c.rank w : ℕ) < K)
    (hzw : (z : ℕ) < (w : ℕ))
    (hexcl : ∀ j' : Fin c.arity, (z : ℕ) < (j' : ℕ) → (j' : ℕ) < (w : ℕ) →
      K ≤ (c.rank j' : ℕ)) :
    ∃ b : ℕ, ∃ tail : List ℕ,
      rankProfile c z = rankProfile c w ++ (b :: tail) ∧
      K ≤ b ∧
      (∀ x ∈ (b :: tail), K ≤ x) ∧
      (∀ z' : Fin c.arity, (z : ℕ) ≤ (z' : ℕ) → (z' : ℕ) < (w : ℕ) →
        K ≤ (c.rank z' : ℕ) → b ≤ (c.rank z' : ℕ)) := by
  simpa only [rankProfile_eq] using
    RankTuple.chain_split_head_le (c := (c : RankTuple Q poolSize)) K z w hz hw hzw hexcl

end LeanNbadet.Determinize.Soundness
