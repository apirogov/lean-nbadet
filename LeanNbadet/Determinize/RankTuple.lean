/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ranked tuples (`RankTuple`) — the shared rank-tree vocabulary

A **ranked tuple** is an ordered tuple of pairwise-disjoint subsets of `Q`,
equipped with an **injective ranking** into a shared global pool.  It is the
common data of the basic construction's `Component` (`Determinize/Component.lean`)
and the modular construction's `MComponent`
(`Determinize/Modular/State.lean`): both extend it, the former additionally
requiring non-empty sets and positive arity.

All rank-tree / rank-profile theory (thesis det:494–516, 1348–1372) is stated
over this structure, so both constructions reuse it instead of duplicating the
definitions and proofs.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}

/-- The ranked-tuple data shared by `Component` and `MComponent`. -/
@[ext] structure RankTuple (Q : Type*) (poolSize : ℕ) where
  /-- Tuple length `n_i` (may be `0`). -/
  arity : ℕ
  /-- The ordered tuple `S₀, S₁, …, S_{n-1}` (left to right). -/
  sets : Fin arity → Set Q
  /-- The ranking: each position gets a rank in the global pool `Fin poolSize`. -/
  rank : Fin arity → Fin poolSize
  /-- Invariant: ranks are injective (no two positions share a rank). -/
  rank_injective : Function.Injective rank
  /-- Sets are pairwise disjoint. -/
  disjoint : ∀ i j : Fin arity, i ≠ j → Disjoint (sets i) (sets j)

namespace RankTuple

variable {poolSize : ℕ} (c : RankTuple Q poolSize)

attribute [local instance] Classical.propDecidable

/-- Union of all sets — all states tracked by this tuple. -/
def Qt : Set Q := ⋃ i : Fin c.arity, c.sets i

/-- Membership characterization of `Qt`. -/
lemma mem_Qt {q : Q} : q ∈ c.Qt ↔ ∃ i : Fin c.arity, q ∈ c.sets i := by
  simp [Qt]

/-- Union of all sets strictly left of position `i` (det:391). -/
def leftUnion (c : RankTuple Q poolSize) (i : Fin c.arity) : Set Q :=
  ⋃ j : {j : Fin c.arity // (j : ℕ) < i}, c.sets j

/-- **Reduced successors** (det:391): successors of `Sᵢ` not reached from any
    earlier set. -/
def reducedSucc {Symbol : Type*} (nba : NA.Buchi Q Symbol) (c : RankTuple Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  nba.setImage (c.sets i) x \ nba.setImage (c.leftUnion i) x

/-- Reduced successors at distinct positions are disjoint (det:391).

    For `i < j`, `S_i ⊆ leftUnion j` (position `i` is left of `j`), so
    `setImage (S_i) ⊆ setImage (leftUnion j)`; the reduced successor of `j`
    removes exactly the latter. -/
lemma reducedSucc_disjoint {Symbol : Type*} (nba : NA.Buchi Q Symbol)
    (c : RankTuple Q poolSize) (i j : Fin c.arity) (x : Symbol)
    (hij : i ≠ j) :
    Disjoint (reducedSucc nba c i x) (reducedSucc nba c j x) := by
  classical
  wlog hij' : (i : ℕ) < j
  · exact Disjoint.symm (reducedSucc_disjoint nba c j i x hij.symm)
  have h_Si_left : c.sets i ⊆ c.leftUnion j := by
    intro q hq
    rw [leftUnion]
    exact Set.mem_iUnion.mpr ⟨⟨i, hij'⟩, hq⟩
  have h_img_mono : nba.setImage (c.sets i) x ⊆ nba.setImage (c.leftUnion j) x := by
    intro q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨s, hs, htr⟩ := hq'
    exact ⟨s, h_Si_left hs, htr⟩
  refine Set.disjoint_left.mpr ?_
  intro q hqSi hqSj
  exact hqSj.2 (h_img_mono (Set.sdiff_subset hqSi))

/-- The union of all reduced successors equals the full image of `Qt` (det:391).

    `∪_j Δ_t(S_j, x) = Δ(∪_k S_k, x) = setImage(Qt, x)`. -/
lemma reducedSucc_union_eq_image {Symbol : Type*} (nba : NA.Buchi Q Symbol)
    (c : RankTuple Q poolSize) (x : Symbol) :
    (⋃ j : Fin c.arity, reducedSucc nba c j x) = nba.setImage c.Qt x := by
  ext q'
  constructor
  · intro hq'
    simp only [Set.mem_iUnion] at hq'
    obtain ⟨j, hj⟩ := hq'
    have h_img : q' ∈ nba.setImage (c.sets j) x := Set.sdiff_subset hj
    have h_Si_Qt : c.sets j ⊆ c.Qt := by
      intro q hq
      simp only [Qt, Set.mem_iUnion]
      exact ⟨j, hq⟩
    have h_mono : nba.setImage (c.sets j) x ⊆ nba.setImage c.Qt x := by
      intro q'' hq''
      rw [LTS.mem_setImage] at hq'' ⊢
      obtain ⟨s, hs, htr⟩ := hq''
      exact ⟨s, h_Si_Qt hs, htr⟩
    exact h_mono h_img
  · intro hq'
    rw [LTS.mem_setImage] at hq'
    obtain ⟨q, hq_qt, hq_tr⟩ := hq'
    simp only [Qt, Set.mem_iUnion] at hq_qt
    obtain ⟨j, hj⟩ := hq_qt
    have hq_img_j : q' ∈ nba.setImage (c.sets j) x :=
      LTS.tr_setImage hj hq_tr
    have hexists : ∃ k : Fin c.arity, (k : ℕ) ≤ j ∧
      q' ∈ nba.setImage (c.sets k) x ∧
      q' ∉ nba.setImage (c.leftUnion k) x := by
      classical
      have h_main : ∀ (n : ℕ), n ≤ (j : ℕ) →
        (∃ k : Fin c.arity, (k : ℕ) ≤ n ∧ q' ∈ nba.setImage (c.sets k) x) →
        ∃ k : Fin c.arity, (k : ℕ) ≤ n ∧
          q' ∈ nba.setImage (c.sets k) x ∧
          q' ∉ nba.setImage (c.leftUnion k) x := by
        intro n hn_le_j
        induction n using Nat.strongRecOn with
        | _ n' ih =>
          intro hwitness
          by_cases hn' : n' < c.arity
          · by_cases h_reaches : q' ∈ nba.setImage (c.sets ⟨n', hn'⟩) x
            · by_cases h_notin : q' ∉ nba.setImage (c.leftUnion ⟨n', hn'⟩) x
              · refine ⟨⟨n', hn'⟩, ?_, h_reaches, h_notin⟩
                exact Nat.le_refl n'
              · have h_in : q' ∈ nba.setImage (c.leftUnion ⟨n', hn'⟩) x :=
                  by simpa using h_notin
                rw [leftUnion] at h_in
                rw [LTS.mem_setImage] at h_in
                obtain ⟨s, hs, htr⟩ := h_in
                simp only [Set.mem_iUnion] at hs
                obtain ⟨msub, hs_mem⟩ := hs
                have hm_lt : (msub : ℕ) < n' := msub.prop
                have hm_reaches : q' ∈ nba.setImage (c.sets msub) x :=
                  LTS.tr_setImage hs_mem htr
                have hm_witness : ∃ k : Fin c.arity, (k : ℕ) ≤ msub ∧
                  q' ∈ nba.setImage (c.sets k) x :=
                  ⟨msub, Nat.le_refl _, hm_reaches⟩
                obtain ⟨k, hk_le_m, hk_img, hk_notin⟩ :=
                  ih (msub : ℕ) hm_lt (by omega) hm_witness
                refine ⟨k, ?_, hk_img, hk_notin⟩
                omega
            · obtain ⟨k, hk_le_n', hk_img⟩ := hwitness
              by_cases hk_eq : (k : ℕ) = n'
              · subst hk_eq
                exact absurd hk_img h_reaches
              · have hk_lt : (k : ℕ) < n' := by omega
                have hk_witness : ∃ k' : Fin c.arity, (k' : ℕ) ≤ k ∧
                  q' ∈ nba.setImage (c.sets k') x :=
                  ⟨k, Nat.le_refl _, hk_img⟩
                obtain ⟨k2, hk2_le_k, hk2_img, hk2_notin⟩ :=
                  ih (k : ℕ) hk_lt (by omega) hk_witness
                refine ⟨k2, ?_, hk2_img, hk2_notin⟩
                omega
          · obtain ⟨k, hk_le_n', hk_img⟩ := hwitness
            have hk_lt : (k : ℕ) < n' := by omega
            have hk_witness : ∃ k' : Fin c.arity, (k' : ℕ) ≤ k ∧
              q' ∈ nba.setImage (c.sets k') x :=
              ⟨k, Nat.le_refl _, hk_img⟩
            obtain ⟨k2, hk2_le_k, hk2_img, hk2_notin⟩ :=
              ih (k : ℕ) hk_lt (by omega) hk_witness
            refine ⟨k2, ?_, hk2_img, hk2_notin⟩
            omega
      exact h_main j (Nat.le_refl _) ⟨j, Nat.le_refl _, hq_img_j⟩
    obtain ⟨k, _, hk_img, hk_notin_left⟩ := hexists
    exact Set.mem_iUnion.mpr ⟨k, ⟨hk_img, hk_notin_left⟩⟩

/-- The **parent** of position `i`: the nearest position `j > i` with smaller
    rank.  Thesis (det:496). -/
noncomputable def parent (i : Fin c.arity) : Option (Fin c.arity) :=
  if h : ∃ j : Fin c.arity, (i : ℕ) < j ∧ c.rank j < c.rank i ∧
         ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < j → c.rank i ≤ c.rank k
  then some (Classical.choose h) else none

/-- The **left subtree boundary** of position `i`.  Thesis (det:508). -/
noncomputable def leftBound (i : Fin c.arity) : Option (Fin c.arity) :=
  if h : ∃ j : Fin c.arity, (j : ℕ) < i ∧ c.rank j ≤ c.rank i ∧
         ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < i → c.rank i < c.rank k
  then some (Classical.choose h) else none

/-- The **subtree set** at position `i`.  Thesis (det:607). -/
noncomputable def subtree (i : Fin c.arity) : Set Q :=
  match c.leftBound i with
  | none => ⋃ k : Fin c.arity, if (k : ℕ) ≤ i then c.sets k else (∅ : Set Q)
  | some j => ⋃ k : Fin c.arity,
      if (j : ℕ) < k ∧ (k : ℕ) ≤ i then c.sets k else (∅ : Set Q)

/-- Find the position of state `q` in the tuple (unique by disjointness). -/
noncomputable def idxOf (q : Q) : Option (Fin c.arity) :=
  if h : ∃ i : Fin c.arity, q ∈ c.sets i
  then some (Classical.choose h) else none

/-- State `q` belongs to at most one set (by disjointness). -/
lemma idxOf_unique {q : Q} {i j : Fin c.arity}
    (hi : q ∈ c.sets i) (hj : q ∈ c.sets j) : i = j := by
  by_contra hne
  exact (Set.disjoint_left.mp (c.disjoint i j hne) hi) hj

/-- The index of a member is its position. -/
lemma idxOf_eq_some_of_mem {q : Q} {j : Fin c.arity} (h : q ∈ c.sets j) :
    c.idxOf q = some j := by
  change (if h' : ∃ i : Fin c.arity, q ∈ c.sets i
        then some (Classical.choose h') else none) = some j
  rw [dite_eq_left ⟨j, h⟩]
  have hs := Classical.choose_spec (show ∃ i : Fin c.arity, q ∈ c.sets i from ⟨j, h⟩)
  exact congrArg some (c.idxOf_unique hs h)

/-- Walk from position `i` up to the root via `parent`, collecting ranks. -/
noncomputable def walkUp : ℕ → Fin c.arity → List ℕ
  | 0, _ => []
  | fuel + 1, j =>
    (c.rank j : ℕ) :: match c.parent j with
                | none => []
                | some p => if (j : ℕ) < (p : ℕ) then walkUp fuel p else []

/-- `walkUp` on `fuel + 1` unfolds. -/
@[simp] theorem walkUp_succ (fuel : ℕ) (j : Fin c.arity) :
    c.walkUp (fuel + 1) j = (c.rank j : ℕ) :: match c.parent j with
                | none => ([] : List ℕ)
                | some p => if (j : ℕ) < (p : ℕ) then c.walkUp fuel p else [] := by
  rfl

/-- The **rank-profile** of position `i`.  Thesis (det:1348–1350). -/
noncomputable def rankProfile (i : Fin c.arity) : List ℕ :=
  (c.walkUp c.arity i).reverse

/-- The rank-profile of a state `q` (requires `q ∈ Qt`). -/
noncomputable def rankProfileOf (q : Q) (_hq : q ∈ c.Qt) : List ℕ :=
  match c.idxOf q with
  | some i => c.rankProfile i
  | none => []

/-- The profile-of-state equals the profile at its (unique) position. -/
lemma rankProfileOf_eq_of_mem (q : Q) (hq : q ∈ c.Qt) (i : Fin c.arity)
    (hi : q ∈ c.sets i) : c.rankProfileOf q hq = c.rankProfile i := by
  have hidx : c.idxOf q = some i := c.idxOf_eq_some_of_mem hi
  unfold rankProfileOf
  rw [hidx]

/-- An arity-one tuple has the singleton walk at its unique position. -/
lemma walkUp_arity_one (c : RankTuple Q poolSize) (h1 : c.arity = 1)
    (i : Fin c.arity) (hi : (i : ℕ) = 0) :
    c.walkUp c.arity i = [((c.rank i : Fin poolSize) : ℕ)] := by
  have har : c.arity = (c.arity - 1) + 1 := by omega
  rw [har, RankTuple.walkUp_succ]
  have hnone : c.parent i = none := by
    unfold RankTuple.parent
    rw [dite_eq_right]
    rintro ⟨j, hij, _hr, _hmin⟩
    have hj := j.isLt
    omega
  rw [hnone]

end RankTuple

end LeanNbadet.Determinize
