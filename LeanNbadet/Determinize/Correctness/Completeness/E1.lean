/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E0

/-!
# completeness E1 — the run-DAG (det:1557–1568)

Level `i` has the sets of the `i`-th macro state as nodes; an edge
`S_{i,j} → S_{i+1,j'}` exists when the reduced successors of `S_{i,j}` meet
`S_{i+1,j'}`.  Marked nodes are the accepting successors.

## Contents
- `S`, `dagPiece`, `dagEdge`, `dagMarked`, `BadPath` (the DAG API).
- Reindexing (`dagEdge_reindex`, `not_dagMarked_reindex`).
- `exists_nacc_of_not_marked`, `successor_coverage` (the finite-branching
  properties consumed by König).
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## E1 — the run-DAG (det:1557–1568)

Level `i` has the sets of the `i`-th macro state as nodes; an edge
`S_{i,j} → S_{i+1,j'}` exists when the reduced successors of `S_{i,j}`
land in `S_{i+1,j'}`; the edge is MARKED when all of them are accepting;
a BAD PATH is an infinite path of unmarked edges. -/

/-- The `j`-th set of the `i`-th macro state — a node of the run-DAG. -/
def S [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity) : Set Q :=
  (pipeSeq nba hne htotal w i).comp.sets j

/-- The piece of reduced successors of `S_{i,j}` that lands in
    `S_{i+1,j'}`. -/
def dagPiece [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity) : Set Q :=
  reducedSucc nba (pipeSeq nba hne htotal w i).comp j (w i)
    ∩ S nba hne htotal w (i + 1) j'

/-- A run-DAG edge: the piece is nonempty (det:1557–1563). -/
def dagEdge [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity) : Prop :=
  (dagPiece nba hne htotal w i j j').Nonempty

/-- A marked edge: only accepting reduced successors of the source set
    land in the target set (det:1564–1567). -/
def dagMarked [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity) : Prop :=
  dagPiece nba hne htotal w i j j' ⊆ nba.accept

/-- A bad path of the run-DAG: every edge along it is unmarked
    (det:1568). -/
def BadPath [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : ∀ i, p i < (pipeSeq nba hne htotal w i).comp.arity),
    (∀ i, dagEdge nba hne htotal w i ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)
    ∧ (∀ i, ¬ dagMarked nba hne htotal w i ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)

/-- Transport a run-DAG edge across a propositionally equal time index. -/
lemma dagEdge_reindex [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {a b : ℕ} (h : a = b) {p₁ p₂ : ℕ}
    (ha1 : p₁ < (pipeSeq nba hne htotal w a).comp.arity)
    (ha2 : p₂ < (pipeSeq nba hne htotal w (a + 1)).comp.arity)
    (hb1 : p₁ < (pipeSeq nba hne htotal w b).comp.arity)
    (hb2 : p₂ < (pipeSeq nba hne htotal w (b + 1)).comp.arity)
    (hedge : dagEdge nba hne htotal w a ⟨p₁, ha1⟩ ⟨p₂, ha2⟩) :
    dagEdge nba hne htotal w b ⟨p₁, hb1⟩ ⟨p₂, hb2⟩ := by
  subst h
  exact hedge

/-- Transport an unmarkedness witness across a propositionally equal time
    index. -/
lemma not_dagMarked_reindex [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {a b : ℕ} (h : a = b) {p₁ p₂ : ℕ}
    (ha1 : p₁ < (pipeSeq nba hne htotal w a).comp.arity)
    (ha2 : p₂ < (pipeSeq nba hne htotal w (a + 1)).comp.arity)
    (hb1 : p₁ < (pipeSeq nba hne htotal w b).comp.arity)
    (hb2 : p₂ < (pipeSeq nba hne htotal w (b + 1)).comp.arity)
    (hnm : ¬ dagMarked nba hne htotal w a ⟨p₁, ha1⟩ ⟨p₂, ha2⟩) :
    ¬ dagMarked nba hne htotal w b ⟨p₁, hb1⟩ ⟨p₂, hb2⟩ := by
  subst h
  exact hnm

/-- **The key content of an unmarked edge:** it carries a non-accepting
    reduced successor into the target. -/
lemma exists_nacc_of_not_marked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    (j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity)
    (hedge : dagEdge nba hne htotal w i j j')
    (hnm : ¬ dagMarked nba hne htotal w i j j') :
    ∃ q ∈ dagPiece nba hne htotal w i j j', q ∉ nba.accept := by
  obtain ⟨q, hq⟩ := hedge
  rw [dagMarked] at hnm
  by_contra h
  push Not at h
  exact hnm fun q' hq' => h q' hq'

/-- **Successor coverage:** every reduced successor of a level-`i` node
    lands in some level-`(i+1)` node — `prune`/`merge`/`normalize` only
    remove empty entries and union sets, so the successor must reappear. -/
lemma successor_coverage [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeq nba hne htotal w i).comp.arity)
    {q : Q} (hq : q ∈ reducedSucc nba (pipeSeq nba hne htotal w i).comp j (w i)) :
    ∃ j' : Fin (pipeSeq nba hne htotal w (i + 1)).comp.arity,
      q ∈ (pipeSeq nba hne htotal w (i + 1)).comp.sets j' := by
  have hposN : 0 < (normalize (prune (step nba
      ((pipeSeq nba hne htotal w i).comp) (w i))).slice).length :=
    htrans_of_total nba htotal w i ((pipeSeq nba hne htotal w i))
  -- 1. q lies in a step entry (left or right child of node j)
  have hunion := reducedSucc_eq_leftChild_union_rightChild nba
    ((pipeSeq nba hne htotal w i).comp) j (w i)
  have hstep : q ∈ ⋃ e ∈ step nba ((pipeSeq nba hne htotal w i).comp) (w i), e.s := by
    simp only [Set.mem_iUnion]
    have hdisj : q ∈ leftChild nba ((pipeSeq nba hne htotal w i).comp) j (w i)
        ∨ q ∈ rightChild nba ((pipeSeq nba hne htotal w i).comp) j (w i) := by
      have hq2 := hq
      rw [hunion] at hq2
      exact hq2
    rcases hdisj with h | h
    · refine ⟨⟨leftChild nba ((pipeSeq nba hne htotal w i).comp) j (w i),
        ((pipeSeq nba hne htotal w i).poolSize + (j : ℕ))⟩, ?_, h⟩
      simp only [step, List.mem_flatMap, List.mem_range]
      refine ⟨(j : ℕ), j.isLt, ?_⟩
      rw [dite_eq_left j.isLt]
      simp
    · refine ⟨⟨rightChild nba ((pipeSeq nba hne htotal w i).comp) j (w i),
        (((pipeSeq nba hne htotal w i).comp.rank j : ℕ))⟩, ?_, h⟩
      simp only [step, List.mem_flatMap, List.mem_range]
      refine ⟨(j : ℕ), j.isLt, ?_⟩
      rw [dite_eq_left j.isLt]
      simp
  -- 2-4. prune/merge/normalize preserve the union
  have hprune := prune_preserves_union (step nba ((pipeSeq nba hne htotal w i).comp) (w i)) hstep
  have hmg := mergeSlice_union
    (identityMergeSpec (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
      (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank
      (by have hlen := normalize_length
            (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
          omega))
    q hprune
  have hnorm := normalize_preserves_union _ q hmg
  -- 5. transport to the transition slice (bare list equality via the identities)
  have heq : normalize (mergeSlice (prune (step nba
        ((pipeSeq nba hne htotal w i).comp) (w i))).slice
        (identityMergeSpec (prune (step nba
          ((pipeSeq nba hne htotal w i).comp) (w i))).slice
          (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank
          (by have hlen := normalize_length
                (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
              omega)))
      = transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
          (identityMergeStrategy Q) hposN := by
    rw [transSliceM_identity]
    rw [show normalize (mergeSlice (prune (step nba
          ((pipeSeq nba hne htotal w i).comp) (w i))).slice
          (identityMergeSpec (prune (step nba
            ((pipeSeq nba hne htotal w i).comp) (w i))).slice
            (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank
            (by have hlen := normalize_length
                  (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
                omega)))
          = normalize (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
      from by rw [mergeSlice_identity]]
  have hnorm' : q ∈ ⋃ e ∈ transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN, e.s := by
    rw [← heq]
    exact hnorm
  -- 6. extract the target node
  rw [Set.mem_iUnion] at hnorm'
  obtain ⟨e, hqe⟩ := hnorm'
  rw [Set.mem_iUnion] at hqe
  obtain ⟨he, hqe⟩ := hqe
  have heL : e ∈ (transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN) := he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heL
  refine ⟨⟨k, ?_⟩, ?_⟩
  · change k < (transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN).length
    exact hk
  · change q ∈ ((transSliceM nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (identityMergeStrategy Q) hposN).get ⟨k, hk⟩).s
    rw [List.get_eq_getElem, hget]
    exact hqe

/-! ## E1 σ-general — the run-DAG over an arbitrary merge strategy -/

/-- The `j`-th set of the `i`-th σ-general macro state. -/
def Sσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity) : Set Q :=
  (pipeSeqσ nba σs hne htotal w i).comp.sets j

/-- The piece of reduced successors of `Sσ i j` landing in `Sσ (i+1) j'`. -/
def dagPieceσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (j' : Fin (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity) : Set Q :=
  reducedSucc nba (pipeSeqσ nba σs hne htotal w i).comp j (w i)
    ∩ Sσ nba σs hne htotal w (i + 1) j'

/-- A σ-general run-DAG edge: the piece is nonempty. -/
def dagEdgeσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (j' : Fin (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity) : Prop :=
  (dagPieceσ nba σs hne htotal w i j j').Nonempty

/-- A σ-general marked edge: only accepting successors land in the target. -/
def dagMarkedσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (j' : Fin (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity) : Prop :=
  dagPieceσ nba σs hne htotal w i j j' ⊆ nba.accept

/-- A σ-general bad path: every edge along it is unmarked. -/
def BadPathσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : ∀ i, p i < (pipeSeqσ nba σs hne htotal w i).comp.arity),
    (∀ i, dagEdgeσ nba σs hne htotal w i ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)
    ∧ (∀ i, ¬ dagMarkedσ nba σs hne htotal w i ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)

/-- **The key content of an unmarked σ-edge:** it carries a non-accepting
    reduced successor into the target. -/
lemma exists_nacc_of_not_markedσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity)
    (j' : Fin (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity)
    (hedge : dagEdgeσ nba σs hne htotal w i j j')
    (hnm : ¬ dagMarkedσ nba σs hne htotal w i j j') :
    ∃ q ∈ dagPieceσ nba σs hne htotal w i j j', q ∉ nba.accept := by
  obtain ⟨q, hq⟩ := hedge
  rw [dagMarkedσ] at hnm
  by_contra h
  push Not at h
  exact hnm fun q' hq' => h q' hq'

/-- **Successor coverage (σ-general):** every reduced successor of a level-`i`
    node lands in some level-`(i+1)` node.  The union-preservation chain
    `prune_preserves_union → mergeSlice_union (σ) → normalize_preserves_union`
    is strategy-generic. -/
lemma successor_coverageσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ)
    (j : Fin (pipeSeqσ nba σs hne htotal w i).comp.arity)
    {q : Q} (hq : q ∈ reducedSucc nba (pipeSeqσ nba σs hne htotal w i).comp j (w i)) :
    ∃ j' : Fin (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity,
      q ∈ (pipeSeqσ nba σs hne htotal w (i + 1)).comp.sets j' := by
  have hposN : 0 < (normalize (prune (step nba
      ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice).length :=
    htrans_of_total nba htotal w i ((pipeSeqσ nba σs hne htotal w i))
  -- 1. q lies in a step entry (left or right child of node j)
  have hunion := reducedSucc_eq_leftChild_union_rightChild nba
    ((pipeSeqσ nba σs hne htotal w i).comp) j (w i)
  have hstep : q ∈ ⋃ e ∈ step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i), e.s := by
    simp only [Set.mem_iUnion]
    have hdisj : q ∈ leftChild nba ((pipeSeqσ nba σs hne htotal w i).comp) j (w i)
        ∨ q ∈ rightChild nba ((pipeSeqσ nba σs hne htotal w i).comp) j (w i) := by
      have hq2 := hq
      rw [hunion] at hq2
      exact hq2
    rcases hdisj with h | h
    · refine ⟨⟨leftChild nba ((pipeSeqσ nba σs hne htotal w i).comp) j (w i),
        ((pipeSeqσ nba σs hne htotal w i).poolSize + (j : ℕ))⟩, ?_, h⟩
      simp only [step, List.mem_flatMap, List.mem_range]
      refine ⟨(j : ℕ), j.isLt, ?_⟩
      rw [dite_eq_left j.isLt]
      simp
    · refine ⟨⟨rightChild nba ((pipeSeqσ nba σs hne htotal w i).comp) j (w i),
        (((pipeSeqσ nba σs hne htotal w i).comp.rank j : ℕ))⟩, ?_, h⟩
      simp only [step, List.mem_flatMap, List.mem_range]
      refine ⟨(j : ℕ), j.isLt, ?_⟩
      rw [dite_eq_left j.isLt]
      simp
  -- 2-4. prune/merge/normalize preserve the union
  have hprune := prune_preserves_union
    (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)) hstep
  have hmg := mergeSlice_union
    (σs.choose (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice
      (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).domRank
      (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).green
      (by have hlen := normalize_length
            (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice
          omega))
    q hprune
  have hnorm := normalize_preserves_union _ q hmg
  have hnorm' : q ∈ ⋃ e ∈ transSliceM nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)
      σs hposN, e.s := by
    simpa only [transSliceM] using hnorm
  -- 5. extract the target node
  rw [Set.mem_iUnion] at hnorm'
  obtain ⟨e, hqe⟩ := hnorm'
  rw [Set.mem_iUnion] at hqe
  obtain ⟨he, hqe⟩ := hqe
  have heL : e ∈ (transSliceM nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)
      σs hposN) := he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp heL
  refine ⟨⟨k, ?_⟩, ?_⟩
  · change k < (transSliceM nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)
      σs hposN).length
    exact hk
  · change q ∈ ((transSliceM nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)
      σs hposN).get ⟨k, hk⟩).s
    rw [List.get_eq_getElem, hget]
    exact hqe

/-- Transport a σ-general run-DAG edge across a propositionally equal time
    index. -/
lemma dagEdge_reindexσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {a b : ℕ} (h : a = b) {p₁ p₂ : ℕ}
    (ha1 : p₁ < (pipeSeqσ nba σs hne htotal w a).comp.arity)
    (ha2 : p₂ < (pipeSeqσ nba σs hne htotal w (a + 1)).comp.arity)
    (hb1 : p₁ < (pipeSeqσ nba σs hne htotal w b).comp.arity)
    (hb2 : p₂ < (pipeSeqσ nba σs hne htotal w (b + 1)).comp.arity)
    (hedge : dagEdgeσ nba σs hne htotal w a ⟨p₁, ha1⟩ ⟨p₂, ha2⟩) :
    dagEdgeσ nba σs hne htotal w b ⟨p₁, hb1⟩ ⟨p₂, hb2⟩ := by
  subst h
  exact hedge

/-- Transport σ-general unmarkedness across a propositionally equal time
    index. -/
lemma not_dagMarked_reindexσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {a b : ℕ} (h : a = b) {p₁ p₂ : ℕ}
    (ha1 : p₁ < (pipeSeqσ nba σs hne htotal w a).comp.arity)
    (ha2 : p₂ < (pipeSeqσ nba σs hne htotal w (a + 1)).comp.arity)
    (hb1 : p₁ < (pipeSeqσ nba σs hne htotal w b).comp.arity)
    (hb2 : p₂ < (pipeSeqσ nba σs hne htotal w (b + 1)).comp.arity)
    (hnm : ¬ dagMarkedσ nba σs hne htotal w a ⟨p₁, ha1⟩ ⟨p₂, ha2⟩) :
    ¬ dagMarkedσ nba σs hne htotal w b ⟨p₁, hb1⟩ ⟨p₂, hb2⟩ := by
  subst h
  exact hnm


end LeanNbadet.Determinize.Completeness
