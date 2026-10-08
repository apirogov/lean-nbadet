/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E2Transition

/-!
# completeness E3 — the run-DAG witness and `lem:goodpieces`
(lem:goodpieces, det:1849–1913; `lem:dpa_to_nba`, det:1916–1951)

## Contents
- The predicate-parameterized reachability `Reach` with the `BadReach`
  (rank `< k`) and `UReach` (unmarked) instances, and their bound/start laws.
- The fresh-rank and lineage facts (`green_lt_poolSize`,
  `k_lineage_step`, `left_no_entry`).
- `unmarked_length_bound` (König), `good_reach`, `goodpieces` (lem:goodpieces, det:1849–1913).
- The checkpoint segments (`RunSeg`, `RunSegAcc`, `ckLen`, `ckTimes`) and
  `exists_accepting_run` (E3 finale).
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- Reachability along unmarked run-DAG edges, where the level-`s` position
    must satisfy the predicate `P s`.  `BadReach` instantiates `P` with the
    dense-rank bound `< k`, `UReach` with `True`. -/
inductive Reach [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t j₀ : ℕ)
    (P : (s : ℕ) → Fin (pipeSeq nba hne htotal w (t + s)).comp.arity → Prop) :
    ℕ → ℕ → Prop
  | zero (hb : j₀ < (pipeSeq nba hne htotal w t).comp.arity)
      (hr : P 0 ⟨j₀, hb⟩) :
      Reach nba hne htotal w t j₀ P 0 j₀
  | step {s j j'} (h : Reach nba hne htotal w t j₀ P s j)
      (hb : j < (pipeSeq nba hne htotal w (t + s)).comp.arity)
      (hr : P s ⟨j, hb⟩)
      (hb' : j' < (pipeSeq nba hne htotal w (t + (s + 1))).comp.arity)
      (hr' : P (s + 1) ⟨j', hb'⟩)
      (hedge : dagEdge nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩)
      (hnm : ¬ dagMarked nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩) :
      Reach nba hne htotal w t j₀ P (s + 1) j'

/-- Bad-path prefixes: every position's dense rank is `< k`. -/
abbrev BadReach [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k t j₀ : ℕ) : ℕ → ℕ → Prop :=
  Reach nba hne htotal w t j₀
    (fun s i => ((pipeSeq nba hne htotal w (t + s)).comp.rank i : ℕ) < k)

/-- The relation between consecutive positions of an unmarked path
    (shared by the `BadReach` and `UReach` families). -/
def BadRel [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t : ℕ) (s j j' : ℕ) : Prop :=
  ∃ (hb : j < (pipeSeq nba hne htotal w (t + s)).comp.arity)
    (hb' : j' < (pipeSeq nba hne htotal w (t + (s + 1))).comp.arity),
    dagEdge nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩
    ∧ ¬ dagMarked nba hne htotal w (t + s) ⟨j, hb⟩ ⟨j', hb'⟩

lemma BadReach.eq_of_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k t j₀ j : ℕ}
    (h : BadReach nba hne htotal w k t j₀ 0 j) :
    j = j₀ := by
  cases h with
  | zero hb hr => rfl

lemma BadReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k t j₀ : ℕ} {s j : ℕ}
    (h : BadReach nba hne htotal w k t j₀ s j) :
    j < (pipeSeq nba hne htotal w (t + s)).comp.arity := by
  induction h with
  | zero hb hr => exact hb
  | step h hb hr hb' hr' hedge hnm ih => exact hb'

lemma BadReach.rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k t j₀ : ℕ} {s j : ℕ}
    (h : BadReach nba hne htotal w k t j₀ s j) :
    ((pipeSeq nba hne htotal w (t + s)).comp.rank ⟨j, h.bound nba hne htotal w⟩ : ℕ) < k := by
  induction h with
  | zero hb hr => exact hr
  | step h hb hr hb' hr' hedge hnm ih => exact hr'

/-- One unmarked extension of a reachable prefix. -/
lemma badReach_steps [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {j₀ : ℕ} {s j : ℕ} (h : BadReach nba hne htotal w k t j₀ s j) :
    ∃ j', BadReach nba hne htotal w k t j₀ (s + 1) j'
      ∧ BadRel nba hne htotal w t s j j' := by
  have hb := h.bound nba hne htotal w
  have hr := h.rank_lt nba hne htotal w
  obtain ⟨j', hr', hedge, hnm⟩ :=
    bad_step nba hne htotal w R (by omega : i₀ ≤ t + s) ⟨j, hb⟩ hr
  exact ⟨j'.1,
    .step h hb hr j'.2 hr' hedge hnm,
    ⟨hb, j'.2, hedge, hnm⟩⟩

/-- **The boundary set lies on a bad path** (thesis det:1880–1885): a set
    with dense rank below `k` starts an infinite unmarked run-DAG path.  The
    path is extracted with König's lemma from the reachable-prefix sets. -/
lemma badFrom_of_rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j₀ : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj₀ : ((pipeSeq nba hne htotal w t).comp.rank j₀ : ℕ) < k) :
    BadFrom nba hne htotal w t j₀.1 := by
  have hS : ∀ s, ({(j : ℕ) | BadReach nba hne htotal w k t j₀.1 s j}).Nonempty := by
    intro s
    induction s with
    | zero => exact ⟨j₀.1, .zero j₀.2 hj₀⟩
    | succ s ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨j', hj', -⟩ := badReach_steps nba hne htotal w R ht hj
      exact ⟨j', hj'⟩
  have hSfin : ∀ s, ({(j : ℕ) | BadReach nba hne htotal w k t j₀.1 s j}).Finite := fun s =>
    Set.Finite.subset
      (Finset.finite_toSet
        (Finset.range ((pipeSeq nba hne htotal w (t + s)).comp.arity + 1)))
      (fun j hj => by
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.le_of_lt (hj.bound nba hne htotal w)))
  have hR : ∀ s j', j' ∈ {(j : ℕ) | BadReach nba hne htotal w k t j₀.1 (s + 1) j} →
      ∃ j ∈ {(j : ℕ) | BadReach nba hne htotal w k t j₀.1 s j},
        BadRel nba hne htotal w t s j j' := by
    intro s j' hj'
    cases hj' with
    | step h hb hr hb' hr' hedge hnm => exact ⟨_, h, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite _ (BadRel nba hne htotal w t) hS hSfin hR
  refine ⟨f, fun s => (hfS s).bound nba hne htotal w, ?_, ?_, ?_⟩
  · exact (hfS 0).eq_of_zero nba hne htotal w
  · intro s
    exact (hfR s).2.2.1
  · intro s
    exact (hfR s).2.2.2

/-- The left subtree boundary lies strictly left of the rank-`k` position. -/
lemma leftBound_lt_rankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    {j : Fin (pipeSeq nba hne htotal w i).comp.arity}
    (hj : (pipeSeq nba hne htotal w i).comp.leftBound
      (rankIdx nba hne htotal w k i hi hklt) = some j) :
    (j : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) :=
  (leftBound_spec nba hne htotal w hi hklt hj).1
/-- A rank recorded at an empty position comes from an EMPTY entry. -/
lemma exists_empty_of_mem_ranksAtEmpty (ps : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    ∃ e ∈ ps, e.r = r ∧ ¬ e.s.Nonempty := by
  have key : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q), r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ ac.ranksAtEmpty ∨ ∃ e ∈ l, e.r = r ∧ ¬ e.s.Nonempty := by
    intro l held tr ac
    induction l generalizing held tr ac with
    | nil =>
      simp only [pruneWalk]
      cases held with
      | none => intro h'; exact Or.inl h'
      | some e => intro h'; exact Or.inl h'
    | cons hd tl ih =>
      by_cases hhd : hd.s.Nonempty
      · simp only [pruneWalk, ite_eq_left hhd]
        cases held with
        | none =>
          intro hr'
          rcases ih (some hd) [] { ac with imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
            hmem | ⟨e, hem, her, hne⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
        | some h =>
          intro hr'
          rcases ih (some hd) []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                      imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
            hmem | ⟨e, hem, her, hne⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
      · simp only [pruneWalk, ite_eq_right hhd]
        intro hr'
        rcases ih held (hd.r :: tr)
          { ac with ranksAtEmpty := hd.r :: ac.ranksAtEmpty,
                    imgAlphaHat := hd.r :: ac.imgAlphaHat } hr' with
          hmem | ⟨e, hem, her, hne⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr ⟨hd, List.mem_cons_self, rfl, hhd⟩
          · exact Or.inl hmem'
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ hem, her, hne⟩
  rcases key ps none [] ⟨[], [], []⟩ hr with hmem | hex
  · simp at hmem
  · exact hex

/-- **Green ranks are below the pool size** (a fresh left-child rank is never
    green): with the D6 *distinct* fresh ranks, the rank `poolSize + p` occurs
    only at position `2p`; a consolidation absorbing it would also absorb the
    adjacent right child (rank `< poolSize`), lowering the minimum. -/
lemma green_lt_poolSize [Fintype Q] (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {r : ℕ}
    (hr : r ∈ (prune (step nba c x)).green) : r < poolSize := by
  by_contra hcon
  push Not at hcon
  -- step ranks are pairwise distinct
  have huniq : ∀ (a b : ℕ) (ha : a < (step nba c x).length) (hb : b < (step nba c x).length),
      ((step nba c x)[a]'ha).r = ((step nba c x)[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba c x).map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha) (by rw [List.length_map]; exact hb)
        hlt (by rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb) (by rw [List.length_map]; exact ha)
        hgt (by rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  obtain ⟨hr_slice, hr_empty⟩ := (green_iff_in_slice_and_ranksAtEmpty (step nba c x) r).mp hr
  -- an EMPTY step entry of rank r
  obtain ⟨e₀, he₀, her₀, hne₀⟩ := exists_empty_of_mem_ranksAtEmpty (step nba c x) hr_empty
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he₀
  have hrj : ((step nba c x)[j]'hj).r = r := by rw [hje]; exact her₀
  have hne_j : ¬ ((step nba c x)[j]'hj).s.Nonempty := by rw [hje]; exact hne₀
  -- `r ≥ poolSize` forces the empty entry to be a left child with r = poolSize + p
  obtain ⟨p, hp_shape⟩ : ∃ p : Fin c.arity,
      ((step nba c x)[j]'hj) = (⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ : PreEntry Q) := by
    rcases step_entry_shape nba c x ((step nba c x)[j]'hj) (List.getElem_mem hj) with
      h | ⟨q, hq⟩
    · exact h
    · exfalso
      have hrq : ((step nba c x)[j]'hj).r = (c.rank q : ℕ) := by rw [hq]
      have := (c.rank q).isLt
      omega
  have hjp : j = 2 * (p : ℕ) := by
    have h2p : 2 * (p : ℕ) < (step nba c x).length := by
      rw [step_length]
      have := p.isLt
      omega
    have hentry := step_entry_leftChild nba c x p h2p
    exact huniq j (2 * (p : ℕ)) hj h2p (by rw [hp_shape, hentry])
  -- a pruned-slice entry of rank r and its nonempty source
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr_slice
  obtain ⟨u, hu, hue⟩ := List.mem_iff_getElem.mp he
  have hu_r : ((prune (step nba c x)).slice[u]'hu).r = r := by rw [hue]; exact her
  have hu_rg : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r = r := by
    rw [List.get_eq_getElem]; exact hu_r
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count (step nba c x) u hu
  -- emission rank ≤ source rank
  have hem_le : ((prune (step nba c x)).slice[u]'hu).r ≤ ((step nba c x)[i]'hi).r := by
    obtain ⟨e', he', he's, he'r⟩ := nonempty_entry_survives_prune_rank_le (step nba c x)
      ((step nba c x).get ⟨i, hi⟩) (List.get_mem _ _) hne_i
    obtain ⟨u', hu', hue'⟩ := List.mem_iff_getElem.mp he'
    have hseteq : ((prune (step nba c x)).slice[u']'hu').s
        = ((prune (step nba c x)).slice[u]'hu).s := by
      rw [hue', he's]
      simpa only [List.get_eq_getElem] using hsets
    have huu' : u' = u :=
      prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x) u' u hu' hu hseteq
    have hfin : (⟨u', hu'⟩ : Fin (prune (step nba c x)).slice.length) = ⟨u, hu⟩ :=
      Fin.ext huu'
    have h1 : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r = e'.r := by
      rw [← hfin]
      exact congrArg PreEntry.r hue'
    change ((prune (step nba c x)).slice.get ⟨u, hu⟩).r ≤ ((step nba c x)[i]'hi).r
    exact h1.symm ▸ he'r
  -- the span analysis
  have hspan := slice_rank_source_span (step nba c x) (step_pairwise_disjoint nba c x)
    i hi hne_i u hu hcount hsets.symm
  rcases hspan with h | ⟨j', hj', hij', hj'emp, hj'r, hbetween⟩
  · have hsrc : ((step nba c x)[i]'hi).r = r := by
      have h1 : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r
          = ((step nba c x).get ⟨i, hi⟩).r := h
      rw [List.get_eq_getElem] at h1
      exact h1.symm.trans hu_r
    have hij : i = j := huniq i j hi hj (hsrc.trans hrj.symm)
    subst hij
    exact hne_j hne_i
  · have hj'j : j' = j := huniq j' j hj' hj ((hj'r.trans hu_rg).trans hrj.symm)
    have hsrc_ge : poolSize + (p : ℕ) ≤ ((step nba c x)[i]'hi).r := by
      have h1 := hem_le
      have h3 : poolSize + (p : ℕ) = r := by
        rw [hp_shape] at hrj
        exact hrj
      omega
    obtain ⟨q, hq_shape⟩ : ∃ q : Fin c.arity,
        ((step nba c x)[i]'hi) = (⟨leftChild nba c q x, poolSize + (q : ℕ)⟩ : PreEntry Q) := by
      rcases step_entry_shape nba c x ((step nba c x)[i]'hi) (List.getElem_mem hi) with
        h | ⟨q, hq⟩
      · exact h
      · exfalso
        have hrq : ((step nba c x)[i]'hi).r = (c.rank q : ℕ) := by rw [hq]
        have := (c.rank q).isLt
        omega
    have hq_ge : (p : ℕ) ≤ (q : ℕ) := by
      have h1 : ((step nba c x)[i]'hi).r = poolSize + (q : ℕ) := by rw [hq_shape]
      omega
    have hi2q : i = 2 * (q : ℕ) := by
      have h2q : 2 * (q : ℕ) < (step nba c x).length := by
        rw [step_length]
        have := q.isLt
        omega
      have hentry := step_entry_leftChild nba c x q h2q
      exact huniq i (2 * (q : ℕ)) hi h2q (by rw [hq_shape, hentry])
    omega


/-- **If the rank-`k` set's right child is nonempty, `k` is not green at
    this transition**: the label `k` sits at a nonempty position. -/
lemma k_not_green_of_rightChild_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) {k : ℕ}
    (j : Fin c.arity) (hj : (c.rank j : ℕ) = k)
    {q : Q} (hq : q ∈ rightChild nba c j x) :
    k ∉ (prune (step nba c x)).green := by
  intro hgreen
  have hrae : k ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty := by
    have := (green_iff_in_slice_and_ranksAtEmpty (step nba c x) k).mp hgreen
    exact this.2
  obtain ⟨e, he, her, hemp⟩ := exists_empty_of_mem_ranksAtEmpty (step nba c x) hrae
  have hmem_rc : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈ step nba c x :=
    rightChild_rank_is_original nba c j x
  have hne_rc : (rightChild nba c j x).Nonempty := ⟨q, hq⟩
  have hrc_rank : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q).r = e.r := by
    rw [her, hj]
  -- the rank-k entry is unique, so `e` IS the nonempty right child
  have hpair := List.pairwise_iff_getElem.mp
    (show ((step nba c x).map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he
  obtain ⟨b, hb, hrb⟩ := List.mem_iff_getElem.mp hmem_rc
  have hab : a = b := by
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have hdis := hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt
      rw [List.getElem_map, List.getElem_map] at hdis
      exact hdis (by rw [hea, hrb, hrc_rank])
    · have hdis := hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map] at hdis
      exact hdis (by rw [hrb, hea, hrc_rank])
  have hee : e = (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) := by
    rw [← hea, ← hrb]
    subst hab
    rfl
  exact hemp (by rw [hee]; exact hne_rc)

/-- **The k-lineage step** (thesis det:1871–1875): an unmarked edge out of
    the rank-`k` set lands on the rank-`k` set at the next level and keeps
    `k` from being green. -/
lemma k_lineage_step [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : ((pipeSeq nba hne htotal w t).comp.rank j : ℕ) = k)
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hedge : dagEdge nba hne htotal w t j j')
    (hnm : ¬ dagMarked nba hne htotal w t j j') :
    ((pipeSeq nba hne htotal w (t + 1)).comp.rank j' : ℕ) = k
    ∧ k ∉ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).green := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  obtain ⟨q, hqpiece, hqF⟩ :=
    exists_nacc_of_not_marked nba hne htotal w t j j' hedge hnm
  have hqΔ : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := hqpiece.1
  have hqR : q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) := ⟨hqΔ, hqF⟩
  have hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j' := hqpiece.2
  refine ⟨?_, k_not_green_of_rightChild_nonempty nba _ (w t) j hj hqR⟩
  -- the surviving rank-k entry is the k-slot; its set contains the right child
  have hmem_rc : (⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
      (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q)
      ∈ step nba ((pipeSeq nba hne htotal w t).comp) (w t) :=
    rightChild_rank_is_original nba _ j (w t)
  obtain ⟨e', he', he's, he'r⟩ :=
    nonempty_entry_survives_prune_rank_le _ _ hmem_rc ⟨q, hqR⟩
  have he'r_eq : e'.r = k := by
    by_contra hne'
    have hfloor := consolidated_green_floor
      (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      ⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
        (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩
      hmem_rc ⟨q, hqR⟩ (by
        intro e'' he'' hs''
        have hentry : e'' = (⟨rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t),
            (((pipeSeq nba hne htotal w t).comp).rank j : ℕ)⟩ : PreEntry Q) := by
          by_contra hne''
          obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he''
          obtain ⟨b, hb, hrb⟩ := List.mem_iff_getElem.mp hmem_rc
          have hab : a ≠ b := by
            intro hab'
            exact hne'' (by
              rw [← hea, ← hrb]
              subst hab'
              rfl)
          rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
          · have hd := List.pairwise_iff_get.mp
              (step_pairwise_disjoint nba ((pipeSeq nba hne htotal w t).comp) (w t))
              ⟨a, ha⟩ ⟨b, hb⟩ hlt
            rw [List.get_eq_getElem, List.get_eq_getElem] at hd
            rw [show (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).s)
                = (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).s)
                from by rw [hea, hrb, hs'']] at hd
            obtain ⟨z, hz⟩ := (show (((step nba ((pipeSeq nba hne htotal w t).comp)
              (w t))[b]'hb).s).Nonempty from by rw [hrb]; exact ⟨q, hqR⟩)
            exact (Set.disjoint_left.mp hd hz) hz
          · have hd := List.pairwise_iff_get.mp
              (step_pairwise_disjoint nba ((pipeSeq nba hne htotal w t).comp) (w t))
              ⟨b, hb⟩ ⟨a, ha⟩ hgt
            rw [List.get_eq_getElem, List.get_eq_getElem] at hd
            rw [show (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).s)
                = (((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).s)
                from by rw [hea, hrb, hs'']] at hd
            obtain ⟨z, hz⟩ := (show (((step nba ((pipeSeq nba hne htotal w t).comp)
              (w t))[b]'hb).s).Nonempty from by rw [hrb]; exact ⟨q, hqR⟩)
            exact (Set.disjoint_left.mp hd hz) hz
        rw [hentry])
      e' he' he's (by rw [hj]; exact hne')
    have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
      le_domRank_of_not_active_below _
        (R.hno_small t ht) (by have := R.hk_card; omega)
    have hk_le_e : k ≤ e'.r := le_trans hdom hfloor
    have he'rk : e'.r ≤ k := by rw [← hj]; exact he'r
    exact hne' (le_antisymm he'rk hk_le_e)
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  have hset_k : ∀ x, x ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) →
      x ∈ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
        ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).s := by
    intro x hx
    have hentry : e' = (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
        ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) := by
      obtain ⟨p', hp', hpe'⟩ := List.mem_iff_getElem.mp he'
      rw [← hpe', List.get_eq_getElem]
      congr 1
      exact prune_step_pos_eq_of_rank_eq nba _ (w t) hp' hkSl_lt (by
        rw [hpe']
        exact he'r_eq.trans hslot.symm)
    rw [← hentry, he's]
    exact hx
  -- q is in the merged k-group
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hk_le : k ≤ (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).domRank :=
    le_domRank_of_not_active_below _
      (R.hno_small t ht) (by have := R.hk_card; omega)
  have hq_merged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
          hkSl_lt⟩⟩).s :=
    mem_mergedEntry_of_mem sp (hset_k q hqR)
  have hgK_lt : (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩)
      < (msComponentTransition nba ((pipeSeq nba hne htotal w t).comp) (w t)
          (identityMergeStrategy Q) hposN).arity := by
    rw [msComponentTransition_arity_eq, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax _)
  have hq_comp : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets
      (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) :=
    nextComp_sets_mem nba _ (w t) hposN
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
          hkSl_lt⟩⟩
      hgK_lt hq_merged
  have hj'_eq : j' = (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
      hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      (((pipeSeq nba hne htotal w (t + 1)).comp).disjoint j' _ hne') hqj') hq_comp
  -- the target's rank is k (the counting argument)
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length)
      (hb : b < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w t)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length),
      (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get ⟨l, hl⟩).r = v :=
    fun v hv => frozen_all_below nba hne htotal w R ht hv
  have hgk_rank : (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
          hkSl_lt⟩⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩ hslot
  have hcount_eq : ((mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).filter
        (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq sp hk_le hdist h_all
  have h_inj := ranks_injective_of_map_nodup (mergeSlice_ranks_nodup sp hdist)
  have hcomp_rank : (((pipeSeq nba hne htotal w (t + 1)).comp.rank
      (⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        hgK_lt⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)) : ℕ) = k := by
    refine (nextComp_rank_eq nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
      ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
          hkSl_lt⟩⟩
      hgK_lt).trans ?_
    rw [List.get_eq_getElem]
    rw [normalize_dense_rank_eq_count (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp) h_inj
      (sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩) (by
        rw [mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax _))]
    rw [mergeSlice_getElem
      (j := ⟨sp.grp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩,
        mergeSlotOf_lt_grpMax sp ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht),
          hkSl_lt⟩⟩)
      (hj := _), hgk_rank]
    exact hcount_eq
  rw [hj'_eq]
  exact hcomp_rank

/-- **The rank-`k` set never lies on a bad path** (thesis det:1871–1875): an
    unmarked path through it would stay on the k-lineage forever and keep `k`
    non-green — contradicting `∃ᶠ green`. -/
lemma not_badFrom_of_rank_eq_k [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity)
    (hj : ((pipeSeq nba hne htotal w t).comp.rank j : ℕ) = k) :
    ¬ BadFrom nba hne htotal w t j.1 := by
  rintro ⟨p, hp, hp0, hedge, hnm⟩
  have hrank : ∀ s, ((pipeSeq nba hne htotal w (t + s)).comp.rank ⟨p s, hp s⟩ : ℕ) = k := by
    intro s
    induction s with
    | zero => simpa only [hp0, Nat.add_zero] using hj
    | succ s ih =>
      exact (k_lineage_step nba hne htotal w R (by omega) ⟨p s, hp s⟩ ih
        ⟨p (s + 1), hp (s + 1)⟩ (hedge s) (hnm s)).1
  have hng : ∀ s, k ∉ (prune (step nba ((pipeSeq nba hne htotal w (t + s)).comp)
      (w (t + s)))).green := by
    intro s
    exact (k_lineage_step nba hne htotal w R (by omega) ⟨p s, hp s⟩ (hrank s)
      ⟨p (s + 1), hp (s + 1)⟩ (hedge s) (hnm s)).2
  have hfreq : ∃ᶠ i in atTop,
      k ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green ∧ i ≥ t :=
    R.hgreen.and_eventually (Filter.eventually_atTop.mpr ⟨t, fun i hi => hi⟩)
  obtain ⟨i, hgi, hit⟩ := hfreq.exists
  have hcontra := hng (i - t)
  rw [show t + (i - t) = i from by omega] at hcontra
  exact hcontra hgi

/-- **Left-side no-entry** (thesis det:1878–1898): a state of a set at or left
    of the bad left neighbour lands at or left of the next bad left
    neighbour. -/
theorem left_no_entry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {l : ℕ} (hl : goodLeft nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht) = some l)
    (j : Fin (pipeSeq nba hne htotal w t).comp.arity) (hjle : (j : ℕ) ≤ l)
    {q : Q} (hq : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t))
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
    (hqj' : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    ∃ l', goodLeft nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) = some l'
      ∧ (j' : ℕ) ≤ l' := by
  have hi1 : 1 ≤ t := le_trans R.hi₀ ht
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  -- the bad path and its tail
  obtain ⟨p, hp, hp0, hedge, hnm⟩ := goodLeft_bad nba hne htotal w k t hi1 (R.hlt t ht) hl
  have htail : BadFrom nba hne htotal w (t + 1) (p 1) := by
    refine ⟨fun s => p (s + 1), ?_, rfl, ?_, ?_⟩
    · intro s
      have h1 : t + (s + 1) = (t + 1) + s := by omega
      rw [← h1]
      exact hp (s + 1)
    · intro s
      have h1 : t + (s + 1) = (t + 1) + s := by omega
      have hb1 : p (s + 1) < (pipeSeq nba hne htotal w ((t + 1) + s)).comp.arity := by
        rw [← h1]; exact hp (s + 1)
      have hb2 : p (s + 1 + 1) < (pipeSeq nba hne htotal w ((t + 1) + (s + 1))).comp.arity := by
        rw [show (t + 1) + (s + 1) = t + (s + 1) + 1 from by omega]
        exact hp (s + 1 + 1)
      exact dagEdge_reindex nba hne htotal w h1 (hp (s + 1)) (hp (s + 1 + 1)) hb1 hb2
        (hedge (s + 1))
    · intro s
      have h1 : t + (s + 1) = (t + 1) + s := by omega
      have hb1 : p (s + 1) < (pipeSeq nba hne htotal w ((t + 1) + s)).comp.arity := by
        rw [← h1]; exact hp (s + 1)
      have hb2 : p (s + 1 + 1) < (pipeSeq nba hne htotal w ((t + 1) + (s + 1))).comp.arity := by
        rw [show (t + 1) + (s + 1) = t + (s + 1) + 1 from by omega]
        exact hp (s + 1 + 1)
      exact not_dagMarked_reindex nba hne htotal w h1 (hp (s + 1)) (hp (s + 1 + 1)) hb1 hb2
        (hnm (s + 1))
  have hl_r : l < (rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) :=
    goodLeft_lt nba hne htotal w k t hi1 (R.hlt t ht) hl
  have hl_lt : l < (pipeSeq nba hne htotal w t).comp.arity := by
    have h2 := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  -- the rank-`k` child position and the k-slot
  have hp_k : 2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1
      < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hrank_k : ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[
      2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1]'hp_k).r = k := by
    rw [step_entry_rightChild nba _ (w t) _ hp_k]
    exact rankIdx_spec nba hne htotal w k t hi1 (R.hlt t ht)
  have huniq : ∀ (a b : ℕ)
      (ha : a < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length)
      (hb : b < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
      ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[a]'ha).r
        = ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).map (·.r)).Pairwise (· ≠ ·)
        from step_ranks_nodup_gen nba _ (w t))
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt (by
          rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt (by
          rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  have hkSl_lt : (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _)
      < (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice.length :=
    (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _).isLt
  have hslot : (((prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice).get
      ⟨kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht), hkSl_lt⟩).r = k :=
    kSlot_spec nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)
  -- the nonaccepting successor of the bad left neighbour
  have hpl : (⟨p 0, hp 0⟩ : Fin (pipeSeq nba hne htotal w (t + 0)).comp.arity)
      = (⟨l, by rw [show t + 0 = t from rfl]; exact hl_lt⟩ :
          Fin (pipeSeq nba hne htotal w (t + 0)).comp.arity) := Fin.ext hp0
  have hedge0 : dagEdge nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ := by
    rw [← hpl]
    exact hedge 0
  have hnm0 : ¬ dagMarked nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ := by
    rw [← hpl]
    exact hnm 0
  obtain ⟨q_l, hq_l_piece, hq_l_F⟩ :=
    exists_nacc_of_not_marked nba hne htotal w (t + 0) ⟨l, hl_lt⟩ ⟨p 1, hp 1⟩ hedge0 hnm0
  have hq_l_rc : q_l ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) ⟨l, hl_lt⟩ (w t) :=
    ⟨hq_l_piece.1, hq_l_F⟩
  -- the (2l+1)-th step entry carries q_l
  have hpEl : 2 * l + 1 < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k t hi1 (R.hlt t ht)).isLt
    omega
  have hqE_l : q_l ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * l + 1]'hpEl).s := by
    rw [step_entry_rightChild nba _ (w t) ⟨l, hl_lt⟩ hpEl]
    exact hq_l_rc
  have hne_l : ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * l + 1]'hpEl).s.Nonempty :=
    ⟨q_l, hqE_l⟩
  -- p 1 is the group of the (2l+1)-survivor
  obtain ⟨u_l, hu_l, hcount_l, hp1_eq⟩ :=
    target_pos_eq_grp_count nba hne htotal w hpEl hqE_l ⟨p 1, hp 1⟩ hq_l_piece.2
  have hp1_eq' : p 1 = ((sp.grp ⟨u_l, hu_l⟩ : ℕ)) := hp1_eq
  -- the count comparison: count(2l+1) ≤ kSlot
  have hu_l_le : u_l ≤ (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht) : Fin _) := by
    rw [hcount_l]
    exact count_le_kSlot_of_nonempty_lt (step nba ((pipeSeq nba hne htotal w t).comp) (w t))
      (step_pairwise_disjoint nba _ (w t))
      (2 * ((rankIdx nba hne htotal w k t hi1 (R.hlt t ht) : Fin _) : ℕ) + 1) hp_k hrank_k
      huniq (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hkSl_lt hslot
      hpEl hne_l (by have := hl_r; omega)
  -- p 1 ≤ r_{t+1}
  have hp1_le_r : (p 1 : ℕ) ≤ (rankIdx nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) : Fin _) := by
    rw [hp1_eq', rankIdx_succ_eq_grp_kSlot nba hne htotal w R ht]
    exact sp.mono ⟨u_l, hu_l⟩
      (kSlot nba hne htotal w hi1 (R.hlt t ht) (R.hk_nred t ht)) hu_l_le
  rcases lt_or_eq_of_le hp1_le_r with hp1_lt_r | hp1_eq_r
  · -- p 1 below r_{t+1}: it is a candidate bad-start, so ≤ l'
    have hp1_cand : (p 1) ∈ goodLeftCand nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega)) := by
      rw [goodLeftCand, Finset.mem_filter, Finset.mem_range]
      exact ⟨hp1_lt_r, htail⟩
    obtain ⟨l', hl'⟩ : ∃ l', goodLeft nba hne htotal w k (t + 1) (by omega)
        (R.hlt (t + 1) (by omega)) = some l' := by
      cases hgl : goodLeft nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega)) with
      | none =>
        rw [goodLeft_none_iff nba hne htotal w k (t + 1) (by omega)
          (R.hlt (t + 1) (by omega))] at hgl
        exact absurd hp1_cand (by rw [hgl]; simp)
      | some l' => exact ⟨l', rfl⟩
    have hp1_le_l' := goodLeft_mem_bounds nba hne htotal w k (t + 1) (by omega)
      (R.hlt (t + 1) (by omega)) hl' hp1_cand
    -- q's child and its target identification
    have hq' : q ∈ leftChild nba ((pipeSeq nba hne htotal w t).comp) j (w t)
        ∨ q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
      have hqq := hq
      rw [reducedSucc_eq_leftChild_union_rightChild] at hqq
      exact hqq
    have hchild : (∃ (hpE : 2 * (j : ℕ)
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
        q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ)]'hpE).s)
      ∨ (∃ (hpE : 2 * (j : ℕ) + 1
          < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length),
        q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t))[2 * (j : ℕ) + 1]'hpE).s) := by
      rcases hq' with hL | hR
      · have hpE : 2 * (j : ℕ)
            < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
          rw [step_length]; have := j.isLt; omega
        exact Or.inl ⟨hpE, by rw [step_entry_leftChild nba _ (w t) j hpE]; exact hL⟩
      · have hpE : 2 * (j : ℕ) + 1
            < (step nba ((pipeSeq nba hne htotal w t).comp) (w t)).length := by
          rw [step_length]; have := j.isLt; omega
        exact Or.inr ⟨hpE, by rw [step_entry_rightChild nba _ (w t) j hpE]; exact hR⟩
    rcases hchild with ⟨hpE, hqE⟩ | ⟨hpE, hqE⟩
    · obtain ⟨u_q, hu_q, hcount_q, hj'_eq⟩ :=
        target_pos_eq_grp_count nba hne htotal w hpE hqE j' hqj'
      have huq_le : u_q ≤ u_l := by
        rw [hcount_q, hcount_l]
        rcases lt_or_eq_of_le (by omega : 2 * (j : ℕ) ≤ 2 * l + 1) with hlt | heq
        · exact le_of_lt (filter_nonempty_position_lt _ _ _ hpE hpEl hlt ⟨q, hqE⟩)
        · rw [heq]
      have hj'_le : (j' : ℕ) ≤ (p 1 : ℕ) := by
        rw [hj'_eq, hp1_eq']
        exact sp.mono ⟨u_q, hu_q⟩ ⟨u_l, hu_l⟩ huq_le
      exact ⟨l', hl', by omega⟩
    · obtain ⟨u_q, hu_q, hcount_q, hj'_eq⟩ :=
        target_pos_eq_grp_count nba hne htotal w hpE hqE j' hqj'
      have huq_le : u_q ≤ u_l := by
        rw [hcount_q, hcount_l]
        rcases lt_or_eq_of_le (by omega : 2 * (j : ℕ) + 1 ≤ 2 * l + 1) with hlt | heq
        · exact le_of_lt (filter_nonempty_position_lt _ _ _ hpE hpEl hlt ⟨q, hqE⟩)
        · rw [heq]
      have hj'_le : (j' : ℕ) ≤ (p 1 : ℕ) := by
        rw [hj'_eq, hp1_eq']
        exact sp.mono ⟨u_q, hu_q⟩ ⟨u_l, hu_l⟩ huq_le
      exact ⟨l', hl', by omega⟩
  · -- p 1 = r_{t+1}: the rank-k set lies on the bad path — contradiction
    exfalso
    have hp1_rank : (((pipeSeq nba hne htotal w (t + 1)).comp).rank
        (⟨p 1, hp 1⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) : ℕ) = k := by
      rw [show (⟨p 1, hp 1⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity)
          = (rankIdx nba hne htotal w k (t + 1) (by omega)
              (R.hlt (t + 1) (by omega)) : Fin _) from Fin.ext hp1_eq_r]
      exact rankIdx_spec nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega))
    exact not_badFrom_of_rank_eq_k nba hne htotal w R (by omega)
      (⟨p 1, hp 1⟩ : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) hp1_rank htail

/-- Unmarked run-DAG reachability with no rank condition (`Reach` with the
    trivial predicate; the prefix tree of an unmarked run-DAG path). -/
abbrev UReach [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t j₀ : ℕ) : ℕ → ℕ → Prop :=
  Reach nba hne htotal w t j₀ (fun _ _ => True)

lemma UReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t j₀ : ℕ} {s j : ℕ}
    (h : UReach nba hne htotal w t j₀ s j) :
    j < (pipeSeq nba hne htotal w (t + s)).comp.arity := by
  induction h with
  | zero hb _ => exact hb
  | step h hb _ hb' _ hedge hnm ih => exact hb'

lemma UReach.start [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t j₀ j : ℕ}
    (h : UReach nba hne htotal w t j₀ 0 j) :
    j = j₀ := by
  cases h with
  | zero hb _ => rfl

/-- A finite unmarked run-DAG path of length `S` from level `i`. -/
def UnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i S : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ (hp : ∀ r ≤ S, p r < (pipeSeq nba hne htotal w (i + r)).comp.arity),
    (∀ r (hr : r < S), dagEdge nba hne htotal w (i + r) ⟨p r, hp r (Nat.le_of_lt hr)⟩
      ⟨p (r + 1), hp (r + 1) (by omega)⟩)
    ∧ (∀ r (hr : r < S), ¬ dagMarked nba hne htotal w (i + r) ⟨p r, hp r (Nat.le_of_lt hr)⟩
      ⟨p (r + 1), hp (r + 1) (by omega)⟩)

/-- **The uniform unmarked bound** (thesis det:1888–1898, the `i'` of
    `lem:goodpieces`): for any time `i ≥ i₀`, there is a length `S` such that
    no unmarked run-DAG path of length `S` starts in `good(i)` (the interval
    `(l_i, r_i]`).  König over the finitely many starting positions. -/
theorem unmarked_length_bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {i : ℕ} (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ∃ S, ∀ (p : ℕ → ℕ),
      p 0 ≤ ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ) →
      (∀ l, goodLeft nba hne htotal w k i hi1 (R.hlt i hi) = some l → l < p 0) →
      ¬ UnmarkedRun nba hne htotal w i S p := by
  by_contra hcon
  push Not at hcon
  -- König over the unmarked-path prefix tree
  set S : ℕ → Set ℕ := fun s => {j | ∃ j₀ : ℕ, j₀ ≤ ((rankIdx nba hne htotal w k i hi1
      (R.hlt i hi) : Fin _) : ℕ) ∧ (∀ l, goodLeft nba hne htotal w k i hi1
        (R.hlt i hi) = some l → l < j₀) ∧ UReach nba hne htotal w i j₀ s j} with hSdef
  have hS : ∀ s, (S s).Nonempty := by
    intro s
    obtain ⟨p, hp0r, hp0l, hunm⟩ := hcon s
    obtain ⟨hp, heds, hnms⟩ := hunm
    have hbuild : ∀ s' ≤ s, UReach nba hne htotal w i (p 0) s' (p s') := by
      intro s'
      induction s' with
      | zero => intro _; exact .zero (hp 0 (by omega)) trivial
      | succ s' ih =>
        intro hs'
        exact .step (ih (by omega)) (hp s' (by omega)) trivial (hp (s' + 1) (by omega))
          trivial (heds s' (by omega)) (hnms s' (by omega))
    exact ⟨p s, p 0, hp0r, hp0l, hbuild s le_rfl⟩
  have hSfin : ∀ s, (S s).Finite := by
    intro s
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.range ((pipeSeq nba hne htotal w (i + s)).comp.arity + 1))) ?_
    rintro j ⟨j₀, -, -, h⟩
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_lt (h.bound nba hne htotal w))
  have hR : ∀ s j', j' ∈ S (s + 1) → ∃ j ∈ S s, BadRel nba hne htotal w i s j j' := by
    rintro s j' ⟨j₀, hj₀r, hj₀l, hreach⟩
    cases hreach with
    | step h hb _ hb' _ hedge hnm =>
      exact ⟨_, ⟨j₀, hj₀r, hj₀l, h⟩, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite S (BadRel nba hne htotal w i) hS hSfin hR
  -- the chain is an infinite unmarked path starting in the interval
  obtain ⟨j₀, hj₀r, hj₀l, h0⟩ := hfS 0
  have hf0 : f 0 = j₀ := h0.start nba hne htotal w
  have hbad : BadFrom nba hne htotal w i (f 0) := by
    refine ⟨f, ?_, rfl, ?_, ?_⟩
    · intro s
      cases s with
      | zero => exact h0.bound nba hne htotal w
      | succ s' => exact (hfR s').choose_spec.choose
    · intro s
      exact (hfR s).choose_spec.choose_spec.1
    · intro s
      exact (hfR s).choose_spec.choose_spec.2
  rcases lt_trichotomy (f 0) ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ) with
    hlt | heq | hgt
  · -- a bad path from below `r_i`: `goodLeft` maximality
    have hmem : f 0 ∈ goodLeftCand nba hne htotal w k i hi1 (R.hlt i hi) := by
      rw [goodLeftCand, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hbad⟩
    obtain ⟨l, hl⟩ : ∃ l, goodLeft nba hne htotal w k i hi1 (R.hlt i hi) = some l := by
      cases hgl : goodLeft nba hne htotal w k i hi1 (R.hlt i hi) with
      | none =>
        rw [goodLeft_none_iff nba hne htotal w k i hi1 (R.hlt i hi)] at hgl
        exact absurd hmem (by rw [hgl]; simp)
      | some l => exact ⟨l, rfl⟩
    have hle := goodLeft_mem_bounds nba hne htotal w k i hi1 (R.hlt i hi) hl hmem
    rw [hf0] at hle
    exact absurd hle (not_le.mpr (hj₀l l hl))
  · -- the rank-`k` set on a bad path
    rw [heq] at hbad
    exact not_badFrom_of_rank_eq_k nba hne htotal w R hi
      (rankIdx nba hne htotal w k i hi1 (R.hlt i hi))
      (rankIdx_spec nba hne htotal w k i hi1 (R.hlt i hi)) hbad
  · -- the interval's right bound
    rw [hf0] at hgt
    exact absurd hj₀r (not_le.mpr hgt)

/-- **A state of the next component has a predecessor in a reduced-successor
    set of the previous component:** the pipeline only filters empty entries
    and unions sets, so every element of a level-`(t+1)` set lies in a
    left/right child of some level-`t` set (reduced successors). -/
lemma pred_of_mem_nextComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {t : ℕ}
    (j' : Fin (pipeSeq nba hne htotal w (t + 1)).comp.arity) {q : Q}
    (hq : q ∈ (pipeSeq nba hne htotal w (t + 1)).comp.sets j') :
    ∃ (j : Fin (pipeSeq nba hne htotal w t).comp.arity) (p : Q),
      p ∈ (pipeSeq nba hne htotal w t).comp.sets j
      ∧ nba.Tr p (w t) q
      ∧ q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
  have hposN : 0 < (normalize (prune (step nba ((pipeSeq nba hne htotal w t).comp)
      (w t))).slice).length :=
    htrans_of_total nba htotal w t ((pipeSeq nba hne htotal w t))
  let sp := pipeSpec nba ((pipeSeq nba hne htotal w t).comp) (w t) hposN
  have hj'_lt : (j' : ℕ) < (normalize (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp)).length := by
    rw [normalize_length, ← msComponentTransition_arity_eq nba _ (w t) hposN]
    exact j'.isLt
  -- the normalized set is the merged entry's set
  have hj'' : (j' : ℕ) < (mergeSlice
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp).length := by
    rw [← normalize_length]
    exact hj'_lt
  have hmerged : q ∈ (mergedEntry
      (prune (step nba ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp
      ⟨(j' : ℕ), by rw [← mergeSlice_length]; exact hj''⟩).s := by
    have h1 : q ∈ ((mergeSlice (prune (step nba
        ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp)[(j' : ℕ)]'hj'').s := by
      have h2 : ((normalize (mergeSlice (prune (step nba
          ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp))[(j' : ℕ)]'
            (by rw [normalize_length]; exact hj'')).s
          = ((mergeSlice (prune (step nba
            ((pipeSeq nba hne htotal w t).comp) (w t))).slice sp)[(j' : ℕ)]'hj'').s :=
        normalize_get_s _ _ hj''
      rw [← h2]
      exact hq
    rw [mergeSlice_getElem sp ⟨(j' : ℕ), by rw [← mergeSlice_length]; exact hj''⟩ hj''] at h1
    exact h1
  obtain ⟨u, -, hqu⟩ := (mem_mergedEntry_s sp
    ⟨(j' : ℕ), by rw [← mergeSlice_length]; exact hj''⟩ q).mp hmerged
  -- the pruned entry has a nonempty step source
  obtain ⟨pE, hpE, -, hsets, -⟩ :=
    slice_source_count (step nba ((pipeSeq nba hne htotal w t).comp) (w t)) (u : ℕ) u.isLt
  have hqstep : q ∈ ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).get
      ⟨pE, hpE⟩).s := by
    rw [hsets, List.get_eq_getElem]
    exact hqu
  -- the step source is a left/right child of some parent
  rcases step_entry_shape nba ((pipeSeq nba hne htotal w t).comp) (w t)
      ((step nba ((pipeSeq nba hne htotal w t).comp) (w t)).get ⟨pE, hpE⟩)
      (List.get_mem _ _) with ⟨m, heq⟩ | ⟨m, heq⟩
  · have hqred : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
      have hmem : q ∈ leftChild nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
        rw [heq] at hqstep
        exact hqstep
      exact hmem.1
    have himg : q ∈ nba.setImage ((pipeSeq nba hne htotal w t).comp.sets m) (w t) := hqred.1
    rw [LTS.mem_setImage] at himg
    obtain ⟨p₀, hp₀, htr₀⟩ := himg
    exact ⟨m, p₀, hp₀, htr₀, hqred⟩
  · have hqred : q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
      have hmem : q ∈ rightChild nba ((pipeSeq nba hne htotal w t).comp) m (w t) := by
        rw [heq] at hqstep
        exact hqstep
      exact hmem.1
    have himg : q ∈ nba.setImage ((pipeSeq nba hne htotal w t).comp.sets m) (w t) := hqred.1
    rw [LTS.mem_setImage] at himg
    obtain ⟨p₀, hp₀, htr₀⟩ := himg
    exact ⟨m, p₀, hp₀, htr₀, hqred⟩


/-- **The good-set predecessor:** every state in `good(t+1)` has a predecessor
    in `good(t)` whose successor-set edge stays inside the interval. -/
lemma good_pred [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {t : ℕ} (ht : i₀ ≤ t)
    {q : Q}
    (hq : q ∈ goodSet nba hne htotal w k (t + 1) (by omega) (R.hlt (t + 1) (by omega))) :
    ∃ (j : Fin (pipeSeq nba hne htotal w t).comp.arity) (p : Q),
      p ∈ (pipeSeq nba hne htotal w t).comp.sets j
      ∧ p ∈ goodSet nba hne htotal w k t (le_trans R.hi₀ ht) (R.hlt t ht)
      ∧ nba.Tr p (w t) q
      ∧ q ∈ reducedSucc nba ((pipeSeq nba hne htotal w t).comp) j (w t) := by
  obtain ⟨j', hcond', hj'r, hqj'⟩ := hq
  obtain ⟨j, p, hpj, htr, hqred⟩ := pred_of_mem_nextComp nba hne htotal w j' hqj'
  refine ⟨j, p, hpj, ⟨j, ?_, ?_, hpj⟩, htr, hqred⟩
  · intro l hl
    by_contra hle
    push Not at hle
    obtain ⟨l', hl', hle'⟩ := left_no_entry nba hne htotal w R ht hl j hle hqred j' hqj'
    exact absurd (hcond' l' hl') (not_lt.mpr hle')
  · by_contra hcon
    push Not at hcon
    exact absurd (right_no_entry nba hne htotal w R ht j hcon hqred j' hqj')
      (not_lt.mpr hj'r)


/-- **The path half of `lem:goodpieces`** (thesis det:1900–1913): with a length
    `S` witnessing `unmarked_length_bound`, every state of `good(i + S)` is
    reached from some state of `good(i)` by a run segment of length `S` that
    visits an accepting state. -/
theorem good_reach [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {i : ℕ} (hi : i₀ ≤ i) (hi1 : 1 ≤ i)
    {S : ℕ}
    (hS : ∀ (p : ℕ → ℕ),
      p 0 ≤ ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ) →
      (∀ l, goodLeft nba hne htotal w k i hi1 (R.hlt i hi) = some l → l < p 0) →
      ¬ UnmarkedRun nba hne htotal w i S p)
    {q : Q}
    (hq : q ∈ goodSet nba hne htotal w k (i + S) (by omega) (R.hlt (i + S) (by omega))) :
    ∃ (p : Q), p ∈ goodSet nba hne htotal w k i hi1 (R.hlt i hi) ∧
      ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
        (∀ r < S, nba.Tr (qs r) (w (i + r)) (qs (r + 1))) ∧
        ∃ r < S, qs (r + 1) ∈ nba.accept := by
  let G : ℕ → Set Q := fun r =>
    goodSet nba hne htotal w k (i + r) (by omega) (R.hlt (i + r) (by omega))
  let RR : ℕ → Q → Q → Prop := fun r p q' =>
    ∃ j : Fin (pipeSeq nba hne htotal w (i + r)).comp.arity,
      p ∈ (pipeSeq nba hne htotal w (i + r)).comp.sets j
      ∧ q' ∈ reducedSucc nba ((pipeSeq nba hne htotal w (i + r)).comp) j (w (i + r))
      ∧ nba.Tr p (w (i + r)) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨j, p, hpS, hpG, htr, hred⟩ :=
      good_pred nba hne htotal w R (t := i + r) (by omega) (q := q') hq'
    exact ⟨p, hpG, j, hpS, hred, htr⟩
  obtain ⟨pf, hpf0, hpfS, hpfIP⟩ :=
    ancestor G RR hR S q (by simpa only [G] using hq) 0 (by omega)
  -- the position of each chain state
  have hspec : ∀ r, r ≤ S → ∃ j : Fin (pipeSeq nba hne htotal w (i + r)).comp.arity,
      (∀ l, goodLeft nba hne htotal w k (i + r) (by omega) (R.hlt (i + r) (by omega)) = some l
        → l < (j : ℕ))
      ∧ (j : ℕ) ≤ ((rankIdx nba hne htotal w k (i + r) (by omega)
          (R.hlt (i + r) (by omega)) : Fin _) : ℕ)
      ∧ pf r ∈ (pipeSeq nba hne htotal w (i + r)).comp.sets j := by
    intro r hr
    exact hpfIP.inS r (by omega) hr
  choose pos hpos using hspec
  let Qpos : ℕ → ℕ := fun r => if hr : r ≤ S then (pos r hr : ℕ) else 0
  have hQpos : ∀ r (hr : r ≤ S), Qpos r = (pos r hr : ℕ) := by
    intro r hr
    simp only [Qpos]
    rw [dite_eq_left hr]
  refine ⟨pf 0, hpf0, pf, rfl, hpfS, ?_, ?_⟩
  · intro r hr
    exact (hpfIP.step r (by omega) hr).choose_spec.2.2
  · by_contra hnoacc
    push Not at hnoacc
    have hbound : ∀ r ≤ S, Qpos r < (pipeSeq nba hne htotal w (i + r)).comp.arity := by
      intro r hr
      rw [hQpos r hr]
      exact (pos r hr).isLt
    have hpath : UnmarkedRun nba hne htotal w i S Qpos := by
      refine ⟨hbound, ?_, ?_⟩
      · intro r hr
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((pipeSeq nba hne htotal w (i + r)).comp).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        have hQR : (⟨Qpos r, hbound r (Nat.le_of_lt hr)⟩ :
            Fin (pipeSeq nba hne htotal w (i + r)).comp.arity) = pos r (by omega) :=
          Fin.ext (hQpos r (by omega))
        have hQT : (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
            Fin (pipeSeq nba hne htotal w (i + (r + 1))).comp.arity) = pos (r + 1) (by omega) :=
          Fin.ext (hQpos (r + 1) (by omega))
        rw [hQR, hQT]
        refine ⟨pf (r + 1), ?_, ?_⟩
        · rw [huniq]
          exact (hpfIP.step r (by omega) hr).choose_spec.2.1
        · exact (hpos (r + 1) (by omega)).2.2
      · intro r hr hmarked
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((pipeSeq nba hne htotal w (i + r)).comp).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        have hQR : (⟨Qpos r, hbound r (Nat.le_of_lt hr)⟩ :
            Fin (pipeSeq nba hne htotal w (i + r)).comp.arity) = pos r (by omega) :=
          Fin.ext (hQpos r (by omega))
        have hQT : (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
            Fin (pipeSeq nba hne htotal w (i + (r + 1))).comp.arity) = pos (r + 1) (by omega) :=
          Fin.ext (hQpos (r + 1) (by omega))
        rw [hQR, hQT] at hmarked
        refine hnoacc r hr (hmarked ?_)
        refine ⟨?_, ?_⟩
        · rw [huniq]
          exact (hpfIP.step r (by omega) hr).choose_spec.2.1
        · exact (hpos (r + 1) (by omega)).2.2
    refine hS Qpos ?_ ?_ hpath
    · rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).2.1
    · intro l hl
      rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).1 l hl

/-- **`lem:goodpieces`** (thesis det:1849–1913): for every time `i ≥ i₀` there
    is a strictly positive length `S` such that every state of `good(i + S)`
    is reached from a state of `good(i)` by a run segment of length `S` that
    visits an accepting state. -/
theorem goodpieces [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) {i : ℕ} (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ∃ S, 0 < S ∧
      ∀ q ∈ goodSet nba hne htotal w k (i + S) (by omega) (R.hlt (i + S) (by omega)),
        ∃ (p : Q), p ∈ goodSet nba hne htotal w k i hi1 (R.hlt i hi) ∧
          ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
            (∀ r < S, nba.Tr (qs r) (w (i + r)) (qs (r + 1))) ∧
            ∃ r < S, qs (r + 1) ∈ nba.accept := by
  obtain ⟨S, hS⟩ := unmarked_length_bound nba hne htotal w R hi hi1
  have hSpos : 0 < S := by
    by_contra hcon
    push Not at hcon
    have hzero : S = 0 := by omega
    subst hzero
    refine hS (fun _ => ((rankIdx nba hne htotal w k i hi1 (R.hlt i hi) : Fin _) : ℕ))
      le_rfl (fun l hl => goodLeft_lt nba hne htotal w k i hi1 (R.hlt i hi) hl) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have : r = 0 := by omega
      subst this
      exact (rankIdx nba hne htotal w k i hi1 (R.hlt i hi)).isLt
    · intro r hr
      omega
    · intro r hr
      omega
  exact ⟨S, hSpos, fun q hq => good_reach nba hne htotal w R hi hi1 hS hq⟩


/-- A finite NBA run segment from `p` to `q` over the levels
    `base, …, base + len - 1`. -/
def RunSeg (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol)
    (base len : ℕ) (p q : Q) : Prop :=
  ∃ qs : ℕ → Q, qs 0 = p ∧ qs len = q
    ∧ ∀ r < len, nba.Tr (qs r) (w (base + r)) (qs (r + 1))

/-- A finite NBA run segment that VISITS an accepting state. -/
def RunSegAcc (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol)
    (base len : ℕ) (p q : Q) : Prop :=
  ∃ qs : ℕ → Q, qs 0 = p ∧ qs len = q
    ∧ (∀ r < len, nba.Tr (qs r) (w (base + r)) (qs (r + 1)))
    ∧ ∃ r < len, qs (r + 1) ∈ nba.accept

/-- **Every state of the macro-state at time `t` is reachable from a start
    state** by a run segment over the first `t` letters (the DAG reverse
    induction through `pred_of_mem_nextComp`). -/
lemma reach_from_start [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (t : ℕ)
    {q : Q} {j : Fin (pipeSeq nba hne htotal w t).comp.arity}
    (hq : q ∈ (pipeSeq nba hne htotal w t).comp.sets j) :
    ∃ p ∈ nba.start, RunSeg nba w 0 t p q := by
  let G : ℕ → Set Q := fun r => {q | ∃ j, q ∈ (pipeSeq nba hne htotal w r).comp.sets j}
  let RR : ℕ → Q → Q → Prop := fun r p q' => nba.Tr p (w r) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨j', hj'⟩ := hq'
    obtain ⟨j, p, hp, htr, -⟩ := pred_of_mem_nextComp nba hne htotal w j' hj'
    exact ⟨p, ⟨j, hp⟩, htr⟩
  obtain ⟨pf, hpf0, hpft, hpfIP⟩ := ancestor G RR hR t q ⟨j, hq⟩ 0 (by omega)
  refine ⟨pf 0, ?_, pf, rfl, hpft, ?_⟩
  · obtain ⟨j0, hj0⟩ := hpf0
    exact hj0
  · intro r hr
    simpa only [Nat.zero_add] using hpfIP.step r (by omega) hr

section Ck

variable [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
  (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
  (w : Cslib.ωSequence Symbol) {k i₀ : ℕ} (R : Regime nba hne htotal w k i₀)

/-- The `goodpieces` length at a time `(i, hi, hi1)`. -/
noncomputable def ckLen (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) : ℕ :=
  (goodpieces nba hne htotal w R hi hi1).choose

lemma ckLen_pos (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) : 0 < ckLen nba hne htotal w R i hi hi1 :=
  (Classical.choose_spec (goodpieces nba hne htotal w R hi hi1)).1

lemma ckLen_spec (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) {q : Q}
    (hq : q ∈ goodSet nba hne htotal w k (i + ckLen nba hne htotal w R i hi hi1)
      (by omega) (R.hlt (i + ckLen nba hne htotal w R i hi hi1) (by omega))) :
    ∃ p ∈ goodSet nba hne htotal w k i hi1 (R.hlt i hi),
      RunSegAcc nba w i (ckLen nba hne htotal w R i hi hi1) p q :=
  (Classical.choose_spec (goodpieces nba hne htotal w R hi hi1)).2 q hq

/-- The checkpoint-time carrier: a time together with its regime proofs. -/
noncomputable def ckTimesAux (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ℕ → {t : ℕ // i₀ ≤ t ∧ 1 ≤ t} :=
  Nat.rec ⟨i, hi, hi1⟩ (fun _ t =>
    ⟨t.1 + ckLen nba hne htotal w R t.1 t.2.1 t.2.2, by refine ⟨by omega, by omega⟩⟩)

/-- The checkpoint times: `ts 0 = i`, `ts (j+1) = ts j + ckLen (ts j)`. -/
noncomputable def ckTimes (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) : ℕ → ℕ :=
  fun j => (ckTimesAux nba hne htotal w R i hi hi1 j).1

lemma ckTimes_zero (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) :
    ckTimes nba hne htotal w R i hi hi1 0 = i := rfl

lemma ckTimes_ge (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    i₀ ≤ ckTimes nba hne htotal w R i hi hi1 j :=
  (ckTimesAux nba hne htotal w R i hi hi1 j).2.1

lemma ckTimes_one_le (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    1 ≤ ckTimes nba hne htotal w R i hi hi1 j :=
  (ckTimesAux nba hne htotal w R i hi hi1 j).2.2

lemma ckTimes_succ (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    ckTimes nba hne htotal w R i hi hi1 (j + 1)
      = ckTimes nba hne htotal w R i hi hi1 j
        + ckLen nba hne htotal w R (ckTimes nba hne htotal w R i hi hi1 j)
            (ckTimes_ge nba hne htotal w R i hi hi1 j)
            (ckTimes_one_le nba hne htotal w R i hi hi1 j) := rfl

lemma ckTimes_mono (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    ckTimes nba hne htotal w R i hi hi1 j < ckTimes nba hne htotal w R i hi hi1 (j + 1) := by
  rw [ckTimes_succ]
  have := ckLen_pos nba hne htotal w R (ckTimes nba hne htotal w R i hi hi1 j)
    (ckTimes_ge nba hne htotal w R i hi hi1 j) (ckTimes_one_le nba hne htotal w R i hi hi1 j)
  omega

lemma ckTimes_le_add (i : ℕ) (hi : i₀ ≤ i) (hi1 : 1 ≤ i) (j : ℕ) :
    j ≤ ckTimes nba hne htotal w R i hi hi1 j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [ckTimes_succ]
    have := ckLen_pos nba hne htotal w R (ckTimes nba hne htotal w R i hi hi1 j)
      (ckTimes_ge nba hne htotal w R i hi hi1 j) (ckTimes_one_le nba hne htotal w R i hi hi1 j)
    omega

end Ck

/-- **The checkpoint-DAG König construction** (thesis det:1916–1951): with the
    `goodpieces` checkpoint times, König's lemma over the run segments yields
    an accepting run of the NBA. -/
theorem exists_accepting_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  let ts : ℕ → ℕ := ckTimes nba hne htotal w R i₀ le_rfl R.hi₀
  have hts0 : ts 0 = i₀ := ckTimes_zero nba hne htotal w R i₀ le_rfl R.hi₀
  have hts_ge : ∀ j, i₀ ≤ ts j := fun j => ckTimes_ge nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_one : ∀ j, 1 ≤ ts j := fun j => ckTimes_one_le nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_succ : ∀ j, ts (j + 1) = ts j + ckLen nba hne htotal w R (ts j)
      (hts_ge j) (hts_one j) := fun j => ckTimes_succ nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_mono : ∀ j, ts j < ts (j + 1) :=
    fun j => ckTimes_mono nba hne htotal w R i₀ le_rfl R.hi₀ j
  have hts_le : ∀ j, j ≤ ts j := fun j => ckTimes_le_add nba hne htotal w R i₀ le_rfl R.hi₀ j
  -- the checkpoint levels (level 0 = start, level j+1 = good(ts j))
  let G : ℕ → Set Q := fun j => if j = 0 then nba.start
    else goodSet nba hne htotal w k (ts (j - 1)) (hts_one (j - 1))
      (R.hlt (ts (j - 1)) (hts_ge (j - 1)))
  -- the checkpoint relation
  let RR : ℕ → Q → Q → Prop := fun j p q => if j = 0
    then RunSeg nba w 0 i₀ p q ∧ p ∈ nba.start
    else RunSegAcc nba w (ts (j - 1)) (ckLen nba hne htotal w R (ts (j - 1))
      (hts_ge (j - 1)) (hts_one (j - 1))) p q
  have hG0 : G 0 = nba.start := by dsimp only [G]; rw [ite_eq_left rfl]
  have hGsucc : ∀ j, G (j + 1) = goodSet nba hne htotal w k (ts j)
      (hts_one j) (R.hlt (ts j) (hts_ge j)) := by
    intro j
    have hjm : (j + 1) - 1 = j := by omega
    dsimp only [G]
    rw [ite_eq_right (by omega : ¬ (j + 1 = 0)), hjm]
  have hRR0 : ∀ p q, RR 0 p q ↔ RunSeg nba w 0 i₀ p q ∧ p ∈ nba.start := by
    intro p q; dsimp only [RR]; rw [ite_eq_left rfl]
  have hRRsucc : ∀ j p q, RR (j + 1) p q ↔ RunSegAcc nba w (ts j)
      (ckLen nba hne htotal w R (ts j) (hts_ge j) (hts_one j)) p q := by
    intro j p q
    have hjm : (j + 1) - 1 = j := by omega
    dsimp only [RR]
    rw [ite_eq_right (by omega : ¬ (j + 1 = 0)), hjm]
  have hS : ∀ j, (G j).Nonempty := by
    intro j
    rcases j with _ | j'
    · rw [hG0]; exact hne
    · rw [hGsucc j']
      exact goodSet_nonempty nba hne htotal w k _ (hts_one j') (R.hlt _ (hts_ge j'))
  have : Finite Q := Finite.of_fintype Q
  have hSfin : ∀ j, (G j).Finite := fun j => (G j).toFinite
  have hR : ∀ j q', q' ∈ G (j + 1) → ∃ p ∈ G j, RR j p q' := by
    intro j q' hq'
    rw [hGsucc j] at hq'
    rcases j with _ | j'
    · obtain ⟨jp, hcond', hb', hmem'⟩ := hq'
      obtain ⟨p, hpstart, hrun⟩ := reach_from_start nba hne htotal w i₀ hmem'
      exact ⟨p, by rw [hG0]; exact hpstart, (hRR0 p q').mpr ⟨hrun, hpstart⟩⟩
    · obtain ⟨p, hpG, hrun⟩ := ckLen_spec nba hne htotal w R (ts j')
        (hts_ge j') (hts_one j') hq' 
      exact ⟨p, by rw [hGsucc j']; exact hpG, (hRRsucc j' p q').mpr hrun⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite G RR hS hSfin hR
  -- the first segment (start to `f 1`)
  obtain ⟨⟨segFun0, hseg0_0, hseg0_len, hseg0_exec⟩, hseg0_start⟩ :=
    (hRR0 (f 0) (f 1)).mp (hfR 0)
  -- the checkpoint segments
  have hfR' : ∀ j, RunSegAcc nba w (ts j) (ckLen nba hne htotal w R (ts j)
      (hts_ge j) (hts_one j)) (f (j + 1)) (f (j + 2)) :=
    fun j => (hRRsucc j (f (j + 1)) (f (j + 2))).mp (hfR (j + 1))
  choose segFun hsegFun_0 hsegFun_len hsegFun_exec hsegFun_acc using hfR'
  -- absolute-time segment functions
  let sg : ℕ → ℕ → Q := fun j m => if j = 0 then segFun0 m else segFun (j - 1) (m - ts (j - 1))
  have sg_zero : ∀ m, sg 0 m = segFun0 m := by intro m; dsimp only [sg]; rw [ite_eq_left rfl]
  have sg_succ : ∀ j m, sg (j + 1) m = segFun j (m - ts j) := by
    intro j m
    have hjm : (j + 1) - 1 = j := by omega
    dsimp only [sg]
    rw [ite_eq_right (by omega : ¬ (j + 1 = 0)), hjm]
  have sg_exec0 : ∀ m < i₀, nba.Tr (sg 0 m) (w m) (sg 0 (m + 1)) := by
    intro m hm
    simpa only [sg_zero, Nat.zero_add] using hseg0_exec m hm
  have sg_exec : ∀ j m, ts j ≤ m → m < ts (j + 1) →
      nba.Tr (sg (j + 1) m) (w m) (sg (j + 1) (m + 1)) := by
    intro j m hbase htop
    have hlt : m - ts j < ckLen nba hne htotal w R (ts j) (hts_ge j) (hts_one j) := by
      have := hts_succ j; omega
    have hex := hsegFun_exec j (m - ts j) hlt
    rw [sg_succ j m, sg_succ j (m + 1)]
    rw [show ts j + (m - ts j) = m from by omega] at hex
    rw [show m - ts j + 1 = m + 1 - ts j from by omega] at hex
    exact hex
  have sg_bdry0 : sg 0 (ts 0) = sg 1 (ts 0) := by
    rw [sg_zero, sg_succ 0 (ts 0), show ts 0 - ts 0 = 0 from by omega, hsegFun_0 0, hts0,
      hseg0_len]
  have hts_mono_le : ∀ i j, i ≤ j → ts i ≤ ts j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hts_mono _))
  -- the run
  have hts_unbdd : ∀ n, ∃ j, n ≤ ts j := fun n => ⟨n, hts_le n⟩
  let segIdx : ℕ → ℕ := fun n => Nat.find (hts_unbdd n)
  have hidx_spec : ∀ n, n ≤ ts (segIdx n) := fun n => Nat.find_spec (hts_unbdd n)
  have hidx_le : ∀ n j, n ≤ ts j → segIdx n ≤ j := fun n j hj => Nat.find_min' (hts_unbdd n) hj
  -- the segment index of `n`
  have segIdx_eq : ∀ n j, segIdx n = j ↔ n ≤ ts j ∧ (j = 0 ∨ ts (j - 1) < n) := by
    intro n j
    constructor
    · intro h
      refine ⟨by rw [← h]; exact hidx_spec n, ?_⟩
      rcases j with _ | j'
      · exact Or.inl rfl
      · refine Or.inr ?_
        by_contra hcon
        push Not at hcon
        have hle : segIdx n ≤ j' := hidx_le n j' hcon
        have hspec := hidx_spec n
        have hmono := hts_mono_le (segIdx n) j' hle
        rw [h] at hmono
        omega
    · rintro ⟨hj, rfl | hjlt⟩
      · apply Nat.le_zero.mp
        exact hidx_le n 0 hj
      · apply le_antisymm
        · exact hidx_le n j hj
        · by_contra hcon
          push Not at hcon
          have hle : segIdx n ≤ j - 1 := by omega
          have hspec := hidx_spec n
          have hmono := hts_mono_le (segIdx n) (j - 1) hle
          omega
  -- boundary: the current segment ends where the next begins
  have sg_bdry_at : ∀ j, 1 ≤ j → sg j (ts j) = sg (j + 1) (ts j) := by
    intro j hj
    rcases j with _ | j'
    · omega
    · rw [sg_succ j' (ts (j' + 1)), sg_succ (j' + 1) (ts (j' + 1))]
      rw [show ts (j' + 1) - ts j' = ckLen nba hne htotal w R (ts j') (hts_ge j') (hts_one j')
        from by have := hts_succ j'; omega]
      rw [hsegFun_len j', show ts (j' + 1) - ts (j' + 1) = 0 from by omega, hsegFun_0 (j' + 1)]
  let run : ℕ → Q := fun n => sg (segIdx n) n
  have hrun0 : run 0 = segFun0 0 := by
    have hidx0 : segIdx 0 = 0 := by
      apply Nat.le_zero.mp
      exact hidx_le 0 0 (by rw [hts0]; exact Nat.zero_le _)
    rw [show run 0 = sg (segIdx 0) 0 from rfl, hidx0, sg_zero]
  have hrun_trans : ∀ n, nba.Tr (run n) (w n) (run (n + 1)) := by
    intro n
    set m := segIdx n with hm
    obtain ⟨hnj, hcase⟩ := (segIdx_eq n m).mp hm.symm
    by_cases hnext : n + 1 ≤ ts m
    · have hidx1 : segIdx (n + 1) = m := by
        refine (segIdx_eq (n + 1) m).mpr ⟨hnext, ?_⟩
        rcases hcase with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hnj hnext hidx1
        have hnlt : n < i₀ := by rw [hts0] at hnj hnext; omega
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact sg_exec0 n hnlt
      · have hpos : 1 ≤ m := by
          by_contra hcon
          push Not at hcon
          have hsp := hidx_spec n
          rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt
          omega
        have hbase : ts (m - 1) ≤ n := le_of_lt hlt
        have hjj : m - 1 + 1 = m := by omega
        have htop : n < ts (m - 1 + 1) := by
          rw [hjj]
          exact lt_of_lt_of_le (Nat.lt_succ_self n) hnext
        have hs := sg_exec (m - 1) n hbase htop
        rw [hjj] at hs
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact hs
    · push Not at hnext
      have hjeq : n = ts m := by omega
      have hidx1 : segIdx (n + 1) = m + 1 := by
        refine (segIdx_eq (n + 1) (m + 1)).mpr ⟨?_, Or.inr ?_⟩
        · have := hts_mono m; omega
        · have hjj : m + 1 - 1 = m := by omega
          rw [hjj]; omega
      rcases hcase with h0 | hlt
      · rw [h0] at hjeq hidx1
        have hs := sg_exec 0 (ts 0) le_rfl (hts_mono 0)
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry0]
        exact hs
      · have hpos : 1 ≤ m := by
          by_contra hcon
          push Not at hcon
          have hsp := hidx_spec n
          rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt
          omega
        have hs := sg_exec m (ts m) le_rfl (hts_mono m)
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq,
          sg_bdry_at m hpos]
        exact hs
  -- accepting visits are frequent
  have hfreq : ∀ j, ∃ a, ts j < a ∧ a ≤ ts (j + 1) ∧ sg (j + 1) a ∈ nba.accept := by
    intro j
    obtain ⟨r, hr, hacc⟩ := hsegFun_acc j
    refine ⟨ts j + (r + 1), by omega, ?_, ?_⟩
    · have := hts_succ j; omega
    · rw [sg_succ j (ts j + (r + 1)),
        show ts j + (r + 1) - ts j = r + 1 from by omega]
      exact hacc
  refine ⟨run, ⟨?_, ?_⟩, ?_⟩
  · change (run 0 : Q) ∈ nba.start
    rw [hrun0, hseg0_0]
    exact hseg0_start
  · intro n
    exact hrun_trans n
  · change ∃ᶠ n in atTop, run n ∈ nba.accept
    rw [frequently_atTop]
    intro N
    obtain ⟨a, hgt, hle, hacc⟩ := hfreq N
    refine ⟨a, by have := hts_le N; omega, ?_⟩
    have hidx1 : segIdx a = N + 1 := by
      refine (segIdx_eq a (N + 1)).mpr ⟨hle, Or.inr ?_⟩
      have hnm : N + 1 - 1 = N := by omega
      rw [hnm]; omega
    change (run a : Q) ∈ nba.accept
    rw [show run a = sg (segIdx a) a from rfl, hidx1]
    exact hacc

end LeanNbadet.Determinize.Completeness
