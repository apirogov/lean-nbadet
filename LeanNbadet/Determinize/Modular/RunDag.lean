/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Scc

/-!
# The modular run-DAG (cross-tuple)

The faithful `lem:dpa_to_nba` port needs the run-DAG on the **whole** modular
run, not per tuple: `relocate` moves stepped states to the tuple of their
responsibility, so an edge can go from tuple `i₁` to a different tuple `i₂`.

This module proves the fundamental structural fact: every state of the next
component's set has a predecessor in *some* tuple whose reduced successors
(under the current letter) reach it, or is the image of a buffer state.  The
buffer-aware lemma is primary; the empty-buffer form is its specialization.

Thesis references: `det:1530–1560` (run-DAG), `opt:190–255` (`relocate`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

/-- `SCCPreserving` covers all states: `⋃ prt = Q`. -/
lemma sccPreserving_mem_prt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (hSCC : SCCPreserving nba σ) (q : Q) : q ∈ Relocate.U σ := by
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact Set.mem_iUnion.mpr ⟨i, hi q rfl⟩

lemma mem_reducedSucc_or_buffer_of_mem_finalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity)
    {q : Q} (hq : q ∈ (finalComp nba s x dec σs i2).sets j') :
    (∃ (i1 : Fin σ.m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x) ∨
      (∃ p ∈ s.buffer, nba.Tr p x q) := by
  classical
  have hm : 0 < (mPruneOf nba s x dec i2).slice.length := by
    by_contra h
    have hnil : (mPruneOf nba s x dec i2).slice = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have har : (finalComp nba s x dec σs i2).arity = 0 := by
      simp [finalComp, mergedSlices, hnil]
    exact Fin.elim0 (har ▸ j')
  let σm := σs.choose (mPruneOf nba s x dec i2).slice (mK nba s x dec)
    (mGreen nba s x dec) hm
  have hms : mergedSlices nba s x dec σs i2
      = mergeSlice (mPruneOf nba s x dec i2).slice σm :=
    mergedSlices_pos nba s x dec σs i2 hm
  have har_eq : (finalComp nba s x dec σs i2).arity
      = (mergeSlice (mPruneOf nba s x dec i2).slice σm).length := by
    rw [show (finalComp nba s x dec σs i2).arity
        = (mergedSlices nba s x dec σs i2).length from rfl, hms]
  have hj'' : j'.val < (mergeSlice (mPruneOf nba s x dec i2).slice σm).length :=
    har_eq ▸ j'.isLt
  have h1 : q ∈ ((mergeSlice (mPruneOf nba s x dec i2).slice σm).get ⟨j'.val, hj''⟩).s := by
    have hq2 : q ∈ ((mergedSlices nba s x dec σs i2).get ⟨j'.val, j'.isLt⟩).s := by
      change q ∈ (finalComp nba s x dec σs i2).sets j'
      exact hq
    rw [List.get_eq_getElem, getElem_congr_coll (i := j'.val) hms] at hq2
    rw [List.get_eq_getElem]
    exact hq2
  obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp
    (mergeSlice_entry_s_subset σm ⟨j'.val, hj''⟩ h1)
  -- `hqa : q ∈ (mPruneOf …).slice.get a`; a step-slice pruned entry
  obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp
    (prune_slice_entry_s_subset ((mReloc nba s x).comps i2).toPreSlice (dec := dec) a hqa)
  obtain ⟨e, he, hqe⟩ : ∃ e ∈ ((mReloc nba s x).comps i2).toPreSlice, q ∈ e.s :=
    ⟨_, List.get_mem _ _, hqk⟩
  rw [mReloc_toPreSlice] at he
  rw [List.mem_append] at he
  rcases he with heL1 | heL2
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp heL1
    obtain ⟨k0, hk0, hke0⟩ := List.mem_iff_getElem.mp he0
    have hq0 : q ∈ e0.s := hqe.1
    rw [← hke0] at hq0
    rw [toPreSlice_getElem] at hq0
    have hk0' : k0 < (s.comps i2).arity * 2 := by
      simpa only [MComponent.toPreSlice_length, MacroState.mStep, MComponent.step] using hk0
    have hqstep : q ∈ ((s.comps i2).stepSet nba x ⟨k0, hk0'⟩) := hq0
    by_cases hb : ((s.comps i2).stepSplit ⟨k0, hk0'⟩).2.val = 0
    · refine Or.inl ⟨i2, ((s.comps i2).stepSplit ⟨k0, hk0'⟩).1, ?_⟩
      rw [MComponent.stepSet, ite_eq_left hb] at hqstep
      exact hqstep.1
    · refine Or.inl ⟨i2, ((s.comps i2).stepSplit ⟨k0, hk0'⟩).1, ?_⟩
      rw [MComponent.stepSet, ite_eq_right hb] at hqstep
      exact hqstep.1
  · rw [List.mem_singleton] at heL2
    subst heL2
    have hqS : q ∈ Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i2 := hqe
    have hqWall : q ∈ Relocate.Wall σ (mStep nba s x).comps (nba.setImage s.buffer x) := hqS.1.1
    rw [Relocate.Wall, Set.mem_union] at hqWall
    rcases hqWall with hqW0 | hqWi
    · rw [Relocate.W0, Set.mem_inter_iff] at hqW0
      obtain ⟨him, -⟩ := hqW0
      rw [LTS.mem_setImage] at him
      obtain ⟨r, hr, htr⟩ := him
      exact Or.inr ⟨r, hr, htr⟩
    · rw [Set.mem_iUnion] at hqWi
      obtain ⟨i1, hqWi1⟩ := hqWi
      have hQt : q ∈ ((mStep nba s x).comps i1).Qt := hqWi1.1
      have hImg : q ∈ nba.setImage ((s.comps i1).Qt) x := by
        rw [← MComponent.step_Qt nba (s.comps i1) x (s.offset i1) s.stepPool _]
        exact hQt
      rw [← MComponent.reducedSucc_union_eq_image nba (s.comps i1) x] at hImg
      rw [Set.mem_iUnion] at hImg
      obtain ⟨p, hp⟩ := hImg
      exact Or.inl ⟨i1, p, hp⟩

/-- **Cross-tuple coverage:** every state of the successor component's set `j'`
    (tuple `i₂`) has a predecessor `p` in *some* tuple `i₁` of the current
    macro-state such that `q` is a reduced successor of `p` under `x`.  This is
    the faithful modular `pred_of_mem_nextComp`: no `S_new = ∅` assumption; the
    fresh-set states are chased back to the tuple they were relocated from. -/
lemma mem_reducedSucc_of_mem_finalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (hbuffer : s.buffer = ∅) (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity)
    {q : Q} (hq : q ∈ (finalComp nba s x dec σs i2).sets j') :
    ∃ (i1 : Fin σ.m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x := by
  rcases mem_reducedSucc_or_buffer_of_mem_finalComp nba σ σs dec s x i2 j' hq with
    ⟨i1, p, hp⟩ | ⟨p, hpbuf, _⟩
  · exact ⟨i1, p, hp⟩
  · rw [hbuffer] at hpbuf
    exact absurd hpbuf (Set.notMem_empty p)

/-- **Same-tuple predecessor:** if `q ∉ S_new`, its `finalComp` predecessor is
in the same tuple. -/
lemma mem_reducedSucc_same_of_mem_finalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity)
    {q : Q} (hq : q ∈ (finalComp nba s x dec σs i2).sets j')
    (hnotSnew : q ∉ Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i2) :
    ∃ p : Fin (s.comps i2).arity, q ∈ (s.comps i2).reducedSucc nba p x := by
  classical
  have hm : 0 < (mPruneOf nba s x dec i2).slice.length := by
    by_contra h
    have hnil : (mPruneOf nba s x dec i2).slice = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have har : (finalComp nba s x dec σs i2).arity = 0 := by
      simp [finalComp, mergedSlices, hnil]
    exact Fin.elim0 (har ▸ j')
  let σm := σs.choose (mPruneOf nba s x dec i2).slice (mK nba s x dec)
    (mGreen nba s x dec) hm
  have hms : mergedSlices nba s x dec σs i2
      = mergeSlice (mPruneOf nba s x dec i2).slice σm :=
    mergedSlices_pos nba s x dec σs i2 hm
  have har_eq : (finalComp nba s x dec σs i2).arity
      = (mergeSlice (mPruneOf nba s x dec i2).slice σm).length := by
    rw [show (finalComp nba s x dec σs i2).arity
        = (mergedSlices nba s x dec σs i2).length from rfl, hms]
  have hj'' : j'.val < (mergeSlice (mPruneOf nba s x dec i2).slice σm).length :=
    har_eq ▸ j'.isLt
  have h1 : q ∈ ((mergeSlice (mPruneOf nba s x dec i2).slice σm).get ⟨j'.val, hj''⟩).s := by
    have hq2 : q ∈ ((mergedSlices nba s x dec σs i2).get ⟨j'.val, j'.isLt⟩).s := by
      change q ∈ (finalComp nba s x dec σs i2).sets j'
      exact hq
    rw [List.get_eq_getElem, getElem_congr_coll (i := j'.val) hms] at hq2
    rw [List.get_eq_getElem]
    exact hq2
  obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp
    (mergeSlice_entry_s_subset σm ⟨j'.val, hj''⟩ h1)
  -- `hqa : q ∈ (mPruneOf …).slice.get a`; a step-slice pruned entry
  obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp
    (prune_slice_entry_s_subset ((mReloc nba s x).comps i2).toPreSlice (dec := dec) a hqa)
  obtain ⟨e, he, hqe⟩ : ∃ e ∈ ((mReloc nba s x).comps i2).toPreSlice, q ∈ e.s :=
    ⟨_, List.get_mem _ _, hqk⟩
  rw [mReloc_toPreSlice] at he
  rw [List.mem_append] at he
  rcases he with heL1 | heL2
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp heL1
    obtain ⟨k0, hk0, hke0⟩ := List.mem_iff_getElem.mp he0
    have hq0 : q ∈ e0.s := hqe.1
    rw [← hke0] at hq0
    rw [toPreSlice_getElem] at hq0
    have hk0' : k0 < (s.comps i2).arity * 2 := by
      simpa only [MComponent.toPreSlice_length, MacroState.mStep, MComponent.step] using hk0
    have hqstep : q ∈ ((s.comps i2).stepSet nba x ⟨k0, hk0'⟩) := hq0
    by_cases hb : ((s.comps i2).stepSplit ⟨k0, hk0'⟩).2.val = 0
    · refine ⟨((s.comps i2).stepSplit ⟨k0, hk0'⟩).1, ?_⟩
      rw [MComponent.stepSet, ite_eq_left hb] at hqstep
      exact hqstep.1
    · refine ⟨((s.comps i2).stepSplit ⟨k0, hk0'⟩).1, ?_⟩
      rw [MComponent.stepSet, ite_eq_right hb] at hqstep
      exact hqstep.1
  · rw [List.mem_singleton] at heL2
    subst heL2
    exact absurd hqe hnotSnew

/-- **Successor coverage (cross-tuple):** every reduced successor of a source
    set reappears in some successor component's set (possibly a different
    tuple, via `relocate`).  Uses `mTransition_tracks` and that the buffer is
    empty (`SCCPreserving`). -/
lemma mem_finalComp_of_mem_reducedSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (hSCC : SCCPreserving nba σ) (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) {q : Q}
    (hq : q ∈ (s.comps i1).reducedSucc nba j x) :
    ∃ (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity),
      q ∈ (finalComp nba s x dec σs i2).sets j' := by
  classical
  obtain ⟨p, hpj, htr⟩ := LTS.mem_setImage.mp hq.1
  have hpQt : p ∈ (s.comps i1).Qt := Set.mem_iUnion.mpr ⟨j, hpj⟩
  have hpQs : p ∈ s.Qs := Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i1, hpQt⟩)
  have hcover : q ∈ Relocate.U σ := sccPreserving_mem_prt nba σ hSCC q
  obtain ⟨i2, hqprt⟩ := Set.mem_iUnion.mp hcover
  have hqQt : q ∈ ((mTransition nba s x dec σs).comps i2).Qt :=
    (mTransition_tracks nba s x dec σs hpQs htr).1 i2 hqprt
  have hqQt' : q ∈ (finalComp nba s x dec σs i2).Qt := hqQt
  rw [MComponent.Qt] at hqQt'
  obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hqQt'
  exact ⟨i2, j', hj'⟩

/-- The cross-tuple run-DAG piece: reduced successors of position `j` of tuple
    `i₁` (current macro-state) landing in position `j'` of tuple `i₂` (next
    macro-state). -/
def mDagPieceX [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : Fin (s.comps i1).arity)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity) : Set Q :=
  (s.comps i1).reducedSucc nba j x ∩ (finalComp nba s x dec σs i2).sets j'

/-- A cross-tuple run-DAG edge: the piece is non-empty. -/
def mDagEdgeX [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : Fin (s.comps i1).arity)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity) : Prop :=
  (mDagPieceX nba σ σs dec s x i1 j i2 j').Nonempty

/-- A marked cross-tuple edge: only accepting reduced successors land in the
    target. -/
def mDagMarkedX [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : Fin (s.comps i1).arity)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity) : Prop :=
  mDagPieceX nba σ σs dec s x i1 j i2 j' ⊆ nba.accept

/-- **The content of an unmarked cross-tuple edge:** it carries a non-accepting
    reduced successor into the target. -/
lemma exists_nacc_of_not_markedX [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) (i2 : Fin σ.m)
    (j' : Fin (finalComp nba s x dec σs i2).arity)
    (hedge : mDagEdgeX nba σ σs dec s x i1 j i2 j')
    (hnm : ¬ mDagMarkedX nba σ σs dec s x i1 j i2 j') :
    ∃ q ∈ mDagPieceX nba σ σs dec s x i1 j i2 j', q ∉ nba.accept := by
  obtain ⟨q, hq⟩ := hedge
  rw [mDagMarkedX] at hnm
  by_contra h
  push Not at h
  exact hnm fun q' hq' => h q' hq'

/-- Every state of a target component set lies in some cross-tuple DAG piece
    (target-side coverage). -/
lemma mem_mDagPieceX_of_mem_target [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (hbuffer : s.buffer = ∅) (i2 : Fin σ.m)
    (j' : Fin (finalComp nba s x dec σs i2).arity) {q : Q}
    (hq : q ∈ (finalComp nba s x dec σs i2).sets j') :
    ∃ (i1 : Fin σ.m) (p : Fin (s.comps i1).arity),
      q ∈ mDagPieceX nba σ σs dec s x i1 p i2 j' := by
  obtain ⟨i1, p, hp⟩ := mem_reducedSucc_of_mem_finalComp nba σ σs dec s x hbuffer i2 j' hq
  exact ⟨i1, p, hp, hq⟩

/-- Every reduced successor of a source position lies in some cross-tuple DAG
    piece (source-side coverage). -/
lemma mem_mDagPieceX_of_mem_source [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (hSCC : SCCPreserving nba σ) (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) {q : Q}
    (hq : q ∈ (s.comps i1).reducedSucc nba j x) :
    ∃ (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity),
      q ∈ mDagPieceX nba σ σs dec s x i1 j i2 j' := by
  obtain ⟨i2, j', hj'⟩ := mem_finalComp_of_mem_reducedSucc nba σ σs dec s x hSCC i1 j hq
  exact ⟨i2, j', hq, hj'⟩

/-- A **bad path over an abstract run sequence** `v` with letters `x`.  This
phrases the run-DAG argument without the concrete time index, so its one-step
tail is definitional (see `BadSeq_tail`); the concrete `mBadFromSame` is the
instantiation `v s := mRun (t₀+s)`, `x s := w (t₀+s)`. -/
def BadSeq [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (v : ℕ → MacroState Q σ) (x : ℕ → Symbol)
    (hv : ∀ n, v (n + 1) = mTransition nba (v n) (x n) dec σs)
    (i0 : Fin σ.m) (j0 : Fin ((v 0).comps i0).arity) : Prop :=
  ∃ (j : ∀ s, Fin ((v s).comps i0).arity),
    HEq (j 0) j0
    ∧ (∀ s, mDagEdgeX nba σ σs dec (v s) (x s) i0 (j s) i0
        (Fin.cast (by rw [hv s]; rfl) (j (s + 1))))
    ∧ (∀ s, ¬ mDagMarkedX nba σ σs dec (v s) (x s) i0 (j s) i0
        (Fin.cast (by rw [hv s]; rfl) (j (s + 1))))

/-- **One-step tail of an abstract bad path:** definitional, no `mRun`
time arithmetic. -/
lemma BadSeq_tail [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (v : ℕ → MacroState Q σ) (x : ℕ → Symbol)
    (hv : ∀ n, v (n + 1) = mTransition nba (v n) (x n) dec σs)
    (i0 : Fin σ.m) (j0 : Fin ((v 0).comps i0).arity)
    (h : BadSeq nba σ σs dec v x hv i0 j0) :
    ∃ j1, BadSeq nba σ σs dec (fun s => v (s + 1)) (fun s => x (s + 1))
      (fun n => hv (n + 1)) i0 j1 := by
  obtain ⟨j, -, hedge, hnm⟩ := h
  exact ⟨j 1, fun s => j (s + 1), HEq.rfl, fun s => hedge (s + 1),
    fun s => hnm (s + 1)⟩

/-- A **bad path in the `i`-th tuple's run-DAG** starting at `(t₀, j₀)`: an
infinite path staying in tuple `i` (the one-tuple run-DAG of the thesis).  This
is the faithful `BadFrom` for the good-left neighbour after the run has
stabilised in a single tuple (see `optimizations.tex`, thm proof). -/
def mBadFromSame [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin σ.m)
    (j0 : Fin ((mRun nba σs dec (mInit nba σ) w t0).comps i0).arity) : Prop :=
  ∃ (j : ∀ s, Fin ((mRun nba σs dec (mInit nba σ) w (t0 + s)).comps i0).arity),
    HEq (j 0) j0
    ∧ (∀ s, mDagEdgeX nba σ σs dec
        (mRun nba σs dec (mInit nba σ) w (t0 + s)) (w (t0 + s))
        i0 (j s) i0 (j (s + 1)))
    ∧ (∀ s, ¬ mDagMarkedX nba σ σs dec
        (mRun nba σs dec (mInit nba σ) w (t0 + s)) (w (t0 + s))
        i0 (j s) i0 (j (s + 1)))

@[simp] lemma mDagPieceX_subset_source [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) (i2 : Fin σ.m)
    (j' : Fin (finalComp nba s x dec σs i2).arity) :
    mDagPieceX nba σ σs dec s x i1 j i2 j'
      ⊆ (s.comps i1).reducedSucc nba j x :=
  Set.inter_subset_left

@[simp] lemma mDagPieceX_subset_target [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) (i2 : Fin σ.m)
    (j' : Fin (finalComp nba s x dec σs i2).arity) :
    mDagPieceX nba σ σs dec s x i1 j i2 j'
      ⊆ (finalComp nba s x dec σs i2).sets j' :=
  Set.inter_subset_right

/-- An unmarked edge's non-accepting witness is a non-accepting reduced
    successor of the source and lies in the target. -/
lemma exists_nacc_spec [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : Fin (s.comps i1).arity)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity)
    (hedge : mDagEdgeX nba σ σs dec s x i1 j i2 j')
    (hnm : ¬ mDagMarkedX nba σ σs dec s x i1 j i2 j') :
    ∃ q, q ∈ (s.comps i1).reducedSucc nba j x
      ∧ q ∈ (finalComp nba s x dec σs i2).sets j' ∧ q ∉ nba.accept := by
  obtain ⟨q, hq, hna⟩ := exists_nacc_of_not_markedX nba σ σs dec s x i1 j i2 j' hedge hnm
  exact ⟨q, mDagPieceX_subset_source _ _ _ _ _ _ _ _ _ _ hq,
    mDagPieceX_subset_target _ _ _ _ _ _ _ _ _ _ hq, hna⟩

/-! ### Nat-indexed positions

The run-DAG arguments are transported across time, where the *positions* move
between component arities.  Indexing positions by `ℕ` with an explicit bound
(as a `Prop`) makes these transports cheap: positions are `ℕ` (definitionally
preserved), and only bound proofs (proof-irrelevant) change. -/

/-- `mDagPieceX` with natural-number positions and explicit bounds. -/
def mDagPieceXN [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : ℕ)
    (hj : j < (s.comps i1).arity) (i2 : Fin σ.m) (j' : ℕ)
    (hj' : j' < (finalComp nba s x dec σs i2).arity) : Set Q :=
  mDagPieceX nba σ σs dec s x i1 ⟨j, hj⟩ i2 ⟨j', hj'⟩

/-- Cross-tuple run-DAG edge with natural-number positions. -/
def mDagEdgeXN [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : ℕ)
    (hj : j < (s.comps i1).arity) (i2 : Fin σ.m) (j' : ℕ)
    (hj' : j' < (finalComp nba s x dec σs i2).arity) : Prop :=
  (mDagPieceXN nba σ σs dec s x i1 j hj i2 j' hj').Nonempty

/-- Marked cross-tuple edge with natural-number positions. -/
def mDagMarkedXN [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : ℕ)
    (hj : j < (s.comps i1).arity) (i2 : Fin σ.m) (j' : ℕ)
    (hj' : j' < (finalComp nba s x dec σs i2).arity) : Prop :=
  mDagPieceXN nba σ σs dec s x i1 j hj i2 j' hj' ⊆ nba.accept

/-- Nat-position version of `exists_nacc_spec`. -/
lemma exists_nacc_specN [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i1 : Fin σ.m) (j : ℕ)
    (hj : j < (s.comps i1).arity) (i2 : Fin σ.m) (j' : ℕ)
    (hj' : j' < (finalComp nba s x dec σs i2).arity)
    (hedge : mDagEdgeXN nba σ σs dec s x i1 j hj i2 j' hj')
    (hnm : ¬ mDagMarkedXN nba σ σs dec s x i1 j hj i2 j' hj') :
    ∃ q, q ∈ (s.comps i1).reducedSucc nba ⟨j, hj⟩ x
      ∧ q ∈ (finalComp nba s x dec σs i2).sets ⟨j', hj'⟩ ∧ q ∉ nba.accept :=
  exists_nacc_spec nba σ σs dec s x i1 ⟨j, hj⟩ i2 ⟨j', hj'⟩ hedge hnm

/-- A **bad path over an abstract run sequence** with natural-number positions.
Contains `h0`/`hx` relating the sequence to the concrete run, but no bound
equalities on positions. -/
def mBadFromSameN [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin σ.m) (j0 : ℕ) : Prop :=
  ∃ (v : ℕ → MacroState Q σ) (x : ℕ → Symbol)
    (hv : ∀ n, v (n + 1) = mTransition nba (v n) (x n) dec σs)
    (h0 : ∀ s, v s = mRun nba σs dec (mInit nba σ) w (t0 + s))
    (hx : ∀ s, x s = w (t0 + s))
    (j : ℕ → ℕ) (hj : ∀ s, j s < ((v s).comps i0).arity) (hj0 : j 0 = j0),
    (∀ s, mDagEdgeXN nba σ σs dec (v s) (x s) i0 (j s) (hj s) i0 (j (s + 1))
        (by
          have h := hj (s + 1)
          rw [hv s] at h
          exact h))
    ∧ (∀ s, ¬ mDagMarkedXN nba σ σs dec (v s) (x s) i0 (j s) (hj s) i0 (j (s + 1))
        (by
          have h := hj (s + 1)
          rw [hv s] at h
          exact h))

/-- **Definitional one-step tail** of a Nat-indexed bad path. -/
lemma mBadFromSameN_tail [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin σ.m) (j0 : ℕ)
    (h : mBadFromSameN nba σ σs dec w t0 i0 j0) :
    ∃ j1, mBadFromSameN nba σ σs dec w (t0 + 1) i0 j1 := by
  obtain ⟨v, x, hv, h0, hx, j, hj, hj0, hedge, hnm⟩ := h
  refine ⟨j 1, fun s => v (s + 1), fun s => x (s + 1), (fun n => hv (n + 1)),
    ?_, ?_, fun s => j (s + 1), fun s => hj (s + 1), rfl, ?_, ?_⟩
  · intro s
    exact (h0 (s + 1)).trans
      (congrArg (fun n => mRun nba σs dec (mInit nba σ) w n) (by omega))
  · intro s
    exact (hx (s + 1)).trans (congrArg w (by omega))
  · intro s
    exact hedge (s + 1)
  · intro s
    exact hnm (s + 1)

end LeanNbadet.Determinize
