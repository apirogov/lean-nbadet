/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Prelim.Konig

/-!
# Buffer-aware run-DAG predecessor coverage

The usual predecessor lemma assumes an empty buffer.  For the rejecting-SCC
optimization the buffer may contain rejecting states, so a target state can
also be the image of a buffer state.  This file records the corresponding
two-case predecessor fact.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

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



/-- Buffer-aware target-side coverage of cross-tuple DAG pieces. -/
lemma mem_mDagPieceX_or_buffer_of_mem_target [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity) {q : Q}
    (hq : q ∈ (finalComp nba s x dec σs i2).sets j') :
    (∃ (i1 : Fin σ.m) (p : Fin (s.comps i1).arity),
      q ∈ mDagPieceX nba σ σs dec s x i1 p i2 j') ∨
      (∃ p ∈ s.buffer, nba.Tr p x q) := by
  rcases mem_reducedSucc_or_buffer_of_mem_finalComp nba σ σs dec s x i2 j' hq with
    ⟨i1, p, hp⟩ | hbuf
  · exact Or.inl ⟨i1, p, hp, hq⟩
  · exact Or.inr hbuf


/-- Buffer-aware source-side coverage: a reduced successor either lands in some
    successor component or in the transition buffer. -/
lemma mem_finalComp_or_buffer_of_mem_reducedSucc [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) {q : Q}
    (hq : q ∈ (s.comps i1).reducedSucc nba j x) :
    (∃ (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity),
      q ∈ (finalComp nba s x dec σs i2).sets j') ∨
      q ∈ (mTransition nba s x dec σs).buffer := by
  obtain ⟨p, hpj, htr⟩ := LTS.mem_setImage.mp hq.1
  have hpQt : p ∈ (s.comps i1).Qt := Set.mem_iUnion.mpr ⟨j, hpj⟩
  have hpQs : p ∈ s.Qs := Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i1, hpQt⟩)
  have htracks := mTransition_tracks nba s x dec σs hpQs htr
  by_cases hU : q ∈ Relocate.U σ
  · obtain ⟨i2, hqprt⟩ := Set.mem_iUnion.mp hU
    have hqQt : q ∈ ((mTransition nba s x dec σs).comps i2).Qt :=
      htracks.1 i2 hqprt
    have hqQt' : q ∈ (finalComp nba s x dec σs i2).Qt := hqQt
    rw [MComponent.Qt] at hqQt'
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hqQt'
    exact Or.inl ⟨i2, j', hj'⟩
  · exact Or.inr (htracks.2 hU)


/-- Buffer-aware source-side coverage of cross-tuple DAG pieces. -/
lemma mem_mDagPieceX_or_buffer_of_mem_source [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i1 : Fin σ.m) (j : Fin (s.comps i1).arity) {q : Q}
    (hq : q ∈ (s.comps i1).reducedSucc nba j x) :
    (∃ (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity),
      q ∈ mDagPieceX nba σ σs dec s x i1 j i2 j') ∨
      q ∈ (mTransition nba s x dec σs).buffer := by
  rcases mem_finalComp_or_buffer_of_mem_reducedSucc nba σ σs dec s x i1 j hq with
    ⟨i2, j', hj'⟩ | hbuf
  · exact Or.inl ⟨i2, j', hq, hj'⟩
  · exact Or.inr hbuf


/-- Every state of the next buffer has a predecessor in the current tracked set. -/
lemma transition_buffer_subset_setImage_Qs [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol) :
    (mTransition nba s x dec σs).buffer ⊆ nba.setImage s.Qs x := by
  intro q hq
  simp only [mTransition, mReloc, MacroState.relocate, Relocate.Bcircle,
    Set.mem_union, Set.mem_sdiff, Set.mem_iUnion] at hq
  rcases hq with ⟨hBtilde, _⟩ | ⟨⟨i, hWi, _⟩, _⟩
  · have hBtilde' : q ∈ nba.setImage s.buffer x := by
      simpa only [mStep] using hBtilde
    rw [LTS.mem_setImage] at hBtilde' ⊢
    obtain ⟨p, hp, htr⟩ := hBtilde'
    exact ⟨p, Or.inl hp, htr⟩
  · have hbound : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
      have h1 := s.offset_add_arity_le_total i
      change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
      omega
    have hWi' : q ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hbound).Qt := by
      simpa only [mStep] using hWi
    have hstep : q ∈ nba.setImage (s.comps i).Qt x := by
      rw [MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool hbound] at hWi'
      exact hWi'
    rw [LTS.mem_setImage] at hstep ⊢
    obtain ⟨p, hp, htr⟩ := hstep
    exact ⟨p, Or.inr (Set.mem_iUnion.mpr ⟨i, hp⟩), htr⟩


/-- Every state tracked by the next macro-state has a predecessor in the
    current tracked set `Qs`. -/
lemma exists_predecessor_in_Qs_of_mem_Qs_next [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    {q : Q} (hq : q ∈ (mTransition nba s x dec σs).Qs) :
    ∃ p ∈ s.Qs, nba.Tr p x q := by
  rw [MacroState.Qs, Set.mem_union] at hq
  rcases hq with hbuf | hcomp
  · have h := transition_buffer_subset_setImage_Qs nba σ σs dec s x hbuf
    rw [LTS.mem_setImage] at h
    exact h
  · rw [Set.mem_iUnion] at hcomp
    obtain ⟨i, hqQt⟩ := hcomp
    rw [MComponent.Qt] at hqQt
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hqQt
    rcases mem_reducedSucc_or_buffer_of_mem_finalComp nba σ σs dec s x i j'
      (by simpa only [mTransition] using hj') with ⟨i1, p, hred⟩ | ⟨p, hp, htr⟩
    · have himg : q ∈ nba.setImage ((s.comps i1).sets p) x := by
        rw [MComponent.reducedSucc] at hred
        exact hred.1
      rw [LTS.mem_setImage] at himg
      obtain ⟨r, hr, htr⟩ := himg
      exact ⟨r, Or.inr (Set.mem_iUnion.mpr ⟨i1, Set.mem_iUnion.mpr ⟨p, hr⟩⟩), htr⟩
    · exact ⟨p, Or.inl hp, htr⟩


/-- Run-level predecessor: every state tracked at time `r+1` comes from a
    state tracked at time `r`. -/
lemma exists_predecessor_mRun_of_mem_Qs_next [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (r : ℕ) {q : Q}
    (hq : q ∈ (mRun nba σs dec (mInit nba σ) w (r + 1)).Qs) :
    ∃ p ∈ (mRun nba σs dec (mInit nba σ) w r).Qs, nba.Tr p (w r) q := by
  have hq' : q ∈ (mTransition nba
      (mRun nba σs dec (mInit nba σ) w r) (w r) dec σs).Qs :=
    by simpa only [mRun_succ] using hq
  simpa only using
    exists_predecessor_in_Qs_of_mem_Qs_next nba σ σs dec
      (mRun nba σs dec (mInit nba σ) w r) (w r) hq'


/-- The initial macro-state tracks exactly the NBA start set. -/
lemma mInit_Qs (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) :
    (mInit nba σ).Qs = nba.start := by
  ext q
  simp only [MacroState.Qs, MacroState.mInit, MComponent.Qt,
    Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro (⟨hstart, -⟩ | ⟨i, j, hstart, -⟩)
    · exact hstart
    · exact hstart
  · intro hstart
    by_cases hU : ∃ i : Fin σ.m, q ∈ σ.prt i
    · exact Or.inr ⟨hU.choose, ⟨0, hstart, hU.choose_spec⟩⟩
    · exact Or.inl ⟨hstart, hU⟩


/-- Every state of a tracked component at time `t` is reachable from an NBA
    start state, with a buffer-aware reverse run-DAG argument. -/
lemma mReachFromStart_of_Qs [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (t : ℕ)
    {q : Q} {i : Fin σ.m}
    {j : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity}
    (hq : q ∈ ((mRun nba σs dec (mInit nba σ) w t).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs t = q ∧
      ∀ r < t, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  classical
  let G : ℕ → Set Q := fun r => (mRun nba σs dec (mInit nba σ) w r).Qs
  let RR : ℕ → Q → Q → Prop := fun r p q' => nba.Tr p (w r) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    exact exists_predecessor_mRun_of_mem_Qs_next nba σ σs dec w r
      (by simpa only [G] using hq')
  have hqG : q ∈ G t := by
    dsimp only [G]
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hq⟩⟩)
  obtain ⟨pf, hpf0, hpft, hpfIP⟩ := ancestor G RR hR t q hqG 0 (by omega)
  refine ⟨pf 0, ?_, pf, rfl, hpft, ?_⟩
  · have h0 : G 0 = nba.start := by
      dsimp only [G]
      rw [mRun_zero, mInit_Qs]
    rw [← h0]
    exact hpf0
  · intro r hr
    simpa only [Nat.zero_add] using hpfIP.step r (by omega) hr

end LeanNbadet.Determinize
