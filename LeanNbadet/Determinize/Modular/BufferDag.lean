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

The buffer-aware predecessor fact is primary in `RunDag`.  This module builds
on it: cross-tuple DAG-piece coverage, next-buffer predecessor coverage, and
relevance from the initial state for the rejecting-SCC optimization.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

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
