/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RightNoEntry
public import LeanNbadet.Determinize.Correctness.Completeness.E2

/-! # Left-side no-entry on the fixed tuple -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- `mGoodLeft = none` iff there is no bad-left candidate. -/
lemma mGoodLeft_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    mGoodLeft nba σ σs dec w t i k hk = none
      ↔ mGoodLeftCand nba σ σs dec w t i k hk = ∅ := by
  unfold mGoodLeft
  by_cases h : (mGoodLeftCand nba σ σs dec w t i k hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

/-- A bad-left candidate yields a `some` good-left neighbour at least as large. -/
lemma mGoodLeft_some_of_mem_cand [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k)
    {j : ℕ} (hj : j ∈ mGoodLeftCand nba σ σs dec w t i k hk) :
    ∃ l', mGoodLeft nba σ σs dec w t i k hk = some l' ∧ j ≤ l' := by
  have hne : (mGoodLeftCand nba σ σs dec w t i k hk).Nonempty := ⟨j, hj⟩
  set l' := (mGoodLeftCand nba σ σs dec w t i k hk).max' hne with hl'
  have hl : mGoodLeft nba σ σs dec w t i k hk = some l' := by
    unfold mGoodLeft
    rw [dite_eq_left hne]
  exact ⟨l', hl, mGoodLeft_mem_bounds nba σ σs dec w t i k hk hl hj⟩

/-- **A successor set index is a merge-group index.**  If `q` lies in the
    pruned-slice slot `u` and in the `finalComp` set at `j'`, then `j'` is the
    merge group of `u` (`sp.grp u`). -/
lemma mFinalComp_sets_eq_grp [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (u : Fin (mPruneOf nba s x dec i).slice.length) {q : Q}
    (hqmem : q ∈ ((mPruneOf nba s x dec i).slice.get u).s)
    (j' : Fin (finalComp nba s x dec σs i).arity)
    (hqj' : q ∈ (finalComp nba s x dec σs i).sets j') :
    ∃ (hg : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp u < (finalComp nba s x dec σs i).arity),
      j' = ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp u, hg⟩ := by
  classical
  let sp := σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm
  have hq' := Completeness.mem_mergedEntry_of_mem sp hqmem
  have hg : (sp.grp u : ℕ) < (finalComp nba s x dec σs i).arity := by
    rw [show (finalComp nba s x dec σs i).arity
        = (mergedSlices nba s x dec σs i).length from rfl,
      mergedSlices_pos nba s x dec σs i hm, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax u)
  have hq_comp : q ∈ (finalComp nba s x dec σs i).sets ⟨sp.grp u, hg⟩ := by
    have h := finalComp_sets_mergedEntry nba σ σs dec s x i hm
      ⟨sp.grp u, mergeSlotOf_lt_grpMax sp u⟩ hq'
    simpa only [sp] using h
  refine ⟨hg, ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp
    ((finalComp nba s x dec σs i).disjoint j' ⟨sp.grp u, hg⟩ hne) hqj') hq_comp

/-- **A reduced successor has a pruned-slice slot.**  There is a child
pre-position `pE ∈ {2j, 2j+1}` of the relocated pre-slice and a pruned slot `u`
whose set equals the pre-slice entry at `pE`, and which contains `q`. -/
lemma mChildSlot [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    {q : Q} (hqprt : q ∈ σ.prt i) (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    ∃ (pE : ℕ) (hpE : pE < ((mReloc nba s x).comps i).toPreSlice.length)
      (u : Fin (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).slice.length),
      (pE = 2 * (j : ℕ) ∨ pE = 2 * (j : ℕ) + 1)
      ∧ q ∈ (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).slice.get u).s)
      ∧ (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).slice.get u).s
          = (((mReloc nba s x).comps i).toPreSlice[pE]'hpE).s) := by
  rcases mReloc_child_mem nba σ s x i j hqprt hq with ⟨pE, hpE, hpEeq, hqE⟩
    | ⟨pE, hpE, hpEeq, hqE⟩
  · obtain ⟨u, hu, huset, -⟩ :=
      prune_slice_getElem_of_nonempty (dec := dec) ((mReloc nba s x).comps i).toPreSlice
        pE hpE ⟨q, hqE⟩
    refine ⟨pE, hpE, ⟨u, hu⟩, Or.inl ?_, ?_, huset⟩
    · rw [hpEeq]; simp [finProdFinEquiv]
    · rw [List.get_eq_getElem, huset]; exact hqE
  · obtain ⟨u, hu, huset, -⟩ :=
      prune_slice_getElem_of_nonempty (dec := dec) ((mReloc nba s x).comps i).toPreSlice
        pE hpE ⟨q, hqE⟩
    refine ⟨pE, hpE, ⟨u, hu⟩, Or.inr ?_, ?_, huset⟩
    · rw [hpEeq]; simp [finProdFinEquiv]; omega
    · rw [List.get_eq_getElem, huset]; exact hqE

/-- **The left-child entry of the relocated pre-slice is accepting.** -/
lemma mReloc_leftChild_subset_accept (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpE : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
      < ((mReloc nba s x).comps i).toPreSlice.length) :
    (((mReloc nba s x).comps i).toPreSlice[
        (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'hpE).s
      ⊆ nba.accept := by
  obtain ⟨hp, hset⟩ := mStep_leftChild_set nba σ s x i j
  have hentry := mReloc_toPreSlice_getElem_lt nba σ s x i _ hp hpE
  rw [hentry]
  intro y hy
  exact (hset ▸ hy.1).2

/-- **The left-child entry is accepting, numeric-index form.** -/
lemma mReloc_leftChild_subset_acceptN (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpE : 2 * (j : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length) :
    (((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'hpE).s ⊆ nba.accept := by
  have hraw : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
      = 2 * (j : ℕ) := finProdFinEquiv_val_zero j
  have hp : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
      < ((mReloc nba s x).comps i).toPreSlice.length := hraw.symm ▸ hpE
  have hentry : ((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'hpE
      = ((mReloc nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'hp :=
    getElem_congr_idx hraw.symm hpE hp
  rw [hentry]
  exact mReloc_leftChild_subset_accept nba σ s x i j hp

end LeanNbadet.Determinize
