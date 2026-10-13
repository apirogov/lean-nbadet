/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Dpa

/-!
# The lineage framework (M5 Layer 3)

The general-`m` completeness analysis needs to know how a tuple's tracked set
`Qt_i` evolves along the modular run, and that in the terminal tuple the
rank-`0` set's lineage is carried.  This module develops that infrastructure:

* `finalComp_Qt_eq` — the exact advance identity
  `Qt_i(n+1) = (setImage(Qt_i(n)) ∪ Wall) ∩ prt i`.

Thesis references: `opt:NNN` = `optimizations.tex`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

/-- **The tracked-set advance identity:** the successor tuple's tracked set is
    the successor image of the current tracked set, unioned with the wrongly
    placed states `Wall`, restricted to the responsibility `prt i`. -/
lemma finalComp_Qt_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt =
      (nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer) ∩ σ.prt i := by
  have h1 : (finalComp nba s x dec σs i).Qt = ((mReloc nba s x).comps i).Qt :=
    Set.Subset.antisymm (finalComp_Qt_subset nba s x dec σs i)
      (mReloc_Qt_subset_finalComp nba s x dec σs i)
  rw [h1]
  simp only [mReloc, relocate]
  rw [StepState.relocatedComp_Qt]
  congr 1
  congr 1
  simp only [mStep]
  exact MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool _

/-- **`relocate` keeps correctly-placed states in place:** a `prt i`-state that
    is in a step-output set of tuple `i` survives into the relocated tuple at
    the same position (with the same rank).  This is the invariant behind
    "`relocate` cannot worsen the rank-profile of the run's states" (Q2): the
    run's states are in `prt i` once settled, so `relocate` leaves them alone. -/
lemma mem_relocatedComp_sets_of_mem_prt (t : StepState Q σ) (i : Fin σ.m)
    (j : Fin (t.comps i).arity) {q : Q} (hq : q ∈ (t.comps i).sets j)
    (hprt : q ∈ σ.prt i) :
    q ∈ (t.relocatedComp i).sets (Fin.castSucc j) := by
  change q ∈ StepState.relocatedSets t i (Fin.castSucc j)
  rw [StepState.relocatedSets_castSucc, Relocate.Scircle_eq_inter_prt]
  exact ⟨hq, hprt⟩

/-- The successor tracked set is contained in the successor image unioned with
    the wrongly-placed states. -/
lemma finalComp_Qt_subset_union (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt ⊆
      nba.setImage ((s.comps i).Qt) x
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer :=
  (finalComp_Qt_eq nba σ s x dec σs i).le.trans Set.inter_subset_left

/-- Successors of the current tracked set that stay in the responsibility are
    tracked by the successor tuple. -/
lemma image_inter_prt_subset_finalComp_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    nba.setImage ((s.comps i).Qt) x ∩ σ.prt i ⊆ (finalComp nba s x dec σs i).Qt := by
  rw [finalComp_Qt_eq nba σ s x dec σs i]
  exact Set.subset_inter (fun _ h => Or.inl h.1) (fun _ h => h.2)

/-- Every entry of the pruned relocated slice is contained in the successor
    tuple's tracked set. -/
lemma mPruneOf_slice_entry_subset_finalComp_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ (mPruneOf nba s x dec i).slice) :
    e.s ⊆ (finalComp nba s x dec σs i).Qt := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
  have h1 : ((mPruneOf nba s x dec i).slice.get ⟨k, hk⟩).s
      ⊆ ((mReloc nba s x).comps i).Qt := by
    refine (prune_slice_entry_s_subset ((mReloc nba s x).comps i).toPreSlice ⟨k, hk⟩).trans ?_
    exact (toPreSlice_Qt ((mReloc nba s x).comps i)).le
  rw [List.get_eq_getElem, hke] at h1
  exact h1.trans (mReloc_Qt_subset_finalComp nba s x dec σs i)

/-- **Run advance:** a run state tracked by tuple `i` whose successor stays in
    `prt i` is tracked by tuple `i` at the next step. -/
lemma mRun_succ_mem_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m) (u : ℕ → Q)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hu : u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt)
    (hu' : u (n + 1) ∈ σ.prt i) :
    u (n + 1) ∈ ((mRun nba σs dec (mInit nba σ) w (n + 1)).comps i).Qt := by
  rw [MacroState.mRun_succ]
  refine image_inter_prt_subset_finalComp_Qt nba σ
    (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i ⟨?_, hu'⟩
  rw [LTS.mem_setImage]
  exact ⟨u n, hu, hrun n⟩

/-- **Not-red means carried:** if a rank `r` of tuple `i`'s relocated component
    is not red at step `n`, then the rank-`r` set is a non-empty survivor in the
    pruned slice.  So `r ∉ red_i` eventually (the `TailComplete` conjunct) says
    the rank-`r` lineage is carried. -/
lemma not_red_mem_slice_of_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {r : ℕ} (hr : r ∈ (((mReloc nba s x).comps i).toPreSlice.map (·.r)))
    (h : r ∉ (mPruneOf nba s x dec i).red) :
    r ∈ (mPruneOf nba s x dec i).slice.map (·.r) := by
  by_contra hc
  refine h ((red_iff _ r).mpr ⟨?_, hc⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hmem := imgAlphaHat_mem_of_mem ((mReloc nba s x).comps i).toPreSlice e he
  rwa [her] at hmem

/-- **A non-empty relocated entry is not green:** if a non-empty entry of tuple
    `i`'s relocated pre-slice has rank `r`, then `r ∉ green_i`. -/
lemma mPruneOf_not_green_of_nonempty_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (e : PreEntry Q) (he : e ∈ ((mReloc nba s x).comps i).toPreSlice)
    (hne : e.s.Nonempty) {r : ℕ} (hr : e.r = r) :
    r ∉ (mPruneOf nba s x dec i).green :=
  not_green_of_nonempty_entry _ e he hne (toPreSlice_ranks_nodup _) hr

/-- **A non-empty right child is not green:** if the rank-`r` right child of
    tuple `i`'s component (at the step symbol `x`) has a state in `prt i`, then
    `r ∉ green_i` (the modular `k_not_green_of_rightChild_nonempty`). -/
lemma mPruneOf_not_green_of_rightChild_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (j : Fin (s.comps i).arity) {q : Q}
    (hq : q ∈ MComponent.rightChild nba (s.comps i) j x) (hqprt : q ∈ σ.prt i) :
    ((s.comps i).rank j : ℕ) ∉ (mPruneOf nba s x dec i).green := by
  set p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (⟨1, by omega⟩ : Fin 2)) with hp
  have hsplit : (s.comps i).stepSplit p = (j, (⟨1, by omega⟩ : Fin 2)) := by
    rw [hp, MComponent.stepSplit, Equiv.symm_apply_apply]
  have hset : ((mReloc nba s x).comps i).sets (Fin.castSucc p) =
      MComponent.rightChild nba (s.comps i) j x ∩ σ.prt i := by
    simp only [mReloc, relocate, StepState.relocatedComp, StepState.relocatedSets_castSucc,
      mStep, MComponent.step, MComponent.stepSet, hsplit, Relocate.Scircle_eq_inter_prt]
    simp
  have hrank : (((mReloc nba s x).comps i).rank (Fin.castSucc p)).val
      = ((s.comps i).rank j : ℕ) := by
    simp only [mReloc, relocate, StepState.relocatedComp, StepState.relocatedRank_castSucc,
      Fin.val_castLE, mStep, MComponent.step, MComponent.stepRank, hsplit]
    simp
  have hmem : (⟨MComponent.rightChild nba (s.comps i) j x ∩ σ.prt i,
      ((s.comps i).rank j : ℕ)⟩ : PreEntry Q) ∈ ((mReloc nba s x).comps i).toPreSlice := by
    rw [MComponent.toPreSlice]
    refine List.mem_ofFn.mpr ⟨Fin.castSucc p, ?_⟩
    rw [hset, hrank]
  have hne : (MComponent.rightChild nba (s.comps i) j x ∩ σ.prt i).Nonempty := ⟨q, hq, hqprt⟩
  exact mPruneOf_not_green_of_nonempty_entry nba σ s x dec i _ hmem hne rfl

/-! ## The run-DAG edge (modular) -/

/-- The modular run-DAG piece: the reduced successors of position `j` of tuple
    `i'` at step `i` that land in position `j'` of the next component. -/
def mDagPiece (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : ℕ) (i' : Fin σ.m)
    (j : Fin ((mRun nba σs dec (mInit nba σ) w i).comps i').arity)
    (j' : Fin ((mRun nba σs dec (mInit nba σ) w (i + 1)).comps i').arity) : Set Q :=
  ((mRun nba σs dec (mInit nba σ) w i).comps i').reducedSucc nba j (w i)
    ∩ ((mRun nba σs dec (mInit nba σ) w (i + 1)).comps i').sets j'

/-- A modular run-DAG edge: the piece is nonempty. -/
def mDagEdge (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : ℕ) (i' : Fin σ.m)
    (j : Fin ((mRun nba σs dec (mInit nba σ) w i).comps i').arity)
    (j' : Fin ((mRun nba σs dec (mInit nba σ) w (i + 1)).comps i').arity) : Prop :=
  (mDagPiece nba σ σs dec w i i' j j').Nonempty

/-- A marked modular edge: only accepting reduced successors land in the target. -/
def mDagMarked (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : ℕ) (i' : Fin σ.m)
    (j : Fin ((mRun nba σs dec (mInit nba σ) w i).comps i').arity)
    (j' : Fin ((mRun nba σs dec (mInit nba σ) w (i + 1)).comps i').arity) : Prop :=
  mDagPiece nba σ σs dec w i i' j j' ⊆ nba.accept

/-- Every state of a run-DAG piece has a predecessor in the source position's
    set (via the transition at step `i`). -/
lemma mDagPiece_predecessor (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : ℕ) (i' : Fin σ.m)
    (j : Fin ((mRun nba σs dec (mInit nba σ) w i).comps i').arity)
    (j' : Fin ((mRun nba σs dec (mInit nba σ) w (i + 1)).comps i').arity) {q : Q}
    (hq : q ∈ mDagPiece nba σ σs dec w i i' j j') :
    ∃ p ∈ ((mRun nba σs dec (mInit nba σ) w i).comps i').sets j,
      nba.Tr p (w i) q := by
  have h := hq.1
  rw [MComponent.reducedSucc, Set.mem_sdiff, LTS.mem_setImage] at h
  exact h.1

/-- A bad path of the modular run-DAG: every edge along it is unmarked. -/
def mBadPath (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i' : Fin σ.m) : Prop :=
  ∃ (p : ℕ → ℕ)
    (hp : ∀ i, p i < ((mRun nba σs dec (mInit nba σ) w i).comps i').arity),
    (∀ i, mDagEdge nba σ σs dec w i i' ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)
    ∧ (∀ i, ¬ mDagMarked nba σ σs dec w i i' ⟨p i, hp i⟩ ⟨p (i + 1), hp (i + 1)⟩)

/-! ## The rank-`r` slot (modular `kSlot`) -/

/-- The position of the rank-`r` entry in the pruned slice of tuple `i'` at
    step `t` (the modular analogue of `kSlot`). -/
noncomputable def mSlot (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.map
      (·.r)) :
    Fin ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.length) :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hr),
    by simpa [List.length_map] using (Classical.choose_spec (List.mem_iff_getElem.mp hr)).1⟩

/-- The slot's rank is `r`. -/
lemma mSlot_spec (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.map
      (·.r)) :
    ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get
      (mSlot nba σ σs dec w t i' r hr)).r = r := by
  have h := (Classical.choose_spec (List.mem_iff_getElem.mp hr)).2
  rw [List.getElem_map] at h
  rw [List.get_eq_getElem]
  exact h

/-- The rank-`r` carrier of tuple `i'` at step `t`: the union of the pruned
    slice entries with rank `r` (at most one, by rank injectivity). -/
noncomputable def mRankSet (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (r : ℕ) : Set Q :=
  ⋃ e : Fin ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.length),
    if ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get e).r = r
      then ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get e).s
      else ∅

/-- The rank-`r` carrier lies in the successor tuple's tracked set. -/
lemma mRankSet_subset_finalComp_Qt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) (r : ℕ) :
    mRankSet nba σ σs dec w t i' r ⊆
      (finalComp nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec σs i').Qt := by
  intro q hq
  rw [mRankSet, Set.mem_iUnion] at hq
  obtain ⟨e, he⟩ := hq
  by_cases h : ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get e).r = r
  · rw [ite_eq_left h] at he
    exact mPruneOf_slice_entry_subset_finalComp_Qt nba σ
      (mRun nba σs dec (mInit nba σ) w t) (w t) dec σs i'
      ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get e)
      (List.get_mem _ _) he
  · rw [ite_eq_right h] at he
    exact absurd he (Set.notMem_empty q)

/-- The rank-`r` carrier is non-empty when `r` is not red (the rank-`r` set is
    a non-empty survivor). -/
lemma mRankSet_nonempty_of_not_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) {r : ℕ}
    (hr : r ∈ ((mReloc nba (mRun nba σs dec (mInit nba σ) w t) (w t)).comps i').toPreSlice.map
      (·.r))
    (h : r ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').red) :
    (mRankSet nba σ σs dec w t i' r).Nonempty := by
  have hslice := not_red_mem_slice_of_rank nba σ
    (mRun nba σs dec (mInit nba σ) w t) (w t) dec i' hr h
  have hslot := mSlot_spec nba σ σs dec w t i' r hslice
  obtain ⟨q, hq⟩ := prune_keeps_nonempty _ (dec := dec)
    ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.get
      (mSlot nba σ σs dec w t i' r hslice)) (List.get_mem _ _)
  exact ⟨q, Set.mem_iUnion.mpr
    ⟨mSlot nba σ σs dec w t i' r hslice, by rw [ite_eq_left hslot]; exact hq⟩⟩

/-- **The dominating rank is `r` at a green-`r` time** when no smaller rank is
    an event. -/
lemma mK_eq_of_green_of_no_smaller (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (hgreen : r ∈ mGreen nba s x dec) (hno : ∀ s' < r, s' ∉ mEvents nba s x dec) :
    mK nba s x dec = r := by
  have hmem : r ∈ mEvents nba s x dec := by
    rw [mEvents]; exact Or.inl hgreen
  unfold mK
  rw [dite_eq_left (show (mEvents nba s x dec).Nonempty from ⟨r, hmem⟩)]
  exact le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨r, hmem⟩ (fun b hb => le_of_not_gt (fun hlt => hno b hlt hb)))

/-- **The rank-`r` merged group has rank `r`** at a green-`r` time (with no
    smaller event): the merge threshold is `r`, so `mergedEntry_rank_eq_of_member`
    applies to the rank-`r` slot. -/
lemma mergedEntry_mSlot_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin σ.m) {r : ℕ}
    (hgreen : r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec)
    (hno : ∀ s < r, s ∉ mEvents nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec)
    (hr : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.map
      (·.r))
    (hpos : 0 < (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice.length) :
    (mergedEntry (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice
      (σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice
        (mK nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec)
        (mGreen nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec) hpos)
      ⟨(σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i').slice
          (mK nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec)
          (mGreen nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec) hpos).grp
          (mSlot nba σ σs dec w t i' r hr),
        mergeSlotOf_lt_grpMax _ _⟩).r = r := by
  have hmK := mK_eq_of_green_of_no_smaller nba σ
    (mRun nba σs dec (mInit nba σ) w t) (w t) dec hgreen hno
  exact mergedEntry_rank_eq_of_member _ (by rw [hmK])
    (mSlot nba σ σs dec w t i' r hr) (mSlot_spec nba σ σs dec w t i' r hr)

end LeanNbadet.Determinize
