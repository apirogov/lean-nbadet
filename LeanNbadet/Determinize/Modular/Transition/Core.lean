/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition.PreSlice

/-!
# Modular transition and priority

The modular transition `mTransition`, its relocation/prune/merge/normalize
components, global green/red events, dominating rank `dominantRank`, and priority
`mPrio`, together with their basic bounds and tracking facts.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

/-! ## The modular transition (opt:216–251) -/

namespace MacroState

variable [Fintype Q]
variable {Symbol : Type*}

/-- The relocated macro-state after `step` (opt:216–234). -/
def mReloc (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol) :
    MacroState Q σ :=
  relocate (mStep nba s x)

/-- Per-tuple prune result (opt:236–238). -/
noncomputable def pruneTuple (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) : PruneResult Q :=
  MComponent.mPrune ((mReloc nba s x).comps i) (dec := dec)

/-- Global green ranks `G = ⋃ᵢ Gᵢ` (opt:238–241). -/
noncomputable def mGreen (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  ⋃ i, (pruneTuple nba s x dec i).green

/-- Global red ranks `R = ⋃ᵢ Rᵢ` (opt:238–241). -/
noncomputable def mRed (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  ⋃ i, (pruneTuple nba s x dec i).red

/-- All signal ranks `G ∪ R`. -/
noncomputable def mEvents (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  mGreen nba s x dec ∪ mRed nba s x dec

/-- The global dominating rank `k = min (G ∪ R)`; `2|Q|+1` when there is no
    event (the thesis's `|Q|+1` sentinel in the 0-based model, cf.
    `Pipeline.prune`). -/
noncomputable def dominantRank (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact if h : (mEvents nba s x dec).Nonempty then sInf (mEvents nba s x dec)
    else s.stepPool + σ.m + 1

/-- Per-tuple merged slices at the global dominating rank (opt:246–249); an
    empty tuple stays empty (opt:167–168). -/
noncomputable def mergedSlices (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    Fin σ.m → PreSlice Q :=
  fun i =>
    if h : 0 < (pruneTuple nba s x dec i).slice.length then
      mergeSlice (pruneTuple nba s x dec i).slice
        (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) h)
    else []

lemma mergedSlices_pos (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length) :
    mergedSlices nba s x dec σs i =
      mergeSlice (pruneTuple nba s x dec i).slice
        (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm) := by
  unfold mergedSlices
  exact dite_eq_left hm

lemma mergedSlices_neg (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : ¬ 0 < (pruneTuple nba s x dec i).slice.length) :
    mergedSlices nba s x dec σs i = [] := by
  unfold mergedSlices
  exact dite_eq_right hm

/-- Merged ranks come from the pruned slice's ranks. -/
lemma mergedSlices_ranks_subset (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ∀ r ∈ (mergedSlices nba s x dec σs i).map (·.r),
      r ∈ (pruneTuple nba s x dec i).slice.map (·.r) := by
  intro r hr
  by_cases hm : 0 < (pruneTuple nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm] at hr
    exact mergeSlice_ranks_subset _ _ hr
  · rw [mergedSlices_neg nba s x dec σs i hm] at hr
    exact absurd hr (by simp)

/-- Merged ranks within a tuple are distinct. -/
lemma mergedSlices_ranks_nodup (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ((mergedSlices nba s x dec σs i).map (·.r)).Nodup := by
  by_cases hm : 0 < (pruneTuple nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm]
    exact mergeSlice_ranks_nodup _
      (ranks_injective_of_map_nodup
        (prune_ranks_nodup _ (toPreSlice_ranks_nodup _)))
  · rw [mergedSlices_neg nba s x dec σs i hm]
    simp

/-- Merged sets within a tuple are pairwise disjoint. -/
lemma mergedSlices_pairwise_disjoint (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (mergedSlices nba s x dec σs i).Pairwise (fun a b => Disjoint a.s b.s) := by
  by_cases hm : 0 < (pruneTuple nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm]
    exact mergeSlice_pairwise_disjoint _
      (prune_slice_pairwise_disjoint _ (toPreSlice_pairwise_disjoint _))
  · rw [mergedSlices_neg nba s x dec σs i hm]
    simp

/-- Every merged set is nonempty (prune keeps only nonempty entries, merging
    unions nonempty sets). -/
lemma mergedSlices_entries_nonempty (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ∀ e ∈ mergedSlices nba s x dec σs i, e.s.Nonempty := by
  intro e he
  by_cases hm : 0 < (pruneTuple nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm] at he
    exact mergeSlice_keeps_nonempty _
      (fun e' he' => prune_keeps_nonempty _ (dec := dec) e' he') e he
  · rw [mergedSlices_neg nba s x dec σs i hm] at he
    exact absurd he (by simp)

/-- Merged sets are subsets of the pruned tuple's union (membership form). -/
lemma mergedSlices_mem_s_subset (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {e : PreEntry Q} (he : e ∈ mergedSlices nba s x dec σs i) :
    e.s ⊆ ⋃ l' : Fin (pruneTuple nba s x dec i).slice.length,
        ((pruneTuple nba s x dec i).slice.get l').s := by
  by_cases hm : 0 < (pruneTuple nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm] at he
    obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp he
    rw [← hej]
    exact mergeSlice_entry_s_subset _ ⟨j, hj⟩
  · rw [mergedSlices_neg nba s x dec σs i hm] at he
    exact absurd he (by simp)

/-- All merged ranks, concatenated: the pool of the global rerank
    (opt:250–251). -/
noncomputable def allRanks (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (mergedSlices nba s x dec σs i).map (·.r)).flatten

/-- The rank pool of the successor macro-state. -/
noncomputable def mPool (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : ℕ :=
  (allRanks nba s x dec σs).length

lemma mem_allRanks_get (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (mergedSlices nba s x dec σs i).length) :
    ((mergedSlices nba s x dec σs i).get j).r ∈ allRanks nba s x dec σs := by
  rw [allRanks]
  refine List.mem_flatten.mpr ⟨(mergedSlices nba s x dec σs i).map (·.r), ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

/-- Every merged rank comes from its tuple's relocated rank set. -/
lemma merged_rank_mem_reloc (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (mergedSlices nba s x dec σs i).length) :
    ∃ p : Fin ((mReloc nba s x).comps i).arity,
      (((mReloc nba s x).comps i).rank p).val
        = ((mergedSlices nba s x dec σs i).get j).r := by
  have hm1 : ((mergedSlices nba s x dec σs i).get j).r
      ∈ ((pruneTuple nba s x dec i).slice.map (·.r)) :=
    mergedSlices_ranks_subset nba s x dec σs i _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have hm2 : ((mergedSlices nba s x dec σs i).get j).r
      ∈ (((mReloc nba s x).comps i).toPreSlice.map (·.r)) :=
    prune_slice_ranks_subset _ _ hm1
  rw [List.mem_map] at hm2
  obtain ⟨e, he, her⟩ := hm2
  rw [MComponent.toPreSlice, List.mem_ofFn] at he
  obtain ⟨p, rfl⟩ := he
  exact ⟨p, her⟩

/-- The successor component of tuple `i` (opt:250–251): sets from the merged
    slice, ranks globally reranked by `rankShift`. -/
noncomputable def finalComp (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : MComponent Q (mPool nba s x dec σs) where
  arity := (mergedSlices nba s x dec σs i).length
  sets := fun j => ((mergedSlices nba s x dec σs i).get j).s
  rank := fun j => ⟨rankShift (allRanks nba s x dec σs)
      ((mergedSlices nba s x dec σs i).get j).r, by
    exact rankShift_lt_length (mem_allRanks_get nba s x dec σs i j)⟩
  rank_injective := by
    intro j k h
    have hmemj := mem_allRanks_get nba s x dec σs i j
    have hmemk := mem_allRanks_get nba s x dec σs i k
    have hraw : ((mergedSlices nba s x dec σs i).get j).r
        = ((mergedSlices nba s x dec σs i).get k).r :=
      rankShift_inj_of_mem hmemj hmemk (congrArg Fin.val h)
    have hnod := mergedSlices_ranks_nodup nba s x dec σs i
    by_contra hjk
    have hraw' : (List.map (·.r) (mergedSlices nba s x dec σs i))[j.val]'(by simp)
        = (List.map (·.r) (mergedSlices nba s x dec σs i))[k.val]'(by simp) := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hraw
    exact (pointwise_ne_of_nodup hnod j.val k.val (by simp) (by simp)
      (fun hh => hjk (Fin.ext hh))) hraw'
  disjoint := by
    intro j k hjk
    have hpair := mergedSlices_pairwise_disjoint nba s x dec σs i
    rcases Nat.lt_or_gt_of_ne (fun hh => hjk (Fin.ext hh)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair j.val k.val j.isLt k.isLt hlt
    · exact Disjoint.symm (List.pairwise_iff_getElem.mp hpair k.val j.val k.isLt j.isLt hgt)

/-- The successor component's sets are nonempty (they come from nonempty
    merged sets). -/
lemma finalComp_sets_nonempty (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).sets j).Nonempty :=
  mergedSlices_entries_nonempty nba s x dec σs i _ (List.get_mem _ _)

/-- `finalComp`'s rank value is `rankShift` of the merged slice's rank. -/
@[simp] lemma finalComp_rank_val (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).rank j).val
      = rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i).get j).r := rfl

omit [Fintype Q] in
/-- The union of a component's pre-slice sets is its tracked set `Qt`. -/
lemma toPreSlice_Qt {poolSize : ℕ} (c : MComponent Q poolSize) :
    (⋃ i : Fin c.toPreSlice.length, (c.toPreSlice.get i).s) = c.Qt := by
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    rw [MComponent.Qt]
    refine Set.mem_iUnion.mpr
      ⟨⟨i.val, by simpa [MComponent.toPreSlice] using i.isLt⟩, ?_⟩
    rw [List.get_eq_getElem] at hi
    simp only [toPreSlice_getElem] at hi ⊢
    exact hi
  · intro hq
    rw [MComponent.Qt] at hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr
      ⟨⟨i.val, Nat.lt_of_lt_of_eq i.isLt (MComponent.toPreSlice_length c).symm⟩, ?_⟩
    rw [List.get_eq_getElem]
    simp only [toPreSlice_getElem] at hi ⊢
    exact hi

/-- The successor tuple's tracked states stay inside the relocated tuple's
    tracked states (sets only shrink/unite along prune/merge). -/
lemma finalComp_Qt_subset (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt ⊆ ((mReloc nba s x).comps i).Qt := by
  rw [MComponent.Qt]
  refine Set.iUnion_subset (fun l => ?_)
  exact Set.Subset.trans
    (mergedSlices_mem_s_subset nba s x dec σs i (List.get_mem _ _))
    (Set.Subset.trans (Set.iUnion_subset (fun l' => prune_slice_entry_s_subset _ l'))
      (le_of_eq (toPreSlice_Qt ((mReloc nba s x).comps i))))

/-- **Every tracked state of the relocated tuple survives `prune`/`merge`**: the
    successor tuple still contains the states of the relocated tuple (empty
    entries contribute nothing; merging unions sets).  This is the converse
    membership direction needed by the run-tracking invariant. -/
lemma mReloc_Qt_subset_finalComp (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ((mReloc nba s x).comps i).Qt ⊆ (finalComp nba s x dec σs i).Qt := by
  intro q hq
  have hq' : q ∈ ⋃ e ∈ ((mReloc nba s x).comps i).toPreSlice, (e : PreEntry Q).s := by
    have hq0 : q ∈ ⋃ j : Fin ((mReloc nba s x).comps i).toPreSlice.length,
        (((mReloc nba s x).comps i).toPreSlice.get j).s := by
      rw [toPreSlice_Qt]
      exact hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq0
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨List.get_mem _ _, hj⟩⟩
  have h2 : q ∈ ⋃ e ∈ (pruneTuple nba s x dec i).slice, (e : PreEntry Q).s :=
    prune_preserves_union _ (dec := dec) hq'
  have h4 : q ∈ ⋃ e ∈ mergedSlices nba s x dec σs i, (e : PreEntry Q).s := by
    by_cases hm : 0 < (pruneTuple nba s x dec i).slice.length
    · rw [mergedSlices_pos nba s x dec σs i hm]
      exact mergeSlice_union _ q h2
    · rw [mergedSlices_neg nba s x dec σs i hm]
      exfalso
      have hnil : (pruneTuple nba s x dec i).slice = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
      rw [hnil] at h2
      simp at h2
  rw [MComponent.Qt]
  change q ∈ ⋃ j : Fin (mergedSlices nba s x dec σs i).length,
    ((mergedSlices nba s x dec σs i).get j).s
  simp only [Set.mem_iUnion] at h4 ⊢
  obtain ⟨e, he, hqe⟩ := h4
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨⟨j, hj⟩, hqe⟩

/-- **The modular transition** (opt:216–251): `step` on every tuple plus the
    buffer image, `relocate`, per-tuple `prune`, per-tuple `merge` at the
    global dominating rank, and the global order-preserving `normalize` (as
    the rank shift `rankShift`). -/
noncomputable def mTransition (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    MacroState Q σ where
  poolSize := mPool nba s x dec σs
  comps := finalComp nba s x dec σs
  buffer := (mReloc nba s x).buffer
  rank_disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro r hri hrj
    simp only [MComponent.rankSet, Set.mem_range] at hri hrj
    obtain ⟨a, ha⟩ := hri
    obtain ⟨b, hb⟩ := hrj
    have hmem_a := mem_allRanks_get nba s x dec σs i a
    have hmem_b := mem_allRanks_get nba s x dec σs j b
    have h1 : rankShift (allRanks nba s x dec σs)
        ((mergedSlices nba s x dec σs i).get a).r = r := congrArg Fin.val ha
    have h2 : rankShift (allRanks nba s x dec σs)
        ((mergedSlices nba s x dec σs j).get b).r = r := congrArg Fin.val hb
    have hraw := rankShift_inj_of_mem hmem_a hmem_b (h1.trans h2.symm)
    obtain ⟨p, hp⟩ := merged_rank_mem_reloc nba s x dec σs i a
    obtain ⟨q, hq⟩ := merged_rank_mem_reloc nba s x dec σs j b
    have hpq : ((mReloc nba s x).comps i).rank p
        = ((mReloc nba s x).comps j).rank q := Fin.ext (hp.trans (hraw.trans hq.symm))
    exact (Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij)
      ⟨p, rfl⟩) (by rw [hpq]; exact ⟨q, rfl⟩)
  sets_disjoint := by
    intro i j hij
    exact Disjoint.mono (finalComp_Qt_subset nba s x dec σs i)
      (finalComp_Qt_subset nba s x dec σs j)
      ((mReloc nba s x).sets_disjoint i j hij)
  tracked_subset := by
    intro i
    exact (finalComp_Qt_subset nba s x dec σs i).trans
      ((mReloc nba s x).tracked_subset i)
  buffer_disjoint := by
    intro i
    exact Disjoint.mono le_rfl (finalComp_Qt_subset nba s x dec σs i)
      ((mReloc nba s x).buffer_disjoint i)

/-- **The modular transition tracks every reached state**: a successor of a
    tracked state is tracked by the responsible tuple's successor component,
    and lands in the new buffer if it belongs to no responsibility. -/
lemma mTransition_tracks (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {q q' : Q}
    (hq : q ∈ s.Qs) (htr : nba.Tr q x q') :
    (∀ j : Fin σ.m, q' ∈ σ.prt j →
      q' ∈ ((mTransition nba s x dec σs).comps j).Qt) ∧
    (q' ∉ Relocate.U σ → q' ∈ (mTransition nba s x dec σs).buffer) := by
  have h1 := StepState.relocate_tracks (mStep nba s x) (mStep_tracks nba s x hq htr)
  constructor
  · intro j hj
    exact mReloc_Qt_subset_finalComp nba s x dec σs j (h1.1 j hj)
  · intro hnotU
    exact h1.2 hnotU

/-- **The modular transition's rank pool is bounded by `|Q|`**: every merged
    set is nonempty and the tuples' tracked sets are pairwise disjoint, so
    representatives of the merged sets inject into `Q`. -/
lemma mTransition_poolSize_le_card (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba s x dec σs).poolSize ≤ Fintype.card Q := by
  classical
  let rep : (Σ i : Fin σ.m, Fin ((finalComp nba s x dec σs i).arity)) → Q :=
    fun p => Classical.choose (finalComp_sets_nonempty nba s x dec σs p.1 p.2)
  have hrep : ∀ p, rep p ∈ (finalComp nba s x dec σs p.1).sets p.2 := fun p =>
    Classical.choose_spec (finalComp_sets_nonempty nba s x dec σs p.1 p.2)
  have hinj : Function.Injective rep := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hpq
    by_cases hc : i = i'
    · subst hc
      have h1 : rep ⟨i, j⟩ ∈ (finalComp nba s x dec σs i).sets j := hrep ⟨i, j⟩
      have h2 : rep ⟨i, j⟩ ∈ (finalComp nba s x dec σs i).sets j' := by
        have hq := hrep ⟨i, j'⟩
        rw [← hpq] at hq
        exact hq
      have hjj : j = j' := by
        by_contra hj
        exact Set.disjoint_left.mp ((finalComp nba s x dec σs i).disjoint j j' hj) h1 h2
      subst hjj
      rfl
    · have h1 : rep ⟨i, j⟩ ∈ ((finalComp nba s x dec σs i)).Qt :=
        Set.mem_iUnion.mpr ⟨j, hrep ⟨i, j⟩⟩
      have h2 : rep ⟨i, j⟩ ∈ ((finalComp nba s x dec σs i')).Qt := by
        have hq := hrep ⟨i', j'⟩
        rw [← hpq] at hq
        exact Set.mem_iUnion.mpr ⟨j', hq⟩
      have hdisj := (mTransition nba s x dec σs).sets_disjoint i i' hc
      exact absurd (Set.disjoint_left.mp hdisj h1 h2) not_false
  calc (mTransition nba s x dec σs).poolSize
      = (allRanks nba s x dec σs).length := rfl
    _ = ∑ i : Fin σ.m, (mergedSlices nba s x dec σs i).length := by
        rw [allRanks, List.length_flatten, List.map_ofFn]
        simp only [List.sum_ofFn, Function.comp_apply, List.length_map]
    _ = Fintype.card (Σ i : Fin σ.m, Fin ((finalComp nba s x dec σs i).arity)) := by
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Fintype.card_fin]
        rfl
    _ ≤ Fintype.card Q := Fintype.card_le_of_injective rep hinj

omit [Fintype Q] in
/-- A relocated component's rank values stay below `stepPool + m`. -/
lemma StepState.relocatedRank_lt (t : StepState Q σ) (i : Fin σ.m)
    (j : Fin (t.relocatedComp i).arity) :
    ((t.relocatedComp i).rank j).val < t.poolSize + σ.m := by
  change (StepState.relocatedRank t i j).val < t.poolSize + σ.m
  cases j using Fin.lastCases with
  | last =>
    rw [StepState.relocatedRank_last]
    have := i.isLt
    omega
  | cast j' =>
    rw [StepState.relocatedRank_castSucc]
    have := ((t.comps i).rank j').isLt
    omega

omit [Fintype Q] in
/-- The relocated tuple's ranks are below `stepPool + m`. -/
lemma mReloc_rank_lt (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) :
    ∀ r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r), r < s.stepPool + σ.m := by
  intro r hr
  rw [MComponent.toPreSlice, List.mem_map] at hr
  obtain ⟨e, he, her⟩ := hr
  rw [List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  rw [← her]
  exact StepState.relocatedRank_lt (mStep nba s x) i j

/-- Every event rank (green or red) is below `stepPool + m`: green ranks are
    surviving slice ranks, red ranks are input ranks, and both are relocated
    ranks. -/
lemma mEvents_lt (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (hr : r ∈ mEvents nba s x dec) : r < s.stepPool + σ.m := by
  rw [mEvents, Set.mem_union] at hr
  rcases hr with hg | hred
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hgi : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).green := hi
    have hslice := (green_iff_in_slice_and_ranksAtEmpty
      ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hgi |>.1
    exact mReloc_rank_lt nba s x i r
      (prune_slice_ranks_subset _ (dec := dec) r hslice)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hred
    have hri : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).red := hi
    have hhat := (red_iff ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hri |>.1
    obtain ⟨e, he, her⟩ :=
      imgAlphaHat_rank_of_entry ((mReloc nba s x).comps i).toPreSlice (dec := dec) r hhat
    exact mReloc_rank_lt nba s x i r (List.mem_map.mpr ⟨e, he, her⟩)

/-- The global dominating rank is bounded by the step pool plus `m` (or by the
    `s.stepPool + σ.m + 1` sentinel when there is no event). -/
lemma dominantRank_le (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    dominantRank nba s x dec ≤ s.stepPool + σ.m + 1 := by
  unfold dominantRank
  by_cases h : (mEvents nba s x dec).Nonempty
  · rw [dite_eq_left h]
    have hmem := Nat.sInf_mem h
    have hlt := mEvents_lt nba s x dec hmem
    exact le_trans (Nat.sInf_le hmem) (by omega)
  · rw [dite_eq_right h]

omit [Fintype Q] in
/-- If every tuple's arity is at most `N`, the offset sum over `n` tuples is
    at most `n * N`. -/
lemma offsetNat_le_mul (s : MacroState Q σ) {N : ℕ}
    (h : ∀ i, (s.comps i).arity ≤ N) :
    ∀ (n : ℕ) (hn : n ≤ σ.m), s.offsetNat n hn ≤ n * N := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [MacroState.offsetNat_succ]
    have h1 := ih (Nat.le_of_succ_le hn)
    have h2 := h ⟨n, Nat.lt_of_succ_le hn⟩
    refine (Nat.add_le_add h1 h2).trans ?_
    rw [Nat.succ_mul]

/-- A successor tuple's arity is at most `|Q|`: its merged sets are nonempty
    and pairwise disjoint inside the tuple, so they inject into `Q`. -/
lemma finalComp_arity_le_card (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (finalComp nba s x dec σs i).arity ≤ Fintype.card Q := by
  classical
  have hne : ∀ j : Fin (mergedSlices nba s x dec σs i).length,
      ((mergedSlices nba s x dec σs i).get j).s.Nonempty :=
    fun j => mergedSlices_entries_nonempty nba s x dec σs i _ (List.get_mem _ _)
  have hpair := mergedSlices_pairwise_disjoint nba s x dec σs i
  let rep : Fin (mergedSlices nba s x dec σs i).length → Q :=
    fun j => Classical.choose (hne j)
  have hrep : ∀ j, rep j ∈ ((mergedSlices nba s x dec σs i).get j).s := fun j =>
    Classical.choose_spec (hne j)
  have hinj : Function.Injective rep := by
    intro a b hab
    by_contra hne_ab
    rcases Nat.lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hgt
    · have hd := (List.pairwise_iff_getElem.mp hpair) a.val b.val a.isLt b.isLt hlt
      exact (Set.disjoint_left.mp hd (hrep a)) (by rw [hab]; exact hrep b)
    · have hd := (List.pairwise_iff_getElem.mp hpair) b.val a.val b.isLt a.isLt hgt
      exact (Set.disjoint_left.mp hd (hrep b)) (by rw [← hab]; exact hrep a)
  have := Fintype.card_le_of_injective rep hinj
  rw [Fintype.card_fin] at this
  exact this

/-- The modular transition's total arity is at most `m * |Q|`. -/
lemma mTransition_totalArity_le (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba s x dec σs).totalArity ≤ σ.m * Fintype.card Q :=
  offsetNat_le_mul _ (fun i => finalComp_arity_le_card nba s x dec σs i) σ.m le_rfl

/-- **The modular transition's priority** (opt:241–244): `2k+2` if the global
    dominating rank `k` is green, `2k+1` otherwise (the faithful 0-based
    translation of the thesis `2k`/`2k-1` formula). -/
noncomputable def mPrio (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact let k := dominantRank nba s x dec
    if k ∈ mGreen nba s x dec then 2 * k + 2 else 2 * k + 1

end MacroState

end LeanNbadet.Determinize
