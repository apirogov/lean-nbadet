/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Correctness.Completeness.E2
public import LeanNbadet.Determinize.Modular.Correctness

/-! # The modular rank-`k` lineage step (upper half) -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

/-- **Every successor set of tuple `i` lies in `prt i`.**  The relocated
    component keeps `sets ∩ prt i` and appends only `Snew ⊆ prt i`, so the
    packed successor macro-state `mTransition` (whose `comps` are `finalComp`)
    has all its tracked sets inside the tuple's responsibility. -/
lemma finalComp_sets_subset_prt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (j : Fin (finalComp nba s x dec σs i).arity) :
    (finalComp nba s x dec σs i).sets j ⊆ σ.prt i := by
  intro q hq
  have hmem : q ∈ ((mTransition nba s x dec σs).comps i).Qt := by
    rw [MComponent.mem_Qt]
    exact ⟨j, hq⟩
  exact (mTransition nba s x dec σs).tracked_subset i hmem

set_option maxHeartbeats 4000000 in
-- reason: temporary workaround for the large `mState` terms; refactor pending.
/-- **The rank-`k` right-child successor lands at rank `k`.** -/
lemma finalComp_rank_eq_k_of_rightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ)
    (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k)
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (i : Fin σ.m)
    (j : Fin ((mState nba σ σs w n).comps i).arity)
    (hj : (((mState nba σ σs w n).comps i).rank j).val = k)
    (q : Q) (hqr : q ∈ MComponent.rightChild nba ((mState nba σ σs w n).comps i) j (w n))
    (j' : Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hqj' : q ∈ (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).sets j') :
    ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).rank j').val = k := by
  classical
  let s : MacroState Q σ := mState nba σ σs w n
  let x : Symbol := w n
  have hk_le' : k ≤ mK nba s x (ambientDec Q) := hk_le
  have hno' : ∀ v < k, v ∉ mEvents nba s x (ambientDec Q) := hno
  have hqprt : q ∈ σ.prt i := finalComp_sets_subset_prt nba σ σs s x (ambientDec Q) i j' hqj'
  have hk_dom : k ≤ (mPruneOf nba s x (ambientDec Q) i).domRank :=
    Completeness.le_domRank_of_not_active_below _
      (fun v hv hmem => hno' v hv (by
        rw [mEvents, Set.mem_union]
        rcases hmem with hg | hr
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hr⟩)))
      (by
        have hcard := mRun_poolSize_le nba σ σs (ambientDec Q) w (n := n) (by omega)
        have hks : k ≤ Fintype.card Q := le_trans hk_pool hcard
        omega)
  obtain ⟨hstep, -⟩ := mStep_rightChild_rank nba σ s x i j
  obtain ⟨hrank, hset⟩ := mStep_rightChild_get nba σ s x i j hstep
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  let e : PreEntry Q := F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩)
  have he_mem : e ∈ ((mReloc nba s x).comps i).toPreSlice := by
    rw [mReloc_toPreSlice]
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩, List.get_mem _ _, rfl⟩)
  have he_r : e.r = k := by
    change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = k
    rw [hrank]; exact hj
  have hq_e : q ∈ e.s := by
    change q ∈ (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).s
      \ Relocate.Wi σ (mStep nba s x).comps i
    refine ⟨?_, ?_⟩
    · rw [hset]; exact hqr
    · intro hw; exact hw.2 hqprt
  obtain ⟨e', he'_mem, he'_s, he'_le⟩ :=
    nonempty_entry_survives_prune_rank_le ((mReloc nba s x).comps i).toPreSlice e he_mem
      ⟨q, hq_e⟩ (dec := ambientDec Q)
  have he'_mem' : e' ∈ (mPruneOf nba s x (ambientDec Q) i).slice := he'_mem
  have he'_r : e'.r = k := by
    by_cases h : e'.r = k
    · exact h
    · exfalso
      have hdisj := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
      have huni : ∀ e'' ∈ ((mReloc nba s x).comps i).toPreSlice, e''.s = e.s → e''.r = e.r :=
        fun e'' he'' hse => pairwise_disjoint_set_rank hdisj he'' he_mem hse (hse ▸ ⟨q, hq_e⟩)
      have hfloor := consolidated_green_floor ((mReloc nba s x).comps i).toPreSlice
        (dec := ambientDec Q) e he_mem ⟨q, hq_e⟩ huni e' he'_mem he'_s (by rw [he_r]; exact h)
      have hk_e : k ≤ e'.r := le_trans hk_dom hfloor
      rw [he_r] at he'_le
      omega
  have hk_slice : k ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'_mem', he'_r⟩
  let sl := mSlot nba σ σs (ambientDec Q) w n i k hk_slice
  have hsl_r : ((mPruneOf nba s x (ambientDec Q) i).slice.get sl).r = k :=
    mSlot_spec nba σ σs (ambientDec Q) w n i k hk_slice
  have hpos : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e', he'_mem'⟩
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp he'_mem'
  have hidx' : (⟨idx, hidx⟩ : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length) = sl := by
    apply mPrunedSlice_rank_inj nba σ s x (ambientDec Q) i
    rw [hsl_r, show ((mPruneOf nba s x (ambientDec Q) i).slice.get ⟨idx, hidx⟩).r = k from by
      rw [List.get_eq_getElem, hidx_eq, he'_r]]
  have hq_sl : q ∈ ((mPruneOf nba s x (ambientDec Q) i).slice.get sl).s := by
    have hge : (mPruneOf nba s x (ambientDec Q) i).slice.get sl = e' := by
      rw [← hidx']
      rw [List.get_eq_getElem, hidx_eq]
    rw [hge]; exact he'_s.symm ▸ hq_e
  let σg := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hpos
  have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
  have hjltM : σg.grp sl < (mergedSlices nba s x (ambientDec Q) σs i).length := by
    rw [hms, mergeSlice_length]; exact Nat.lt_succ_of_le (σg.grp_le_grpMax sl)
  let jj : Fin (mergedSlices nba s x (ambientDec Q) σs i).length := ⟨σg.grp sl, hjltM⟩
  have hgs : σg.grp sl < σg.grpMax + 1 := Nat.lt_succ_of_le (σg.grp_le_grpMax sl)
  have hmerged : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp sl, hgs⟩).r = k :=
    mergedEntry_rank_eq_of_member σg hk_le' sl
      (by have h := hsl_r; rw [List.get_eq_getElem] at h; exact h)
  have hq_merged : q ∈ (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp sl, hgs⟩).s :=
    (mem_mergedEntry_s σg ⟨σg.grp sl, hgs⟩ q).mpr ⟨sl, rfl, hq_sl⟩
  have hjMS : (jj : ℕ) < (mergeSlice (mPruneOf nba s x (ambientDec Q) i).slice σg).length := by
    rw [mergeSlice_length]; exact hgs
  have hget' : (mergedSlices nba s x (ambientDec Q) σs i).get jj
      = mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg ⟨jj.val, hgs⟩ := by
    rw [List.get_of_eq hms, List.get_eq_getElem]
    exact mergeSlice_getElem σg (j := ⟨jj.val, hgs⟩) hjMS
  have hq_fc : q ∈ (finalComp nba s x (ambientDec Q) σs i).sets jj := by
    change q ∈ ((mergedSlices nba s x (ambientDec Q) σs i).get jj).s
    rw [hget']
    exact hq_merged
  have hrank_fc : ((finalComp nba s x (ambientDec Q) σs i).rank jj).val = k := by
    change rankShift (allRanks nba s x (ambientDec Q) σs)
      ((mergedSlices nba s x (ambientDec Q) σs i).get jj).r = k
    rw [hget', hmerged]
    exact hfrozen
  have hj'_eq : j' = jj := by
    by_contra hne
    exact (Set.disjoint_left.mp
      ((finalComp nba s x (ambientDec Q) σs i).disjoint j' jj hne) hqj') hq_fc
  rw [hj'_eq]; exact hrank_fc

set_option maxHeartbeats 4000000 in
-- reason: temporary workaround for the large `mState` terms; refactor pending.
/-- **The modular rank-`k` lineage step** (same-tuple, in-`prt i`): an unmarked
edge out of the rank-`k` set lands on the rank-`k` set at the next level and
keeps `k` from being green.  Together the two halves are the thesis
`k_lineage_step` under the run-lineage restriction for `S_new`. -/
lemma mK_lineage_step_of_rightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ)
    (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k)
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (i : Fin σ.m)
    (j : Fin ((mState nba σ σs w n).comps i).arity)
    (hj : (((mState nba σ σs w n).comps i).rank j).val = k)
    (q : Q)
    (hqr : q ∈ MComponent.rightChild nba ((mState nba σ σs w n).comps i) j (w n))
    (j' : Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hqj' : q ∈ (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).sets j') :
    ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).rank j').val = k
    ∧ k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green := by
  have hqprt : q ∈ σ.prt i :=
    finalComp_sets_subset_prt nba σ σs (mState nba σ σs w n) (w n) (ambientDec Q) i j' hqj'
  refine ⟨finalComp_rank_eq_k_of_rightChild nba σ σs w n hn hk_le hfrozen hk_pool hno i j hj
    q hqr j' hqj', ?_⟩
  rw [← hj]
  exact mPruneOf_not_green_of_rightChild_nonempty nba σ (mState nba σ σs w n) (w n)
    (ambientDec Q) i j hqr hqprt

set_option maxHeartbeats 4000000 in
-- reason: temporary workaround for the large `mState` terms; refactor pending.
/-- **A rank-`k` node starts no bad path in its tuple** (the faithful
`not_badFrom`, on the fixed tuple).  Along a same-tuple bad path every
successor set is in `prt i` (so the rank-`k` lineage step applies), forcing the
rank to stay `k` and `k` to stay non-green forever — contradicting `k` green
infinitely often. -/
lemma not_mBadFromSame_of_rank_eq_k [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    {k t0 : ℕ} (ht0 : 0 < t0) (i : Fin σ.m)
    (hreg : ∀ n ≥ t0,
      k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
      ∧ k ≤ (mState nba σ σs w n).poolSize
      ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
      ∧ rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k)
    (hgreen : ∃ᶠ n in atTop,
      k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green)
    (j0 : Fin ((mState nba σ σs w t0).comps i).arity)
    (hj0 : (((mState nba σ σs w t0).comps i).rank j0).val = k) :
    ¬ mBadFromSame nba σ σs (ambientDec Q) w t0 i j0 := by
  classical
  rintro ⟨j, hj0heq, hedge, hnm⟩
  have hstep : ∀ s, (((mState nba σ σs w (t0 + s)).comps i).rank (j s)).val = k →
      (((mState nba σ σs w (t0 + s + 1)).comps i).rank (j (s + 1))).val = k
      ∧ k ∉ (mPruneOf nba (mState nba σ σs w (t0 + s)) (w (t0 + s))
          (ambientDec Q) i).green := by
    intro s ih
    obtain ⟨q, hqred, hqfc, hqna⟩ :=
      exists_nacc_spec nba σ σs (ambientDec Q) (mState nba σ σs w (t0 + s))
        (w (t0 + s)) i (j s) i (j (s + 1)) (hedge s) (hnm s)
    have hqr : q ∈ MComponent.rightChild nba
        ((mState nba σ σs w (t0 + s)).comps i) (j s) (w (t0 + s)) := ⟨hqred, hqna⟩
    obtain ⟨hreg1, hreg2, hreg3, hfrozen⟩ := hreg (t0 + s) (by omega)
    exact mK_lineage_step_of_rightChild nba σ σs w (t0 + s) (by omega)
      hreg1 hfrozen hreg2 hreg3 i (j s) ih q hqr (j (s + 1)) hqfc
  have hrank : ∀ s, (((mState nba σ σs w (t0 + s)).comps i).rank (j s)).val = k := by
    intro s
    induction s with
    | zero =>
      have hjeq : j 0 = j0 := eq_of_heq hj0heq
      rw [hjeq]
      simpa using hj0
    | succ s ih => exact (hstep s ih).1
  have hng : ∀ s, k ∉ (mPruneOf nba (mState nba σ σs w (t0 + s)) (w (t0 + s))
      (ambientDec Q) i).green := fun s => (hstep s (hrank s)).2
  obtain ⟨n, hgn, hnge⟩ :=
    (hgreen.and_eventually (Filter.eventually_atTop.mpr ⟨t0, fun n hn => hn⟩)).exists
  exact hng (n - t0) (by rw [show t0 + (n - t0) = n from by omega]; exact hgn)


set_option maxHeartbeats 4000000 in
-- reason: temporary workaround for the large `mState` terms; refactor pending.
/-- **Nat-indexed `not_badFrom`:** a rank-`k` node starts no Nat-indexed
same-tuple bad path.  We substitute `v`/`x` by their canonical values
(`funext` of `h0`/`hx` + `subst`), so `v s`/`x s` are definitionally
`mState (t₀+s)`/`w (t₀+s)` and no `Fin` transport is needed. -/
lemma not_mBadFromSameN_of_rank_eq_k [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    {k t0 : ℕ} (ht0 : 0 < t0) (i : Fin σ.m)
    (hreg : ∀ n ≥ t0,
      k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
      ∧ k ≤ (mState nba σ σs w n).poolSize
      ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
      ∧ rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k)
    (hgreen : ∃ᶠ n in atTop,
      k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green)
    (j0 : ℕ) (hj0 : j0 < ((mState nba σ σs w t0).comps i).arity)
    (hj0rank : (((mState nba σ σs w t0).comps i).rank ⟨j0, hj0⟩).val = k) :
    ¬ mBadFromSameN nba σ σs (ambientDec Q) w t0 i j0 := by
  classical
  rintro ⟨v, x, hv, h0, hx, j, hj, hj0eq, hedge, hnm⟩
  have hv_eq : v = fun s => mState nba σ σs w (t0 + s) :=
    funext (fun s => by simpa [mState] using h0 s)
  have hx_eq : x = fun s => w (t0 + s) := funext hx
  subst hv_eq
  subst hx_eq
  subst hj0eq
  have hrank : ∀ s, (((mState nba σ σs w (t0 + s)).comps i).rank ⟨j s, hj s⟩).val = k := by
    intro s
    induction s with
    | zero => simpa using hj0rank
    | succ s ih =>
      obtain ⟨q, hqred, hqfc, hqna⟩ :=
        exists_nacc_specN nba σ σs (ambientDec Q) (mState nba σ σs w (t0 + s))
          (w (t0 + s)) i (j s) (hj s) i (j (s + 1)) (hj (s + 1)) (hedge s) (hnm s)
      have hqr : q ∈ MComponent.rightChild nba
          ((mState nba σ σs w (t0 + s)).comps i) ⟨j s, hj s⟩ (w (t0 + s)) :=
        ⟨hqred, hqna⟩
      obtain ⟨hreg1, hreg2, hreg3, hfrozen⟩ := hreg (t0 + s) (by omega)
      exact (mK_lineage_step_of_rightChild nba σ σs w (t0 + s) (by omega)
        hreg1 hfrozen hreg2 hreg3 i (⟨j s, hj s⟩) ih q hqr
        (⟨j (s + 1), hj (s + 1)⟩) hqfc).1
  have hng : ∀ s, k ∉ (mPruneOf nba (mState nba σ σs w (t0 + s)) (w (t0 + s))
      (ambientDec Q) i).green := by
    intro s
    obtain ⟨q, hqred, hqfc, hqna⟩ :=
      exists_nacc_specN nba σ σs (ambientDec Q) (mState nba σ σs w (t0 + s))
        (w (t0 + s)) i (j s) (hj s) i (j (s + 1)) (hj (s + 1)) (hedge s) (hnm s)
    have hqr : q ∈ MComponent.rightChild nba
        ((mState nba σ σs w (t0 + s)).comps i) ⟨j s, hj s⟩ (w (t0 + s)) :=
      ⟨hqred, hqna⟩
    obtain ⟨hreg1, hreg2, hreg3, hfrozen⟩ := hreg (t0 + s) (by omega)
    exact (mK_lineage_step_of_rightChild nba σ σs w (t0 + s) (by omega)
      hreg1 hfrozen hreg2 hreg3 i (⟨j s, hj s⟩) (hrank s) q hqr
      (⟨j (s + 1), hj (s + 1)⟩) hqfc).2
  obtain ⟨n, hgn, hnge⟩ :=
    (hgreen.and_eventually (Filter.eventually_atTop.mpr ⟨t0, fun n hn => hn⟩)).exists
  have hstate : mState nba σ σs w (t0 + (n - t0)) = mState nba σ σs w n :=
    congrArg (fun z => mState nba σ σs w z) (by omega)
  have hletter : w (t0 + (n - t0)) = w n := congrArg w (by omega)
  rw [← hstate, ← hletter] at hgn
  exact hng (n - t0) hgn

end LeanNbadet.Determinize
