/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.GoodSet

/-! # The modular rank-`k` lineage step (upper half) -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

variable {Q Symbol : Type*}

set_option maxHeartbeats 4000000 in
-- reason: temporary workaround for the large `mState` terms; refactor pending.
/-- **The rank-`k` right-child successor lands at rank `k`.** -/
lemma finalComp_rank_eq_k_of_rightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ)
    (hn : 0 < n) {k : ℕ}
    (hk : mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (i : Fin σ.m)
    (hact : k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
      ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red)
    (j : Fin ((mState nba σ σs w n).comps i).arity)
    (hj : (((mState nba σ σs w n).comps i).rank j).val = k)
    (q : Q) (hqr : q ∈ MComponent.rightChild nba ((mState nba σ σs w n).comps i) j (w n))
    (hqprt : q ∈ σ.prt i)
    (j' : Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hqj' : q ∈ (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).sets j') :
    ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).rank j').val = k := by
  classical
  let s : MacroState Q σ := mState nba σ σs w n
  let x : Symbol := w n
  have hk' : mK nba s x (ambientDec Q) = k := hk
  have hno' : ∀ v < k, v ∉ mEvents nba s x (ambientDec Q) := hno
  have hdom : (mPruneOf nba s x (ambientDec Q) i).domRank = k :=
    mPruneOf_domRank_eq_mK nba σ s x (ambientDec Q) i hk' hact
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
      rw [show (prune ((mReloc nba s x).comps i).toPreSlice (dec := ambientDec Q)).domRank
          = (mPruneOf nba s x (ambientDec Q) i).domRank from rfl, hdom] at hfloor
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
      ⟨σg.grp sl, hgs⟩).r = k := by
    rw [← hk']; exact mergedEntry_r_eq_of_grp (sl := sl) σg (by rw [hk']; exact hsl_r)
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
    exact rankShift_allRanks_eq_of_frozen nba σ σs w n hn hk hk_pool hno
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
    (hk : mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (i : Fin σ.m)
    (hact : k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
      ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red)
    (j : Fin ((mState nba σ σs w n).comps i).arity)
    (hj : (((mState nba σ σs w n).comps i).rank j).val = k)
    (q : Q)
    (hqr : q ∈ MComponent.rightChild nba ((mState nba σ σs w n).comps i) j (w n))
    (hqprt : q ∈ σ.prt i)
    (j' : Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hqj' : q ∈ (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).sets j') :
    ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).rank j').val = k
    ∧ k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green := by
  refine ⟨finalComp_rank_eq_k_of_rightChild nba σ σs w n hn hk hk_pool hno i hact j hj
    q hqr hqprt j' hqj', ?_⟩
  rw [← hj]
  exact mPruneOf_not_green_of_rightChild_nonempty nba σ (mState nba σ σs w n) (w n)
    (ambientDec Q) i j hqr hqprt

end LeanNbadet.Determinize
