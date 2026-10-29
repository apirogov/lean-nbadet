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

set_option maxHeartbeats 8000000 in
-- reason: large `mState`/`mSlot`/`mergeSlice` terms; refactor pending.
set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `ambientDec` to match `mPruneOf`.
/-- **Left-side no-entry** (thesis det:1878–1898, fixed tuple). -/
theorem mLeftNoEntry [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ} (i : Fin σ.m)
    (hk : mK nba (mState nba σ σs w t) (w t) (ambientDec Q) = k)
    (_hk_pool : k ≤ (mState nba σ σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w t) (w t) (ambientDec Q))
    (_hact : k ∈ (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).green
      ∪ (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).red)
    (hgreen_k : k ∈ (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).green)
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (hk_t : ∃ p : Fin ((mState nba σ σs w t).comps i).arity,
      (((mState nba σ σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k)
    {l : ℕ} (hl : mGoodLeft nba σ σs (ambientDec Q) w t i k hk_t = some l)
    (j : Fin ((mState nba σ σs w t).comps i).arity) (hjle : (j : ℕ) ≤ l)
    {q : Q} (hq : q ∈ ((mState nba σ σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).arity)
    (hqj' : q ∈ (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).sets j')
    (hreg1 : ∀ n ≥ t + 1,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k
      ∧ k ≤ (mState nba σ σs w n).poolSize
      ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
      ∧ k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
          ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green) :
    ∃ l', mGoodLeft nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 = some l'
      ∧ (j' : ℕ) ≤ l' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := (ambientDec Q)
  let s : MacroState Q σ := mState nba σ σs w t
  let x : Symbol := w t
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  have hqprt : q ∈ σ.prt i := finalComp_sets_subset_prt nba σ σs s x (ambientDec Q) i j' hqj'
  obtain ⟨e, he, her, -⟩ :=
    exists_slice_entry_of_green nba s x (ambientDec Q) i (by simpa only [s, x] using hgreen_k)
  have hm : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length := List.length_pos_of_mem he
  let sp := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hm
  have hk_mem : k ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := mSlot nba σ σs (ambientDec Q) w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt : (kSlot : ℕ) < (mPruneOf nba s x (ambientDec Q) i).slice.length := by
    simpa only [s, x] using kSlot.isLt
  have hslot : ((mPruneOf nba s x (ambientDec Q) i).slice.get ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using
      mSlot_spec nba σ σs (ambientDec Q) w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
    change (kSlot : ℕ) < (mPruneOf nba s x (ambientDec Q) i).slice.length; exact hkSl_lt
  have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
    change ((mPruneOf nba s x (ambientDec Q) i).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
    exact hslot
  obtain ⟨hgK_lt, hmr⟩ :=
    mRankIdx_eq_grp_kSlot nba σ σs w i hm (by simpa only [s, x] using hk)
      (by simpa only [s, x] using hfrozen) kSlot hslot hk_t1
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- q's slot
  obtain ⟨pE_q, hpE_q, u_q, hpE_q_eq, hq_slot_q, huset_q⟩ :=
    mChildSlot nba σ (ambientDec Q) s x i j hqprt hq
  have hpE_q_lt : pE_q < ps.length := by simpa only [ps] using hpE_q
  have hne_q : (ps[pE_q]'hpE_q_lt).s.Nonempty := ⟨q, huset_q ▸ hq_slot_q⟩
  have hqmem_q : q ∈ ((mPruneOf nba s x (ambientDec Q) i).slice.get u_q).s := by
    simpa only [ps, mPruneOf, MComponent.mPrune] using hq_slot_q
  obtain ⟨hg_q, hj'_eq⟩ :=
    mFinalComp_sets_eq_grp nba σ σs (ambientDec Q) s x i hm u_q hqmem_q j' hqj'
  have hj'_le_grp : (j' : ℕ) ≤ (σs.choose (mPruneOf nba s x (ambientDec Q) i).slice
      (mK nba s x (ambientDec Q)) (mGreen nba s x (ambientDec Q)) hm).grp u_q := by
    rw [hj'_eq]
  -- destruct the bad path from l and canonicalise
  have hl_bad : mBadFromSameN nba σ σs (ambientDec Q) w t i l :=
    mGoodLeft_bad nba σ σs (ambientDec Q) w t i k hk_t hl
  obtain ⟨v, xx, hv, h0, hx, jj, hj, hj0, hedge, hnm⟩ := hl_bad
  have hv_eq : v = fun r => mState nba σ σs w (t + r) :=
    funext (fun r => by simpa [mState] using h0 r)
  have hx_eq : xx = fun r => w (t + r) := funext hx
  subst hv_eq
  subst hx_eq
  have hj0' : jj 0 = l := hj0
  have hjle' : (j : ℕ) ≤ jj 0 := hj0'.symm ▸ hjle
  have hl_lt : jj 0 < (s.comps i).arity := by
    have h3 := mGoodLeft_lt nba σ σs (ambientDec Q) w t i k hk_t hl
    have h4 : l < ((mState nba σ σs w t).comps i).arity :=
      lt_trans h3 (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t).isLt
    have h5 : jj 0 < ((mState nba σ σs w t).comps i).arity := by rw [hj0']; exact h4
    simpa only [s] using h5
  obtain ⟨q_l, hq_l_red, hq_l_fc, hq_l_na⟩ :=
    exists_nacc_specN nba σ σs (ambientDec Q) (mState nba σ σs w (t + 0)) (w (t + 0))
      i (jj 0) (hj 0) i (jj 1) (hj 1) (by simpa using hedge 0) (by simpa using hnm 0)
  have hq_l_red_l : q_l ∈ (s.comps i).reducedSucc nba ⟨jj 0, hl_lt⟩ (w t) := hq_l_red
  have hq_l_prt : q_l ∈ σ.prt i :=
    finalComp_sets_subset_prt nba σ σs (mState nba σ σs w t) (w t) (ambientDec Q)
      i (⟨jj 1, hj 1⟩) hq_l_fc
  obtain ⟨pE_l, hpE_l, u_l, hpE_l_eq, hq_l_slot, huset_l⟩ :=
    mChildSlot nba σ (ambientDec Q) s x i ⟨jj 0, hl_lt⟩ hq_l_prt hq_l_red_l
  have hpE_l_lt : pE_l < ps.length := by simpa only [ps] using hpE_l
  have hne_l : (ps[pE_l]'hpE_l_lt).s.Nonempty := ⟨q_l, huset_l ▸ hq_l_slot⟩
  have hpE_l_right : pE_l = 2 * (jj 0) + 1 := by
    rcases hpE_l_eq with h | h
    · exfalso
      have hpE_num : 2 * (jj 0) < ps.length := h ▸ hpE_l
      have hentry : ps[pE_l]'hpE_l = ps[2 * (jj 0)]'hpE_num := getElem_congr_idx h hpE_l hpE_num
      have hq : q_l ∈ (ps[2 * (jj 0)]'hpE_num).s := hentry ▸ (huset_l ▸ hq_l_slot)
      exact hq_l_na (mReloc_leftChild_subset_acceptN nba σ s x i ⟨jj 0, hl_lt⟩ hpE_num hq)
    · exact h
  have hu_le : (u_q : ℕ) ≤ (u_l : ℕ) := by
    have hpE_q_le : pE_q ≤ pE_l := by
      rw [hpE_l_right]; rcases hpE_q_eq with h | h <;> omega
    exact prune_slot_le_of_le ps hdisj hpE_q_lt hpE_l_lt hpE_q_le hne_q hne_l
      u_q.isLt u_l.isLt huset_q huset_l
  have hgrp_le : sp.grp u_q ≤ sp.grp u_l := sp.mono u_q u_l hu_le
  have hq_l_fc' : q_l ∈ (finalComp nba s x (ambientDec Q) σs i).sets ⟨jj 1, hj 1⟩ := hq_l_fc
  have hq_l_mem : q_l ∈ ((mPruneOf nba s x (ambientDec Q) i).slice.get u_l).s := by
    simpa only [ps, mPruneOf, MComponent.mPrune] using hq_l_slot
  obtain ⟨hg_l, hj1_eq⟩ :=
    mFinalComp_sets_eq_grp nba σ σs (ambientDec Q) s x i hm u_l hq_l_mem ⟨jj 1, hj 1⟩ hq_l_fc'
  have hj'_le_j1 : (j' : ℕ) ≤ jj 1 := by
    have h1 : (j' : ℕ) = sp.grp u_q := by rw [hj'_eq]
    have h2 : (jj 1 : ℕ) = sp.grp u_l := by
      have := congrArg Fin.val hj1_eq; simpa using this
    omega
  -- u_l ≤ kSlot
  have hu_l_le_k : (u_l : ℕ) ≤ (kSlot : ℕ) := by
    obtain ⟨p_k, hp_k, hp_k_eq, hrank_k, -⟩ :=
      mReloc_rightChild_rankK nba σ s x i (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t)
        (mRankIdx_spec nba σ σs (ambientDec Q) w t i k hk_t)
    have hp_k_lt : p_k < ps.length := by simpa only [ps] using hp_k
    have hp_k_num : p_k = 2 * ((mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : Fin _) : ℕ) + 1 :=
      hp_k_eq.trans (finProdFinEquiv_val_one (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t))
    have huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
        (ps[a]'ha).r = (ps[b]'hb).r → a = b := by
      intro a b ha hb hab
      have ha' : a < ((mReloc nba s x).comps i).arity := by
        simpa only [ps, MComponent.toPreSlice_length] using ha
      have hb' : b < ((mReloc nba s x).comps i).arity := by
        simpa only [ps, MComponent.toPreSlice_length] using hb
      have e1 : (ps[a]'ha).r = (((mReloc nba s x).comps i).rank ⟨a, ha'⟩).val := by
        simp only [ps]; rw [toPreSlice_getElem]
      have e2 : (ps[b]'hb).r = (((mReloc nba s x).comps i).rank ⟨b, hb'⟩).val := by
        simp only [ps]; rw [toPreSlice_getElem]
      rw [e1, e2] at hab
      exact congrArg Fin.val (((mReloc nba s x).comps i).rank_injective (Fin.ext hab))
    have hlt : pE_l < p_k := by
      rw [hpE_l_right, hp_k_num]
      have hle : (jj 0) < (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : Fin _) :=
        hj0'.symm ▸ mGoodLeft_lt nba σ σs (ambientDec Q) w t i k hk_t hl
      omega
    have hle_slot := Completeness.count_le_kSlot_of_nonempty_lt ps hdisj p_k hp_k_lt hrank_k huniq
      (kSlot : ℕ) hkSl_lt' hslot' (g := pE_l) hpE_l_lt hne_l hlt
    have hu_l_count : (u_l : ℕ) = ((ps.take pE_l).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps hdisj pE_l hpE_l_lt hne_l u_l u_l.isLt huset_l
    rw [hu_l_count]; exact hle_slot
  have hj1_le_mr : (jj 1 : ℕ) ≤ (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 : ℕ) := by
    have h1 : (jj 1 : ℕ) = sp.grp u_l := by
      have := congrArg Fin.val hj1_eq; simpa using this
    have h2 : (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 : ℕ) = sp.grp kSlot := by
      rw [hmr]
    rw [h1, h2]; exact sp.mono u_l kSlot hu_l_le_k
  have htail : mBadFromSameN nba σ σs (ambientDec Q) w (t + 1) i (jj 1) := by
    refine ⟨fun r => mState nba σ σs w (t + (r + 1)), fun r => w (t + (r + 1)),
      fun r => rfl, fun r => ?_, fun r => ?_, fun r => jj (r + 1), fun r => hj (r + 1),
      rfl, ?_, ?_⟩
    · exact congrArg (fun n => mState nba σ σs w n) (by omega)
    · exact congrArg w (by omega)
    · intro r; exact hedge (r + 1)
    · intro r; exact hnm (r + 1)
  by_cases hj1lt : (jj 1 : ℕ) < (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 : ℕ)
  · have hcand : jj 1 ∈ mGoodLeftCand nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 := by
      rw [mGoodLeftCand, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk_t1).isLt; omega
      · rw [ite_eq_left hj1lt]; exact htail
    obtain ⟨l', hl', hle⟩ :=
      mGoodLeft_some_of_mem_cand nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 hcand
    exact ⟨l', hl', le_trans hj'_le_j1 hle⟩
  · exfalso
    have hj1eq : (jj 1 : ℕ) = (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 : ℕ) := by omega
    have hj0rank : (((mState nba σ σs w (t + 1)).comps i).rank ⟨jj 1, hj 1⟩).val = k := by
      have hspec := mRankIdx_spec nba σ σs (ambientDec Q) w (t + 1) i k hk_t1
      have hfin : (⟨jj 1, hj 1⟩ : Fin ((mState nba σ σs w (t + 1)).comps i).arity)
          = mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk_t1 := by
        apply Fin.ext; simpa using hj1eq
      rw [hfin]; simpa only [mState] using hspec
    exact not_mBadFromSameN_of_rank_eq_k nba σ σs w (by omega) i hreg1 hgreen1
      (jj 1) (hj 1) hj0rank htail

/-- **The last relocated pre-slice entry is the fresh `S_new` set.** -/
lemma mReloc_toPreSlice_getElem_last (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (h : ((mStep nba s x).comps i).toPreSlice.length
      < ((mReloc nba s x).comps i).toPreSlice.length) :
    ((mReloc nba s x).comps i).toPreSlice[((mStep nba s x).comps i).toPreSlice.length]'h
      = ⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
          (mStep nba s x).poolSize + i⟩ := by
  have hEq := mReloc_toPreSlice (nba := nba) (σ := σ) (s := s) (x := x) i
  refine (getElem_congr_coll (i := ((mStep nba s x).comps i).toPreSlice.length) hEq).trans ?_
  rw [List.getElem_append_right (by rw [List.length_map])]
  simp

/-- **Group order of the rank-`k` slot.**  If the rank-`k` pruned slot is
strictly before the last slot, then the successor rank-`k` index is strictly
below `grpMax` (i.e. it is not the last merge group). -/
lemma mRankIdx_lt_grpMax_of_slot_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ}
    (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hk : mK nba (mState nba σ σs w t) (w t) (ambientDec Q) = k)
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (kSlot : Fin (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hslot : ((mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.get kSlot).r = k)
    (hk' : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k)
    (hlt : kSlot < ⟨(mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length - 1,
      by have := hm; omega⟩) :
    (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk' : ℕ)
      < (σs.choose (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice
          (mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
          (mGreen nba (mState nba σ σs w t) (w t) (ambientDec Q)) hm).grpMax := by
  classical
  let s : MacroState Q σ := mState nba σ σs w t
  let x : Symbol := w t
  let sp := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hm
  obtain ⟨hgK, hmr⟩ := mRankIdx_eq_grp_kSlot nba σ σs w i hm
    (by simpa only [s, x] using hk) (by simpa only [s, x] using hfrozen)
    kSlot (by simpa only [s, x] using hslot) hk'
  have hk_le : k ≤ mK nba s x (ambientDec Q) := by
    have h : mK nba s x (ambientDec Q) = k := by simpa only [s, x] using hk
    exact le_of_eq h.symm
  have hslotE : ((mPruneOf nba s x (ambientDec Q) i).slice[kSlot.val]'kSlot.isLt).r = k := by
    have h := hslot
    rw [List.get_eq_getElem] at h
    simpa only [s, x] using h
  have hlast_lt : (kSlot : ℕ) < ((mPruneOf nba s x (ambientDec Q) i).slice.length - 1) :=
    (Fin.lt_def.mp (by simpa only [s, x] using hlt))
  have hlast_bound : ((mPruneOf nba s x (ambientDec Q) i).slice.length - 1)
      < (mPruneOf nba s x (ambientDec Q) i).slice.length := by have := hm; omega
  have hgrp := Completeness.MergeSpec.grp_lt_of_right sp hk_le hslotE
    ⟨(mPruneOf nba s x (ambientDec Q) i).slice.length - 1, hlast_bound⟩
    hlast_lt
  rw [hmr]
  change sp.grp kSlot < sp.grpMax
  simpa only [MergeSpec.grpMax] using hgrp

/-- **The rank-`k` slot is strictly before the last slot when `S_new` is
nonempty.**  The trailing `S_new` pre-entry survives as the last slice entry
with rank `mStep.poolSize + i > k`, so the rank-`k` slot cannot be the last. -/
lemma mKSlot_lt_last_of_Snew_hne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (kSlot : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length)
    (hslot : ((mPruneOf nba s x (ambientDec Q) i).slice.get kSlot).r = k)
    (hklt : k < (mStep nba s x).poolSize + i)
    (hne : (Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i).Nonempty) :
    kSlot < ⟨(mPruneOf nba s x (ambientDec Q) i).slice.length - 1, by
      have := kSlot.isLt; omega⟩ := by
  classical
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  let e : PreEntry Q := ⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
    (mStep nba s x).poolSize + i⟩
  let front : PreSlice Q := (((mStep nba s x).comps i).toPreSlice).map
    (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using mReloc_toPreSlice nba s x i
  have hhne : e.s.Nonempty := hne
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (prune ps).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    ⟨(mPruneOf nba s x (ambientDec Q) i).slice.length - 1, by have := kSlot.isLt; omega⟩
  have hlastval : (((mPruneOf nba s x (ambientDec Q) i).slice.get lastFin).r
      = (mStep nba s x).poolSize + i) := by
    have h1 : (prune ps).slice.getLast? = some e := hlast?
    have h2 := List.getLast?_eq_getElem? (l := (mPruneOf nba s x (ambientDec Q) i).slice)
    have h3 : (mPruneOf nba s x (ambientDec Q) i).slice[lastFin.val]? = some e := by
      rw [← h2]; exact h1
    have h4 : (mPruneOf nba s x (ambientDec Q) i).slice[lastFin.val]'lastFin.isLt = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h3; exact Option.some.inj h3
    rw [List.get_eq_getElem, h4]
  have hne_last : kSlot ≠ lastFin := by
    intro heq
    have h1 : ((mPruneOf nba s x (ambientDec Q) i).slice.get kSlot).r
        = (mStep nba s x).poolSize + i := by rw [heq]; exact hlastval
    rw [hslot] at h1; omega
  exact Fin.lt_def.mpr (by
    have hval : (kSlot : ℕ) ≠ (mPruneOf nba s x (ambientDec Q) i).slice.length - 1 := by
      intro hv; exact hne_last (Fin.ext hv)
    exact lt_of_le_of_ne (Nat.le_pred_of_lt kSlot.isLt) hval)

/-- **The successor rank-`k` index is below `grpMax` when `S_new` is nonempty**
(so it is not the last merge group). -/
lemma mRankIdx_lt_grpMax_of_Snew_hne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ}
    (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hk : mK nba (mState nba σ σs w t) (w t) (ambientDec Q) = k)
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (kSlot : Fin (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hslot : ((mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.get kSlot).r = k)
    (hk' : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (mStep nba (mState nba σ σs w t) (w t)).poolSize + i)
    (hne : (Relocate.Snew σ (mStep nba (mState nba σ σs w t) (w t)).comps
      (nba.setImage (mState nba σ σs w t).buffer (w t)) i).Nonempty) :
    (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk' : ℕ)
      < (σs.choose (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice
          (mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
          (mGreen nba (mState nba σ σs w t) (w t) (ambientDec Q)) hm).grpMax :=
  mRankIdx_lt_grpMax_of_slot_lt nba σ σs w i hm hk hfrozen kSlot hslot hk'
    (mKSlot_lt_last_of_Snew_hne nba σ (mState nba σ σs w t) (w t) i kSlot hslot hklt hne)

/-- **A state of `S_new` lies in the last merge group.**  If `S_new` is
nonempty, it is the last slice entry, hence its merge group is `grpMax`; so any
`finalComp` set containing a state of `S_new` has index `grpMax`. -/
lemma mSnew_mem_implies_grpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {t : ℕ}
    (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hne : (Relocate.Snew σ (mStep nba (mState nba σ σs w t) (w t)).comps
      (nba.setImage (mState nba σ σs w t).buffer (w t)) i).Nonempty)
    {q : Q}
    (hqSnew : q ∈ Relocate.Snew σ (mStep nba (mState nba σ σs w t) (w t)).comps
      (nba.setImage (mState nba σ σs w t).buffer (w t)) i)
    (j : Fin (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).arity)
    (hqj : q ∈ (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).sets j) :
    (j : ℕ) = (σs.choose (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice
        (mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
        (mGreen nba (mState nba σ σs w t) (w t) (ambientDec Q)) hm).grpMax := by
  classical
  let s : MacroState Q σ := mState nba σ σs w t
  let x : Symbol := w t
  let sp := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hm
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  let e : PreEntry Q := ⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
    (mStep nba s x).poolSize + i⟩
  let front : PreSlice Q := (((mStep nba s x).comps i).toPreSlice).map
    (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e, s, x] using mReloc_toPreSlice nba s x i
  have hhne : e.s.Nonempty := by simpa only [e] using hne
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (prune ps).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  have hm' : 0 < (prune ps).slice.length := hm
  have hlen_eq : (mPruneOf nba s x (ambientDec Q) i).slice.length = (prune ps).slice.length := rfl
  set lastFin : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    ⟨(mPruneOf nba s x (ambientDec Q) i).slice.length - 1,
      by have h1 := hm; omega⟩
  have hlast_entry : ((mPruneOf nba s x (ambientDec Q) i).slice.get lastFin) = e := by
    have h2 : (mPruneOf nba s x (ambientDec Q) i).slice[lastFin.val]? = some e := by
      rw [← List.getLast?_eq_getElem?]; exact hlast?
    have h4 : (mPruneOf nba s x (ambientDec Q) i).slice[lastFin.val]'lastFin.isLt = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h2; exact Option.some.inj h2
    rw [List.get_eq_getElem, h4]
  have hqmem : q ∈ ((mPruneOf nba s x (ambientDec Q) i).slice[lastFin.val]'lastFin.isLt).s := by
    rw [List.get_eq_getElem] at hlast_entry
    exact hlast_entry ▸ hqSnew
  have hqmerged := Completeness.mem_mergedEntry_of_mem (l := lastFin) sp hqmem
  have hg' : ((mPruneOf nba s x (ambientDec Q) i).slice.length
      < 0 + (mPruneOf nba s x (ambientDec Q) i).slice.length) ∨ True := Or.inr trivial
  have hq_comp : q ∈ (finalComp nba s x (ambientDec Q) σs i).sets
      ⟨(sp.grp lastFin : ℕ), by
        rw [show (finalComp nba s x (ambientDec Q) σs i).arity
            = (mergedSlices nba s x (ambientDec Q) σs i).length from rfl,
          mergedSlices_pos nba s x (ambientDec Q) σs i hm, mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax lastFin)⟩ :=
    finalComp_sets_mergedEntry nba σ σs (ambientDec Q) s x i hm
      ⟨sp.grp lastFin, mergeSlotOf_lt_grpMax sp lastFin⟩ hqmerged
  have hj_eq : j = ⟨(sp.grp lastFin : ℕ), by
        rw [show (finalComp nba s x (ambientDec Q) σs i).arity
            = (mergedSlices nba s x (ambientDec Q) σs i).length from rfl,
          mergedSlices_pos nba s x (ambientDec Q) σs i hm, mergeSlice_length]
        exact Nat.lt_succ_of_le (sp.grp_le_grpMax lastFin)⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      ((finalComp nba s x (ambientDec Q) σs i).disjoint j _ hne') hqj) hq_comp
  rw [hj_eq]
  change (sp.grp lastFin : ℕ) = sp.grpMax
  rfl

/-- **No `mGoodSet` state is an `S_new` state.**  A `mGoodSet` position is
`≤ mRankIdx`, while an `S_new` state lives in the last merge group `grpMax`,
and `mRankIdx < grpMax` when `S_new` is nonempty. -/
lemma mGoodSet_not_Snew [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ}
    (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hk : mK nba (mState nba σ σs w t) (w t) (ambientDec Q) = k)
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (kSlot : Fin (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hslot : ((mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.get kSlot).r = k)
    (hk' : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (mStep nba (mState nba σ σs w t) (w t)).poolSize + i)
    (j : Fin (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).arity)
    (hj : (j : ℕ) ≤ (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk' : ℕ))
    {q : Q}
    (hqj : q ∈ (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).sets j) :
    q ∉ Relocate.Snew σ (mStep nba (mState nba σ σs w t) (w t)).comps
      (nba.setImage (mState nba σ σs w t).buffer (w t)) i := by
  intro hqSnew
  have hne : (Relocate.Snew σ (mStep nba (mState nba σ σs w t) (w t)).comps
      (nba.setImage (mState nba σ σs w t).buffer (w t)) i).Nonempty := ⟨q, hqSnew⟩
  have hgrp := mSnew_mem_implies_grpMax nba σ σs w i hm hne hqSnew j hqj
  have hlt := mRankIdx_lt_grpMax_of_Snew_hne nba σ σs w i hm hk hfrozen kSlot hslot hk' hklt hne
  omega

end LeanNbadet.Determinize
