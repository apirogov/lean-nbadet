/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.LeftNoEntry

/-! # `mGoodPred`: good-set predecessors on the fixed tuple -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

set_option maxHeartbeats 8000000 in
-- reason: large `mState`/`mSlot`/`mergeSlice` terms; refactor pending.
/-- **`mGoodPred`** (thesis det:1708–1712): a state of `mGoodSet(i)` at `t+1`
has a predecessor in `mGoodSet(i)` at `t` connected by a run edge. -/
theorem mGoodPred [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ} (i : Fin σ.m)
    (hk : mK nba (mState nba σ σs w t) (w t) (ambientDec Q) = k)
    (hk_pool : k ≤ (mState nba σ σs w t).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w t) (w t) (ambientDec Q))
    (hgreen_k : k ∈ (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).green)
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (hk_t : ∃ p : Fin ((mState nba σ σs w t).comps i).arity,
      (((mState nba σ σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k)
    (hreg1 : ∀ n ≥ t + 1,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k
      ∧ k ≤ (mState nba σ σs w n).poolSize
      ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
      ∧ k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
          ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green)
    (hklt : k < (mStep nba (mState nba σ σs w t) (w t)).poolSize + i)
    (hbuffer : (mState nba σ σs w t).buffer = ∅)
    {q : Q}
    (hq : q ∈ mGoodSet nba σ σs (ambientDec Q) w (t + 1) i k hk_t1) :
    ∃ (j : Fin ((mState nba σ σs w t).comps i).arity) (p : Q),
      p ∈ ((mState nba σ σs w t).comps i).sets j
      ∧ p ∈ mGoodSet nba σ σs (ambientDec Q) w t i k hk_t
      ∧ nba.Tr p (w t) q
      ∧ q ∈ ((mState nba σ σs w t).comps i).reducedSucc nba j (w t) := by
  classical
  let s : MacroState Q σ := mState nba σ σs w t
  let x : Symbol := w t
  obtain ⟨j', hcond', hj'r, hqj'⟩ := hq
  have hm : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length := by
    by_contra h
    have hnil : (mPruneOf nba s x (ambientDec Q) i).slice = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have har : (finalComp nba s x (ambientDec Q) σs i).arity = 0 := by
      simp [finalComp, mergedSlices, hnil]
    exact Fin.elim0 (har ▸ j')
  obtain ⟨e, he, her, -⟩ :=
    exists_slice_entry_of_green nba s x (ambientDec Q) i (by simpa only [s, x] using hgreen_k)
  have hk_mem : k ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := mSlot nba σ σs (ambientDec Q) w t i k (by simpa only [s, x] using hk_mem)
  have hslot : ((mPruneOf nba s x (ambientDec Q) i).slice.get kSlot).r = k := by
    simpa only [s, x] using
      mSlot_spec nba σ σs (ambientDec Q) w t i k (by simpa only [s, x] using hk_mem)
  have hnotSnew := mGoodSet_not_Snew nba σ σs w i hm
    (by simpa only [s, x] using hk) (by simpa only [s, x] using hfrozen) kSlot hslot hk_t1
    (by simpa only [s, x] using hklt) j' (by simpa only [s, x] using hj'r)
    (by simpa only [s, x, mRun_succ, mTransition] using hqj')
  obtain ⟨p, hqred⟩ :=
    mem_reducedSucc_same_of_mem_finalComp nba σ σs (ambientDec Q) s x hbuffer i j' hqj' hnotSnew
  obtain ⟨r, hrj, htr⟩ := LTS.mem_setImage.mp hqred.1
  refine ⟨p, r, hrj, ⟨p, ?_, ?_, hrj⟩, htr, hqred⟩
  · intro l hl
    by_contra hle
    push Not at hle
    obtain ⟨l', hl', hle'⟩ :=
      mLeftNoEntry nba σ σs w i hk hk_pool hno (Or.inl hgreen_k) hgreen_k hfrozen hk_t hk_t1
        hl p hle hqred j' hqj' hreg1 hgreen1
    exact absurd (hcond' l' hl') (not_lt.mpr hle')
  · by_contra hcon
    push Not at hcon
    exact absurd
      (mRightCore nba σ σs w i (by simpa only [mR, s, x] using hk)
        (by simpa only [mR, s, x] using hk_pool)
        (by simpa only [mR, s, x] using hno) (Or.inl hgreen_k) hgreen_k
        (by simpa only [mR, s, x] using hfrozen)
        (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t)
        (mRankIdx_spec nba σ σs (ambientDec Q) w t i k hk_t) p hcon hqred j' hqj' hk_t1)
      (not_lt.mpr hj'r)

/-- A **modular unmarked run of length `S`** starting at level `t` in tuple `i`:
an unmarked run-DAG path of positions `p r` for `r ≤ S`. -/
def mUnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (_dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t S : ℕ) (i : Fin σ.m) (p : ℕ → ℕ) : Prop :=
  ∃ (hp : ∀ r ≤ S, p r < ((mState nba σ σs w (t + r)).comps i).arity),
    (∀ r (hr : r < S), mDagEdgeXN nba σ σs (ambientDec Q) (mState nba σ σs w (t + r))
        (w (t + r)) i (p r) (hp r (Nat.le_of_lt hr)) i (p (r + 1))
        (hp (r + 1) (by omega)))
    ∧ (∀ r (hr : r < S), ¬ mDagMarkedXN nba σ σs (ambientDec Q)
        (mState nba σ σs w (t + r)) (w (t + r)) i (p r) (hp r (Nat.le_of_lt hr)) i
        (p (r + 1)) (hp (r + 1) (by omega)))

/-- **Modular regime** on a tail: all per-step facts needed to iterate
`mGoodPred` from time `t0` in tuple `i` (dominating rank `k`, pool bound, no
smaller events, `k` green, frozen global rank, rank-`k` position exists, empty
buffer, room for a fresh rank), plus `k` green infinitely often. -/
def mRegime [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k t0 : ℕ) (i : Fin σ.m) : Prop :=
  (∀ n ≥ t0,
    mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k
    ∧ k ≤ (mState nba σ σs w n).poolSize
    ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
    ∧ k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
    ∧ rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k
    ∧ (∃ p : Fin ((mState nba σ σs w n).comps i).arity,
        (((mState nba σ σs w n).comps i).rank p).val = k)
    ∧ (mState nba σ σs w n).buffer = ∅
    ∧ k < (mStep nba (mState nba σ σs w n) (w n)).poolSize + i)
  ∧ (∃ᶠ n in atTop,
      k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green)

end LeanNbadet.Determinize
