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
    (hk_le : k ≤ mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
    (hk_pool : k ≤ (mState nba σ σs w t).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w t) (w t) (ambientDec Q))
    (hnred : k ∉ (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).red)
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (hk_t : ∃ p : Fin ((mState nba σ σs w t).comps i).arity,
      (((mState nba σ σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k)
    (hreg1 : ∀ n ≥ t + 1,
      k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
      ∧ k ≤ (mState nba σ σs w n).poolSize
      ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
      ∧ rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k)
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
  obtain ⟨e, he, her⟩ :=
    exists_slice_entry_of_nred nba σ σs (ambientDec Q) w t i hk_t (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := mSlot nba σ σs (ambientDec Q) w t i k (by simpa only [s, x] using hk_mem)
  have hslot : ((mPruneOf nba s x (ambientDec Q) i).slice.get kSlot).r = k := by
    simpa only [s, x] using
      mSlot_spec nba σ σs (ambientDec Q) w t i k (by simpa only [s, x] using hk_mem)
  have hnotSnew := mGoodSet_not_Snew nba σ σs w i hm
    (by simpa only [s, x] using hk_le) (by simpa only [s, x] using hfrozen) kSlot hslot hk_t1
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
      mLeftNoEntry nba σ σs w i hk_le hk_pool hno hnred hfrozen hk_t hk_t1
        hl p hle hqred j' hqj' hreg1 hgreen1
    exact absurd (hcond' l' hl') (not_lt.mpr hle')
  · by_contra hcon
    push Not at hcon
    exact absurd
      (mRightCore nba σ σs w i (by simpa only [mR, s, x] using hk_le)
        (by simpa only [mR, s, x] using hk_pool)
        (by simpa only [mR, s, x] using hno) (by simpa only [mR, s, x] using hnred)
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

/-- The per-step good-regime condition at time `n` (see `mRegime`). -/
def mRegimeStep [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k : ℕ) (n : ℕ) (i : Fin σ.m) : Prop :=
  k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
  ∧ k ≤ (mState nba σ σs w n).poolSize
  ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
  ∧ k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red
  ∧ rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k
  ∧ (∃ p : Fin ((mState nba σ σs w n).comps i).arity,
      (((mState nba σ σs w n).comps i).rank p).val = k)
  ∧ (mState nba σ σs w n).buffer = ∅
  ∧ k < (mStep nba (mState nba σ σs w n) (w n)).poolSize + i

/-- **Modular regime** on a tail: all per-step facts needed to iterate
`mGoodPred` from time `t0` in tuple `i` (dominating rank `k`, pool bound, no
smaller events, `k` green, frozen global rank, rank-`k` position exists, empty
buffer, room for a fresh rank), plus `k` green infinitely often. -/
def mRegime [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k t0 : ℕ) (i : Fin σ.m) : Prop :=
  (∀ n ≥ t0, mRegimeStep nba σ σs w k n i)
  ∧ (∃ᶠ n in atTop,
      k ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green)

set_option maxHeartbeats 8000000 in
-- reason: large `mState`/`mGoodSet`/`mSlot` terms; refactor pending.
/-- **`mGoodReach`** (thesis `lem:goodpieces` path half): every state of
`mGoodSet(i+S)` is reached from a state of `mGoodSet(i)` by a length-`S` run
segment that visits an accepting state. -/
theorem mGoodReach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin σ.m)
    (hreg : mRegime nba σ σs w k t0 i) {t S : ℕ} (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((mState nba σ σs w t).comps i).arity,
      (((mState nba σ σs w t).comps i).rank p).val = k)
    (hS : ∀ (p : ℕ → ℕ),
      p 0 ≤ (mRankIdx nba σ σs (ambientDec Q) w t i k hk_t : ℕ) →
      (∀ l, mGoodLeft nba σ σs (ambientDec Q) w t i k hk_t = some l → l < p 0) →
      ¬ mUnmarkedRun nba σ σs (ambientDec Q) w t S i p)
    {q : Q}
    (hq : q ∈ mGoodSet nba σ σs (ambientDec Q) w (t + S) i k
      ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1)) :
    ∃ (p : Q), p ∈ mGoodSet nba σ σs (ambientDec Q) w t i k hk_t ∧
      ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
        (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
        ∃ r < S, qs (r + 1) ∈ nba.accept := by
  classical
  let hkAt : ∀ r, ∃ p : Fin ((mState nba σ σs w (t + r)).comps i).arity,
      (((mState nba σ σs w (t + r)).comps i).rank p).val = k :=
    fun r => (hreg.1 (t + r) (by omega)).2.2.2.2.2.1
  let G : ℕ → Set Q := fun r => mGoodSet nba σ σs (ambientDec Q) w (t + r) i k (hkAt r)
  let RR : ℕ → Q → Q → Prop := fun r p q' =>
    ∃ j : Fin ((mState nba σ σs w (t + r)).comps i).arity,
      p ∈ ((mState nba σ σs w (t + r)).comps i).sets j
      ∧ q' ∈ ((mState nba σ σs w (t + r)).comps i).reducedSucc nba j (w (t + r))
      ∧ nba.Tr p (w (t + r)) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨hk, hk_pool, hno, hnred, hfrozen, -, hbuffer, hklt⟩ := hreg.1 (t + r) (by omega)
    have hk_t1 := hkAt (r + 1)
    have hreg1 : ∀ n ≥ (t + r) + 1,
        k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
        ∧ k ≤ (mState nba σ σs w n).poolSize
        ∧ (∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q))
        ∧ rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k := by
      intro n hn
      obtain ⟨a, b, c, -, d, -, -, -⟩ := hreg.1 n (by omega)
      exact ⟨a, b, c, d⟩
    obtain ⟨j, p, hpS, hpG, htr, hred⟩ :=
      mGoodPred nba σ σs w i hk hk_pool hno hnred hfrozen (hkAt r) hk_t1 hreg1 hreg.2
        hklt hbuffer hq'
    exact ⟨p, hpG, j, hpS, hred, htr⟩
  obtain ⟨pf, hpf0, hpfS, hpfIP⟩ :=
    ancestor G RR hR S q (by simpa only [G] using hq) 0 (by omega)
  have hspec : ∀ r, r ≤ S → ∃ j : Fin ((mState nba σ σs w (t + r)).comps i).arity,
      (∀ l, mGoodLeft nba σ σs (ambientDec Q) w (t + r) i k (hkAt r) = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (mRankIdx nba σ σs (ambientDec Q) w (t + r) i k (hkAt r) : ℕ)
      ∧ pf r ∈ ((mState nba σ σs w (t + r)).comps i).sets j := by
    intro r hr
    exact hpfIP.inS r (by omega) hr
  choose pos hpos using hspec
  let Qpos : ℕ → ℕ := fun r => if hr : r ≤ S then (pos r hr : ℕ) else 0
  have hQpos : ∀ r (hr : r ≤ S), Qpos r = (pos r hr : ℕ) := by
    intro r hr
    simp only [Qpos]
    rw [dite_eq_left hr]
  refine ⟨pf 0, ?_, pf, rfl, hpfS, ?_, ?_⟩
  · rw [mGoodSet_congr_hk nba σ σs (ambientDec Q) w t i k hk_t (hkAt 0)]
    exact hpf0
  · intro r hr
    exact (hpfIP.step r (by omega) hr).choose_spec.2.2
  · by_contra hnoacc
    push Not at hnoacc
    have hbound : ∀ r ≤ S, Qpos r < ((mState nba σ σs w (t + r)).comps i).arity := by
      intro r hr
      rw [hQpos r hr]
      exact (pos r hr).isLt
    have hpath : mUnmarkedRun nba σ σs (ambientDec Q) w t S i Qpos := by
      refine ⟨hbound, ?_, ?_⟩
      · intro r hr
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((mState nba σ σs w (t + r)).comps i).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        refine ⟨pf (r + 1), ?_, ?_⟩
        · simpa only [hQpos r (by omega), huniq] using
            (hpfIP.step r (by omega) hr).choose_spec.2.1
        · change pf (r + 1) ∈ ((mState nba σ σs w (t + r + 1)).comps i).sets
            ⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩
          rw [show (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
                Fin ((mState nba σ σs w (t + r + 1)).comps i).arity)
              = pos (r + 1) (by omega) from Fin.ext (hQpos (r + 1) (by omega))]
          exact (hpos (r + 1) (by omega)).2.2
      · intro r hr hmarked
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((mState nba σ σs w (t + r)).comps i).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        refine hnoacc r hr (hmarked ?_)
        refine ⟨?_, ?_⟩
        · simpa only [hQpos r (by omega), huniq] using
            (hpfIP.step r (by omega) hr).choose_spec.2.1
        · change pf (r + 1) ∈ ((mState nba σ σs w (t + r + 1)).comps i).sets
            ⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩
          rw [show (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
                Fin ((mState nba σ σs w (t + r + 1)).comps i).arity)
              = pos (r + 1) (by omega) from Fin.ext (hQpos (r + 1) (by omega))]
          exact (hpos (r + 1) (by omega)).2.2
    refine hS Qpos ?_ ?_ hpath
    · rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).2.1
    · intro l hl
      rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).1 l hl

end LeanNbadet.Determinize
