/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoKNeverRed
public import LeanNbadet.Determinize.Modular.TailTransfer

/-!
# Language equivalence from a tracked accepting run

The global never-red engine discharges the soundness and zero-red analysis.  This
file isolates the remaining eventual activity and tracking premises.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- Min-even acceptance of the modular priority sequence started from an
    arbitrary macro-state. -/
def mDPAAcceptsFrom (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (s0 : MacroState Q σ) : Prop :=
  ∃ e : ℕ, Even e ∧
    (∃ᶠ n in atTop, mPrio nba (mRun nba σs dec s0 w n) (w n) dec = e) ∧
    ∀ p < e, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec s0 w n) (w n) dec = p

/-- A finite time shift does not change frequent occurrence. -/
private lemma frequently_add_iff (p : ℕ → Prop) (N : ℕ) :
    (∃ᶠ n in Filter.atTop, p (n + N)) ↔ (∃ᶠ n in Filter.atTop, p n) := by
  rw [Filter.frequently_atTop, Filter.frequently_atTop]
  constructor
  · intro h M
    obtain ⟨n, hnM, hn⟩ := h M
    exact ⟨n + N, by omega, hn⟩
  · intro h M
    obtain ⟨m, hm, hmp⟩ := h (M + N)
    refine ⟨m - N, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact hmp

/-- **Finite-prefix invariance of DPA acceptance:** accepting the original word
    is equivalent to min-even acceptance of the priority sequence started at the
    macro-state reached after `N` steps on the dropped word. -/
theorem mDPA_accepts_iff_shift [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (N : ℕ) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔
      mDPAAcceptsFrom nba σ σs dec (ωSequence.drop N w)
        (mRun nba σs dec (mInit nba σ) w N) := by
  change (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop, (mDPA nba σ dec σs).prioSeq w n = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop, (mDPA nba σ dec σs).prioSeq w n = p) ↔
    (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = e) ∧
      ∀ p < e, ¬ ∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
          (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = p)
  simp only [mDPA_prioSeq]
  let s0 := mRun nba σs dec (mInit nba σ) w N
  let x := ωSequence.drop N w
  have hprio : ∀ t, mPrio nba (mRun nba σs dec (mInit nba σ) w (N + t))
      (w (N + t)) dec = mPrio nba (mRun nba σs dec s0 x t) (x t) dec :=
    fun t => mPrio_shift nba σ σs dec (mInit nba σ) w N t
  constructor
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = e) N).mpr hfreq
      simpa only [Nat.add_comm, hprio] using h
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, hprio] using hf
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = e) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, hprio] using hfreq
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) N).mpr hf
      simpa only [Nat.add_comm, hprio] using h

/-- **Finite-prefix invariance from an arbitrary macro-state.** -/
theorem mDPAAcceptsFrom_shift [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (s0 : MacroState Q σ) (N : ℕ) :
    mDPAAcceptsFrom nba σ σs dec w s0 ↔
      mDPAAcceptsFrom nba σ σs dec (ωSequence.drop N w)
        (mRun nba σs dec s0 w N) := by
  unfold mDPAAcceptsFrom
  constructor
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = e) N).mpr hfreq
      simpa only [Nat.add_comm, mPrio_shift] using h
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = p) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, mPrio_shift] using hf
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = e) N).mp ?_
      · exact h
      · simpa only [Nat.add_comm, mPrio_shift] using hfreq
    · intro p hp hf
      apply hmin p hp
      have h := (frequently_add_iff (fun n =>
          mPrio nba (mRun nba σs dec s0 w n) (w n) dec = p) N).mpr hf
      simpa only [Nat.add_comm, mPrio_shift] using h

/-- **Finite-prefix invariance of existential acceptance for a run.** -/
lemma run_accept_shift_iff (nba : NA.Buchi Q Symbol) (u : ℕ → Q) (N : ℕ) :
    (∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) ↔
      (∃ᶠ n in Filter.atTop, u (N + n + 1) ∈ nba.accept) := by
  rw [← frequently_add_iff (fun n => u (n + 1) ∈ nba.accept) N]
  simp only [Nat.add_assoc, Nat.add_comm]

/-- **Global-dense profile from an arbitrary start macro-state.**  This is the
    shifted-run analogue of `profileAtGlobal`. -/
noncomputable def profileAtGlobalFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) : List ℕ :=
  RankTuple.rankProfileOf ((mRun nba σs dec s0 w n).comps i).toRankTuple (u n)
    ((mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 n i (hprt n))

/-- `profileAtGlobalFrom n` is the global rank profile at `u n`'s position. -/
lemma profileAtGlobalFrom_eq_rankProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos : Fin ((mRun nba σs dec s0 w n).comps i).arity,
      ((mRun nba σs dec s0 w n).comps i).idxOf (u n) = some pos ∧
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n
        = RankTuple.rankProfile ((mRun nba σs dec s0 w n).comps i).toRankTuple pos := by
  let c := (mRun nba σs dec s0 w n).comps i
  have hmem : u n ∈ c.Qt :=
    (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 n i (hprt n)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  · unfold profileAtGlobalFrom
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u n) _ pos hpos

/-- **Boundedness of arbitrary-start global profiles.** -/
lemma profileAtGlobalFrom_hbounded [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k : ℕ) :
    ∃ bound : ℕ, ∀ n,
      (kcut k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)).length
          ≤ bound ∧
      ∀ r ∈ kcut k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n),
        r ≤ bound + k := by
  let B := max s0.poolSize (Fintype.card Q)
  refine ⟨max (k + 1) B, ?_⟩
  intro n
  obtain ⟨pos, _hidx, hprof⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt n
  have hpool : (mRun nba σs dec s0 w n).poolSize ≤ B := by
    rcases n with _ | m
    · simp [B]
    · rw [mRun_succ]
      exact (mTransition_poolSize_le_card nba (mRun nba σs dec s0 w m) (w m) dec
        σs).trans (le_max_right _ _)
  constructor
  · rw [hprof]
    exact (kcut_length_le_of_pairwise_lt (RankTuple.rankProfile_strictly_increasing
      ((mRun nba σs dec s0 w n).comps i).toRankTuple pos)).trans
      (le_max_left _ _)
  · intro r hr
    rw [hprof] at hr
    have hlt := RankTuple.rankProfile_elements_lt_poolSize
      ((mRun nba σs dec s0 w n).comps i).toRankTuple pos r
      (kcut_elements_mem r hr)
    have hB : B ≤ max (k + 1) B := le_max_right _ _
    omega

/-- **Successor profile from an arbitrary start state.** -/
lemma profileAtGlobalFrom_succ_eq [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ h : u (n + 1) ∈
        (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).Qt,
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)
        = RankTuple.rankProfileOf
            (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).toRankTuple
            (u (n + 1)) h := by
  refine ⟨?_, ?_⟩
  · have h := (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 (n + 1) i (hprt (n + 1))
    simpa only [mRun_succ, mTransition] using h
  · unfold profileAtGlobalFrom
    simp only [mRun_succ, mTransition]

/-- **Arbitrary-start profile stabilization.** -/
lemma profileAtGlobalFrom_stabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hstep : ∀ n, M ≤ n →
      profileLEk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
  obtain ⟨bound, hbounded⟩ :=
    profileAtGlobalFrom_hbounded nba σ σs dec s0 w u i hQs hinit hrun hprt k
  obtain ⟨i₀', hstab⟩ := profile_stabilizes
    (fun t => profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (M + t))
    k bound (fun t => hstep (M + t) (by omega)) (fun t => hbounded (M + t))
  refine ⟨M + i₀', fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = M + t := ⟨n - M, by omega⟩
  exact hstab t (by omega)

/-- **Arbitrary-start one-step global profile monotonicity.** -/
theorem hmono_step_global_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hstep : ∀ p : Fin ((mRun nba σs dec s0 w n).comps i).arity,
      u (n + 1) ∈ MComponent.reducedSucc nba
        ((mRun nba σs dec s0 w n).comps i) p (w n) →
      profileLEk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
        (RankTuple.rankProfile
          ((mRun nba σs dec s0 w n).comps i).toRankTuple p)) :
    profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
  let c := (mRun nba σs dec s0 w n).comps i
  have htrack := (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2
  have h_rc_i : u n ∈ c.Qt := htrack n i (hprt n)
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt n
  have h_pos_i : u n ∈ c.sets pos_n := by
    rw [MComponent.mem_Qt] at h_rc_i
    obtain ⟨j, hj⟩ := h_rc_i
    have h1 := RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hj
    have h2 : j = pos_n := Option.some.inj (h1.symm.trans hidx_n)
    rwa [h2] at hj
  have h_img_pos : u (n + 1) ∈ nba.setImage (c.sets pos_n) (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, h_pos_i, hrun n⟩
  have h_img_qt : u (n + 1) ∈ nba.setImage c.Qt (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, h_rc_i, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba c (w n)] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos_n : ℕ) := by
    by_contra hnot
    have hp_gt : (pos_n : ℕ) < p := by omega
    have h_subset : c.sets pos_n ⊆ c.leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos_n, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c.sets pos_n) (w n)
        ⊆ nba.setImage (c.leftUnion p) (w n) := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    rw [MComponent.reducedSucc] at hp_reduced
    exact absurd (h_img_subset h_img_pos) hp_reduced.2
  have h_step_mono := hstep p hp_reduced
  have hq_p_mem : (c.sets p).Nonempty := by
    rw [MComponent.reducedSucc] at hp_reduced
    obtain ⟨h1, _⟩ := hp_reduced
    rw [LTS.mem_setImage] at h1
    obtain ⟨s, hs, _⟩ := h1
    exact ⟨s, hs⟩
  obtain ⟨q_p, hq_p_mem⟩ := hq_p_mem
  have hq_p_qt : q_p ∈ c.Qt := by
    rw [MComponent.mem_Qt]; exact ⟨p, hq_p_mem⟩
  have h_at_q_p : RankTuple.rankProfileOf c.toRankTuple q_p hq_p_qt
      = RankTuple.rankProfile c.toRankTuple p :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) q_p hq_p_qt p hq_p_mem
  have h_at_rho : RankTuple.rankProfileOf c.toRankTuple (u n) h_rc_i
      = RankTuple.rankProfile c.toRankTuple pos_n :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u n) h_rc_i pos_n h_pos_i
  have h_pos_mono : profileLEk k (RankTuple.rankProfile c.toRankTuple p)
      (RankTuple.rankProfile c.toRankTuple pos_n) := by
    have h_mono := RankTuple.profile_monotone c.toRankTuple k h_rc_i hq_p_qt
      pos_n h_pos_i p hq_p_mem hp_le
    rwa [h_at_rho, h_at_q_p] at h_mono
  rw [← h_at_n] at h_pos_mono
  exact profileLEk_trans k h_step_mono h_pos_mono

/-- **Arbitrary-start iterated global profile monotonicity.** -/
theorem hmono_global_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k N : ℕ)
    (hstep : ∀ n p, u (n + 1) ∈ MComponent.reducedSucc nba
        ((mRun nba σs dec s0 w n).comps i) p (w n) →
      profileLEk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
        (RankTuple.rankProfile ((mRun nba σs dec s0 w n).comps i).toRankTuple p)) :
    ∀ m, profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (N + m))
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans k
      (hmono_step_global_from nba σ σs dec s0 w u i hQs hinit hrun hprt k (N + m)
        (hstep (N + m))) ih

/-- **Arbitrary-start pruned-slice positivity.** -/
lemma stepRegime_hlen_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).slice.length := by
  have hq2 : u (n + 1) ∈
      ((finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 (n + 1) i
      (hprt (n + 1))
    rwa [mRun_succ] at h
  by_contra h
  rw [MComponent.toRankTupleLocal_Qt, MComponent.mem_Qt] at hq2
  obtain ⟨j, _⟩ := hq2
  have har : (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity = 0 := by
    simp [finalComp, mergedSlices, h]
  rw [har] at j
  exact Fin.elim0 j

/-- **Arbitrary-start `finalComp` position witness.** -/
noncomputable def mRunDltFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ n, Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity :=
  fun n => ⟨0, by
    rw [finalComp_arity_eq_grpMax nba (mRun nba σs dec s0 w n) (w n) dec σs i
      (stepRegime_hlen_from nba σ σs dec s0 w u i hQs hinit hrun hprt n)]
    omega⟩

/-- **Arbitrary-start accepting left-child visits.** -/
lemma mRun_visits_leftChild_inf_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ n in atTop,
      ∃ j : Fin ((mRun nba σs dec s0 w n).comps i).arity,
        u (n + 1) ∈ MComponent.leftChild nba
          ((mRun nba σs dec s0 w n).comps i) j (w n) := by
  refine hinf.mono ?_
  intro n hn
  have htrack := (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 n i (hprt n)
  have himg : u (n + 1) ∈ nba.setImage
      ((mRun nba σs dec s0 w n).comps i).Qt (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, htrack, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((mRun nba σs dec s0 w n).comps i) (w n)] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨j, ⟨hj, hn⟩⟩

/-- **Arbitrary-start Step 3/4 rank floor at an accepting left visit.** -/
lemma mRun_left_visit_kcutLast_ge_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {k : ℕ}
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs)
    (hpool : k ≤ (mRun nba σs dec s0 w n).poolSize)
    {p : Fin ((mRun nba σs dec s0 w n).comps i).arity}
    (hl : u (n + 1) ∈ MComponent.leftChild nba
      ((mRun nba σs dec s0 w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec s0 w n) (w n)).comps i) :
    k ≤ kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
  let S := mRun nba σs dec s0 w n
  have hne : (MComponent.leftChild nba (S.comps i) p (w n)
      \ Relocate.Wi σ (mStep nba S (w n)).comps i).Nonempty := ⟨u (n + 1), hl, huW⟩
  obtain ⟨h, heq⟩ := profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i
    hQs hinit hrun hprt n
  have hqset : u (n + 1) ∈ (finalComp nba S (w n) dec σs i).sets
      (mlpsiF nba S (w n) dec σs i p hne) :=
    mlpsiF_subset nba S (w n) dec σs i p hne ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf (finalComp nba S (w n) dec σs i).toRankTuple
        (u (n + 1)) h
      = RankTuple.rankProfile (finalComp nba S (w n) dec σs i).toRankTuple
        (mlpsiF nba S (w n) dec σs i p hne) :=
    RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba S (w n) dec σs i).toRankTuple)
      (u (n + 1)) h (mlpsiF nba S (w n) dec σs i p hne) hqset
  have hge : k ≤ ((finalComp nba S (w n) dec σs i).rank
      (mlpsiF nba S (w n) dec σs i p hne)).val :=
    mlpsiF_rank_ge_of_pool nba S (w n) dec σs i hk kdom hdense p hne hpool
  rw [heq, hprof]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((finalComp nba S (w n) dec σs i).rank
      (mlpsiF nba S (w n) dec σs i p hne)).val, ?_, hge⟩
  have hl2 := RankTuple.rankProfile_last (finalComp nba S (w n) dec σs i).toRankTuple
    (mlpsiF nba S (w n) dec σs i p hne)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Arbitrary-start Step 3/4: the cut boundary stays above `k`.** -/
theorem mRun_step3_4_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hstable : ∀ n ≥ i₀,
      profileEqk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (hk : ∀ n ≥ i₀, k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : ∀ n ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (hdense : ∀ n ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs)
    (hpool : ∀ n ≥ i₀, k ≤ (mRun nba σs dec s0 w n).poolSize)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∀ n ≥ i₀, k ≤ kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
  intro n hn
  by_contra hcontra
  have hlt : kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) < k := by
    omega
  have hconst : ∀ j ≥ n,
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j
        = profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hn hj'
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt
        (hstable j' hj'_i₀) (by rw [ih]; exact hlt)
      rw [← hthis, ih]
  have hvis := mRun_visits_leftChild_inf_from nba σ σs dec s0 w u i hQs hinit hrun
    hprt hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨j, hj_ge, p, hj_lc⟩ := hvis n
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hn hj_ge
  have huW : u (j + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec s0 w j) (w j)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (j + 1))
  have hge := mRun_left_visit_kcutLast_ge_from nba σ σs dec s0 w u i hQs hinit hrun
    hprt (hk j hj_i₀) (kdom j hj_i₀) (hdense j hj_i₀) (hpool j hj_i₀) hj_lc huW
  rw [hconst (j + 1) (by omega)] at hge
  omega

/-- **Arbitrary-start one-step monotonicity, `rank p ≥ k` case.** -/
lemma step_profile_mono_succ_from_of_rank_ge [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs)
    (dlt : Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec s0 w n).comps i).arity)
    (hge : k ≤ (((mRun nba σs dec s0 w n).comps i).rank p : ℕ))
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec s0 w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      (RankTuple.rankProfile
        ((mRun nba σs dec s0 w n).comps i).toRankTuple p) := by
  let S := mRun nba σs dec s0 w n
  have huW : u (n + 1) ∉ Relocate.Wi σ (mStep nba S (w n)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (n + 1))
  by_cases hacc : u (n + 1) ∈ nba.accept
  · have hl : u (n + 1) ∈ MComponent.leftChild nba (S.comps i) p (w n) := ⟨hu, hacc⟩
    obtain ⟨h, heq⟩ := profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i
      hQs hinit hrun hprt n
    rw [heq]
    exact leftChild_profileLEk_ge nba S (w n) dec σs i hk kdom hdense dlt p hge
      (u (n + 1)) h hl huW
  · have hr : u (n + 1) ∈ MComponent.rightChild nba (S.comps i) p (w n) := ⟨hu, hacc⟩
    have hneP : (MComponent.rightChild nba (S.comps i) p (w n)
        \ Relocate.Wi σ (mStep nba S (w n)).comps i).Nonempty := ⟨u (n + 1), hr, huW⟩
    obtain ⟨h, heq⟩ := profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i
      hQs hinit hrun hprt n
    rw [heq]
    have hqset : u (n + 1) ∈ (finalComp nba S (w n) dec σs i).sets
        (mhpsiF nba S (w n) dec σs i p hneP) :=
      mhpsiF_subset nba S (w n) dec σs i p hneP ⟨hr, huW⟩
    have hprof : RankTuple.rankProfileOf (finalComp nba S (w n) dec σs i).toRankTuple
          (u (n + 1)) h
        = RankTuple.rankProfile (finalComp nba S (w n) dec σs i).toRankTuple
          (mhpsiF nba S (w n) dec σs i p hneP) :=
      RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba S (w n) dec σs i).toRankTuple)
        (u (n + 1)) h (mhpsiF nba S (w n) dec σs i p hneP) hqset
    rw [hprof]
    exact mhpsiF_profileLEk_ge nba S (w n) dec σs i hk kdom hdense dlt p hneP hge

/-- **Arbitrary-start successor profile after a left-child run step.** -/
lemma profileAtGlobalFrom_succ_le_leftChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (dflt : Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec s0 w n).comps i).arity)
    (hp : (((mRun nba σs dec s0 w n).comps i).rank p : ℕ) < k)
    (hu : u (n + 1) ∈ MComponent.leftChild nba
      ((mRun nba σs dec s0 w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec s0 w n) (w n)).comps i) :
    profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      (RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).toRankTuple
        (mhpsiFOr nba (mRun nba σs dec s0 w n) (w n) dec σs i dflt p)) := by
  obtain ⟨h, heq⟩ := profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i
    hQs hinit hrun hprt n
  rw [heq]
  exact leftChild_profile_le nba (mRun nba σs dec s0 w n) (w n) dec σs i
    kdom dflt p hp (u (n + 1)) h hu huW

/-- **Arbitrary-start successor profile in the right-child case.** -/
lemma profileAtGlobalFrom_succ_eq_rightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ)
    (p : Fin ((mRun nba σs dec s0 w n).comps i).arity)
    (hne : (MComponent.rightChild nba
        ((mRun nba σs dec s0 w n).comps i) p (w n)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec s0 w n) (w n)).comps i).Nonempty)
    (hu : u (n + 1) ∈ MComponent.rightChild nba
      ((mRun nba σs dec s0 w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec s0 w n) (w n)).comps i) :
    profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)
      = RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).toRankTuple
          (mhpsiF nba (mRun nba σs dec s0 w n) (w n) dec σs i p hne) := by
  obtain ⟨h, heq⟩ := profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i
    hQs hinit hrun hprt n
  rw [heq]
  have hmem : u (n + 1) ∈
      (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).sets
        (mhpsiF nba (mRun nba σs dec s0 w n) (w n) dec σs i p hne) :=
    mhpsiF_subset nba (mRun nba σs dec s0 w n) (w n) dec σs i p hne ⟨hu, huW⟩
  exact RankTuple.rankProfileOf_eq_of_mem
    (c := (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).toRankTuple)
    (u (n + 1)) h
    (mhpsiF nba (mRun nba σs dec s0 w n) (w n) dec σs i p hne) hmem

/-- **Arbitrary-start one-step monotonicity, `rank p < k` case.** -/
lemma step_profile_mono_succ_from_of_rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (dflt : Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec s0 w n).comps i).arity)
    (hp : (((mRun nba σs dec s0 w n).comps i).rank p : ℕ) < k)
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec s0 w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      (RankTuple.rankProfile
        ((mRun nba σs dec s0 w n).comps i).toRankTuple p) := by
  let S := mRun nba σs dec s0 w n
  have huW : u (n + 1) ∉ Relocate.Wi σ (mStep nba S (w n)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (n + 1))
  have hne : (MComponent.rightChild nba (S.comps i) p (w n)
      \ Relocate.Wi σ (mStep nba S (w n)).comps i).Nonempty :=
    rc_weakened_nonempty_of_rank_lt nba S (w n) dec i kdom p hp
  have hstep := step_profile_mono_mhpsiFOr nba S (w n) dec σs i hk kdom dflt p hp
  by_cases hacc : u (n + 1) ∈ nba.accept
  · have hl : u (n + 1) ∈ MComponent.leftChild nba (S.comps i) p (w n) := ⟨hu, hacc⟩
    exact profileLEk_trans k
      (profileAtGlobalFrom_succ_le_leftChild nba σ σs dec s0 w u i hQs hinit hrun
        hprt n k kdom dflt p hp hl huW) hstep
  · have hr : u (n + 1) ∈ MComponent.rightChild nba (S.comps i) p (w n) := ⟨hu, hacc⟩
    rw [profileAtGlobalFrom_succ_eq_rightChild nba σ σs dec s0 w u i hQs hinit hrun
      hprt n p hne hr huW]
    rw [mhpsiFOr_of_nonempty nba S (w n) dec σs i dflt p hne] at hstep
    exact hstep

/-- **Arbitrary-start full one-step monotonicity.** -/
lemma step_profile_mono_succ_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs)
    (dlt : Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec s0 w n).comps i).arity)
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec s0 w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      (RankTuple.rankProfile
        ((mRun nba σs dec s0 w n).comps i).toRankTuple p) := by
  by_cases hpk : (((mRun nba σs dec s0 w n).comps i).rank p : ℕ) < k
  · exact step_profile_mono_succ_from_of_rank_lt nba σ σs dec s0 w u i hQs hinit
      hrun hprt n k hk kdom dlt p hpk hu
  · exact step_profile_mono_succ_from_of_rank_ge nba σ σs dec s0 w u i hQs hinit
      hrun hprt n k hk kdom hdense dlt p (Nat.le_of_not_lt hpk) hu

/-- **Arbitrary-start profile stabilization from dense data.** -/
theorem profileAtGlobalFrom_stabilizes_of_dense [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
  apply profileAtGlobalFrom_stabilizes nba σ σs dec s0 w u i hQs hinit hrun hprt k M
  intro n hn
  exact hmono_step_global_from nba σ σs dec s0 w u i hQs hinit hrun hprt k n
    (fun p hp => step_profile_mono_succ_from nba σ σs dec s0 w u i hQs hinit hrun
      hprt n k (hk n hn) (kdom n hn) (hdense n hn) (dlt n) p hp)

/-- **Arbitrary-start Steps 2+3+4 from dense data.** -/
theorem mRun_step3_4_of_dense_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec s0 w n) (w n) dec σs i).arity)
    (hpool : ∀ n, M ≤ n → k ≤ (mRun nba σs dec s0 w n).poolSize)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept) :
    ∃ i₀, ∀ n ≥ i₀, k ≤ kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
  obtain ⟨i₁, hstab⟩ := profileAtGlobalFrom_stabilizes_of_dense nba σ σs dec s0 w u i
    hQs hinit hrun hprt k M hk kdom hdense dlt
  refine ⟨max i₁ M, fun n hn => mRun_step3_4_from nba σ σs dec s0 w u i hQs hinit
    hrun hprt k (max i₁ M) (fun m hm => hstab m (by omega))
    (fun m hm => hk m (by omega)) (fun m hm => kdom m (by omega))
    (fun m hm => hdense m (by omega)) (fun m hm => hpool m (by omega)) hinf n hn⟩

/-- **Hit-local event activity from the pool bound, arbitrary start.** -/
lemma mRun_hev_at_hits_of_pool_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (s0 : MacroState Q σ) (k N : ℕ)
    (hpool : ∀ n ≥ N, k ≤ (mRun nba σs dec s0 w n).poolSize) :
    ∀ᶠ n in atTop, mK nba (mRun nba σs dec s0 w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec s0 w n) (w n) dec).Nonempty := by
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn hmk => ?_⟩
  by_contra hev
  unfold mK at hmk
  rw [dite_eq_right hev] at hmk
  have hle := hpool n hn
  simp only [MacroState.stepPool] at hmk
  omega

/-- **Density forces the next pool bound, arbitrary start.** -/
lemma mRun_poolSize_succ_ge_of_dense_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (s0 : MacroState Q σ) (n k : ℕ)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs) :
    k ≤ (mRun nba σs dec s0 w (n + 1)).poolSize := by
  let ranks := allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs
  have hsub : (Finset.Iio k) ⊆ ranks.toFinset := by
    intro v hv
    rw [Finset.mem_Iio] at hv
    exact List.mem_toFinset.mpr (hdense v hv)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Iio, List.toFinset_card_of_nodup (allRanks_nodup nba
    (mRun nba σs dec s0 w n) (w n) dec σs)] at hc
  simpa only [mRun_succ, mTransition, mPool] using hc

/-- **Arbitrary-start component ranks are dense.** -/
lemma comps_rank_dense_from [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (s0 : MacroState Q σ)
    {n v : ℕ} (hn : 0 < n) (hv : v < (mRun nba σs dec s0 w n).poolSize) :
    ∃ (i : Fin σ.m) (j : Fin ((mRun nba σs dec s0 w n).comps i).arity),
      (((mRun nba σs dec s0 w n).comps i).rank j).val = v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv' : v < mPool nba (mRun nba σs dec s0 w m) (w m) dec σs := by
    simpa only [mRun_succ, mTransition] using hv
  obtain ⟨i, j, hj⟩ := finalComp_ranks_globally_dense nba σ σs dec
    (mRun nba σs dec s0 w m) (w m) hv'
  exact ⟨i, j, by simpa only [mRun_succ, mTransition] using hj⟩

/-- **Every rank below `stepPool + σ.m` occurs in the relocated pre-slice,
    arbitrary start.** -/
lemma mReloc_preSlice_rank_mem_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (s0 : MacroState Q σ) {n v : ℕ} (hn : 0 < n)
    (hv : v < (mRun nba σs dec s0 w n).stepPool + σ.m) :
    ∃ i : Fin σ.m, v ∈ ((mReloc nba (mRun nba σs dec s0 w n) (w n)).comps i).toPreSlice.map
      (·.r) := by
  classical
  let s := mRun nba σs dec s0 w n
  let x := w n
  rcases Nat.lt_or_ge v s.poolSize with hvold | hvnew
  · obtain ⟨i, j, hj⟩ := comps_rank_dense_from nba σ σs w s0 hn (n := n) hvold
    refine ⟨i, ?_⟩
    have h := mem_reloc_preSlice_of_comp_rank (nba := nba) (σ := σ) s x i j
    rw [hj] at h
    simpa only [s, x] using h
  · have hvq : s.poolSize + (v - s.poolSize) = v := by
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvnew
    rcases Nat.lt_or_ge v s.stepPool with hvfresh | hvsnew
    · obtain ⟨i, j, hoff⟩ := offset_cover (s := s) (q := v - s.poolSize) (by
        rw [Nat.sub_lt_iff_lt_add hvnew]
        have hsp : s.stepPool = s.poolSize + s.totalArity := rfl
        exact Nat.add_comm s.poolSize s.totalArity ▸ (hsp ▸ hvfresh))
      obtain ⟨hpos, hrank⟩ := mStep_leftChild_rank nba σ s x i j
      refine ⟨i, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      left
      have hsr : (((mStep nba s x).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩).r
          = v := by
        rw [List.get_eq_getElem, hrank]
        calc s.poolSize + s.offset i + (j : ℕ)
            = s.poolSize + (s.offset i + (j : ℕ)) := by omega
          _ = s.poolSize + (v - s.poolSize) := by rw [hoff]
          _ = v := hvq
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨_, List.get_mem _
            ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩,
          rfl⟩, ?_⟩
      simpa using hsr
    · have hi : v - s.stepPool < σ.m := by
        rw [Nat.sub_lt_iff_lt_add hvsnew]
        exact Nat.add_comm s.stepPool σ.m ▸ hv
      refine ⟨⟨v - s.stepPool, hi⟩, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      right
      refine List.mem_map.mpr ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      change s.stepPool + (v - s.stepPool) = v
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvsnew

/-- **Density below `k` from the event bound, arbitrary start.** -/
lemma allRanks_dense_below_of_mK_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (s0 : MacroState Q σ) {n k : ℕ} (hn : 0 < n)
    (hrB : k < (mRun nba σs dec s0 w n).stepPool + σ.m)
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec) :
    ∀ v < k, v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs := by
  intro v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let s := mRun nba σs dec s0 w (m + 1)
  let x := w (m + 1)
  have hvr : v < s.stepPool + σ.m := lt_trans hv (by simpa only [s] using hrB)
  obtain ⟨i, hmem⟩ := mReloc_preSlice_rank_mem_from nba σ σs w s0
    (n := m + 1) (by omega) (by simpa only [s, x] using hvr)
  have hvred : v ∉ (mPruneOf nba s x dec i).red := by
    intro hred
    have hmk : k ≤ mK nba s x dec := by simpa only [s, x] using hk
    exact (not_le_of_gt hv) (le_trans hmk (mK_le_of_mem_events nba s x dec
      (Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩))))
  have hsl : v ∈ (mPruneOf nba s x dec i).slice.map (·.r) :=
    not_red_mem_slice_of_rank nba σ s x dec i hmem hvred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  obtain ⟨sl, hsl_slice, hsl_e⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x dec i).slice.length := ⟨sl, hsl_slice⟩
  have hsl_r : ((mPruneOf nba s x dec i).slice[sl]'hsl_slice).r = v := by
    rw [hsl_e]; exact her
  have hpos : 0 < (mPruneOf nba s x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg := σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hpos
  have hvk : v < mK nba s x dec := lt_of_lt_of_le hv (by simpa only [s, x] using hk)
  have hmerged : (mergedEntry (mPruneOf nba s x dec i).slice σg
      ⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := slF) σg hsl_r hvk
  have hms := mergedSlices_pos nba s x dec σs i hpos
  have hmm : v ∈ (mergedSlices nba s x dec σs i).map (·.r) := by
    rw [hms]
    refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
    rw [mergeSlice_eq]
    exact List.mem_ofFn.mpr ⟨⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩, rfl⟩
  rw [allRanks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmm⟩
/-- **The pool bound follows from event activity at hits, arbitrary start:**
    once `k` is a genuine event at one late hit, `k < stepPool + σ.m`, so rank
    density gives `k ≤ poolSize` at the next step.  The pool bound then
    bootstraps itself: `poolSize ≤ stepPool` keeps density valid forever. -/
lemma mRun_poolSize_ge_of_hev_hits_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (s0 : MacroState Q σ) (i : Fin σ.m) (k : ℕ)
    (hk : ∀ᶠ n in Filter.atTop,
      k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (hhits : ∃ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec s0 w n) (w n) dec = k)
    (hev : ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec s0 w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec s0 w n) (w n) dec).Nonempty) :
    ∃ N, ∀ n ≥ N, k ≤ (mRun nba σs dec s0 w n).poolSize := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hk
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  rw [Filter.frequently_atTop] at hhits
  obtain ⟨j, hj_ge, hj_hit⟩ := hhits (max N₀ (max N₁ 1))
  have hjN₀ : N₀ ≤ j := le_trans (le_max_left _ _) hj_ge
  have hjN₁ : N₁ ≤ j :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj_ge
  have hjpos : 0 < j :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj_ge
  have hevj := hN₁ j hjN₁ hj_hit
  have hmem := mK_mem_mEvents nba σ (mRun nba σs dec s0 w j) (w j) dec hevj
  have hrlt := mEvents_lt nba (mRun nba σs dec s0 w j) (w j) dec hmem
  have hmkle := mK_le_of_mem_events nba (mRun nba σs dec s0 w j) (w j) dec hmem
  have hrB : k < (mRun nba σs dec s0 w j).stepPool + σ.m := by omega
  have hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec s0 w j) (w j) dec σs :=
    allRanks_dense_below_of_mK_from nba σ σs w s0 hjpos hrB (hN₀ j hjN₀)
  have hpoolj : k ≤ (mRun nba σs dec s0 w (j + 1)).poolSize :=
    mRun_poolSize_succ_ge_of_dense_from nba σ σs w s0 j k hdense
  have hstep : ∀ n ≥ j + 1, k ≤ (mRun nba σs dec s0 w n).poolSize →
      k ≤ (mRun nba σs dec s0 w (n + 1)).poolSize := by
    intro n hn hp
    have hrBn : k < (mRun nba σs dec s0 w n).stepPool + σ.m := by
      have hle : (mRun nba σs dec s0 w n).poolSize ≤ (mRun nba σs dec s0 w n).stepPool := by
        rw [MacroState.stepPool]; omega
      have hmpos : 0 < σ.m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    have hdn : ∀ v : ℕ, v < k →
        v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs :=
      allRanks_dense_below_of_mK_from nba σ σs w s0 (by omega) hrBn
        (hN₀ n (le_trans hjN₀ (by omega)))
    exact mRun_poolSize_succ_ge_of_dense_from nba σ σs w s0 n k hdn
  have hmono : ∀ d, k ≤ (mRun nba σs dec s0 w (j + 1 + d)).poolSize := by
    intro d
    induction d with
    | zero => simpa using hpoolj
    | succ d ih =>
      simpa only [Nat.add_assoc] using hstep (j + 1 + d) (by omega) ih
  refine ⟨j + 1, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
  exact hmono d

/-- **Tail tracking data:** eventual responsibility tracking supplies the
    permanent tracking of the shifted run together with the initial tracking
    facts required by `mRun_tracks_from`. -/
lemma eventual_prt_shift_data [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (u : ℕ → Q) (i : Fin σ.m) (N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hN : ∀ n ≥ N, u n ∈ σ.prt i) :
    (∀ n, u (N + n) ∈ σ.prt i) ∧
      u N ∈ (mRun nba σs dec (mInit nba σ) w N).Qs ∧
      (∀ j : Fin σ.m, u N ∈ σ.prt j →
        u N ∈ ((mRun nba σs dec (mInit nba σ) w N).comps j).Qt) := by
  refine ⟨fun n => hN (N + n) (by omega), ?_, ?_⟩
  · exact (mRun_tracks nba σ σs dec hstart hrun).1 N
  · intro j hj
    exact (mRun_tracks nba σ σs dec hstart hrun).2 N j hj

/-- A finite time shift does not change eventual occurrence. -/
private lemma eventually_add_iff (p : ℕ → Prop) (N : ℕ) :
    (∀ᶠ n in Filter.atTop, p (n + N)) ↔ (∀ᶠ n in Filter.atTop, p n) := by
  rw [Filter.eventually_atTop, Filter.eventually_atTop]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a + N, fun b hb => ?_⟩
    have hbN : b - N ≥ a := by omega
    have h := ha (b - N) hbN
    rwa [Nat.sub_add_cancel (by omega)] at h
  · rintro ⟨a, ha⟩
    exact ⟨a, fun b hb => ha (b + N) (by omega)⟩

/-- Event activity at hits transfers from the original run to the shifted run. -/
lemma mEvents_hits_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ)
    (h : ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k →
      (mEvents nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec).Nonempty := by
  let p : ℕ → Prop := fun n =>
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
    (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty
  have hshift : ∀ᶠ n in Filter.atTop, p (n + N) :=
    (eventually_add_iff p N).mpr h
  filter_upwards [hshift] with n hn
  simpa only [p, Nat.add_comm, mK_shift, mEvents_shift] using hn

/-- Non-redness at hits transfers from the shifted run back to the original. -/
lemma mRed_hits_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (N k : ℕ)
    (h : ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec = k →
      k ∉ mRed nba (mRun nba σs dec (mRun nba σs dec (mInit nba σ) w N)
        (ωSequence.drop N w) n) ((ωSequence.drop N w) n) dec) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
  let p : ℕ → Prop := fun n =>
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
    k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
  have hshift : ∀ᶠ n in Filter.atTop, p (n + N) := by
    filter_upwards [h] with n hn
    simpa only [p, Nat.add_comm, mK_shift, mRed_shift] using hn
  have hpre : ∀ᶠ n in Filter.atTop, p (n + N) := hshift
  simpa only [p] using (eventually_add_iff p N).mp hpre

/-- **Modular language equivalence from a tracked accepting run.**  The global
    engine proves `hnred` and `hzero_red`; activity of the run tuple supplies
    `hev`.  The only remaining analytic inputs are the run's permanent tuple
    tracking and its eventual prune activity. -/
theorem modular_language_of_tracked_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hA : ∀ᶠ n in atTop,
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ []) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  obtain ⟨k, hklt, hdom, hhits⟩ := exists_mK_event nba σ σs (ambientDec Q) w
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
  obtain ⟨NA, hNA⟩ := Filter.eventually_atTop.mp hA
  let M := max N (max NA 1)
  have hM : 1 ≤ M := by simp [M]
  have hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q) :=
    fun n hn => hN n (by omega)
  have hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [] :=
    fun n hn => hNA n (by omega)
  have hnred := mRun_hnred_of_pack nba σ σs w u i hstart hrun hprt k M hM hk hA_ev hinf
  have hev : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty :=
    (mRun_hev_of_active nba σ σs w i hA).mono fun _ h _ => h
  have hzero := mRun_hzero_red nba σ σs w u i hstart hrun hprt
  exact modular_language nba σ σs w hne htotal hSCC k hklt hdom hhits hnred hev hzero

/-- **Language equivalence from tracking and the pool bound.**  This is the
    activity-free form of `modular_language_of_tracked_run`: the pool bound
    supplies prune domination, density, hit-local event nonemptiness, and the
    uniform rank bound. -/
theorem modular_language_of_tracked_run_of_pool [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m) (k N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hdom : ∀ n ≥ N, k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hpool : ∀ n ≥ N, k ≤ (mState nba σ σs w n).poolSize) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  let M := max N 1
  have hM : 1 ≤ M := by simp [M]
  have hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q) :=
    fun n hn => hdom n (by omega)
  have hp : ∀ n, M ≤ n → k ≤ (mState nba σ σs w n).poolSize :=
    fun n hn => hpool n (by omega)
  have hklt : k < rankBound Q σ := by
    have hkM := hp M le_rfl
    have hle := mRun_poolSize_le nba σ σs (ambientDec Q) w (n := M) hM
    change k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w M).poolSize at hkM
    rw [rankBound]
    omega
  have hnred : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
        ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
    filter_upwards [mRun_k_never_red_global_pack_of_pool nba σ σs w u i hstart hrun hprt
      k M hM hk hp hinf] with n hn
    intro hmk
    rw [hmk]
    exact hn
  have hev := mRun_hev_at_hits_of_pool nba σ σs w k N hpool
  have hzero := mRun_hzero_red nba σ σs w u i hstart hrun hprt
  exact modular_language nba σ σs w hne htotal hSCC k hklt
    (Filter.eventually_atTop.mpr ⟨N, hdom⟩) hhits hnred hev hzero

/-- **Language equivalence from tracking and event activity at hits.**  The
    hit-local event set yields the pool bound, so no permanent prune activity is
    needed. -/
theorem modular_language_of_tracked_run_of_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m) (k N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hdom : ∀ n ≥ N, k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hev : ∀ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  obtain ⟨Np, hp⟩ := mRun_poolSize_ge_of_hev_hits nba σ σs w i
    (Filter.eventually_atTop.mpr ⟨N, hdom⟩) hhits hev
  refine modular_language_of_tracked_run_of_pool nba σ σs w hne htotal hSCC u i k
    (max N Np) hstart hrun hprt hinf (fun n hn => hdom n (by omega)) hhits
    (fun n hn => hp n (by omega))

end LeanNbadet.Determinize
