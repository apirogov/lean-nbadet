/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Automata.Dpa

/-!
# Packaging the modular construction as a DPA (M4, opt:160–252)

The macro-state transition `MacroState.mTransition` and priority
`MacroState.mPrio` are packaged into a transition-based DPA (`D1`/`D2`, see
`Automata/Dpa.lean`): the initial macro-state `mInit` (opt:205–207) puts the
initial states in their responsibilities, the transition runs
`step → relocate → prune → merge → normalize` (opt:216–251), and each
transition emits `mPrio` (opt:241–244).  The run of the packaged DPA is by
construction the iteration `mRun`.

The correctness theorem (language equivalence, M5) is proved in
`Modular/PoolFrom.lean` (`modular_language_of_nonempty_total`); this module supplies
the state/priority packaging over which it is stated.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

/-- **The modular initial macro-state** (opt:205–207): tuple `i` holds
    `Q₀ ∩ prt(i)` as its single set with rank `i`, and the buffer holds the
    initial states outside every responsibility.  Empty intersections are
    allowed (`MComponent`). -/
noncomputable def mInit (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) :
    MacroState Q σ where
  poolSize := σ.m
  comps := fun i =>
    { arity := 1
      sets := fun _ => nba.start ∩ σ.prt i
      rank := fun _ => ⟨i.val, i.isLt⟩
      rank_injective := by
        intro a b _
        apply Fin.ext
        have ha := a.isLt
        have hb := b.isLt
        omega
      disjoint := by
        intro a b hab
        exact absurd (Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)) hab }
  buffer := nba.start \ ⋃ i, σ.prt i
  rank_disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro r hr hr'
    simp only [MComponent.rankSet, Set.mem_range] at hr hr'
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hr'
    have hv : i.val = j.val := by
      have := congrArg Fin.val (ha.trans hb.symm)
      simpa using this
    exact hij (Fin.ext hv)
  sets_disjoint := by
    intro i j hij
    refine Disjoint.mono ?_ ?_ (σ.prt_disjoint i j hij)
    · intro q hq
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
      exact hk.2
    · intro q hq
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
      exact hk.2
  tracked_subset := by
    intro i q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
    exact hk.2
  buffer_disjoint := by
    intro i
    refine Set.disjoint_left.mpr ?_
    intro q hq hqt
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hqt
    exact hq.2 (Set.mem_iUnion.mpr ⟨i, hk.2⟩)

omit [Fintype Q] in
/-- `mInit` of the single setup is the single macro-state of the start
    component. -/
lemma mInit_single_eq (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty) :
    mInit nba (ModularSetup.single (Q := Q)) = MacroState.single 1 (startComponent nba hne) := by
  apply MacroState.ext
  · rfl
  · exact heq_of_eq (by
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have := i.isLt
        simp [ModularSetup.single] at this ⊢
        omega
      subst hi
      apply MComponent.ext
      · rfl
      · exact heq_of_eq (by funext k; exact Set.inter_univ _)
      · exact heq_of_eq (by funext k; exact Fin.ext rfl))
  · have hU : (⋃ _ : Fin (ModularSetup.single (Q := Q)).m, (Set.univ : Set Q)) = Set.univ := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_univ]
      exact ⟨fun _ => trivial, fun _ => ⟨0, trivial⟩⟩
    change nba.start \ ⋃ _ : Fin (ModularSetup.single (Q := Q)).m, (Set.univ : Set Q)
      = (MacroState.single 1 (startComponent nba hne)).buffer
    rw [hU]
    simp [MacroState.single]

omit [Fintype Q] in
/-- Every start state is tracked by `mInit` (buffer or a responsibility tuple). -/
lemma mInit_Qs {q : Q} (hq : q ∈ nba.start) : q ∈ (mInit nba σ).Qs := by
  unfold mInit Qs
  by_cases hU : ∃ j : Fin σ.m, q ∈ σ.prt j
  · right
    obtain ⟨j, hj⟩ := hU
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨(0 : Fin 1), ⟨hq, hj⟩⟩⟩
  · left
    exact ⟨hq, fun hmem => hU (Set.mem_iUnion.mp hmem)⟩

omit [Fintype Q] in
/-- A start state in responsibility `j` is tracked by tuple `j` of `mInit`. -/
lemma mInit_comps_Qt {q : Q} {j : Fin σ.m} (hq : q ∈ nba.start) (hj : q ∈ σ.prt j) :
    q ∈ ((mInit nba σ).comps j).Qt := by
  unfold mInit MComponent.Qt
  exact Set.mem_iUnion.mpr ⟨(0 : Fin 1), ⟨hq, hj⟩⟩

/-- The modular run: iterate `mTransition` (opt:216–251) from the initial
    macro-state on the letters of `w`. -/
noncomputable def mRun (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) : ℕ → MacroState Q σ :=
  Nat.rec s0 fun n s => mTransition nba s (w n) dec σs

@[simp] lemma mRun_zero (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) : mRun nba σs dec s0 w 0 = s0 := rfl

@[simp] lemma mRun_succ (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (n : ℕ) :
    mRun nba σs dec s0 w (n + 1)
      = mTransition nba (mRun nba σs dec s0 w n) (w n) dec σs := rfl

/-- The modular run's state after `n` steps from the modular initial state. -/
noncomputable abbrev mState (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) : MacroState Q σ :=
  mRun nba σs (ambientDec Q) (mInit nba σ) w n

/-- **The modular run is time-shift invariant:** after `N` steps, the remaining
    run is the run from the current macro-state on the dropped word. -/
lemma mRun_shift (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (N : ℕ) :
    ∀ t, mRun nba σs dec s0 w (N + t)
      = mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N + (t + 1) = (N + t) + 1 from by omega, mRun_succ, ih, mRun_succ,
      ωSequence.drop]
    congr 1
    exact congrArg w (Nat.add_comm N t)

/-- **Run shape invariant (single setup, identity strategy):** every state of
    the modular run is a single macro-state. -/
lemma mRun_single_isSingle (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba (identityMergeStrategy Q) dec (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c := by
  intro n
  induction n with
  | zero => exact ⟨1, startComponent nba hne, mInit_single_eq nba hne⟩
  | succ n ih =>
    obtain ⟨p, c, hc⟩ := ih
    obtain ⟨c', heq, _⟩ := mTransition_single_eq_single nba c (w n) dec
      (LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal c (w n) dec)
    exact ⟨_, c', by rw [MacroState.mRun_succ, hc]; exact heq⟩

/-- **Run shape invariant (single setup, arbitrary merge strategy):** every
    state of the modular single run is a single macro-state. -/
lemma mRun_single_isSingle_gen (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba σs dec (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c := by
  intro n
  induction n with
  | zero => exact ⟨1, startComponent nba hne, mInit_single_eq nba hne⟩
  | succ n ih =>
    obtain ⟨p, c, hc⟩ := ih
    obtain ⟨c', heq, _⟩ := mTransition_single_eq_single_gen nba c (w n) dec σs
      (LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal c (w n) dec)
    exact ⟨_, c', by rw [MacroState.mRun_succ, hc]; exact heq⟩

end MacroState

namespace MacroState

/-- **The dominating rank is time-shift invariant.** -/
lemma mK_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mK nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mK nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The global red signal is time-shift invariant.** -/
lemma mRed_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mRed nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mRed nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The global event set is time-shift invariant.** -/
lemma mEvents_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mEvents nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mEvents nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The emitted priority is time-shift invariant.** -/
lemma mPrio_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mPrio nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mPrio nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The global green signal is time-shift invariant.** -/
lemma mGreen_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mGreen nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mGreen nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **Run tracking from an arbitrary start macro-state:** every state of an NBA
    run is tracked by the corresponding modular run (globally, and by tuple `j`
    whenever it belongs to `prt j`). -/
theorem mRun_tracks_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hstart : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    (∀ n, u n ∈ (mRun nba σs dec s0 w n).Qs) ∧
    (∀ n (j : Fin σ.m), u n ∈ σ.prt j →
      u n ∈ ((mRun nba σs dec s0 w n).comps j).Qt) := by
  have hP : ∀ n, u n ∈ (mRun nba σs dec s0 w n).Qs ∧
      ∀ j : Fin σ.m, u n ∈ σ.prt j →
        u n ∈ ((mRun nba σs dec s0 w n).comps j).Qt := by
    intro n
    induction n with
    | zero => exact ⟨hstart, fun j hj => hinit j hj⟩
    | succ n ih =>
      have htracks := mTransition_tracks nba (mRun nba σs dec s0 w n) (w n) dec σs
        ih.1 (hrun n)
      constructor
      · by_cases hU : ∃ j : Fin σ.m, u (n + 1) ∈ σ.prt j
        · obtain ⟨j, hj⟩ := hU
          right
          exact Set.mem_iUnion.mpr ⟨j, htracks.1 j hj⟩
        · left
          exact htracks.2 (fun hmem => hU (Set.mem_iUnion.mp hmem))
      · intro j hj
        simpa only [mRun_succ] using htracks.1 j hj
  exact ⟨fun n => (hP n).1, fun n j hj => (hP n).2 j hj⟩

/-- **The modular DPA** (M4): states are macro-states, the transition is the
    modular transition, the priority is the global priority, and the start
    state is `mInit`. -/
noncomputable def mDPA (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    DPA (MacroState Q σ) Symbol where
  tr := fun s x => mTransition nba s x dec σs
  start := mInit nba σ
  prio := fun s x => mPrio nba s x dec

/-- The packaged DPA's run is the modular run (pointwise). -/
@[simp] theorem mDPA_run_apply (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (mDPA nba σ dec σs).run w n = mRun nba σs dec (mInit nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, mRun_succ, ih]; rfl

/-- The packaged DPA's priority sequence is `mPrio` along the modular run. -/
@[simp] theorem mDPA_prioSeq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (mDPA nba σ dec σs).prioSeq w n
      = mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
  rw [DPA.prioSeq, mDPA_run_apply]
  rfl

end MacroState

end LeanNbadet.Determinize
