/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.MergeTransport
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Prelim.Konig

/-!
# Shared modular correctness facts and the single-tuple bridge

This module keeps the modular priority/parity and event facts, the analysis
contracts `TailSound`/`TailComplete` with their basic run bounds, and the proof
that the one-tuple modular run and priority sequence coincide with the
executable base construction.  The general modular language theorem and its
direct analysis live in `Modular/TailEngine.lean` and `Modular/PoolFrom.lean`;
this module contains the shared definitions and the single-tuple bridge.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

/-- If every priority `< 2r+2` occurs only finitely often, then eventually the
    emitted priority is at least `2r+2`. -/
lemma eventually_two_mul_add_two_le_of_forall_lt_not_frequently (u : ℕ → ℕ) {r : ℕ}
    (h : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop, u n = p) :
    ∀ᶠ n in atTop, 2 * r + 2 ≤ u n := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ᶠ n in atTop, u n ≠ p) →
      ∀ᶠ n in atTop, ∀ p ∈ s, u n ≠ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hh
        rw [Finset.forall_mem_insert] at hh
        filter_upwards [hh.1, ih hh.2] with n h1 h2
        rw [Finset.forall_mem_insert]
        exact ⟨h1, h2⟩
  have hall := key (Finset.range (2 * r + 2))
    (fun p hp => Filter.not_frequently.mp (h p (Finset.mem_range.mp hp)))
  filter_upwards [hall] with n hn
  by_contra hlt
  push Not at hlt
  exact hn (u n) (Finset.mem_range.mpr hlt) rfl

/-- The initial macro-state's total arity is at most `m * max 1 |Q|`. -/
lemma mInit_totalArity_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) :
    (mInit nba σ).totalArity ≤ σ.m * max 1 (Fintype.card Q) := by
  refine offsetNat_le_mul _ (fun i => ?_) σ.m le_rfl
  exact (le_of_eq (by simp [MacroState.mInit])).trans (le_max_left 1 _)

/-- **Arbitrary-start pool cardinality bound:** from step `1` on, the rank pool
    of the modular run is at most `|Q|`. -/
lemma mRun_poolSize_le_card_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) :
    (mRun nba σs dec s0 w n).poolSize ≤ Fintype.card Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact mTransition_poolSize_le_card nba _ (w k) dec σs

/-- Along the modular run (from step 1 on), the rank pool is at most `|Q|`. -/
lemma mRun_poolSize_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {n : ℕ} (hn : 1 ≤ n) :
    (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ Fintype.card Q :=
  mRun_poolSize_le_card_from nba σ σs dec (mInit nba σ) w (n := n) (by omega)

/-- **A uniform bound on the dominating rank along the run** (the finite
    priority range used by the soundness transfer). -/
theorem mK_run_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (n : ℕ) :
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      ≤ 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
  rcases n with _ | k
  · have hpool : (mInit nba σ).poolSize = σ.m := rfl
    have htot : (mInit nba σ).totalArity ≤ σ.m * max 1 (Fintype.card Q) :=
      mInit_totalArity_le nba σ
    have hN : max 1 (Fintype.card Q) ≤ Fintype.card Q + 1 := by omega
    have hstep : (mInit nba σ).stepPool + σ.m
        ≤ 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
      rw [MacroState.stepPool, hpool]
      have htot' : (mInit nba σ).totalArity ≤ σ.m * (Fintype.card Q + 1) :=
        htot.trans (Nat.mul_le_mul_left _ hN)
      nlinarith
    exact (mK_le nba (mInit nba σ) (w 0) dec).trans (by omega)
  · have hpool : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).poolSize
        ≤ Fintype.card Q := mTransition_poolSize_le_card nba _ (w k) dec σs
    have htot : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).totalArity
        ≤ σ.m * Fintype.card Q := mTransition_totalArity_le nba _ (w k) dec σs
    have hstep : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).stepPool
          + σ.m ≤ 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
      rw [MacroState.stepPool]
      have htot' : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).totalArity
          ≤ σ.m * (Fintype.card Q + 1) := htot.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      nlinarith
    rw [MacroState.mRun_succ]
    exact (mK_le nba _ (w (k + 1)) dec).trans (by omega)

end MacroState

open MacroState

/-- A uniform bound on the modular dominating rank along a run: it exceeds the
    sentinel `s.stepPool + σ.m + 1` and every genuine event (cf. `mK_run_le`). -/
noncomputable def rankBound (Q : Type*) [Fintype Q] (σ : ModularSetup Q) : ℕ :=
  2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1

/-- **Soundness tail condition**: the accepting run stays in
    tuple `i` from `N` on, and there is an extracted rank `k` (below the
    uniform bound) with: the global dominating rank is eventually `≥ k`, equals
    `k` infinitely often, and whenever it equals `k` the rank `k` is green. -/
def TailSound (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ) : Prop :=
  (∃ u : ℕ → Q,
    (u 0 ∈ nba.start) ∧
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
    (∃ᶠ n in atTop, u n ∈ nba.accept) ∧
    (∀ n ≥ N, u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt))
  ∧ ∃ k : ℕ,
      k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
          k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)


/-- **Completeness tail condition**: the rank `r` (below the
    sentinel) is carried by tuple `i` from time `j` on (green infinitely often,
    red only finitely often), every tail level tracks a state, and `2r+2` is
    the min-i.o. priority.  This mirrors the thesis's "the most important rank is
    green infinitely often and red only finitely often, hence from some point
    it is always assigned to a set inside the same tuple", without demanding
    greenness at every single step (which `rankShift` would not preserve). -/
def TailComplete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (j r : ℕ) : Prop :=
  r < rankBound Q σ ∧
  (∀ n ≥ j, ((mRun nba σs dec (mInit nba σ) w n).Qs).Nonempty) ∧
  (∀ᶠ n in atTop,
    r ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) ∧
  (∃ᶠ n in atTop,
    r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) ∧
  (∃ᶠ n in atTop, mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2) ∧
  (∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p)




/-- The classical nonemptiness oracle, as a named function. -/
noncomputable def singleDec (Q : Type*) : ∀ s : Set Q, Decidable s.Nonempty :=
  fun s => Classical.propDecidable s.Nonempty

/-- The modular single run (identity strategy, classical oracle), as a named
    function, for compact statement terms. -/
noncomputable def singleRun (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) : ℕ → MacroState Q (ModularSetup.single (Q := Q)) :=
  fun n => mRun nba (identityMergeStrategy Q) (singleDec Q)
    (mInit nba (ModularSetup.single (Q := Q))) w n

/-- **The base correspondence invariant** (part 2b): every modular single-setup
    run state (identity strategy, classical oracle) is the abstract base
    `macroStateSeqσ` state, with matching component data. -/
theorem mRun_single_corr (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba (identityMergeStrategy Q)
          (fun s => Classical.propDecidable s.Nonempty)
          (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c
      ∧ p = ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).poolSize)
      ∧ c.arity = ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w
          (Packaging.htrans_of_total nba htotal w) n).comp).arity
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          c.sets ⟨j, h₁⟩ = ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).sets ⟨j, h₂⟩)
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          (c.rank ⟨j, h₁⟩ : ℕ) = (((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).rank ⟨j, h₂⟩ : ℕ)) := by
  set base := Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) with hbase
  intro n
  induction n with
  | zero =>
    refine ⟨1, startComponent nba hne, mInit_single_eq nba hne, rfl, rfl, ?_, ?_⟩
    · intro j h₁ h₂; rfl
    · intro j h₁ h₂; rfl
  | succ n ih =>
    obtain ⟨p, c, hrun, hp, har, hsets, hrank⟩ := ih
    subst hp
    have hstepEq : LeanNbadet.Determinize.step nba c (w n)
        = LeanNbadet.Determinize.step nba (base n).comp (w n) :=
      step_eq_of_compData har hsets hrank (w n)
    have hposM : 0 < (prune (LeanNbadet.Determinize.step nba c (w n))
        (dec := fun s => Classical.propDecidable s.Nonempty)).slice.length := by
      have h := Packaging.htrans_of_total nba htotal w n (base n)
      rw [normalize_length, ← hstepEq] at h
      exact h
    obtain ⟨c', heq', hcomp'⟩ := mTransition_single_eq_single nba c (w n)
      (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) hposM
    have hbaseSucc : base (n + 1)
        = Soundness.macroTransition nba (base n) (w n) (identityMergeStrategy Q)
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hbase]
      exact Soundness.macroStateSeqσ_succ nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
    have hps : (MComponent.ofComponent c').toPreSlice
        = transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hcomp', single_finalComp_toPreSlice]
      have hsliceM := (single_mPruneOf_slice_green nba c (w n)
        (dec := fun s => Classical.propDecidable s.Nonempty)).1
      have hm : 0 < (mPruneOf nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) 0).slice.length := by
        rw [hsliceM]
        exact hposM
      rw [mergedSlices_pos nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0 hm,
        identityMergeStrategy_mergeSlice, hsliceM, hstepEq]
      unfold transSliceM
      rw [identityMergeStrategy_mergeSlice]
    have hlenT : (transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).length = c'.arity := by
      rw [← hps, MComponent.toPreSlice_length]
      rfl
    have hpoolEq : mPool nba (MacroState.single (base n).poolSize c) (w n)
        (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q)
        = (transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
          (Packaging.htrans_of_total nba htotal w n (base n))).length := by
      rw [MacroState.mPool, allRanks_single, List.length_map]
      have h2 : (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0).length
          = c'.arity := by
        rw [show (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
            (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0).length
            = (finalComp nba (MacroState.single (base n).poolSize c) (w n)
              (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0).arity
            from rfl,
          ← hcomp', MComponent.ofComponent_arity]
      rw [h2, hlenT]
    refine ⟨_, c', ?_, ?_, ?_, ?_, ?_⟩
    · rw [MacroState.mRun_succ, hrun, heq']
    · rw [hbaseSucc]
      exact hpoolEq
    · rw [hbaseSucc]
      change c'.arity = (transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).length
      exact hlenT.symm
    · intro j h₁ h₂
      change c'.sets ⟨j, h₁⟩ = ((transSliceM nba (base n).comp (w n)
        (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).s
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            (identityMergeStrategy Q) (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.s hget
    · intro j h₁ h₂
      change (c'.rank ⟨j, h₁⟩ : ℕ) = (((transSliceM nba (base n).comp (w n)
        (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).r : ℕ)
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            (identityMergeStrategy Q) (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.r hget

/-- The base macro-state sequence for the single setup (identity strategy,
    initial macro-state, totalized transition oracle), as a named function. -/
noncomputable def singleBase (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ℕ → Soundness.MacroStateAt Q :=
  fun i => Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) i

/-- **Genuine-event ⟹ genuine dominating rank**: if the base transition has an
    event (`pruneA ≠ []`) and the rank range fits the sentinel
    (`poolSize + arity ≤ 2|Q|`), then `domRank < 2|Q|+1`. -/
lemma domRank_lt_sentinel_of_pruneA_ne_nil (nba : NA.Buchi Q Symbol)
    (c : Component Q ps) (x : Symbol) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [])
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    (prune (LeanNbadet.Determinize.step nba c x)).domRank < 2 * Fintype.card Q + 1 := by
  have hmem := minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hne
  have hgr := (mem_pruneA (LeanNbadet.Determinize.step nba c x) _).mp hmem
  have hlt := active_rank_lt_step nba c x _ hgr
  rw [prune_domRank']
  exact lt_of_le_of_lt (List.minD_le_of_mem _ _ _ hmem) (by omega)

/-- **Single-setup priority bridge (genuine-event regime)**: when the base
    transition has a genuine event, the modular single priority equals the base
    priority. -/
lemma single_mPrio_base (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    mPrio nba (MacroState.single ps c) x dec
      = (prune (LeanNbadet.Determinize.step nba c x)).priority := by
  unfold mPrio
  rw [single_mK nba c x (dec := dec) hnd, single_mGreen nba c x (dec := dec),
    prune_priority]
  have hnil : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [] := by
    intro h
    rw [prune_domRank', h] at hnd
    change 2 * Fintype.card Q + 1 < 2 * Fintype.card Q + 1 at hnd
    omega
  rw [ite_eq_right hnil]
  have hmem : (prune (LeanNbadet.Determinize.step nba c x)).domRank
        ∈ pruneG (LeanNbadet.Determinize.step nba c x)
      ↔ (prune (LeanNbadet.Determinize.step nba c x)).domRank
          ∈ (prune (LeanNbadet.Determinize.step nba c x)).green := by
    rw [prune_green, Set.mem_ofPred_eq]
  by_cases hg : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      ∈ (prune (LeanNbadet.Determinize.step nba c x)).green
  · rw [ite_eq_left hg, ite_eq_left (hmem.mpr hg)]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg (hmem.mp h))]

/-- **Single-setup `mK` in the `A = ∅` regime**: when the base transition has no
    genuine event (`pruneA = []`), the modular global `mK` is the fresh rank
    `ps + arity` left in red by `relocate`'s appended empty set. -/
lemma single_mK_of_A_empty (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hA : pruneA (LeanNbadet.Determinize.step nba c x) = []) :
    mK nba (MacroState.single ps c) x dec = ps + c.arity := by
  classical
  have hg : (prune (LeanNbadet.Determinize.step nba c x)).green = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨a, ha⟩
    have hmem := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a).mpr (Or.inl ha)
    rw [hA] at hmem
    exact nomatch hmem
  have hr : (prune (LeanNbadet.Determinize.step nba c x)).red = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨a, ha⟩
    have hmem := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a).mpr (Or.inr ha)
    rw [hA] at hmem
    exact nomatch hmem
  have hgreen := single_mGreen nba c x (dec := dec)
  have hred := single_mRed nba c x (dec := dec)
  have hset : mEvents nba (MacroState.single ps c) x dec = {ps + c.arity} := by
    rw [mEvents, hgreen, hred, hg, hr]
    simp
  rw [mK]
  rw [dite_eq_left (show (mEvents nba (MacroState.single ps c) x dec).Nonempty from
      ⟨ps + c.arity, by rw [hset]; simp⟩)]
  rw [hset, csInf_singleton]

/-- At `A = ∅`, every lawful merge is the identity on both the base and the
modular single-tuple side, even though their merge keys differ. -/
lemma single_mergedSlices_of_A_empty (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hA : pruneA (LeanNbadet.Determinize.step nba c x) = [])
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    mergedSlices nba (MacroState.single ps c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  have hslice := (single_mPruneOf_slice_green nba c x (dec := dec)).1
  have hm : 0 < (mPruneOf nba (MacroState.single ps c) x dec 0).slice.length := by
    rw [hslice]
    exact hne
  have hmk := single_mK_of_A_empty nba c x (dec := dec) hA
  have hleft : mergedSlices nba (MacroState.single ps c) x dec σs 0
      = (mPruneOf nba (MacroState.single ps c) x dec 0).slice := by
    rw [mergedSlices_pos nba (MacroState.single ps c) x dec σs 0 hm]
    apply mergeSlice_eq_self_of_forall_lt
    intro i
    rw [hmk]
    have hentry := congrArg PreEntry.r (List.getElem_of_eq hslice i.isLt)
    have hi' : (i : ℕ) < (prune (LeanNbadet.Determinize.step nba c x)).slice.length := by
      simpa only [← hslice] using i.isLt
    have hb : ((prune (LeanNbadet.Determinize.step nba c x)).slice[i]'hi').r
        < ps + c.arity := by
      obtain ⟨e, he, her⟩ := List.mem_map.mp (prune_slice_ranks_subset
        (LeanNbadet.Determinize.step nba c x) _
        (List.mem_map.mpr ⟨_, List.getElem_mem hi', rfl⟩))
      exact Eq.subst (motive := fun r : ℕ => r < ps + c.arity) her
        (step_ranks_lt nba c x e he)
    exact Eq.subst (motive := fun r : ℕ => r < ps + c.arity) hentry.symm hb
  have hright : mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
      (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
        (prune (LeanNbadet.Determinize.step nba c x)).domRank
        (prune (LeanNbadet.Determinize.step nba c x)).green hne)
      = (prune (LeanNbadet.Determinize.step nba c x)).slice := by
    apply mergeSlice_eq_self_of_forall_lt
    intro i
    obtain ⟨e, he, her⟩ := List.mem_map.mp (prune_slice_ranks_subset
      (LeanNbadet.Determinize.step nba c x) _
      (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩))
    have hi := step_ranks_lt nba c x e he
    rw [prune_domRank', hA]
    exact Eq.subst (motive := fun r : ℕ => r < 2 * Fintype.card Q + 1) her (by omega)
  rw [hleft, hslice, hright]

/-- The modular single-tuple merge agrees with the base merge for any strategy. -/
lemma single_mergedSlices_any (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    mergedSlices nba (MacroState.single ps c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  by_cases hA : pruneA (LeanNbadet.Determinize.step nba c x) = []
  · exact single_mergedSlices_of_A_empty nba c x σs hne hA hpa
  · exact single_mergedSlices nba c x σs hne
      (domRank_lt_sentinel_of_pruneA_ne_nil nba c x hA hpa)

lemma singleBase_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    (singleBase nba w hne htotal n).poolSize ≤ Fintype.card Q := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change (Packaging.initialMacroState nba hne).poolSize ≤ Fintype.card Q
    rw [Packaging.initialMacroState_poolSize]
    obtain ⟨q, -⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨q⟩
  · exact Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n hn

/-- The modular single-tuple run for an arbitrary merge strategy. -/
noncomputable def singleRunAny (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ℕ → MacroState Q (ModularSetup.single (Q := Q)) :=
  fun n => mRun nba σs (singleDec Q) (mInit nba (ModularSetup.single (Q := Q))) w n

/-- The base macro-state sequence for an arbitrary merge strategy. -/
noncomputable def singleBaseAny (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ℕ → Soundness.MacroStateAt Q :=
  fun n => Soundness.macroStateSeqσ nba σs (Packaging.initialMacroState nba hne) w
    (Packaging.htrans_of_total nba htotal w) n

/-- The pool size of any strategy's base run is bounded by the state count. -/
lemma singleBaseAny_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (n : ℕ) : (singleBaseAny nba σs w hne htotal n).poolSize ≤ Fintype.card Q := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change (Packaging.initialMacroState nba hne).poolSize ≤ Fintype.card Q
    rw [Packaging.initialMacroState_poolSize]
    obtain ⟨q, -⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨q⟩
  · exact Soundness.macroStateSeqσ_poolSize_le_card nba σs
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n hn

theorem mRun_single_corr_any (nba : NA.Buchi Q Symbol) [Fintype Q] (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba σsAbs
          (fun s => Classical.propDecidable s.Nonempty)
          (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c
      ∧ p = ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).poolSize)
      ∧ c.arity = ((Soundness.macroStateSeqσ nba σsAbs
          (Packaging.initialMacroState nba hne) w
          (Packaging.htrans_of_total nba htotal w) n).comp).arity
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          c.sets ⟨j, h₁⟩ = ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).sets ⟨j, h₂⟩)
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          (c.rank ⟨j, h₁⟩ : ℕ) = (((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).rank ⟨j, h₂⟩ : ℕ)) := by
  set base := Soundness.macroStateSeqσ nba σsAbs
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) with hbase
  intro n
  induction n with
  | zero =>
    refine ⟨1, startComponent nba hne, mInit_single_eq nba hne, rfl, rfl, ?_, ?_⟩
    · intro j h₁ h₂; rfl
    · intro j h₁ h₂; rfl
  | succ n ih =>
    obtain ⟨p, c, hrun, hp, har, hsets, hrank⟩ := ih
    subst hp
    have hstepEq : LeanNbadet.Determinize.step nba c (w n)
        = LeanNbadet.Determinize.step nba (base n).comp (w n) :=
      step_eq_of_compData har hsets hrank (w n)
    have hposM : 0 < (prune (LeanNbadet.Determinize.step nba c (w n))
        (dec := fun s => Classical.propDecidable s.Nonempty)).slice.length := by
      have h := Packaging.htrans_of_total nba htotal w n (base n)
      rw [normalize_length, ← hstepEq] at h
      exact h
    obtain ⟨c', heq', hcomp'⟩ := mTransition_single_eq_single nba c (w n)
      (fun s => Classical.propDecidable s.Nonempty) σsAbs hposM
    have hbaseSucc : base (n + 1)
        = Soundness.macroTransition nba (base n) (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hbase]
      exact Soundness.macroStateSeqσ_succ nba σsAbs
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
    have hpcard : (base n).poolSize ≤ Fintype.card Q := by
      dsimp only [base]
      exact singleBaseAny_poolSize_le_card nba σsAbs w hne htotal n
    have harcard : (base n).comp.arity ≤ Fintype.card Q :=
      Component.arity_le_card (base n).comp
    have hpa : (base n).poolSize + c.arity ≤ 2 * Fintype.card Q := by
      rw [har]
      nlinarith
    have hps : (MComponent.ofComponent c').toPreSlice
        = transSliceM nba (base n).comp (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      classical
      rw [hcomp', single_finalComp_toPreSlice,
        single_mergedSlices_any nba c (w n)
          (dec := fun s => Classical.propDecidable s.Nonempty) σsAbs hposM hpa]
      unfold transSliceM
      exact congrArg normalize (choose_mergeSlice_congr
        (ps₁ := (prune (LeanNbadet.Determinize.step nba c (w n))).slice)
        (ps₂ := (prune (LeanNbadet.Determinize.step nba (base n).comp (w n))).slice)
        σsAbs (by rw [hstepEq]) (by rw [hstepEq]) (by rw [hstepEq]) hposM _)
    have hlenT : (transSliceM nba (base n).comp (w n) σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).length = c'.arity := by
      rw [← hps, MComponent.toPreSlice_length]
      rfl
    have hpoolEq : mPool nba (MacroState.single (base n).poolSize c) (w n)
        (fun s => Classical.propDecidable s.Nonempty) σsAbs
        = (transSliceM nba (base n).comp (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n))).length := by
      rw [MacroState.mPool, allRanks_single, List.length_map]
      have h2 : (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).length
          = c'.arity := by
        rw [show (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
            (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).length
            = (finalComp nba (MacroState.single (base n).poolSize c) (w n)
              (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).arity
            from rfl,
          ← hcomp', MComponent.ofComponent_arity]
      rw [h2, hlenT]
    refine ⟨_, c', ?_, ?_, ?_, ?_, ?_⟩
    · rw [MacroState.mRun_succ, hrun, heq']
    · rw [hbaseSucc]
      exact hpoolEq
    · rw [hbaseSucc]
      change c'.arity = (transSliceM nba (base n).comp (w n) σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).length
      exact hlenT.symm
    · intro j h₁ h₂
      change c'.sets ⟨j, h₁⟩ = ((transSliceM nba (base n).comp (w n)
        σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).s
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            σsAbs (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.s hget
    · intro j h₁ h₂
      change (c'.rank ⟨j, h₁⟩ : ℕ) = (((transSliceM nba (base n).comp (w n)
        σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).r : ℕ)
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            σsAbs (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.r hget

/-- **Single-setup priority bridge, all regimes:** the modular single priority
    equals the base pipeline priority at every step.  On genuine-event steps
    this is `single_mPrio_base`; on `A = ∅` steps both sides use the fresh-rank
    odd convention. -/
lemma single_mPrio_base_all (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    mPrio nba (singleRun nba w n) (w n) (singleDec Q)
      = (prune (step nba ((singleBase nba w hne htotal n).comp) (w n))
          (dec := singleDec Q)).priority := by
  classical
  let base : Soundness.MacroStateAt Q :=
    Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
  change mPrio nba (singleRun nba w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
  have hpool' : p = base.poolSize := hpool
  subst hpool'
  have hstep : step nba c (w n) = step nba base.comp (w n) :=
    step_eq_of_compData har hsets hrank (w n)
  have hpcard : base.poolSize ≤ Fintype.card Q := by
    dsimp only [base]
    exact singleBase_poolSize_le_card nba w hne htotal n
  have harcard : base.comp.arity ≤ Fintype.card Q := by
    dsimp only [base]
    exact Component.arity_le_card (singleBase nba w hne htotal n).comp
  have harc : c.arity ≤ Fintype.card Q := by rw [har]; exact harcard
  rw [singleRun]
  change mPrio nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  rw [hrun]
  by_cases hA : pruneA (step nba c (w n)) = []
  · have hA' : pruneA (step nba base.comp (w n)) = [] := by rw [← hstep]; exact hA
    have hgreenEq := single_mGreen nba c (w n) (dec := singleDec Q)
    have hgreen : mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) = ∅ := by
      rw [hgreenEq, hstep]
      exact prune_green_eq_empty_of_A_empty nba _ _ hA'
    have hmk := single_mK_of_A_empty nba c (w n) (dec := singleDec Q) hA
    unfold mPrio
    rw [hmk]
    have hnotgreen : base.poolSize + c.arity
        ∉ mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) := by
      rw [hgreen]; simp
    dsimp only
    rw [ite_eq_right hnotgreen]
    rw [prune_priority_of_A_empty nba base.comp (w n) (dec := singleDec Q) hA']
    rw [har]
  · have hpa : base.poolSize + c.arity ≤ 2 * Fintype.card Q := by
      nlinarith [hpcard, harc]
    have hdom := domRank_lt_sentinel_of_pruneA_ne_nil nba c (w n) hA hpa
    rw [single_mPrio_base nba c (w n) (dec := singleDec Q) hdom, hstep]

lemma single_mPrio_base_all_any (nba : NA.Buchi Q Symbol) [Fintype Q] (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    mPrio nba (singleRunAny nba σsAbs w n) (w n) (singleDec Q)
      = (prune (step nba ((singleBaseAny nba σsAbs w hne htotal n).comp) (w n))
          (dec := singleDec Q)).priority := by
  classical
  let base : Soundness.MacroStateAt Q :=
    Soundness.macroStateSeqσ nba σsAbs
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
  change mPrio nba (singleRunAny nba σsAbs w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr_any nba σsAbs w hne htotal n
  have hpool' : p = base.poolSize := hpool
  subst hpool'
  have hstep : step nba c (w n) = step nba base.comp (w n) :=
    step_eq_of_compData har hsets hrank (w n)
  have hpcard : base.poolSize ≤ Fintype.card Q := by
    dsimp only [base]
    exact singleBaseAny_poolSize_le_card nba σsAbs w hne htotal n
  have harcard : base.comp.arity ≤ Fintype.card Q := by
    dsimp only [base]
    exact Component.arity_le_card (singleBaseAny nba σsAbs w hne htotal n).comp
  have harc : c.arity ≤ Fintype.card Q := by rw [har]; exact harcard
  rw [singleRunAny]
  change mPrio nba (mRun nba σsAbs
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  rw [hrun]
  by_cases hA : pruneA (step nba c (w n)) = []
  · have hA' : pruneA (step nba base.comp (w n)) = [] := by rw [← hstep]; exact hA
    have hgreenEq := single_mGreen nba c (w n) (dec := singleDec Q)
    have hgreen : mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) = ∅ := by
      rw [hgreenEq, hstep]
      exact prune_green_eq_empty_of_A_empty nba _ _ hA'
    have hmk := single_mK_of_A_empty nba c (w n) (dec := singleDec Q) hA
    unfold mPrio
    rw [hmk]
    have hnotgreen : base.poolSize + c.arity
        ∉ mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) := by
      rw [hgreen]; simp
    dsimp only
    rw [ite_eq_right hnotgreen]
    rw [prune_priority_of_A_empty nba base.comp (w n) (dec := singleDec Q) hA']
    rw [har]
  · have hpa : base.poolSize + c.arity ≤ 2 * Fintype.card Q := by
      nlinarith [hpcard, harc]
    have hdom := domRank_lt_sentinel_of_pruneA_ne_nil nba c (w n) hA hpa
    rw [single_mPrio_base nba c (w n) (dec := singleDec Q) hdom, hstep]

/-- **Single-tuple priority sequence equality:** the modular single DPA and the
    executable base `determinizeG` emit the same priority at every step. -/
theorem mDPA_single_prioSeq_eq_determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)).prioSeq w
      = (determinizeG nba (identityEMergeStrategy (Q := Q))
          (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  rw [mDPA_prioSeq]
  rw [prioSeq_eq_pipeline_G nba (identityEMergeStrategy (Q := Q))
    (identityMergeStrategy Q) strategyCorr_identity htotal hne w n]
  exact single_mPrio_base_all nba w hne htotal n

/-- The modular single-tuple DPA and executable base DPA have identical
priority sequences for every compatible strategy pair. -/
theorem mDPA_single_prioSeq_eq_determinizeG_any [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q) σsAbs).prioSeq w
      = (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  rw [mDPA_prioSeq]
  rw [prioSeq_eq_pipeline_G nba σs σsAbs hσ htotal hne w n]
  exact single_mPrio_base_all_any nba σsAbs w hne htotal n

end LeanNbadet.Determinize
