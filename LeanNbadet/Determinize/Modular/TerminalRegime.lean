/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileTransport

/-!
# Modular terminal-regime assembly

Per-step regime bundles and the global profile used by the modular analysis;
the generic profile/transport plumbing lives in `ProfileTransport.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

open LeanNbadet.Determinize.Soundness MacroState

attribute [local instance] Classical.propDecidable

/-- **Per-step terminal-regime bundle.**  Everything the two `profileLEk_finalComp`
    variants need from one run step, abstracted so it can be produced once and
    consumed per step (no giant duplicated signature).  Covers both the
    `Snew = ∅` (`profileLEk_finalComp`) and `Snew ≠ ∅` (`hstep_mono_general`)
    cases; the case itself is decided by `Set.eq_empty_or_nonempty`. -/
structure StepRegime (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (n K : ℕ) where
  /-- the component is nonempty -/
  hpos : 0 < ((mState nba σ σs w n).comps i).arity
  /-- every set of the component is nonempty -/
  hne : ∀ j, (((mState nba σ σs w n).comps i).sets j).Nonempty
  /-- step entries avoid the relocate index set -/
  hsub : ∀ e ∈ ((mStep nba (mState nba σ σs w n) (w n)).comps i).toPreSlice,
    e.s ⊆ (Relocate.Wi σ (mStep nba (mState nba σ σs w n) (w n)).comps i)ᶜ
  /-- relabelled step ranks stay below the fresh rank -/
  hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponent hpos hne) (w n)).map
      (PreEntry.relabel (fun r => if (mState nba σ σs w n).poolSize ≤ r
        then r + (mState nba σ σs w n).offset i else r)),
      e.r < (mStep nba (mState nba σ σs w n) (w n)).poolSize + i
  /-- the pruned merged slice is nonempty -/
  hlen : 0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length
  /-- the relabelled base slice is nonempty -/
  hprefix : 0 < (List.map (PreEntry.relabel (fun r => if (mState nba σ σs w n).poolSize ≤ r
      then r + (mState nba σ σs w n).offset i else r))
      (prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps i).toComponent
        hpos hne) (w n)) (dec := ambientDec Q)).slice).length
  /-- the base (pre-relabel) cut -/
  ks : ℕ
  /-- `ks` maps to the merged rank `mK` -/
  hκ : (fun r => if (mState nba σ σs w n).poolSize ≤ r
      then r + (mState nba σ σs w n).offset i else r) ks = mK nba (mState nba σ σs w n) (w n)
        (ambientDec Q)
  /-- the relabel is strictly monotone on base ranks -/
  hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r),
    ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r), a < b →
      (fun r => if (mState nba σ σs w n).poolSize ≤ r then r + (mState nba σ σs w n).offset i
        else r) a < (fun r => if (mState nba σ σs w n).poolSize ≤ r
          then r + (mState nba σ σs w n).offset i else r) b
  /-- `localDenseRelabel` is strictly monotone on base ranks -/
  hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r),
    ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
      i).toComponent hpos hne) (w n))).slice).map (·.r), a < b →
      localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) a
        < localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) b
  /-- the cut is at most the pruned slice's `domRank` -/
  hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal hpos hne) (w n))).domRank
  /-- the cut is at most the local arity -/
  hk_arity : K ≤ (((mState nba σ σs w n).comps i).toComponentLocal hpos hne).arity
  /-- the cut is dominated by the relabelled base cut -/
  hkt : K ≤ localDenseRelabel (((mState nba σ σs w n).comps i).toComponent hpos hne) ks
  /-- the pruned step slice is nonempty -/
  hne' : 0 < (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal hpos hne) (w n))).slice.length

/-- **`mStep`'s tracked set stays in `prt i`** when `prt i` is successor-closed
    (the terminal-regime "closed SCC" condition): the component tracks states in
    `prt i` (`tracked_subset`) and `step` takes successors. -/
lemma mStep_Qt_subset_prt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i) :
    ((mStep nba s x).comps i).Qt ⊆ σ.prt i := by
  rw [show ((mStep nba s x).comps i).Qt = nba.setImage ((s.comps i).Qt) x from
    MComponent.step_Qt nba (s.comps i) x (s.offset i) s.stepPool _]
  intro q' hq'
  rw [LTS.mem_setImage] at hq'
  obtain ⟨q, hq, htr⟩ := hq'
  exact hclosed q (s.tracked_subset i hq) x q' htr

/-- **Global-dense modular `profileAt`.**  Unlike `profileAt` (which uses
    `toRankTupleLocal`, ranks compressed to `0..arity-1`), this uses
    `MComponent.toRankTuple` — the ranks are the **global-dense**
    `finalComp.rank = rankShift (allRanks …)`, a total order over all tuples.
    This is the scale in which the thesis's Step 3/4 red-killing works: a red
    rank `k` in *any* tuple shifts the run's ranks. -/
noncomputable def profileAtGlobal (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) : List ℕ :=
  RankTuple.rankProfileOf ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple (u n)
    ((mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n))

/-- `profileAtGlobal n` is the global-dense rank-profile at `u n`'s position. -/
lemma profileAtGlobal_eq_rankProfile (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos : Fin (((mRun nba σs dec (mInit nba σ) w n).comps i)).arity,
      ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos ∧
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt n
        = RankTuple.rankProfile ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos := by
  let c := (mRun nba σs dec (mInit nba σ) w n).comps i
  have hmem : u n ∈ c.Qt := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  · unfold profileAtGlobal
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u n) _ pos hpos


/-- **Global-dense `profileAtGlobal` is bounded** (same bound as `profileAt`): the
    global ranks are `< (mRun … n).poolSize ≤ max σ.m |Q|`. -/
lemma profileAtGlobal_hbounded (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k : ℕ) :
    ∃ bound : ℕ, ∀ n,
      (kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)).length ≤ bound ∧
      ∀ r ∈ kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n), r ≤ bound + k := by
  refine ⟨max (k + 1) (max σ.m (Fintype.card Q)), ?_⟩
  intro n
  obtain ⟨pos, _hidx, hprof⟩ := profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have hpool : (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ max σ.m (Fintype.card Q) := by
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0
      change (mInit nba σ).poolSize ≤ max σ.m (Fintype.card Q)
      rw [show (mInit nba σ).poolSize = σ.m from rfl]
      exact Nat.le_max_left _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [mRun_succ]
      exact (mTransition_poolSize_le_card nba (mRun nba σs dec (mInit nba σ) w m)
        (w m) dec σs).trans (Nat.le_max_right σ.m (Fintype.card Q))
  constructor
  · rw [hprof]
    exact (kcut_length_le_of_pairwise_lt (RankTuple.rankProfile_strictly_increasing
      ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos)).trans
      (Nat.le_max_left _ _)
  · intro r hr
    rw [hprof] at hr
    have hlt := RankTuple.rankProfile_elements_lt_poolSize
      ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos r
      (kcut_elements_mem r hr)
    have hle : max σ.m (Fintype.card Q) ≤ max (k + 1) (max σ.m (Fintype.card Q)) :=
      Nat.le_max_right _ _
    omega

end LeanNbadet.Determinize
