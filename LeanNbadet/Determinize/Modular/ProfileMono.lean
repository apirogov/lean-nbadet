/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.RankPrune
public import LeanNbadet.Determinize.Correctness.RankTree
public import LeanNbadet.Determinize.Correctness.Hpsi

/-!
# Modular profile monotonicity (M5 Layer 3)

The modular soundness analysis (`Accepts nba w → ∃ i N, TailSound …`) runs the
base `lem:nba_to_dpa` argument on the tracked run's rank-profile inside its
terminal tuple.  This module introduces the modular `profileAt` (the
rank-profile of the tracked run-state at time `n` in tuple `i`) and its basic
plumbing, mirroring the base `profileAtσ`.

Thesis references: `opt:216–273`, `det:1348–1372`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

namespace MacroState

/-- The **modular `profileAt`**: the rank-profile of the tracked run-state
    `u n` in tuple `i` of the modular run.  Mirrors the base `profileAtσ`. -/
noncomputable def profileAt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) : List ℕ :=
  RankTuple.rankProfileOf ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTupleLocal (u n)
    (by rw [MComponent.toRankTupleLocal_Qt]
        exact (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n))

/-- **`h_at_i` for the modular sequence:** `profileAt n` is the rank-profile at
    the (unique) position of `u n` in tuple `i`. -/
lemma profileAt_eq_rankProfile (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
      ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos ∧
      profileAt nba σ σs dec w u i hstart hrun hprt n
        = RankTuple.rankProfile ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTupleLocal
            pos := by
  let c := (mRun nba σs dec (mInit nba σ) w n).comps i
  have hmem : u n ∈ c.Qt := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  rw [MComponent.mem_Qt] at hmem
  obtain ⟨pos, hpos⟩ := hmem
  refine ⟨pos, ?_, ?_⟩
  · exact RankTuple.idxOf_eq_some_of_mem (c := c.toRankTupleLocal) hpos
  · unfold profileAt
    exact RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTupleLocal) (u n) _ pos hpos

open LeanNbadet.Determinize.Soundness

/-- **Modular `hmono_step`:** the run's rank-profile is non-increasing in the
    `profileLEk` order along the modular run, given the `finalComp` pipeline
    monotonicity (`step_profile_mono`).  Ports the base `hmono_stepσ`. -/
theorem hmono_step (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k : ℕ) (n : ℕ)
    (hstep_mono : ∀ p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
        u (n + 1) ∈ MComponent.reducedSucc nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) →
        profileLEk k (profileAt nba σ σs dec w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile
            ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTupleLocal p)) :
    profileLEk k (profileAt nba σ σs dec w u i hstart hrun hprt (n + 1))
      (profileAt nba σ σs dec w u i hstart hrun hprt n) := by
  let c := (mRun nba σs dec (mInit nba σ) w n).comps i
  have h_rc_i : u n ∈ c.Qt := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  have h_tr := hrun n
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    profileAt_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have h_pos_i : u n ∈ c.sets pos_n := by
    rw [MComponent.mem_Qt] at h_rc_i
    obtain ⟨j, hj⟩ := h_rc_i
    have h1 := RankTuple.idxOf_eq_some_of_mem (c := c.toRankTupleLocal) hj
    have h2 : j = pos_n := Option.some.inj (h1.symm.trans hidx_n)
    rwa [h2] at hj
  have h_img_pos : u (n + 1) ∈ nba.setImage (c.sets pos_n) (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, h_pos_i, h_tr⟩
  have h_img_qt : u (n + 1) ∈ nba.setImage c.Qt (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n), h_tr⟩
  have h_eq_union : (⋃ j : Fin c.arity, MComponent.reducedSucc nba c j (w n))
      = nba.setImage c.Qt (w n) := MComponent.reducedSucc_union_eq_image nba c (w n)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos_n : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_n : ℕ) < p := by omega
    have h_subset : c.sets pos_n ⊆ c.leftUnion p := by
      intro q hq
      simp only [MComponent.leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_n, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c.sets pos_n) (w n)
        ⊆ nba.setImage (c.leftUnion p) (w n) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    rw [MComponent.reducedSucc] at hp_reduced
    exact absurd (h_img_subset h_img_pos) hp_reduced.2
  have h_step_mono := hstep_mono p hp_reduced
  have hq_p_mem : (c.sets p).Nonempty := by
    rw [MComponent.reducedSucc] at hp_reduced
    obtain ⟨h1, _⟩ := hp_reduced
    rw [LTS.mem_setImage] at h1
    obtain ⟨s, hs, _⟩ := h1
    exact ⟨s, hs⟩
  obtain ⟨q_p, hq_p_mem⟩ := hq_p_mem
  have hq_p_qt : q_p ∈ c.Qt := by
    rw [MComponent.mem_Qt]; exact ⟨p, hq_p_mem⟩
  have h_rc_i' : u n ∈ c.toRankTupleLocal.Qt := by
    rw [MComponent.toRankTupleLocal_Qt]; exact h_rc_i
  have hq_p_qt' : q_p ∈ c.toRankTupleLocal.Qt := by
    rw [MComponent.toRankTupleLocal_Qt]; exact hq_p_qt
  have h_at_q_p : RankTuple.rankProfileOf c.toRankTupleLocal q_p hq_p_qt'
      = RankTuple.rankProfile c.toRankTupleLocal p :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTupleLocal) q_p hq_p_qt' p hq_p_mem
  have h_at_rho : RankTuple.rankProfileOf c.toRankTupleLocal (u n) h_rc_i'
      = RankTuple.rankProfile c.toRankTupleLocal pos_n :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTupleLocal) (u n) h_rc_i' pos_n h_pos_i
  have h_pos_mono : profileLEk k (RankTuple.rankProfile c.toRankTupleLocal p)
      (RankTuple.rankProfile c.toRankTupleLocal pos_n) := by
    have h_mono := RankTuple.profile_monotone c.toRankTupleLocal k h_rc_i' hq_p_qt'
      pos_n h_pos_i p hq_p_mem hp_le
    rwa [h_at_rho, h_at_q_p] at h_mono
  rw [← h_at_n] at h_pos_mono
  exact profileLEk_trans k h_step_mono h_pos_mono

/-- **Modular `hmono`:** iterating `hmono_step`, the run's rank-profile at any
    later time is `profileLEk k`-dominated by its profile at time `N`. -/
theorem hmono (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k N : ℕ)
    (hstep_mono : ∀ n p, u (n + 1) ∈ MComponent.reducedSucc nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) →
        profileLEk k (profileAt nba σ σs dec w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile
            ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTupleLocal p)) :
    ∀ m, profileLEk k (profileAt nba σ σs dec w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs dec w u i hstart hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans k
      (hmono_step nba σ σs dec w u i hstart hrun hprt k (N + m)
        (hstep_mono (N + m))) ih

end MacroState

open LeanNbadet.Determinize.Soundness MacroState

attribute [local instance] Classical.propDecidable

/-- **`mergeNormSlice` is invariant under a set-preserving rank relabel** (the
    spec is transported along the slice equality). -/
lemma mergeNormSlice_map_relabel (nba : NA.Buchi Q Symbol) [Fintype Q] {poolSize : ℕ}
    (c c' : Component Q poolSize) (x : Symbol) (ρ : ℕ → ℕ)
    (h : (prune (step nba c' x)).slice = ((prune (step nba c x)).slice).map (PreEntry.relabel ρ))
    {K : ℕ} (σ : MergeSpec (prune (step nba c x)).slice K)
    (hmono_pr : ∀ a ∈ K :: ((prune (step nba c x)).slice).map (·.r),
      ∀ b ∈ K :: ((prune (step nba c x)).slice).map (·.r), a < b → ρ a < ρ b)
    (hmono_mg : ∀ a ∈ (mergeSlice (prune (step nba c x)).slice σ).map (·.r),
      ∀ b ∈ (mergeSlice (prune (step nba c x)).slice σ).map (·.r), a < b → ρ a < ρ b) :
    mergeNormSlice nba c' x (h.symm ▸ σ.relabel ρ hmono_pr) = mergeNormSlice nba c x σ := by
  unfold mergeNormSlice
  rw [← mergeSlice_transport h.symm (σ.relabel ρ hmono_pr)]
  rw [mergeSlice_relabel σ ρ hmono_pr]
  exact normalize_map_relabel (mergeSlice (prune (step nba c x)).slice σ) ρ hmono_mg

/-- **`hcomp`'s profile is invariant under a set-preserving rank relabel** (the
    `c'`-side spec is passed explicitly with its transport equation). -/
lemma hcomp_map_relabel_profile (nba : NA.Buchi Q Symbol) [Fintype Q] {poolSize : ℕ}
    (c c' : Component Q poolSize) (x : Symbol) (ρ : ℕ → ℕ)
    (h : (prune (step nba c' x)).slice = ((prune (step nba c x)).slice).map (PreEntry.relabel ρ))
    {K : ℕ} (σ : MergeSpec (prune (step nba c x)).slice K)
    (hmono_pr : ∀ a ∈ K :: ((prune (step nba c x)).slice).map (·.r),
      ∀ b ∈ K :: ((prune (step nba c x)).slice).map (·.r), a < b → ρ a < ρ b)
    (hmono_mg : ∀ a ∈ (mergeSlice (prune (step nba c x)).slice σ).map (·.r),
      ∀ b ∈ (mergeSlice (prune (step nba c x)).slice σ).map (·.r), a < b → ρ a < ρ b)
    (σ' : MergeSpec (prune (step nba c' x)).slice (ρ K))
    (hσ' : σ' = h.symm ▸ σ.relabel ρ hmono_pr)
    (q : Q) (hq1 : q ∈ (hcomp nba c' x σ').Qt) (hq2 : q ∈ (hcomp nba c x σ).Qt) :
    (hcomp nba c' x σ').rankProfileOf q hq1
      = (hcomp nba c x σ).rankProfileOf q hq2 := by
  have hMN : mergeNormSlice nba c' x σ' = mergeNormSlice nba c x σ := by
    rw [hσ']; exact mergeNormSlice_map_relabel nba c c' x ρ h σ hmono_pr hmono_mg
  have har : (hcomp nba c' x σ').arity = (hcomp nba c x σ).arity := by
    rw [hcomp_arity_eq, hcomp_arity_eq]; exact congrArg List.length hMN
  have hsets : ∀ i : Fin (hcomp nba c' x σ').arity,
      (hcomp nba c' x σ').sets i = (hcomp nba c x σ).sets (Fin.cast har i) := by
    intro i
    rw [hcomp_sets_eq, hcomp_sets_eq]
    change ((mergeNormSlice nba c' x σ')[i.val]'i.isLt).s
      = ((mergeNormSlice nba c x σ)[(Fin.cast har i).val]'(Fin.cast har i).isLt).s
    exact congrArg PreEntry.s (getElem_congr_coll hMN)
  have hrank : ∀ i : Fin (hcomp nba c' x σ').arity,
      ((hcomp nba c' x σ').rank i).val = ((hcomp nba c x σ).rank (Fin.cast har i)).val := by
    intro i
    rw [hcomp_rank_eq_r, hcomp_rank_eq_r]
    change ((mergeNormSlice nba c' x σ')[i.val]'i.isLt).r
      = ((mergeNormSlice nba c x σ)[(Fin.cast har i).val]'(Fin.cast har i).isLt).r
    exact congrArg PreEntry.r (getElem_congr_coll hMN)
  obtain ⟨i, hi⟩ := (RankTuple.mem_Qt (c := (hcomp nba c' x σ').toRankTuple)).mp hq1
  have hi2 : q ∈ (hcomp nba c x σ).sets (Fin.cast har i) := (hsets i) ▸ hi
  rw [RankTuple.rankProfileOf_eq_of_mem (c := (hcomp nba c' x σ').toRankTuple) q hq1 i hi,
      RankTuple.rankProfileOf_eq_of_mem (c := (hcomp nba c x σ).toRankTuple) q hq2
        (Fin.cast har i) hi2]
  exact RankTuple.rankProfile_cast_eq (hcomp nba c' x σ').toRankTuple
    (hcomp nba c x σ).toRankTuple har hrank i

set_option maxHeartbeats 1000000 in
-- `settledSpec` unifies `MergeSpec` types across the explicit `dec` and the
-- ambient `Classical.propDecidable`; the dependent defeq check needs a higher
-- heartbeat limit.
/-- The settled-tuple merge spec (global spec pulled back to the local slice). -/
noncomputable def settledSpec (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x dec i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x dec)
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b) :
    MergeSpec ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x) (dec := (fun s : Set Q => Classical.propDecidable s.Nonempty))).slice) k := by
  -- `hcomp`'s `prune` uses the ambient `Classical.propDecidable`; since `Decidable`
  -- is a subsingleton we may replace the explicit `dec` by it definitionally.
  let dec0 : ∀ t : Set Q, Decidable t.Nonempty := fun s => Classical.propDecidable s.Nonempty
  have hdec : dec = dec0 := funext fun s => Subsingleton.elim _ _
  subst dec
  exact ((mPruneOf_slice_settled nba s x dec0 i hpos hne hsub hSnew hbig) ▸
    σs.choose (mPruneOf nba s x dec0 i).slice (mK nba s x dec0) (mGreen nba s x dec0) hlen
    ).unrelabel hmono hκ

set_option maxHeartbeats 1000000 in
-- The successor-correspondence defeq check crosses the `dec`/ambient-`Decidable`
-- boundary and the two rank scales; it needs a higher heartbeat limit.
/-- **Clean part of the successor correspondence** (terminal regime): the base
    pipeline's `hcomp` of the local-dense `toComponent` under the pulled-back
    `settledSpec` has the same rank-profile as the modular `finalComp`'s
    local-dense `RankTuple`.  Combined with `hcomp_map_relabel_profile` this is
    `hcomp (toComponentLocal) = toRankTupleLocal (finalComp … i)`. -/
lemma hcomp_toComponent_profile (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x dec i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x dec)
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (q : Q)
    (hq1 : q ∈ (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x dec σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).Qt)
    (hq2 : q ∈ ((finalComp nba s x dec σs i).toRankTupleLocal).Qt) :
    (hcomp nba ((s.comps i).toComponent hpos hne) x
        (settledSpec nba s x dec σs i hpos hne hsub hSnew hbig hlen k hκ hmono)).rankProfileOf
        q hq1
      = ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfileOf q hq2 := by
  -- Specialize to the ambient `Decidable` instance (defeq to it by the subsingleton
  -- of `Decidable _`), so the base `hcomp` pipeline and the modular `finalComp`
  -- live over the same `prune`.
  let dec0 : ∀ t : Set Q, Decidable t.Nonempty := fun s => Classical.propDecidable s.Nonempty
  have hdec : dec = dec0 := funext fun s => Subsingleton.elim _ _
  subst dec
  let c : Component Q s.poolSize := (s.comps i).toComponent hpos hne
  let sl : PreSlice Q := (prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice
  let σl : MergeSpec sl k :=
    settledSpec nba s x dec0 σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  let φ : ℕ → ℕ := fun r => if s.poolSize ≤ r then r + s.offset i else r
  let lm : PreSlice Q := mergeSlice sl σl
  have hmr : mergedSlices nba s x dec0 σs i = lm.map (PreEntry.relabel φ) :=
    mergedSlices_eq_map_relabel nba s x dec0 σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  have hrk : (mergedSlices nba s x dec0 σs i).map (·.r) = (lm.map (·.r)).map φ := by
    rw [hmr, List.map_map, List.map_map]
    apply List.map_congr_left
    intro e _
    rfl
  have hall : ∀ r ∈ (mergedSlices nba s x dec0 σs i).map (·.r),
      r ∈ allRanks nba s x dec0 σs := by
    intro r hr
    rw [allRanks]
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hr⟩
  have hφmem : ∀ a ∈ lm.map (·.r), φ a ∈ allRanks nba s x dec0 σs := by
    intro a ha
    exact hall (φ a) (hrk.symm ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hφmono : ∀ a ∈ lm.map (·.r), ∀ b ∈ lm.map (·.r), a < b → φ a < φ b := by
    intro a ha b hb hab
    exact hmono a (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σl a ha)) b
      (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σl b hb)) hab
  have hnodup_sl : (sl.map (·.r)).Nodup :=
    prune_ranks_nodup (LeanNbadet.Determinize.step nba c x) (step_ranks_nodup_gen nba c x)
  have hnodup : (lm.map (·.r)).Nodup :=
    mergeSlice_ranks_nodup σl (ranks_injective_of_map_nodup hnodup_sl)
  have har_len : (hcomp nba c x σl).arity = lm.length := by
    rw [hcomp_arity_eq, mergeNormSlice, normalize_length]
  have har : (hcomp nba c x σl).arity
      = (mergedSlices nba s x dec0 σs i).length := by
    rw [har_len, hmr, List.length_map]
  have hsets : ∀ i' : Fin (hcomp nba c x σl).arity,
      (hcomp nba c x σl).sets i'
        = ((finalComp nba s x dec0 σs i).toRankTupleLocal).sets (Fin.cast har i') := by
    intro i'
    have hi' : (i' : ℕ) < lm.length := by rw [← har_len]; exact i'.isLt
    have hiN : (i' : ℕ) < (normalize lm).length := by rw [normalize_length]; exact hi'
    change ((normalize lm)[(i' : ℕ)]'hiN).s
      = ((mergedSlices nba s x dec0 σs i)[(i' : ℕ)]'(Fin.cast har i').isLt).s
    rw [getElem_congr_coll hmr, List.getElem_map, PreEntry.relabel_s,
      normalize_get_s lm (i' : ℕ) hi']
  have hrank : ∀ i' : Fin (hcomp nba c x σl).arity,
      ((hcomp nba c x σl).rank i').val
        = (((finalComp nba s x dec0 σs i).toRankTupleLocal).rank (Fin.cast har i')).val := by
    intro i'
    have hi' : (i' : ℕ) < lm.length := by rw [← har_len]; exact i'.isLt
    have hiN : (i' : ℕ) < (normalize lm).length := by rw [normalize_length]; exact hi'
    have hL : ((hcomp nba c x σl).rank i').val
        = rankShift (lm.map (·.r)) ((lm[(i' : ℕ)]'hi').r) := by
      change ((normalize lm)[(i' : ℕ)]'hiN).r = _
      exact (rankShift_map_eq_normalize lm hnodup (i' : ℕ) hi').symm
    have hlist : ((lm.map (PreEntry.relabel φ)).map
          (fun e => rankShift (allRanks nba s x dec0 σs) e.r))
        = (lm.map (·.r)).map (fun r => rankShift (allRanks nba s x dec0 σs) (φ r)) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro e _
      rfl
    have hget : ((mergedSlices nba s x dec0 σs i).get (Fin.cast har i')).r
        = φ ((lm[(i' : ℕ)]'hi').r) := by
      change ((mergedSlices nba s x dec0 σs i)[(i' : ℕ)]'(Fin.cast har i').isLt).r
        = φ ((lm[(i' : ℕ)]'hi').r)
      rw [getElem_congr_coll hmr, List.getElem_map, PreEntry.relabel_r]
    have hR : (((finalComp nba s x dec0 σs i).toRankTupleLocal).rank (Fin.cast har i')).val
        = rankShift ((lm.map (·.r)).map (fun r => rankShift (allRanks nba s x dec0 σs) (φ r)))
            ((fun r => rankShift (allRanks nba s x dec0 σs) (φ r))
              ((lm[(i' : ℕ)]'hi').r)) := by
      change rankShift ((finalComp nba s x dec0 σs i).toPreSlice.map (·.r))
          (rankShift (allRanks nba s x dec0 σs)
            ((mergedSlices nba s x dec0 σs i).get (Fin.cast har i')).r)
        = rankShift ((lm.map (·.r)).map (fun r => rankShift (allRanks nba s x dec0 σs) (φ r)))
            ((fun r => rankShift (allRanks nba s x dec0 σs) (φ r))
              ((lm[(i' : ℕ)]'hi').r))
      rw [finalComp_toPreSlice_ranks, hget, hmr, hlist]
    rw [hL, hR]
    exact (rankShift_map_of_monoOn (l := lm.map (·.r))
      (φ := fun r => rankShift (allRanks nba s x dec0 σs) (φ r)) (r := (lm[(i' : ℕ)]'hi').r)
      (List.mem_map.mpr ⟨_, List.getElem_mem hi', rfl⟩)
      (fun a ha b hb hab =>
        rankShift_lt_of_lt_of_mem (hφmem a ha) (hφmono a ha b hb hab))
      (fun a ha b hb hlt => by
        by_contra hnab
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hnab) with hba | heq
        · exact absurd (rankShift_lt_of_lt_of_mem (hφmem b hb) (hφmono b hb a ha hba))
            (not_lt.mpr (le_of_lt hlt))
        · subst heq; exact absurd hlt (lt_irrefl _))).symm
  exact RankTuple.rankProfileOf_cast_eq (hcomp nba c x σl).toRankTuple
    ((finalComp nba s x dec0 σs i).toRankTupleLocal) har hsets hrank q hq1 hq2

/-- The **local-densification relabel** of a component: global-dense ranks are
    re-densified (`rankShift`), while ranks `≥ poolSize` (the fresh `step` ranks)
    are fixed. -/
noncomputable def localDenseRelabel {poolSize : ℕ} {Q : Type*} (c : Component Q poolSize) :
    ℕ → ℕ :=
  fun r => if r < poolSize then rankShift (List.ofFn fun j : Fin c.arity => (c.rank j : ℕ)) r
    else r

/-- The local-densification relabel fixes the fresh `step` ranks and is strictly
    increasing on the ranks produced by the base `step`. -/
lemma step_rank_localRelabel_lt (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {a b : ℕ}
    (ha : a ∈ (LeanNbadet.Determinize.step nba c x).map (·.r))
    (hb : b ∈ (LeanNbadet.Determinize.step nba c x).map (·.r)) (hab : a < b) :
    localDenseRelabel c a < localDenseRelabel c b := by
  classical
  unfold localDenseRelabel
  have key : ∀ {r : ℕ}, r ∈ (LeanNbadet.Determinize.step nba c x).map (·.r) →
      (∃ p : Fin c.arity, r = poolSize + (p : ℕ))
        ∨ (∃ p : Fin c.arity, r = (c.rank p : ℕ)) := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rcases step_entry_shape nba c x e he with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  have harity : c.arity ≤ poolSize := by
    simpa using Fintype.card_le_of_injective c.rank c.rank_injective
  have hmem : ∀ p : Fin c.arity,
      (c.rank p : ℕ) ∈ List.ofFn fun j : Fin c.arity => (c.rank j : ℕ) :=
    fun p => List.mem_ofFn.mpr ⟨p, rfl⟩
  obtain ⟨p, hap⟩ | ⟨p, hap⟩ := key ha <;> obtain ⟨q, hbq⟩ | ⟨q, hbq⟩ := key hb
  · rw [hap, hbq] at hab ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · rw [hap, hbq] at hab
    have := (c.rank q).isLt
    omega
  · rw [hap, hbq]
    rw [ite_eq_left (by have := (c.rank p).isLt; omega), ite_eq_right (by omega)]
    have h1 : rankShift (List.ofFn fun j : Fin c.arity => (c.rank j : ℕ)) ((c.rank p : ℕ))
        < c.arity := by
      simpa only [List.length_ofFn] using rankShift_lt_length (hmem p)
    omega
  · rw [hap, hbq] at hab ⊢
    rw [ite_eq_left (by have := (c.rank p).isLt; omega),
      ite_eq_left (by have := (c.rank q).isLt; omega)]
    exact rankShift_lt_of_lt_of_mem (hmem p) hab

/-- The local-densification relabel is strictly increasing on `k ::` the pruned
    step ranks whenever `k` is itself a step rank (in the terminal regime `k` is
    the pre-image of the global dominating rank). -/
lemma localDenseRelabel_lt_of_mem_step (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    [Fintype Q] (c : Component Q poolSize) (x : Symbol) {k : ℕ}
    (hk : k ∈ (LeanNbadet.Determinize.step nba c x).map (·.r)) :
    ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba c x)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba c x)).slice).map (·.r),
        a < b → localDenseRelabel c a < localDenseRelabel c b := by
  intro a ha b hb hab
  refine step_rank_localRelabel_lt nba c x ?_ ?_ hab
  · rcases List.mem_cons.mp ha with rfl | ha'
    · exact hk
    · exact prune_slice_ranks_subset (LeanNbadet.Determinize.step nba c x) a ha'
  · rcases List.mem_cons.mp hb with rfl | hb'
    · exact hk
    · exact prune_slice_ranks_subset (LeanNbadet.Determinize.step nba c x) b hb'

set_option maxHeartbeats 1000000 in
-- `step_map_relabel` and `prune_slice_relabel` meet at the local/global rank
-- scales; the dependent defeq check needs a higher heartbeat limit.
/-- **Step/prune slice relabel** between the global-dense `toComponent` and the
    local-dense `toComponentLocal`: the pruned base-step slice of the local view is
    the global one with ranks re-densified by `localDenseRelabel`. -/
lemma prune_slice_relabel_step (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponentLocal hpos hne) x)).slice
      = ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)).slice).map
          (PreEntry.relabel (localDenseRelabel ((s.comps i).toComponent hpos hne))) := by
  let m := s.comps i
  let c : Component Q s.poolSize := m.toComponent hpos hne
  let c' : Component Q s.poolSize := m.toComponentLocal hpos hne
  have hlist : m.toPreSlice.map (·.r) = List.ofFn fun j : Fin c.arity => (c.rank j : ℕ) := by
    rw [MComponent.toPreSlice, List.map_ofFn]
    rfl
  have har : c.arity = c'.arity := rfl
  have hsets : ∀ j : Fin c.arity, c'.sets (Fin.cast har j) = c.sets j := by
    intro j
    change m.sets (Fin.cast har j) = m.sets j
    congr 1
  have hrank : ∀ j : Fin c.arity, (c'.rank (Fin.cast har j)).val
      = localDenseRelabel c (c.rank j).val := by
    intro j
    have hval : (c'.rank (Fin.cast har j)).val
        = rankShift (m.toPreSlice.map (·.r)) ((m.rank j).val) := rfl
    rw [hval]
    unfold localDenseRelabel
    rw [ite_eq_left (by exact (m.rank j).isLt), ← hlist]
    rfl
  have hfresh : ∀ n, localDenseRelabel c (s.poolSize + n) = s.poolSize + n := by
    intro n
    unfold localDenseRelabel
    rw [ite_eq_right (by omega)]
  have hstep : LeanNbadet.Determinize.step nba c' x
      = (LeanNbadet.Determinize.step nba c x).map
          (PreEntry.relabel (localDenseRelabel c)) :=
    step_map_relabel nba c c' x (localDenseRelabel c) har hsets hrank hfresh
  rw [show m.toComponentLocal hpos hne = c' from rfl,
    show m.toComponent hpos hne = c from rfl, hstep]
  exact prune_slice_relabel (LeanNbadet.Determinize.step nba c x) (localDenseRelabel c)
    (fun a ha b hb hab => step_rank_localRelabel_lt nba c x ha hb hab)

/-- **`hcomp`'s tracked set is invariant under a merge-normalized-slice equality**
    (the sets only change by the rank relabel, which preserves `.s`). -/
lemma hcomp_Qt_eq_of_mergeNormSlice_eq {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    [Fintype Q] (c c' : Component Q poolSize) (x : Symbol) {t t' : ℕ}
    (σ : MergeSpec (prune (LeanNbadet.Determinize.step nba c x)).slice t)
    (σ' : MergeSpec (prune (LeanNbadet.Determinize.step nba c' x)).slice t')
    (hMN : mergeNormSlice nba c' x σ' = mergeNormSlice nba c x σ) :
    (hcomp nba c' x σ').Qt = (hcomp nba c x σ).Qt := by
  have har : (hcomp nba c' x σ').arity = (hcomp nba c x σ).arity := by
    rw [hcomp_arity_eq, hcomp_arity_eq]
    exact congrArg List.length hMN
  have hsets : ∀ i : Fin (hcomp nba c' x σ').arity,
      (hcomp nba c' x σ').sets i = (hcomp nba c x σ).sets (Fin.cast har i) := by
    intro i
    rw [hcomp_sets_eq, hcomp_sets_eq]
    change ((mergeNormSlice nba c' x σ')[i.val]'i.isLt).s
      = ((mergeNormSlice nba c x σ)[(Fin.cast har i).val]'(Fin.cast har i).isLt).s
    exact congrArg PreEntry.s (getElem_congr_coll hMN)
  ext q
  simp only [RankTuple.Qt, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast har i, (hsets i) ▸ hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨Fin.cast har.symm i, ?_⟩
    have hidx : (Fin.cast har (Fin.cast har.symm i) : Fin (hcomp nba c x σ).arity) = i := by
      simp only [Fin.cast_cast, Fin.cast_eq_self]
    rw [hsets (Fin.cast har.symm i), hidx]
    exact hi

set_option maxHeartbeats 1000000 in
-- Pulling `settledSpec` back along `localDenseRelabel` crosses the
-- `dec`/ambient-`Decidable` boundary; the defeq check needs a higher limit.
/-- The `settledSpec`, pulled back along `localDenseRelabel` to the local-dense
    `toComponentLocal` base-step slice. -/
noncomputable def settledSpecLocal (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x dec i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x dec)
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hρ : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := (fun s : Set Q => Classical.propDecidable s.Nonempty))).slice).map
          (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := (fun s : Set Q => Classical.propDecidable s.Nonempty))).slice).map
          (·.r), a < b →
      localDenseRelabel ((s.comps i).toComponent hpos hne) a
        < localDenseRelabel ((s.comps i).toComponent hpos hne) b) :
    MergeSpec ((prune (LeanNbadet.Determinize.step nba
        ((s.comps i).toComponentLocal hpos hne) x)
        (dec := (fun s : Set Q => Classical.propDecidable s.Nonempty))).slice)
      (localDenseRelabel ((s.comps i).toComponent hpos hne) k) :=
  (prune_slice_relabel_step nba s x i hpos hne).symm ▸
    (settledSpec nba s x dec σs i hpos hne hsub hSnew hbig hlen k hκ hmono).relabel
      (localDenseRelabel ((s.comps i).toComponent hpos hne)) hρ

set_option maxHeartbeats 1000000 in
-- The combination crosses the `dec`/ambient-`Decidable` boundary and both rank
-- scales; the dependent defeq check needs a higher heartbeat limit.
/-- **Successor correspondence (full):** for a settled tuple `i`, the base
    pipeline's `hcomp` of the local-dense `toComponentLocal` under the pulled-back
    `settledSpecLocal` has the same rank-profile as the modular `finalComp`'s
    local-dense `RankTuple`.  Chaining `hcomp_map_relabel_profile` (local↔global)
    with `hcomp_toComponent_profile` (global↔modular). -/
lemma hcomp_toComponentLocal_profile (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i)
    (hlen : 0 < (mPruneOf nba s x dec i).slice.length)
    (k : ℕ) (hκ : (fun r => if s.poolSize ≤ r then r + s.offset i else r) k
      = mK nba s x dec)
    (hmono : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := dec)).slice).map (·.r), a < b →
      (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
        < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b)
    (hρ : ∀ a ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := (fun s : Set Q => Classical.propDecidable s.Nonempty))).slice).map
          (·.r),
      ∀ b ∈ k :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent
        hpos hne) x) (dec := (fun s : Set Q => Classical.propDecidable s.Nonempty))).slice).map
          (·.r), a < b →
      localDenseRelabel ((s.comps i).toComponent hpos hne) a
        < localDenseRelabel ((s.comps i).toComponent hpos hne) b)
    (q : Q)
    (hq1 : q ∈ (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocal nba s x dec σs i hpos hne hsub hSnew hbig hlen k hκ hmono hρ)).Qt)
    (hq2 : q ∈ ((finalComp nba s x dec σs i).toRankTupleLocal).Qt) :
    (hcomp nba ((s.comps i).toComponentLocal hpos hne) x
        (settledSpecLocal nba s x dec σs i hpos hne hsub hSnew hbig hlen k hκ hmono hρ)
        ).rankProfileOf q hq1
      = ((finalComp nba s x dec σs i).toRankTupleLocal).rankProfileOf q hq2 := by
  let dec0 : ∀ t : Set Q, Decidable t.Nonempty := fun s => Classical.propDecidable s.Nonempty
  have hdec : dec = dec0 := funext fun s => Subsingleton.elim _ _
  subst dec
  let c : Component Q s.poolSize := (s.comps i).toComponent hpos hne
  let c' : Component Q s.poolSize := (s.comps i).toComponentLocal hpos hne
  let ρ : ℕ → ℕ := localDenseRelabel c
  let σ : MergeSpec ((prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice) k :=
    settledSpec nba s x dec0 σs i hpos hne hsub hSnew hbig hlen k hκ hmono
  let σ' : MergeSpec ((prune (LeanNbadet.Determinize.step nba c' x) (dec := dec0)).slice) (ρ k) :=
    settledSpecLocal nba s x dec0 σs i hpos hne hsub hSnew hbig hlen k hκ hmono hρ
  have h : ((prune (LeanNbadet.Determinize.step nba c' x) (dec := dec0)).slice)
      = ((prune (LeanNbadet.Determinize.step nba c x) (dec := dec0)).slice).map
          (PreEntry.relabel ρ) :=
    prune_slice_relabel_step nba s x i hpos hne
  have hσ' : σ' = h.symm ▸ σ.relabel ρ hρ := rfl
  have hρmg : ∀ a ∈ (mergeSlice ((prune (LeanNbadet.Determinize.step nba c x)
          (dec := dec0)).slice) σ).map (·.r),
      ∀ b ∈ (mergeSlice ((prune (LeanNbadet.Determinize.step nba c x)
          (dec := dec0)).slice) σ).map (·.r), a < b → ρ a < ρ b := by
    intro a ha b hb hab
    exact hρ a (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σ a ha)) b
      (List.mem_cons_of_mem _ (mergeSlice_ranks_subset σ b hb)) hab
  have hMN : mergeNormSlice nba c' x σ' = mergeNormSlice nba c x σ := by
    rw [hσ']
    exact mergeNormSlice_map_relabel nba c c' x ρ h σ hρ hρmg
  have hqMid : q ∈ (hcomp nba c x σ).Qt :=
    (hcomp_Qt_eq_of_mergeNormSlice_eq nba c c' x σ σ' hMN) ▸ hq1
  exact (hcomp_map_relabel_profile nba c c' x ρ h σ hρ hρmg σ' hσ' q hq1 hqMid).trans
    (hcomp_toComponent_profile nba s x dec0 σs i hpos hne hsub hSnew hbig hlen k hκ hmono
      q hqMid hq2)

end LeanNbadet.Determinize
