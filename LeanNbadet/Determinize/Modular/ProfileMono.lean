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
        x) (dec := dec)).slice) k :=
  ((mPruneOf_slice_settled nba s x dec i hpos hne hsub hSnew hbig) ▸
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hlen
    ).unrelabel hmono hκ

end LeanNbadet.Determinize
