/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.EventFrom
public import Cslib.Foundations.Semantics.LTS.Total

/-!
# Eventual pool domination from the stabilized run profile

This file derives the thesis Step-3 fact that the rank pool along the terminal
tuple of an accepting run is eventually at least the minimal infinitely-often
dominating rank `k` (`det:1441–1536`).  The pool comparison is an internal
proof device: the final capstone `accepts_mDPA_of_eventual_mK` has no pool
hypothesis and discharges `accepts_mDPA_of_pool`'s `hpool` from the stabilized
global profile.

The argument has three layers, all at the arbitrary-start scale of
`Language.mRun`:

1. `step_profile_mono_succ_from_mK`: one-step `k`-cut monotonicity using only
   the event bound `k ≤ mK`.  If a position has rank `≥ k` the pool is already
   `≥ k`, which supplies the rank density below `k` needed by the `≥ k` seam;
   positions of rank `< k` use only the `domRank` bound.
2. `profileAtGlobalFrom_stabilizes_mK` / `mRun_kcutLast_ge_k_eventually_from`:
   the thesis Steps 2 and 3/4.  A late step with `poolSize < k` is handled at
   the smaller profile level `poolSize`, so no global density below `k` is
   assumed.
3. `mRun_poolSize_ge_k_eventually_from`: `kcutLast ≥ k` is a state rank, hence
   strictly below `poolSize`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}

/-- **Longer profiles are better:** if `x` is a proper prefix of `y`, then `y`
    is strictly `profileLT`-smaller than `x` (the common prefix is `x` and `y`
    is longer). -/
lemma profileLT_of_prefix {x y : List ℕ} (h : x <+: y) (hne : x ≠ y) :
    profileLT y x := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ [] := by
    intro hnil
    exact hne (by rw [hnil, List.append_nil])
  unfold profileLT
  have hmin : min (x ++ t).length x.length = x.length := by
    rw [List.length_append]
    omega
  rw [hmin]
  right
  refine ⟨by simp, ?_⟩
  rw [List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff_ne_nil.mpr ht)

/-- **Cut-level monotonicity transfer:** if the second profile is entirely below
    `pool ≤ k`, then `pool`-cut ordering implies `k`-cut ordering.  The `pool`-cut
    of `b` is `b` itself, and `k`-cuts are prefix extensions of `pool`-cuts. -/
lemma profileLEk_of_forall_lt_of_le {pool k : ℕ} (hpk : pool ≤ k) {a b : List ℕ}
    (hb : ∀ x ∈ b, x < pool) (h : profileLEk pool a b) : profileLEk k a b := by
  have hbpool : kcut pool b = b := kcut_of_all_lt hb
  have hbk : kcut k b = b := kcut_of_all_lt (fun x hx => lt_of_lt_of_le (hb x hx) hpk)
  have hpre : kcut pool a <+: kcut k a := kcut_prefix_of_le pool k a hpk
  change profileLT (kcut k a) (kcut k b) ∨ kcut k a = kcut k b
  rw [hbk]
  rcases h with hlt | heq
  · rw [hbpool] at hlt
    by_cases hxy : kcut pool a = kcut k a
    · rw [← hxy]
      exact Or.inl hlt
    · exact Or.inl (profileLT_trans (profileLT_of_prefix hpre hxy) hlt)
  · rw [hbpool] at heq
    by_cases hxy : kcut pool a = kcut k a
    · exact Or.inr (hxy.symm.trans heq)
    · exact Or.inl (by rw [← heq]; exact profileLT_of_prefix hpre hxy)

/-- **Arbitrary-start pool cardinality bound:** from step `1` on, the rank pool
    of the modular run is at most `|Q|`. -/
lemma mRun_poolSize_le_card_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) :
    (mRun nba σs dec s0 w n).poolSize ≤ Fintype.card Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact mTransition_poolSize_le_card nba _ (w m) dec σs

/-- **Arbitrary-start component arity bound:** from step `1` on, every tuple of
    the modular run has at most `|Q|` positions. -/
lemma mRun_arity_le_card_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (i : Fin σ.m) {n : ℕ} (hn : 0 < n) :
    ((mRun nba σs dec s0 w n).comps i).arity ≤ Fintype.card Q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact finalComp_arity_le_card nba _ (w m) dec σs i

/-- **Dominating-rank floor from the event bound and the pool:** if `K ≤ mK` and
    `K ≤ poolSize ≤ |Q|`, then tuple `i`'s dominating rank is at least `K`.
    Either the tuple has an active rank (an event, hence `≥ mK ≥ K`) or its
    dominating rank is the sentinel `2|Q|+1 > |Q| ≥ K`. -/
lemma mPruneOf_domRank_ge_of_hk [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {K : ℕ}
    (hk : K ≤ mK nba s x dec) (hle : K ≤ s.poolSize)
    (hcard : s.poolSize ≤ Fintype.card Q) :
    K ≤ (mPruneOf nba s x dec i).domRank := by
  by_cases hA : pruneA ((mReloc nba s x).comps i).toPreSlice = []
  · have hdr : (mPruneOf nba s x dec i).domRank = 2 * Fintype.card Q + 1 := by
      change (prune ((mReloc nba s x).comps i).toPreSlice).domRank = _
      rw [prune_domRank', hA]
      rfl
    rw [hdr]
    omega
  · exact le_trans hk (mK_le_mPruneOf_domRank nba s x dec i hA)

/-- **One-step `k`-cut monotonicity from the event bound only:** the rank
    density below `k` required by the `≥ k` seam is derived internally from
    `k ≤ mK`.  A position of rank `≥ k` already forces `k ≤ poolSize < stepPool
    + σ.m`, so `allRanks` is dense below `k`; positions of rank `< k` need only
    the tuple's `domRank` floor. -/
lemma step_profile_mono_succ_from_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ) (hn : 0 < n)
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec s0 w n) (w n) dec i).domRank)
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
  · have hge : k ≤ (((mRun nba σs dec s0 w n).comps i).rank p : ℕ) :=
      Nat.le_of_not_lt hpk
    have hdense : ∀ v : ℕ, v < k →
        v ∈ allRanks nba (mRun nba σs dec s0 w n) (w n) dec σs := by
      apply allRanks_dense_below_of_mK_from nba σ σs w s0 hn _ hk
      have hrankpool : (((mRun nba σs dec s0 w n).comps i).rank p : ℕ)
          < (mRun nba σs dec s0 w n).poolSize :=
        (((mRun nba σs dec s0 w n).comps i).rank p).isLt
      have hsp : (mRun nba σs dec s0 w n).poolSize ≤ (mRun nba σs dec s0 w n).stepPool := by
        rw [MacroState.stepPool]
        omega
      have hmpos : 0 < σ.m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    exact step_profile_mono_succ_from_of_rank_ge nba σ σs dec s0 w u i hQs hinit
      hrun hprt n k hk kdom hdense dlt p hge hu

/-- **Per-step `k`-cut monotonicity from the event bound:** at a step with
    `poolSize ≥ k` the level-`k` seam applies directly; at a step with
    `poolSize < k` the profile is compared at the smaller level `poolSize`
    (where density and the `domRank` floor are automatic) and the comparison is
    transferred back to level `k`. -/
lemma hmono_step_from_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ) (hn : 0 < n)
    (hk : k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec) :
    profileLEk k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
  by_cases hpool : k ≤ (mRun nba σs dec s0 w n).poolSize
  · exact hmono_step_global_from nba σ σs dec s0 w u i hQs hinit hrun hprt k n
      (fun p hp => step_profile_mono_succ_from_mK nba σ σs dec s0 w u i hQs hinit
        hrun hprt n k hn hk
        (mPruneOf_domRank_ge_of_hk nba σ _ _ dec i hk hpool
          (mRun_poolSize_le_card_from nba σ σs dec s0 w hn))
        (mRunDltFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) p hp)
  · have hlt : (mRun nba σs dec s0 w n).poolSize < k := Nat.lt_of_not_ge hpool
    have hk' : (mRun nba σs dec s0 w n).poolSize
        ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec :=
      le_of_lt (lt_of_lt_of_le hlt hk)
    have hstep' : profileLEk (mRun nba σs dec s0 w n).poolSize
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) :=
      hmono_step_global_from nba σ σs dec s0 w u i hQs hinit hrun hprt
        (mRun nba σs dec s0 w n).poolSize n
        (fun p hp => step_profile_mono_succ_from_mK nba σ σs dec s0 w u i hQs hinit
          hrun hprt n (mRun nba σs dec s0 w n).poolSize hn hk'
          (mPruneOf_domRank_ge_of_hk nba σ _ _ dec i hk' le_rfl
            (mRun_poolSize_le_card_from nba σ σs dec s0 w hn))
          (mRunDltFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) p hp)
    obtain ⟨pos, _hidx, hprof⟩ :=
      profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt n
    refine profileLEk_of_forall_lt_of_le (Nat.le_of_lt hlt) ?_ hstep'
    rw [hprof]
    exact RankTuple.rankProfile_elements_lt_poolSize
      ((mRun nba σs dec s0 w n).comps i).toRankTuple pos

/-- **Arbitrary-start profile stabilization (thesis Step 2) from the event
    bound:** the `k`-cut of the global run profile eventually stops changing.
    Only `k ≤ mK` is needed; no density or pool hypothesis. -/
theorem profileAtGlobalFrom_stabilizes_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) :=
  profileAtGlobalFrom_stabilizes nba σ σs dec s0 w u i hQs hinit hrun hprt k M
    (fun n hn => hmono_step_from_mK nba σ σs dec s0 w u i hQs hinit hrun hprt
      n k (by omega) (hk n hn))

/-- **Thesis Steps 3/4 (faithful, no pool hypothesis):** after the `k`-cut of
    the global run profile stabilizes, its boundary rank is at least `k`.  If
    the boundary dropped below `k`, the whole profile would be `< k` and hence
    constant; at an accepting left visit the run successor moves into a fresh
    left-child group strictly left of its transported parent profile, so the
    profile strictly improves (`profileLT`) — contradicting constancy. -/
theorem mRun_kcutLast_ge_k_from_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ) (hi₀ : 1 ≤ i₀)
    (hstable : ∀ n ≥ i₀,
      profileEqk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (hk : ∀ n ≥ i₀, k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ n ≥ i₀, k ≤ kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
  intro n hn
  by_contra hcontra
  have hlt : kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) < k :=
    Nat.lt_of_not_ge hcontra
  have hall : ∀ v ∈ profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n,
      v < k := by
    intro v hv
    by_contra hvk
    exact absurd (kcutLast_ge_of_exists_ge ⟨v, hv, Nat.le_of_not_lt hvk⟩)
      (Nat.not_le.mpr hlt)
  have hconst : ∀ j ≥ n,
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j
        = profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hn hj'
      have hm : kcutLast k
          (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j') < k := by
        rw [ih]
        exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt (hstable j' hj'_i₀) hm
      rw [← hthis, ih]
  have hvis := mRun_visits_leftChild_inf_from nba σ σs dec s0 w u i hQs hinit hrun
    hprt hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨j, hj_ge, p, hj_lc⟩ := hvis n
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hn hj_ge
  have hj_pos : 0 < j := Nat.lt_of_lt_of_le (by omega) hj_ge
  have huW : u (j + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec s0 w j) (w j)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (j + 1))
  obtain ⟨pos_j, hidx_j, hprof_j⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt j
  have hPj : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j
      = RankTuple.rankProfile
        ((mRun nba σs dec s0 w j).comps i).toRankTuple pos_j := hprof_j
  have hall_j : ∀ v ∈ profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j,
      v < k := by
    rw [hconst j hj_ge]
    exact hall
  have hrank_mem : (((mRun nba σs dec s0 w j).comps i).rank pos_j : ℕ)
      ∈ profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j := by
    rw [hPj]
    have hl := RankTuple.rankProfile_last
      ((mRun nba σs dec s0 w j).comps i).toRankTuple pos_j
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hys]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hqk : (((mRun nba σs dec s0 w j).comps i).rank pos_j : ℕ) < k :=
    hall_j _ hrank_mem
  have h_qj : u j ∈ ((mRun nba σs dec s0 w j).comps i).Qt :=
    (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 j i (hprt j)
  have h_pos_j : u j ∈ ((mRun nba σs dec s0 w j).comps i).sets pos_j := by
    rw [MComponent.mem_Qt] at h_qj
    obtain ⟨j', hj'⟩ := h_qj
    have h1 := RankTuple.idxOf_eq_some_of_mem
      (c := ((mRun nba σs dec s0 w j).comps i).toRankTuple) hj'
    have h2 : j' = pos_j := Option.some.inj (h1.symm.trans hidx_j)
    rwa [h2] at hj'
  have h_img_pos : u (j + 1)
      ∈ nba.setImage (((mRun nba σs dec s0 w j).comps i).sets pos_j) (w j) := by
    rw [LTS.mem_setImage]
    exact ⟨u j, h_pos_j, hrun j⟩
  have hp_le : (p : ℕ) ≤ (pos_j : ℕ) := by
    by_contra hnot
    have hp_gt : (pos_j : ℕ) < (p : ℕ) := by omega
    have h_subset : ((mRun nba σs dec s0 w j).comps i).sets pos_j
        ⊆ ((mRun nba σs dec s0 w j).comps i).leftUnion p := by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨pos_j, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage (((mRun nba σs dec s0 w j).comps i).sets pos_j) (w j)
        ⊆ nba.setImage (((mRun nba σs dec s0 w j).comps i).leftUnion p) (w j) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    exact absurd (h_img_sub h_img_pos) hj_lc.1.2
  have hne_p : (MComponent.leftChild nba
      ((mRun nba σs dec s0 w j).comps i) p (w j)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec s0 w j) (w j)).comps i).Nonempty :=
    ⟨u (j + 1), hj_lc, huW⟩
  have hq_mem : u (j + 1) ∈
      (finalComp nba (mRun nba σs dec s0 w j) (w j) dec σs i).sets
        (mlpsiF nba (mRun nba σs dec s0 w j) (w j) dec σs i p hne_p) :=
    mlpsiF_subset nba (mRun nba σs dec s0 w j) (w j) dec σs i p hne_p
      ⟨hj_lc, huW⟩
  obtain ⟨h', heq'⟩ :=
    profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i hQs hinit hrun hprt j
  have hprof_j1 : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (j + 1)
      = RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec s0 w j) (w j) dec σs i).toRankTuple
        (mlpsiF nba (mRun nba σs dec s0 w j) (w j) dec σs i p hne_p) :=
    heq'.trans
      (RankTuple.rankProfileOf_eq_of_mem
        (c := (finalComp nba (mRun nba σs dec s0 w j) (w j) dec σs i).toRankTuple)
        (u (j + 1)) h'
        (mlpsiF nba (mRun nba σs dec s0 w j) (w j) dec σs i p hne_p) hq_mem)
  have hk' : (((mRun nba σs dec s0 w j).comps i).rank pos_j : ℕ) + 1
      ≤ mK nba (mRun nba σs dec s0 w j) (w j) dec :=
    le_trans (Nat.succ_le_of_lt hqk) (hk j hj_i₀)
  have hle' : (((mRun nba σs dec s0 w j).comps i).rank pos_j : ℕ) + 1
      ≤ (mRun nba σs dec s0 w j).poolSize :=
    Nat.succ_le_of_lt (((mRun nba σs dec s0 w j).comps i).rank pos_j).isLt
  have kdom' : (((mRun nba σs dec s0 w j).comps i).rank pos_j : ℕ) + 1
      ≤ (mPruneOf nba (mRun nba σs dec s0 w j) (w j) dec i).domRank :=
    mPruneOf_domRank_ge_of_hk nba σ _ _ dec i hk' hle'
      (mRun_poolSize_le_card_from nba σ σs dec s0 w hj_pos)
  have hdense' : ∀ v : ℕ, v < (((mRun nba σs dec s0 w j).comps i).rank pos_j : ℕ) + 1 →
      v ∈ allRanks nba (mRun nba σs dec s0 w j) (w j) dec σs := by
    apply allRanks_dense_below_of_mK_from nba σ σs w s0 hj_pos _ hk'
    have hsp : (mRun nba σs dec s0 w j).poolSize
        ≤ (mRun nba σs dec s0 w j).stepPool := by
      rw [MacroState.stepPool]
      omega
    have hmpos : 0 < σ.m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    omega
  have htransport : RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec s0 w j) (w j) dec σs i).toRankTuple
        (mhpsiFOr nba (mRun nba σs dec s0 w j) (w j) dec σs i
          (mRunDltFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j) pos_j)
      = profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j :=
    (mhpsiFOr_rankProfile_eq nba (mRun nba σs dec s0 w j) (w j) dec σs i
      hk' kdom' hdense'
      (mRunDltFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j) pos_j
      (Nat.lt_succ_self _)).trans hprof_j.symm
  have hplt := mRun_left_visit_profileLT nba σ σs dec
    (mRun nba σs dec s0 w j) (w j) i hk' kdom'
    (mRunDltFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j)
    p pos_j hp_le (Nat.lt_succ_self _) hne_p
  rw [← hprof_j1, htransport] at hplt
  have heq : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j
      = profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (j + 1) :=
    (hconst j hj_ge).trans (hconst (j + 1) (by omega)).symm
  rw [heq] at hplt
  exact profileLT_irrefl _ hplt

/-- The boundary rank `kcutLast k p` is an element of the nonempty profile
    `p` (it is the last element of the `k`-cut, which is a sublist of `p`). -/
lemma kcutLast_mem_self {k : ℕ} {p : List ℕ} (hp : p ≠ []) :
    kcutLast k p ∈ p := by
  have hcut_ne : kcut k p ≠ [] := kcut_ne_nil_of_ne_nil hp
  have hlast : kcutLast k p = (kcut k p).getLast hcut_ne := by
    unfold kcutLast
    rw [List.getLast?_eq_some_getLast hcut_ne]
    rfl
  rw [hlast]
  exact kcut_subset_self k p _ (List.getLast_mem _)

/-- **Eventual pool domination (thesis Step 3 conclusion), no pool input:** if
    the minimal event rank `k` is eventually dominated (`k ≤ mK`) along the run,
    then the rank pool of the terminal tuple's run is eventually at least `k`.
    The boundary rank supplied by Steps 2–4 is a state rank, hence strictly
    below the pool. -/
theorem mRun_poolSize_ge_k_eventually_from [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec s0 w n) (w n) dec)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ N, ∀ n ≥ N, k ≤ (mRun nba σs dec s0 w n).poolSize := by
  obtain ⟨i₁, hstab⟩ := profileAtGlobalFrom_stabilizes_mK nba σ σs dec s0 w u i
    hQs hinit hrun hprt k M hM hk
  refine ⟨max i₁ M, fun n hn => ?_⟩
  have hi₀ : 1 ≤ max i₁ M := le_trans hM (le_max_right _ _)
  have hstable : ∀ m ≥ max i₁ M,
      profileEqk k
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt m)
        (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (m + 1)) :=
    fun m hm => hstab m (by omega)
  have hk' : ∀ m ≥ max i₁ M,
      k ≤ mK nba (mRun nba σs dec s0 w m) (w m) dec :=
    fun m hm => hk m (by omega)
  have h34 := mRun_kcutLast_ge_k_from_mK nba σ σs dec s0 w u i hQs hinit hrun
    hprt k (max i₁ M) hi₀ hstable hk' hinf
  have hge := h34 n hn
  obtain ⟨pos, _hidx, hprof⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt n
  have hne : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n ≠ [] := by
    rw [hprof]
    exact List.ne_nil_of_length_pos (by
      have h := RankTuple.rankProfile_nonempty
        ((mRun nba σs dec s0 w n).comps i).toRankTuple pos
      omega)
  have hmem : kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      ∈ profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n :=
    kcutLast_mem_self hne
  have hlt : kcutLast k
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      < (mRun nba σs dec s0 w n).poolSize := by
    rw [hprof] at hmem ⊢
    exact RankTuple.rankProfile_elements_lt_poolSize
      ((mRun nba σs dec s0 w n).comps i).toRankTuple pos _ hmem
  omega

/-- **Soundness capstone without any pool premise:** from the accepting NBA run,
    the minimal infinitely-often event bound `k ≤ mK` and its hits, the modular
    DPA accepts.  The eventual pool bound consumed by `accepts_mDPA_of_pool` is
    derived internally from the stabilized terminal-tuple profile. -/
theorem accepts_mDPA_of_eventual_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSCC : SCCPreserving nba σ) (haccept : ωAcceptor.Accepts nba w)
    (k : ℕ) (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q) = k) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w := by
  obtain ⟨N, i, hN⟩ := mRun_final_prt (u := Soundness.acceptingRun nba w haccept)
    (w := w) nba σ hSCC (fun n => Soundness.acceptingRun_trans nba w haccept n)
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w N
  let w' := ωSequence.drop N w
  let u' : ℕ → Q := fun n => Soundness.acceptingRun nba w haccept (N + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w
    (Soundness.acceptingRun nba w haccept) i N
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n) hN
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (Soundness.acceptingRun nba w haccept (N + n))
      ((ωSequence.drop N w) n) (Soundness.acceptingRun nba w haccept (N + (n + 1)))
    rw [show (ωSequence.drop N w) n = w (n + N) from rfl,
      show w (n + N) = w (N + n) from congrArg w (Nat.add_comm n N)]
    exact Soundness.acceptingRun_trans nba w haccept (N + n)
  have hinf' : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept := by
    have h := (run_accept_shift_iff nba (Soundness.acceptingRun nba w haccept) N).mp
      (acceptingRun_inf_accept_succ nba w haccept)
    simpa only [u', Nat.add_assoc] using h
  have hdom' := (mK_eventually_shift nba σ σs (ambientDec Q) w N k).mp hdom
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.mp hdom'
  have hk : ∀ n, max Nd 1 ≤ n → k ≤ mK nba
      (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    fun n hn => hNd n (le_trans (le_max_left _ _) hn)
  obtain ⟨Np, hpool'⟩ := mRun_poolSize_ge_k_eventually_from nba σ σs (ambientDec Q)
    s0 w' u' i hQs hinit hrun' hprt' k (max Nd 1) (le_max_right _ _) hk hinf'
  have hpool : ∃ N₀, ∀ n ≥ N₀,
      k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w n).poolSize := by
    refine ⟨N + Np, fun n hn => ?_⟩
    have ht : Np ≤ n - N := by omega
    have h := hpool' (n - N) ht
    have heq : n = N + (n - N) := by omega
    have hshift : mRun nba σs (ambientDec Q) (mInit nba σ) w (N + (n - N))
        = mRun nba σs (ambientDec Q) s0 w' (n - N) :=
      mRun_shift nba σs (ambientDec Q) (mInit nba σ) w N (n - N)
    rw [heq, hshift]
    exact h
  exact accepts_mDPA_of_pool nba σ σs w hSCC haccept k hklt hdom hhits hpool

/-- **Eventual pool domination for the initial modular run:** if `k ≤ mK` holds
    eventually along an accepting run that is eventually tracked by the terminal
    tuple, then the pool of the `mInit`-started run is eventually at least `k`.
    Derived by shifting to the tail run and transferring the bound back. -/
theorem mRun_poolSize_ge_k_eventually_of_dom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (u : ℕ → Q) (i : Fin σ.m) (k : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprtEv : ∃ Np, ∀ n ≥ Np, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept)
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
        (ambientDec Q)) :
    ∃ N, ∀ n ≥ N,
      k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w n).poolSize := by
  obtain ⟨Np, hNp⟩ := hprtEv
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
  have hM0 : 1 ≤ max Np (max N 1) := le_trans (le_max_right _ _) (le_max_right _ _)
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w (max Np (max N 1))
  let w' := ωSequence.drop (max Np (max N 1)) w
  let u' : ℕ → Q := fun n => u (max Np (max N 1) + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w u i
    (max Np (max N 1)) hstart hrun
    (fun n hn => hNp n (le_trans (le_max_left _ _) hn))
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (u (max Np (max N 1) + n))
      ((ωSequence.drop (max Np (max N 1)) w) n) (u (max Np (max N 1) + (n + 1)))
    rw [show (ωSequence.drop (max Np (max N 1)) w) n = w (n + max Np (max N 1)) from rfl,
      show w (n + max Np (max N 1)) = w (max Np (max N 1) + n) from
        congrArg w (Nat.add_comm n (max Np (max N 1)))]
    exact hrun (max Np (max N 1) + n)
  have hinf' : ∃ᶠ n in Filter.atTop, u' (n + 1) ∈ nba.accept := by
    have h := (run_accept_shift_iff nba u (max Np (max N 1))).mp hinf
    simpa only [u', Nat.add_assoc] using h
  have hdom' := (mK_eventually_shift nba σ σs (ambientDec Q) w
    (max Np (max N 1)) k).mp hdom
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.mp hdom'
  have hk : ∀ n, max Nd 1 ≤ n → k ≤ mK nba
      (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    fun n hn => hNd n (le_trans (le_max_left _ _) hn)
  obtain ⟨Npool, hpool'⟩ := mRun_poolSize_ge_k_eventually_from nba σ σs (ambientDec Q)
    s0 w' u' i hQs hinit hrun' hprt' k (max Nd 1) (le_max_right _ _) hk hinf'
  refine ⟨max Np (max N 1) + Npool, fun n hn => ?_⟩
  have ht : Npool ≤ n - max Np (max N 1) := by omega
  have h := hpool' (n - max Np (max N 1)) ht
  have heq : n = max Np (max N 1) + (n - max Np (max N 1)) := by omega
  have hshift : mRun nba σs (ambientDec Q) (mInit nba σ) w
        (max Np (max N 1) + (n - max Np (max N 1)))
      = mRun nba σs (ambientDec Q) s0 w' (n - max Np (max N 1)) :=
    mRun_shift nba σs (ambientDec Q) (mInit nba σ) w (max Np (max N 1))
      (n - max Np (max N 1))
  rw [heq, hshift]
  exact h

/-- **Modular language equivalence from a tracked accepting run and the event
    bound only:** the pool premise of `modular_language_of_tracked_run_of_pool`
    is discharged internally by the Step-3 profile argument. -/
theorem modular_language_of_tracked_run_of_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) (u : ℕ → Q) (i : Fin σ.m) (k N : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in atTop, u (n + 1) ∈ nba.accept)
    (hdom : ∀ n ≥ N, k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔ ωAcceptor.Accepts nba w := by
  obtain ⟨Np, hpool⟩ := mRun_poolSize_ge_k_eventually_of_dom nba σ σs w u i k
    hstart hrun ⟨0, fun n _ => hprt n⟩ hinf (Filter.eventually_atTop.mpr ⟨N, hdom⟩)
  exact modular_language_of_tracked_run_of_pool nba σ σs w hne htotal hSCC u i k
    (max N Np) hstart hrun hprt hinf (fun n hn => hdom n (by omega)) hhits
    (fun n hn => hpool n (by omega))

/-- **The event conjunct from the accepting run alone:** the minimal event rank
    `k` is green infinitely often and never red at its hits.  The never-red
    engine is fed by the pool bound derived in Step 3, so no pool, density,
    `domRank` or prune-activity premise remains. -/
theorem mRun_hEvent_of_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSCC : SCCPreserving nba σ) (haccept : ωAcceptor.Accepts nba w)
    (k : ℕ) (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
      (w n) (ambientDec Q) = k) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
        (w n) (ambientDec Q)) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n)
        (w n) (ambientDec Q) = k) ∧
      (∀ᶠ n in atTop,
        mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
        k ∈ mGreen nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q)) := by
  obtain ⟨N, i, hN⟩ := mRun_final_prt (u := Soundness.acceptingRun nba w haccept)
    (w := w) nba σ hSCC (fun n => Soundness.acceptingRun_trans nba w haccept n)
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w N
  let w' := ωSequence.drop N w
  let u' : ℕ → Q := fun n => Soundness.acceptingRun nba w haccept (N + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w
    (Soundness.acceptingRun nba w haccept) i N
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n) hN
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (Soundness.acceptingRun nba w haccept (N + n))
      ((ωSequence.drop N w) n) (Soundness.acceptingRun nba w haccept (N + (n + 1)))
    rw [show (ωSequence.drop N w) n = w (n + N) from rfl,
      show w (n + N) = w (N + n) from congrArg w (Nat.add_comm n N)]
    exact Soundness.acceptingRun_trans nba w haccept (N + n)
  have hinf' : ∃ᶠ n in atTop, u' (n + 1) ∈ nba.accept := by
    have h := (run_accept_shift_iff nba (Soundness.acceptingRun nba w haccept) N).mp
      (acceptingRun_inf_accept_succ nba w haccept)
    simpa only [u', Nat.add_assoc] using h
  have hdom' := (mK_eventually_shift nba σ σs (ambientDec Q) w N k).mp hdom
  have hhits' := (mK_frequently_shift nba σ σs (ambientDec Q) w N k).mp hhits
  obtain ⟨N₀, hN₀⟩ := mRun_poolSize_ge_k_eventually_of_dom nba σ σs w
    (Soundness.acceptingRun nba w haccept) i k
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n)
    ⟨N, hN⟩ (acceptingRun_inf_accept_succ nba w haccept) hdom
  have hpool' : ∀ᶠ t in atTop,
      k ≤ (mRun nba σs (ambientDec Q) s0 w' t).poolSize := by
    have hshift : ∀ᶠ t in atTop,
        k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t)).poolSize :=
      Filter.eventually_atTop.mpr ⟨N₀, fun t ht =>
        hN₀ (N + t) (le_trans ht (Nat.le_add_left t N))⟩
    filter_upwards [hshift] with t ht
    rw [mRun_shift] at ht
    simpa only [s0, w'] using ht
  have hev' := mRun_hev_at_hits_of_pool_from nba σ σs w' s0 k N₀ (by
    intro t ht
    have h := hN₀ (N + t) (le_trans ht (Nat.le_add_left t N))
    rw [mRun_shift] at h
    simpa only [s0, w'] using h)
  have hnr' := mRun_hnred_shift_of_event_hits nba σ σs w' u' i s0 k hQs hinit hrun'
    hprt' hinf' hdom' hhits' hev'
  have hnrK : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) = k →
      k ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w' n) (w' n) (ambientDec Q) :=
    hnr'.mono fun n hn hmk => by simpa [hmk] using hn hmk
  have hnr := mRed_hits_shift nba σ σs (ambientDec Q) w N k (by
    simpa only [s0, w'] using hnrK)
  have hnrM : ∀ᶠ n in atTop,
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) :=
    hnr.mono fun n hn hmk => by simpa [hmk] using hn
  have hevOrig := mRun_hev_at_hits_of_pool nba σ σs w k N₀ hN₀
  exact hEvent_of_eventually_not_mRed nba σ σs (ambientDec Q) w k hklt hdom hhits
    hnrM hevOrig

/-- **The m-general language theorem with the soundness analysis fully
    discharged:** the only remaining hypotheses are `SCCPreserving`, the two
    completeness obligations, and the automaton data.  In particular there is
    no pool bound, no event/non-redness premise, and no prune-activity
    assumption: all of them are derived from the accepting run's stabilized
    terminal-tuple profile (thesis `det:1441–1536`). -/
theorem modular_language_of_mK [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (_hne : nba.start.Nonempty)
    (_htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ (ambientDec Q) σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ (ambientDec Q) σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w := by
  refine modular_complete nba σ (ambientDec Q) σs w ?_ ?_ hCompleteAnalysis
    hCompleteTransfer
  · intro hacc
    obtain ⟨k, hklt, hdom, hhits⟩ := exists_mK_event nba σ σs (ambientDec Q) w
    exact tailSound_of_event nba σ σs (ambientDec Q) w hSCC hacc
      (mRun_hEvent_of_mK nba σ σs w hSCC hacc k hklt hdom hhits)
  · intro i N hT
    exact accepts_of_tailSound nba σ σs (ambientDec Q) w hT

/-- **Existence of an infinite NBA run** from a nonempty start set and a total
    transition relation. -/
lemma naRun_exists (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (w : ωSequence Symbol) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧ ∀ n, nba.Tr (u n) (w n) (u (n + 1)) := by
  let lts : Cslib.LTS Q Symbol := { Tr := nba.Tr }
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨ss, hss, h0⟩ := Cslib.LTS.Total.omegaExecution_exists (lts := lts)
    (h := ⟨fun q x => htotal q x⟩) q0 w
  exact ⟨ss, by rw [h0]; exact hq0, hss⟩

/-- **Zero-red finiteness for every tuple, from any total NBA with nonempty
    start:** an arbitrary infinite run supplies a terminal tuple for the global
    zero-red engine (`mRun_hzero_red`), and the pruned-`green`/`red` signals are
    time-shift invariant, so the result transfers to the `mInit`-started run. -/
theorem mRun_hzero_red_auto [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).red := by
  obtain ⟨u, hstart, hrun⟩ := naRun_exists nba hne htotal w
  obtain ⟨N, i₀, hN⟩ := mRun_final_prt nba σ hSCC hrun
  let s0 := mRun nba σs (ambientDec Q) (mInit nba σ) w N
  let w' := ωSequence.drop N w
  let u' : ℕ → Q := fun n => u (N + n)
  obtain ⟨hprt', hQs, hinit⟩ := eventual_prt_shift_data nba σ σs (ambientDec Q) w u i₀ N
    hstart hrun hN
  have hrun' : ∀ n, nba.Tr (u' n) (w' n) (u' (n + 1)) := by
    intro n
    change nba.Tr (u (N + n)) ((ωSequence.drop N w) n) (u (N + (n + 1)))
    rw [show (ωSequence.drop N w) n = w (n + N) from rfl,
      show w (n + N) = w (N + n) from congrArg w (Nat.add_comm n N)]
    exact hrun (N + n)
  have hz := EngineFrom.mRun_hzero_red nba σ σs w' u' i₀ s0 hQs hinit hrun' hprt'
  intro i hgi
  have hconvG : ∀ t,
      (0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t))
        (w (N + t)) (ambientDec Q) i).green) ↔
      (0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w' t) (w' t)
        (ambientDec Q) i).green) := by
    intro t
    have hrun_eq : mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t)
        = mRun nba σs (ambientDec Q) s0 w' t :=
      mRun_shift nba σs (ambientDec Q) (mInit nba σ) w N t
    have hsym : w (N + t) = w' t := congrArg w (Nat.add_comm N t)
    rw [hrun_eq, hsym]
  have hgi' : ∃ᶠ t in atTop,
      0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w' t) (w' t)
        (ambientDec Q) i).green := by
    have hpre : ∃ᶠ t in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t))
          (w (N + t)) (ambientDec Q) i).green := by
      have h := (frequently_add_iff (fun n =>
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
          (ambientDec Q) i).green) N).mpr hgi
      simpa only [Nat.add_comm] using h
    exact hpre.mono fun t ht => (hconvG t).mp ht
  have hred' := hz i hgi'
  have hconvR : ∀ t,
      (0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w' t) (w' t)
        (ambientDec Q) i).red) ↔
      (0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t))
        (w (N + t)) (ambientDec Q) i).red) := by
    intro t
    have hrun_eq : mRun nba σs (ambientDec Q) (mInit nba σ) w (N + t)
        = mRun nba σs (ambientDec Q) s0 w' t :=
      mRun_shift nba σs (ambientDec Q) (mInit nba σ) w N t
    have hsym : w (N + t) = w' t := congrArg w (Nat.add_comm N t)
    rw [hrun_eq, hsym]
  have hpre : ∀ᶠ t in atTop,
      0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w (t + N))
        (w (t + N)) (ambientDec Q) i).red := by
    have h := hred'.mono fun t ht => (hconvR t).mp ht
    simpa only [Nat.add_comm] using h
  exact (eventually_add_iff (fun n =>
    0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) (mInit nba σ) w n) (w n)
      (ambientDec Q) i).red) N).mp hpre

/-- **The m-general language theorem, unconditional in the analysis:** the
    modular DPA is language-equivalent to the NBA for every merge strategy and
    every SCC-preserving tuple setup, assuming only a nonempty start set and a
    total transition relation.  Soundness uses the accepting run's stabilized
    terminal-tuple profile (Steps 1–4, including the Step-3 pool bound); the
    completeness analysis uses zero-red finiteness from *any* infinite run. -/
theorem modular_language_unconditional [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ) :
    ωAcceptor.Accepts (mDPA nba σ (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w := by
  refine modular_complete nba σ (ambientDec Q) σs w ?_ ?_ ?_ ?_
  · intro hacc
    obtain ⟨k, hklt, hdom, hhits⟩ := exists_mK_event nba σ σs (ambientDec Q) w
    exact tailSound_of_event nba σ σs (ambientDec Q) w hSCC hacc
      (mRun_hEvent_of_mK nba σ σs w hSCC hacc k hklt hdom hhits)
  · intro i N hT
    exact accepts_of_tailSound nba σ σs (ambientDec Q) w hT
  · intro hacc
    exact tailComplete_of_accepts_of_settled nba σ σs (ambientDec Q) w hne htotal hacc
      (mRun_hzero_red_auto nba σ σs w hne htotal hSCC)
  · intro i j r hT
    exact tailComplete_transfer nba σ σs w hne hSCC i j r hT

/-- **The canonical SCC-partition instance:** for every finite total NBA, the
    modular DPA built from the one-tuple-per-SCC setup accepts exactly the NBA's
    words, for any merge strategy. -/
theorem modular_language_scc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (sccSetup nba) (ambientDec Q) σs) w ↔
      ωAcceptor.Accepts nba w :=
  modular_language_unconditional nba (sccSetup nba) σs w hne htotal
    (sccSetup_sccPreserving nba)


end LeanNbadet.Determinize
