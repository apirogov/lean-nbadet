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

/-- **Per-step profile monotonicity from a `StepRegime`.**  Case-splits on
    `Snew = ∅` (`profileLEk_finalComp`) vs `Snew ≠ ∅` (`hstep_mono_general`).
    The conclusion is exactly the `hstep_mono` shape consumed by `hmono`. -/
lemma hstep_mono_of_regime (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n K : ℕ) (d : StepRegime nba σ σs w i n K) :
    ∀ p : Fin ((mState nba σ σs w n).comps i).arity,
      u (n + 1) ∈ MComponent.reducedSucc nba ((mState nba σ σs w n).comps i) p (w n) →
      profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
        (RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p) := by
  intro p hp
  have hq2 : u (n + 1) ∈ ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
      i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  obtain ⟨hquiet, hdensity⟩ :=
    hquiet_hdensity_of_domRank nba ((mState nba σ σs w n).comps i) d.hpos d.hne (w n) K
      d.hdom d.hk_arity
  rcases Set.eq_empty_or_nonempty
    (Relocate.Snew σ (mStep nba (mState nba σ σs w n) (w n)).comps
      (nba.setImage (mState nba σ σs w n).buffer (w n)) i) with hSnew | hneed
  · have hq_qt : u (n + 1) ∈ (hcomp nba
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) (w n)
        (settledSpecLocal nba (mState nba σ σs w n) (w n) σs i d.hpos d.hne d.hsub hSnew
          d.hbig d.hlen d.ks d.hκ d.hmono d.hρ)).Qt :=
      reducedSucc_subset_hcomp_Qt nba
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) (w n) _ p
        (reducedSucc_toComponentLocal nba ((mState nba σ σs w n).comps i) d.hpos d.hne p
          (w n) ▸ hp)
    have h := profileLEk_finalComp nba (mState nba σ σs w n) (w n) σs i d.hpos d.hne d.hsub
      hSnew d.hbig d.hlen d.ks d.hκ d.hmono d.hρ K d.hdom d.hkt hquiet hdensity d.hne'
      p (u (n + 1)) hp hq_qt hq2
    rw [← profileAt_succ_eq_finalComp nba σ σs (ambientDec Q) w u i hstart hrun hprt n] at h
    have hR : Soundness.rankProfile
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) p
        = RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p :=
      Soundness.rankProfile_eq
        (((mState nba σ σs w n).comps i).toComponentLocal d.hpos d.hne) p
    rw [hR] at h
    exact h
  · exact hstep_mono_general nba σ σs w u i hstart hrun hprt n d.hpos d.hne d.hsub hneed
      d.hbig d.hlen d.hprefix d.ks d.hκ d.hmono d.hρ K d.hdom d.hk_arity d.hkt d.hne' p hp

/-- **Modular `hmono` from per-step `StepRegime` data.**  Feeds
    `hstep_mono_of_regime` into `MacroState.hmono`: the run's rank-profile at any
    later time is `profileLEk K`-dominated by its profile at `N`. -/
theorem hmono_general (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (N K : ℕ)
    (hd : ∀ n, StepRegime nba σ σs w i n K) :
    ∀ m, profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt N) := by
  refine MacroState.hmono nba σ σs (ambientDec Q) w u i hstart hrun hprt K N ?_
  intro n p hp
  exact hstep_mono_of_regime nba σ σs w u i hstart hrun hprt n K (hd n) p hp

/-- Every set of a run component is nonempty (the modular pipeline only keeps
    nonempty entries; for `n ≥ 1` this is `finalComp_sets_nonempty`). -/
lemma mState_comps_sets_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (n : ℕ) (hn : 0 < n)
    (j : Fin ((mState nba σ σs w n).comps i).arity) :
    (((mState nba σ σs w n).comps i).sets j).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact finalComp_sets_nonempty nba (mState nba σ σs w m) (w m) (ambientDec Q) σs i j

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

/-- **`StepRegime.hsub` from the closed-SCC condition:** every stepped entry's set
    lies in `mStep`'s `Qt ⊆ prt i`, while `Wi = Qt \ prt i`. -/
lemma mStep_hsub_of_closed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i) :
    ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ := by
  have hQt_sub := mStep_Qt_subset_prt nba σ i s x hclosed
  intro e he q hq
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  have hq_Qt : q ∈ ((mStep nba s x).comps i).Qt := by
    rw [← toPreSlice_Qt ((mStep nba s x).comps i)]
    refine Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩
    rw [List.get_eq_getElem, hje]
    exact hq
  rw [Relocate.Wi, Set.mem_compl_iff, Set.mem_sdiff]
  exact fun h => h.2 (hQt_sub hq_Qt)

/-- **`StepRegime.hpos`:** a tracked run state (`hprt`) makes the component
    nonempty, hence its arity is positive. -/
lemma mState_comps_arity_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < ((mState nba σ σs w n).comps i).arity :=
  MComponent.arity_pos_of_Qt_nonempty (c := (mState nba σ σs w n).comps i)
    ⟨u n, (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 n i (hprt n)⟩

/-- **`StepRegime.hne'`:** with totality, the pruned step slice of the local view
    is nonempty. -/
lemma stepRegime_hne' (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 < (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponentLocal hpos hne) x)
      (dec := ambientDec Q)).slice.length :=
  LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal _ x (ambientDec Q)

/-- **`StepRegime.hprefix`:** the same for the relabelled global view (length is
    preserved by `List.map`). -/
lemma stepRegime_hprefix (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    0 < (List.map (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r))
      (prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
        (dec := ambientDec Q)).slice).length := by
  rw [List.length_map]
  exact LeanNbadet.Determinize.Exec.prune_step_slice_nonempty nba htotal _ x (ambientDec Q)

/-- **`StepRegime.hlen`:** the pruned merged slice is nonempty, else `finalComp`
    would have arity `0` (`mergedSlices` falls back to `[]`) and could not track
    the run's successor. -/
lemma stepRegime_hlen (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length := by
  have hq2 : u (n + 1) ∈
      ((finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
        i).toRankTupleLocal).Qt := by
    rw [MComponent.toRankTupleLocal_Qt]
    have h := (mRun_tracks nba σ σs (ambientDec Q) hstart hrun).2 (n + 1) i (hprt (n + 1))
    rwa [mRun_succ] at h
  by_contra h
  rw [MComponent.toRankTupleLocal_Qt, MComponent.mem_Qt] at hq2
  obtain ⟨j, _⟩ := hq2
  have har : (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity = 0 := by
    simp [finalComp, mergedSlices, h]
  rw [har] at j
  exact Fin.elim0 j

/-- **`StepRegime.hbig`:** every relabelled base-step rank is below Snew's fresh
    rank `stepPool + i`.  Base step ranks are `< poolSize + arity`
    (`step_ranks_lt`); `φ` adds `offset i` only to ranks `≥ poolSize`, and
    `offset i + arity ≤ totalArity`, so they stay `≤ poolSize + totalArity`. -/
lemma stepRegime_hbig (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
      e.r < (mStep nba s x).poolSize + i := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  rw [PreEntry.relabel_r]
  have hlt : e.r < s.poolSize + (s.comps i).arity :=
    step_ranks_lt nba ((s.comps i).toComponent hpos hne) x e he
  have hoff := s.offset_add_arity_le_total i
  change (if s.poolSize ≤ e.r then e.r + s.offset i else e.r) < s.poolSize + s.totalArity + i
  split_ifs with h
  · omega
  · omega

/-- **`StepRegime` constructor (for `n ≥ 1`).**  All structural fields are
    discharged from the closed-SCC condition + totality; the cut-design fields
    (`ks`, `hκ`, `hmono`, `hρ`, `hdom`, `hk_arity`, `hkt`) are supplied by the
    terminal-regime event argument, exactly as the base takes `k` and
    `hdomrank_ge_k` as hypotheses. -/
noncomputable def stepRegimeOf (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n K : ℕ) (hn : 0 < n)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (ks : ℕ)
    (hκ : (fun r => if (mState nba σ σs w n).poolSize ≤ r
        then r + (mState nba σ σs w n).offset i else r) ks
        = mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hmono : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
        a < b → (fun r => if (mState nba σ σs w n).poolSize ≤ r
          then r + (mState nba σ σs w n).offset i else r) a
          < (fun r => if (mState nba σ σs w n).poolSize ≤ r
            then r + (mState nba σ σs w n).offset i else r) b)
    (hρ : ∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba (((mState nba σ σs w n).comps
        i).toComponent (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).slice).map (·.r),
        a < b → localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
          (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) a
          < localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
          (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
          (mState_comps_sets_nonempty nba σ σs w i n hn)) b)
    (hdom : K ≤ (prune (LeanNbadet.Determinize.step nba
      (((mState nba σ σs w n).comps i).toComponentLocal
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)) (w n))).domRank)
    (hk_arity : K ≤ (((mState nba σ σs w n).comps i).toComponentLocal
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)).arity)
    (hkt : K ≤ localDenseRelabel (((mState nba σ σs w n).comps i).toComponent
        (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
        (mState_comps_sets_nonempty nba σ σs w i n hn)) ks) :
    StepRegime nba σ σs w i n K :=
  { hpos := mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n
    hne := fun j => mState_comps_sets_nonempty nba σ σs w i n hn j
    hsub := mStep_hsub_of_closed nba σ i (mState nba σ σs w n) (w n) hclosed
    hbig := stepRegime_hbig nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j)
    hlen := stepRegime_hlen nba σ σs w u i hstart hrun hprt n
    hprefix := stepRegime_hprefix nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j) htotal
    ks := ks
    hκ := hκ
    hmono := hmono
    hρ := hρ
    hdom := hdom
    hk_arity := hk_arity
    hkt := hkt
    hne' := stepRegime_hne' nba σ i (mState nba σ σs w n) (w n)
      (mState_comps_arity_pos nba σ σs w u i hstart hrun hprt n)
      (fun j => mState_comps_sets_nonempty nba σ σs w i n hn j) htotal }

/-- **Modular `hmono` from `N`.**  Like `MacroState.hmono`, but the per-step
    monotonicity is only required for `n ≥ N` (so `StepRegime`-style data valid
    from the settling time `N` suffices). -/
theorem hmono_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (N K : ℕ)
    (hstep : ∀ n, N ≤ n → ∀ p : Fin ((mState nba σ σs w n).comps i).arity,
        u (n + 1) ∈ MComponent.reducedSucc nba ((mState nba σ σs w n).comps i) p (w n) →
        profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile ((mState nba σ σs w n).comps i).toRankTupleLocal p)) :
    ∀ m, profileLEk K (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt (N + m))
      (profileAt nba σ σs (ambientDec Q) w u i hstart hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans K
      (MacroState.hmono_step nba σ σs (ambientDec Q) w u i hstart hrun hprt K (N + m)
        (hstep (N + m) (by omega))) ih

/-- **`StepRegime.hmono` + `hρ` from `ks` being a step rank.**  `ks` is the
    `φ`-preimage of the global dominating rank `mK`, which is a rank of a pruned
    step entry, hence a step rank.  Then `step_rank_relabel_lt` and
    `localDenseRelabel_lt_of_mem_step` give strict monotonicity on
    `ks :: pruned-step-ranks`. -/
lemma hmono_hρ_of_mem_step (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (i : Fin σ.m) (s : MacroState Q σ) (x : Symbol)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    {ks : ℕ}
    (hk : ks ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map (·.r)) :
    (∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r), a < b →
        (fun r => if s.poolSize ≤ r then r + s.offset i else r) a
          < (fun r => if s.poolSize ≤ r then r + s.offset i else r) b) ∧
    (∀ a ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r),
      ∀ b ∈ ks :: ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne)
        x)).slice).map (·.r), a < b →
        localDenseRelabel ((s.comps i).toComponent hpos hne) a
          < localDenseRelabel ((s.comps i).toComponent hpos hne) b) := by
  constructor
  · intro a ha b hb hab
    refine MComponent.step_rank_relabel_lt nba ((s.comps i).toComponent hpos hne) x
      (s.offset i) ?_ ?_ hab
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hk
      · exact prune_slice_ranks_subset _ a ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hk
      · exact prune_slice_ranks_subset _ b hb'
  · exact localDenseRelabel_lt_of_mem_step nba ((s.comps i).toComponent hpos hne) x hk

/-- **`mK` is the minimum event** when the event set is nonempty (so it is a
    green or red rank of some tuple's prune). -/
lemma mK_mem_mEvents (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : (mEvents nba s x dec).Nonempty) :
    mK nba s x dec ∈ mEvents nba s x dec := by
  unfold mK
  rw [dite_eq_left h]
  exact Nat.sInf_mem h

/-- **Green step of `TailSound`:** if the minimum event `mK` equals `k` and `k`
    is not red, then `k` is green (the event set is nonempty).  Generalizes the
    `hgen` step of `tailSound_single`. -/
lemma mem_mGreen_of_mK_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {k : ℕ} (hmk : mK nba s x dec = k) (hred : k ∉ mRed nba s x dec)
    (hev : (mEvents nba s x dec).Nonempty) :
    k ∈ mGreen nba s x dec := by
  have hmem : k ∈ mEvents nba s x dec := by
    rw [← hmk]; exact mK_mem_mEvents nba σ s x dec hev
  rw [mEvents, Set.mem_union] at hmem
  rcases hmem with hg | hr
  · exact hg
  · exact absurd hr hred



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
