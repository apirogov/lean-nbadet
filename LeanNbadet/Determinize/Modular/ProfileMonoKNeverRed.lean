/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoReloc

/-!
# Modular k-never-red (faithful port)

Case-(a)/(b) helpers for the modular k-never-red analysis: the height case, the
relocated step-entry classification, the death lemma, the survivor floor, the
RC-case rank constraint, and the absorber contradiction.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]
set_option maxHeartbeats 2000000 in
-- Large global profile terms; elaboration needs more heartbeats.
/-- **k-never-red, height case (`k = poolSize`):** if `k` equals the run's pool
    size, then `kcutLast k (profileAtGlobal n) < k` (every profile rank is
    `< poolSize = k`), contradicting the Step-3/4 lower bound `k ≤ kcutLast`.
    Faithful `k = poolSize` branch of `k_never_redσ`. -/
lemma mRun_pool_ne_k_of_step3_4 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {k n : ℕ}
    (h34 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (hpool_eq : k = (mRun nba σs dec (mInit nba σ) w n).poolSize) :
    False := by
  obtain ⟨pos, _hidx, hprof⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) < k := by
    rw [hprof]
    apply RankTuple.rankProfile_kcutLast_lt_of_rank_lt pos
    have h := (((mRun nba σs dec (mInit nba σ) w n).comps i).rank pos).isLt
    omega
  omega


omit [Fintype Q] in
/-- **`mStep` entry shape:** every entry of the modular step pre-slice is either a
    left-child entry (fresh rank `poolSize + offset + p`) or a right-child entry
    (inherited rank `(s.comps i).rank p`).  Mirror of base `step_entry_shape`. -/
lemma mStep_entry_shape (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice) :
    (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.leftChild nba (s.comps i) p x,
          s.poolSize + s.offset i + (p : ℕ)⟩)
    ∨ (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.rightChild nba (s.comps i) p x, ((s.comps i).rank p : ℕ)⟩) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hpf : ((mStep nba s x).comps i).toPreSlice
      = List.ofFn (fun (j : Fin ((s.comps i).arity * 2)) =>
          (⟨(s.comps i).stepSet nba x j,
            ((s.comps i).stepRank (s.offset i) s.stepPool hstepb j).val⟩ : PreEntry Q)) := by
    simp only [MComponent.toPreSlice, mStep, MComponent.step]
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj]
  by_cases hb : ((s.comps i).stepSplit j).2.val = 0
  · left
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_left nba (s.comps i) x hb,
      MComponent.stepRank_left (s.comps i) (s.offset i) s.stepPool hstepb hb]
  · right
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_right nba (s.comps i) x hb,
      MComponent.stepRank_right (s.comps i) (s.offset i) s.stepPool hstepb hb]


omit [Fintype Q] in
/-- **`mStep` rank `< poolSize` entries are right-child entries:** an entry of the
    modular step pre-slice with rank `< s.poolSize` is `⟨rightChild p, (c.rank p)⟩`.
    Left-child entries have fresh rank `≥ poolSize`, so cannot meet the bound. -/
lemma mStep_rank_lt_pool_is_rightChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice) (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = MComponent.rightChild nba (s.comps i) p x ∧ e.r = ((s.comps i).rank p : ℕ) := by
  rcases mStep_entry_shape nba σ s x i e he with ⟨p, hpe⟩ | ⟨p, hpe⟩
  · exfalso
    rw [hpe] at hr
    change s.poolSize + s.offset i + (p : ℕ) < s.poolSize at hr
    omega
  · refine ⟨p, ?_, ?_⟩
    · rw [hpe]
    · rw [hpe]


omit [Fintype Q] in
/-- **Relocated-pre-slice rank `< poolSize` entries are right-child entries:**
    an entry of `(mReloc …).toPreSlice` with rank `< s.poolSize` is
    `⟨rightChild p \ Wᵢ, (c.rank p)⟩`.  Via `mReloc_toPreSlice` (mapped step
    entries inherit `mStep_rank_lt_pool_is_rightChild`; the `S_new` entry has
    fresh rank `stepPool + i ≥ poolSize`). -/
lemma mReloc_rank_lt_pool_is_rightChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mReloc nba s x).comps i).toPreSlice) (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i) ∧ e.r = ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  rw [mReloc_toPreSlice] at he
  rcases List.mem_append.mp he with he' | he'
  · obtain ⟨e0, he0, heeq⟩ := List.mem_map.mp he'
    rw [← heeq] at hr ⊢
    have hr0 : e0.r < s.poolSize := hr
    obtain ⟨p, hsp, hrp⟩ := mStep_rank_lt_pool_is_rightChild nba σ s x i e0 he0 hr0
    refine ⟨p, ?_, ?_⟩
    · simpa only [PreEntry.s] using congrArg (fun st => st \ Relocate.Wi σ
        (mStep nba s x).comps i) hsp
    · simpa only [PreEntry.r] using hrp
  · rw [List.mem_singleton] at he'
    subst he'
    exfalso
    change s.stepPool + (i : ℕ) < s.poolSize at hr
    omega


/-- **Rank-`k` relocated entries are empty when `domRank = k` and `k` is red**
    (modular `rank_k_step_entry_empty`): a nonempty rank-`k` entry would survive
    with rank `≤ k`; rank `= k` contradicts `k ∈ red`, rank `< k` is green and
    forces `domRank < k`. -/
lemma mReloc_rank_k_entry_empty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (hdom_eq : (mPruneOf nba s x dec i).domRank = k)
    (hk_red : k ∈ (mPruneOf nba s x dec i).red) :
    ∀ e ∈ ((mReloc nba s x).comps i).toPreSlice, e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  have hdisj : ((mReloc nba s x).comps i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  change (prune ((mReloc nba s x).comps i).toPreSlice).domRank = k at hdom_eq
  change k ∈ (prune ((mReloc nba s x).comps i).toPreSlice).red at hk_red
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le ((mReloc nba s x).comps i).toPreSlice e he hne
  have hle : e'.r ≤ k := by rw [hrk] at he'r_le; exact he'r_le
  have h_r_map : e'.r ∈ (prune ((mReloc nba s x).comps i).toPreSlice).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ := (red_iff ((mReloc nba s x).comps i).toPreSlice k).mp hk_red
    exact h2 h_r_map
  · have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ ((mReloc nba s x).comps i).toPreSlice, e''.s = e.s → e''.r = e.r := by
      intro e'' he'' hs''
      have heq := pairwise_set_entry_eq _ hdisj e e'' he he'' hne (hs''.symm)
      exact congrArg PreEntry.r heq.symm
    have h_rae : e'.r ∈ (pruneWalk ((mReloc nba s x).comps i).toPreSlice none []
        ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice e he hne
        h_uniq e'.r ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune ((mReloc nba s x).comps i).toPreSlice).green :=
      (green_iff_in_slice_and_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice e'.r).mpr
        ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green ((mReloc nba s x).comps i).toPreSlice e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega


set_option maxHeartbeats 2000000 in
-- Explicit `mRun` terms; elaboration needs more heartbeats.
/-- **Run successor lies in a step entry (modular `run_succ_in_step_entryσ`):**
    the run's position `pos` has index `idxOf (u n)`, and the successor
    `u (n+1)` lies in `leftChild` or `rightChild` of a claimer `p ≤ pos`. -/
lemma mRun_succ_in_step_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
      ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos ∧
      u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos ∧
      (p : ℕ) ≤ (pos : ℕ) ∧
      (u (n + 1) ∈ MComponent.leftChild nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
        ∨ u (n + 1) ∈ MComponent.rightChild nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) := by
  have h_rc_qt : u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt :=
    (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  have h_rc_i := h_rc_qt
  rw [MComponent.mem_Qt] at h_rc_i
  obtain ⟨pos, hpos⟩ := h_rc_i
  have hidx : ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos :=
    RankTuple.idxOf_eq_some_of_mem
      (c := ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) hpos
  have h_img_pos : u (n + 1) ∈ nba.setImage
      (((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos) (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, hpos, hrun n⟩
  have h_img_qt : u (n + 1) ∈ nba.setImage
      ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, h_rc_qt, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((mRun nba σs dec (mInit nba σ) w n).comps i) (w n)] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos : ℕ) := by
    by_contra hnot
    have hp_gt : (pos : ℕ) < (p : ℕ) := by omega
    have h_subset : ((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos
        ⊆ ((mRun nba σs dec (mInit nba σ) w n).comps i).leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage
        (((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos) (w n)
        ⊆ nba.setImage (((mRun nba σs dec (mInit nba σ) w n).comps i).leftUnion p) (w n) := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hpd := hp_reduced
    rw [MComponent.reducedSucc] at hpd
    exact absurd (h_img_sub h_img_pos) hpd.2
  refine ⟨pos, p, hidx, hpos, hp_le, ?_⟩
  by_cases hacc : u (n + 1) ∈ nba.accept
  · exact Or.inl ⟨hp_reduced, hacc⟩
  · exact Or.inr ⟨hp_reduced, hacc⟩


set_option maxHeartbeats 2000000 in
-- Large `mPruneOf`/`finalComp` terms; elaboration needs more heartbeats.
/-- **Death lemma (modular `kcutLast_lt_of_merged_survivor_rank_lt`):** if a
    pruned survivor slot `n` has rank `< k` (with `k ≤ mK`) and ranks are dense
    below `k`, then the `finalComp` profile at `n`'s merged group has `k`-cut
    last `< k`. -/
lemma mRun_death_survivor (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (n : ℕ) (hn : n < (mPruneOf nba s x dec i).slice.length)
    (hrk : ((mPruneOf nba s x dec i).slice[n]'hn).r < k) :
    kcutLast k (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
      (⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩)) < k := by
  classical
  set σm := σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm with hσm
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨σm.grp ⟨n, hn⟩, by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)⟩ with hg
  have hgtop : (g : ℕ) < σm.grpMax + 1 := by
    rw [hg]; exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)
  have hmerged : (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop⟩).r
      = ((mPruneOf nba s x dec i).slice[n]'hn).r := by
    have h := mergedEntry_rank_of_lt_k σm (sl := ⟨n, hn⟩)
      (v := ((mPruneOf nba s x dec i).slice[n]'hn).r) rfl (hrk.trans_le hk)
    simpa only [hg, Fin.val_mk] using h
  have hget : (mergedSlices nba s x dec σs i).get g
      = (mergedSlices nba s x dec σs i).get ⟨(g : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]; exact hgtop⟩ := by
    congr 1
  have hrankval : ((finalComp nba s x dec σs i).rank g).val
      = ((mPruneOf nba s x dec i).slice[n]'hn).r := by
    rw [finalComp_rank_val, hget,
      mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop⟩, hmerged]
    exact rankShift_allRanks_eq_of_density nba s x dec σs (fun v hv => hdense v (lt_trans hv hrk))
  exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt g (by rw [hrankval]; exact hrk)


set_option maxHeartbeats 3000000 in
-- Large `mRun`/`finalComp` terms; elaboration needs more heartbeats.
/-- **k-never-red survivor floor (modular `k_never_red_survivor_gt`):** for a
    step entry `e_star` containing the run successor `u (i+1)`, every pruned
    survivor of `e_star`'s set has rank `> k` (given Step-3/4 at `i+1`, `k ≤ mK`,
    density below `k`, and `k` absent from the slice). -/
lemma mRun_k_never_red_survivor_gt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (h34 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (h_not_mem : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice.map
      (·.r))
    (e_star : PreEntry Q) (h_rho_star : u (n + 1) ∈ e_star.s) :
    ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice,
      e'.s = e_star.s → k < e'.r := by
  intro e' he' hs'
  have hne : e'.r ≠ k := fun hr => h_not_mem (List.mem_map.mpr ⟨e', he', hr⟩)
  rcases Nat.lt_or_ge e'.r k with hlt | hge
  · exfalso
    obtain ⟨n₀, hn₀, hn₀_eq⟩ := List.mem_iff_getElem.mp he'
    have hm : 0 < (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e', he'⟩
    have h_rho_n : u (n + 1)
        ∈ ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice[n₀]'hn₀).s := by
      rw [hn₀_eq, hs']; exact h_rho_star
    have hrk : (((mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice[n₀]'hn₀).r)
        < k := by
      rw [hn₀_eq]; exact hlt
    have hdeath := mRun_death_survivor nba σ σs dec
      (mRun nba σs dec (mInit nba σ) w n) (w n) i hk hdense hm n₀ hn₀ hrk
    set gfin : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity :=
      ⟨(σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice
          (mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
          (mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) hm).grp ⟨n₀, hn₀⟩,
        by
          have h1 := (σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice
            (mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
            (mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) hm).grp_le_grpMax ⟨n₀, hn₀⟩
          rw [finalComp_arity_eq_grpMax nba _ _ dec σs i hm]; omega⟩ with hgfin
    have hdeath' : kcutLast k
        (RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
          gfin) < k := hdeath
    -- profileAtGlobal (i+1) = the profile at g(n)
    set σm := σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice
      (mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
      (mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) hm with hσm
    have hgtop : (σm.grp ⟨n₀, hn₀⟩) < σm.grpMax + 1 :=
      Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n₀, hn₀⟩)
    have hq_me : u (n + 1) ∈ (mergedEntry
        (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice σm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩).s := by
      rw [mem_mergedEntry_s]; exact ⟨⟨n₀, hn₀⟩, rfl, h_rho_n⟩
    have hq_fin : u (n + 1) ∈
        (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).sets
        ⟨σm.grp ⟨n₀, hn₀⟩, by rw [finalComp_arity_eq_grpMax nba _ _ dec σs i hm]; exact hgtop⟩ :=
      finalComp_sets_mergedEntry nba σ σs dec (mRun nba σs dec (mInit nba σ) w n) (w n) i hm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩ hq_me
    obtain ⟨h', heq'⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
    have hprof : profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)
        = RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
          gfin := by
      rw [heq']
      exact RankTuple.rankProfileOf_eq_of_mem
        (c := (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple)
        (u (n + 1)) h' gfin (by rw [hgfin]; exact hq_fin)
    rw [hprof] at h34
    omega
  · omega


/-- **RC-case rank constraint (modular `k_never_red_rc_rank`):** if the run's
    successor entry `e_star` equals `rightChild p \ Wᵢ` and every pruned survivor
    of `e_star`'s set has rank `> k`, then `k < (s.comps i).rank p`. -/
lemma mRun_k_never_red_rc_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (_σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_gt : ∀ e' ∈ (mPruneOf nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (e_k : PreEntry Q) (_h_empty : ¬ e_k.s.Nonempty)
    (j₀ : Fin (s.comps i).arity)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ Relocate.Wi σ (mStep nba s x).comps i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (hr_k : e_k.r = k) (p : Fin (s.comps i).arity) :
    e_star.s = (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → k < ((s.comps i).rank p : ℕ) := by
  intro hq
  have hne_RC : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty := by rw [← hq]; exact hne_star
  by_contra hge
  rcases Nat.lt_or_ge ((s.comps i).rank p : ℕ) k with hlt | hge2
  · obtain ⟨e', he'mem, he's, he'r⟩ :=
      mPruneOf_rc_survivor_rank nba s x dec i k kdom p hlt hne_RC
    have hgt := h_gt e' he'mem (he's.trans hq.symm)
    rw [he'r] at hgt
    omega
  · have hrp : ((s.comps i).rank p : ℕ) = k :=
      le_antisymm (Nat.le_of_not_lt hge) hge2
    have hp_j0 : p = j₀ := (s.comps i).rank_injective
      (Fin.ext (by rw [hrp]; exact (hj₀r.symm.trans hr_k).symm))
    rw [hp_j0] at hq
    rw [hq, ← hj₀s] at hne_star
    exact _h_empty hne_star


/-- **Absorber contradiction (generic `PreSlice` port of `k_never_red_absorb`):**
    if `e_star` (slot `nE`, nonempty) precedes the empty entry `e_k` (slot `nK`,
    rank `k`) and all entries strictly between are empty, then a `prune`
    survivor of `e_star`'s set has rank `≤ k`, contradicting the floor `h_gt`. -/
lemma k_never_red_absorb_ps
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (ps : PreSlice Q) (k : ℕ) (e_star e_k : PreEntry Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (h_gt : ∀ e' ∈ (prune ps).slice, e'.s = e_star.s → k < e'.r)
    (nE nK : ℕ) (hnE : nE < ps.length) (hnK : nK < ps.length) (hlt : nE < nK)
    (hgetE : ps[nE]'hnE = e_star) (hgetK : ps[nK]'hnK = e_k)
    (hbetween : ∀ m, nE < m → m < nK → ∀ hm : m < ps.length,
      ¬ (ps[m]'hm).s.Nonempty) :
    False := by
  obtain ⟨s', hs_mem, hs_set, hs_r⟩ :=
    prune_survivor_le_of_empty_between ps nE nK hnE hnK hlt
      (by rw [hgetE]; exact hne_star) (by rw [hgetK]; exact h_empty) hbetween
  have h_slice : (prune ps).slice
      = (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s' ∈ (prune ps).slice := by
    rw [h_slice]; exact List.mem_reverse.mpr hs_mem
  have hgt := h_gt s' hs_prune (by rw [hs_set, hgetE])
  have hrk : s'.r ≤ k := by rw [hgetK, hr_k] at hs_r; exact hs_r
  omega




set_option maxHeartbeats 2000000 in
-- Large `mReloc`/`mPruneOf` terms; elaboration needs more heartbeats.
/-- **Positional split (modular `k_never_red_pos_split`):** either the rank-`k`
    position `j₀` is left of `p`, or a nonempty entry sits strictly between
    `p`'s RC slot and `e_k`'s slot (else the absorber contradicts `h_gt`). -/
lemma mRun_k_never_red_pos_split (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (_σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (e_star e_k : PreEntry Q) (j₀ p : Fin (s.comps i).arity) (rho : Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ Relocate.Wi σ (mStep nba s x).comps i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (h_gt : ∀ e' ∈ (mPruneOf nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (h_rho_star : rho ∈ e_star.s)
    (h_or : rho ∈ (MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ∨ rho ∈ (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i))
    (hp2 : 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (hp21 : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (h_slot : ((mReloc nba s x).comps i).toPreSlice[2 * (p : ℕ)]'hp2 = e_star
      ∨ ((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hp21 = e_star) :
    (j₀ : ℕ) < (p : ℕ) ∨ ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (j₀ : ℕ) ∧
      ∃ (hm : m < ((mReloc nba s x).comps i).toPreSlice.length),
        (((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty := by
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hlen : ((mReloc nba s x).comps i).toPreSlice.length = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length, harity]
  have hposj0 : 1 + 2 * (j₀ : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [harity]; have := j₀.isLt; omega
  have hj0lt : 1 + 2 * (j₀ : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
    rw [hlen]; have := j₀.isLt; omega
  have hslotK : ((mReloc nba s x).comps i).toPreSlice[1 + 2 * (j₀ : ℕ)]'hj0lt = e_k := by
    cases e_k with
    | mk sk rk =>
      rw [relocated_entry_rightChild nba s x i j₀ hposj0]
      rw [← hj₀s, ← hj₀r]
  have hlcrc : ∀ q ∈ (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i),
      q ∉ (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i) := by
    intro q hq hr
    simp only [MComponent.leftChild, MComponent.rightChild, Set.mem_sdiff,
      Set.mem_inter_iff] at hq hr
    exact hr.1.2 hq.1.2
  rcases h_or with hLc | hRc
  · have hslotE : ((mReloc nba s x).comps i).toPreSlice[2 * (p : ℕ)]'
        (by rw [hlen]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exact h
      · exfalso
        have hsetRC : (MComponent.rightChild nba (s.comps i) p x
            \ Relocate.Wi σ (mStep nba s x).comps i) = e_star.s := by
          rw [← congrArg PreEntry.s h, relocated_entry_rightChild nba s x i p
            (by rw [harity]; have := p.isLt; omega)]
        exact hlcrc _ hLc (by rw [hsetRC]; exact h_rho_star)
    by_cases hj0p : (j₀ : ℕ) < (p : ℕ)
    · exact Or.inl hj0p
    · right
      by_contra hcon
      push Not at hcon
      exact (k_never_red_absorb_ps (dec := dec) ((mReloc nba s x).comps i).toPreSlice k
        e_star e_k hne_star h_empty hr_k h_gt (2 * (p : ℕ)) (1 + 2 * (j₀ : ℕ))
        (by rw [hlen]; have := p.isLt; omega) hj0lt (by omega) hslotE hslotK
        (fun m h1 h2 hm => Set.not_nonempty_iff_eq_empty.mpr (hcon m h1 h2 hm))).elim
  · have hslotE : ((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'
        (by rw [hlen]; have := p.isLt; omega) = e_star := by
      rcases h_slot with h | h
      · exfalso
        have hsetLC : (MComponent.leftChild nba (s.comps i) p x
            \ Relocate.Wi σ (mStep nba s x).comps i) = e_star.s := by
          rw [← congrArg PreEntry.s h, relocated_entry_leftChild nba s x i p
            (by rw [harity]; have := p.isLt; omega)]
        exact hlcrc _ (by rw [hsetLC]; exact h_rho_star) hRc
      · exact h
    rcases Nat.lt_trichotomy (j₀ : ℕ) (p : ℕ) with hj0p | hj0p | hj0p
    · exact Or.inl hj0p
    · exfalso
      have hfin : j₀ = p := Fin.ext hj0p
      subst hfin
      exact h_empty (by rw [hslotK.symm.trans hslotE]; exact hne_star)
    · right
      by_contra hcon
      push Not at hcon
      exact (k_never_red_absorb_ps (dec := dec) ((mReloc nba s x).comps i).toPreSlice k
        e_star e_k hne_star h_empty hr_k h_gt (1 + 2 * (p : ℕ)) (1 + 2 * (j₀ : ℕ))
        (by rw [hlen]; have := p.isLt; omega) hj0lt (by omega) hslotE hslotK
        (fun m h1 h2 hm => Set.not_nonempty_iff_eq_empty.mpr (hcon m (by omega) h2 hm))).elim


omit [Fintype Q] in
/-- **The maximal nonempty slot below a bound** (generic slice fact): if some
    nonempty position lies in `(lo, k₀]` of `L`, there is a MAXIMAL such position.
    Descending induction on `k₀`. -/
lemma exists_max_nonempty_le (L : PreSlice Q) (lo k₀ : ℕ)
    (h : ∃ m, lo < m ∧ m ≤ k₀ ∧
      ∃ hm : m < L.length, (L[m]'hm).s.Nonempty) :
    ∃ m, lo < m ∧ m ≤ k₀ ∧
      (∃ hm : m < L.length, (L[m]'hm).s.Nonempty) ∧
      (∀ m', m < m' → m' ≤ k₀ →
        ∀ hm' : m' < L.length, ¬((L[m']'hm').s.Nonempty)) := by
  classical
  revert h
  induction k₀ with
  | zero =>
    intro hex
    obtain ⟨m, hm1, hm2, _, _⟩ := hex
    omega
  | succ k₁ ih =>
    intro hex
    by_cases htop : ∃ hm : k₁ + 1 < L.length, (L[k₁+1]'hm).s.Nonempty
    · refine ⟨k₁+1, ?_, by omega, htop, ?_⟩
      · obtain ⟨mm, hmm1, hmm2, _, _⟩ := hex; omega
      · intro m' hm'1 hm'2 hm'len hcon
        omega
    · obtain ⟨mm, hmm1, hmm2, hmm3⟩ := hex
      have hmm2' : mm ≤ k₁ := by
        rcases Nat.lt_or_ge mm (k₁ + 1) with hlt' | hge'
        · omega
        · have heq'' : mm = k₁ + 1 := by omega
          subst heq''
          exact absurd hmm3 htop
      obtain ⟨m'', hm1'', hm2'', hm3'', hm4''⟩ := ih ⟨mm, hmm1, hmm2', hmm3⟩
      refine ⟨m'', hm1'', by omega, hm3'', ?_⟩
      intro m' hm'1 hm'2 hm'len hcon
      rcases Nat.lt_or_ge m' (k₁ + 1) with hlt' | hge'
      · exact hm4'' m' hm'1 (by omega) hm'len hcon
      · have heq' : m' = k₁ + 1 := by omega
        subst heq'
        exact htop ⟨hm'len, hcon⟩


/-- **Every member of `e_star`'s group has rank `> k`** (modular
    `k_never_red_grp_gt`): a `≤ k` member would be `= k` (contra `k ∉` slice) or
    `< k` (a `<k` singleton, hence `n_s`, whose rank is `> k`). -/
lemma mRun_k_never_red_grp_gt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (hk : k ≤ mK nba s x dec)
    (h_not_mem : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (mPruneOf nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (hs_set : ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s = e_star.s) :
    ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp i'
        = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
  intro i' hig
  by_contra hle
  have hmem' : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r
      ∈ (mPruneOf nba s x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨((mPruneOf nba s x dec i).slice[i']'i'.isLt),
      List.getElem_mem i'.isLt, rfl⟩
  have hne_k : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r ≠ k := by
    intro h; rw [h] at hmem'; exact h_not_mem hmem'
  rcases Nat.lt_or_ge ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r k with hlt' | hge'
  · have hsingle :=
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).lt_k_single i' (Nat.lt_of_lt_of_le hlt' hk)
        ⟨n_s, hn_s⟩ hig.symm
    have hfin : (⟨n_s, hn_s⟩ : Fin (mPruneOf nba s x dec i).slice.length) = i' := Fin.ext hsingle
    subst hfin
    exact hle (h_gt _ (List.getElem_mem hn_s) hs_set)
  · omega

/-- **The merged image misses `k`** (modular `k_never_red_merged_missing`). -/
lemma mRun_k_never_red_merged_missing (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (h_not_mem : k ∉ (mPruneOf nba s x dec i).slice.map (·.r)) :
    k ∉ (mergeSlice (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)).map (·.r) := by
  intro hmem
  obtain ⟨idx, hidx, hidx_r⟩ := List.mem_iff_getElem.mp hmem
  have hidx_len : (idx : ℕ) <
      (mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm)).length := by
    rw [List.length_map] at hidx; exact hidx
  have hidx_grp : (idx : ℕ) < (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm).grpMax + 1 := by
    rw [← mergeSlice_length]
    exact hidx_len
  have hMent := mergeSlice_getElem (σs.choose (mPruneOf nba s x dec i).slice
    (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(idx : ℕ), hidx_grp⟩ hidx_len
  have hmap_idx :
      ((mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm)).map (·.r))[idx]'hidx
      = ((mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm))[idx]'hidx_len).r := by
    simp only [List.getElem_map]
  obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm)
    ⟨(idx : ℕ), hidx_grp⟩
  have hk_mem : ((mPruneOf nba s x dec i).slice[i'']'i''.isLt).r
      ∈ (mPruneOf nba s x dec i).slice.map (·.r) :=
    List.mem_map.mpr
      ⟨((mPruneOf nba s x dec i).slice[i'']'i''.isLt), List.getElem_mem i''.isLt, rfl⟩
  have hkey : ((mPruneOf nba s x dec i).slice[i'']'i''.isLt).r = k := by
    rw [← hi''r, ← congrArg PreEntry.r hMent, ← hmap_idx]; exact hidx_r
  rw [hkey] at hk_mem
  exact h_not_mem hk_mem


/-- **Pruned-slot → `finalComp` membership** (modular `comp_sets_of_pruned_slotσ`):
    a state in pruned slot `n`'s set lies in `finalComp`'s set at the merged
    position of `n`. -/
lemma mRun_pruned_slot_mem_finalComp (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (n : ℕ) (hn : n < (mPruneOf nba s x dec i).slice.length) (q : Q)
    (hq : q ∈ ((mPruneOf nba s x dec i).slice[n]'hn).s) :
    q ∈ (finalComp nba s x dec σs i).sets
      ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩ := by
  have hgtop : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n, hn⟩
      < (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grpMax + 1 :=
    Nat.lt_succ_of_le ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩)
  have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)
      ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩, hgtop⟩).s := by
    rw [mem_mergedEntry_s]
    exact ⟨⟨n, hn⟩, rfl, hq⟩
  exact finalComp_sets_mergedEntry nba σ σs dec s x i hm _ hq_me


/-- **`rankShift` drops by one past a missing rank:** if `k < r` and `k` is
    absent from the (nodup) rank list, then `rankShift ranks r ≤ r - 1`
    (the present ranks `< r` inject into `{0,…,r-1} \ {k}`). -/
lemma rankShift_le_pred_of_missing {ranks : List ℕ} {k r : ℕ}
    (hnd : ranks.Nodup) (hklt : k < r) (hkmiss : k ∉ ranks) :
    rankShift ranks r ≤ r - 1 := by
  unfold rankShift
  set l := ranks.filter (fun x => decide (x < r)) with hl
  have hndl : l.Nodup := hnd.filter _
  have hsub : l.toFinset ⊆ (Finset.Iio r).erase k := by
    intro x hx
    rw [List.mem_toFinset, hl, List.mem_filter] at hx
    simp only [decide_eq_true_iff] at hx
    rw [Finset.mem_erase, Finset.mem_Iio]
    exact ⟨fun hxk => hkmiss (hxk ▸ hx.1), hx.2⟩
  rw [← List.toFinset_card_of_nodup hndl]
  calc (ranks.filter (fun x => decide (x < r))).toFinset.card
      ≤ ((Finset.Iio r).erase k).card := Finset.card_le_card hsub
    _ = (Finset.Iio r).card - 1 := Finset.card_erase_of_mem (Finset.mem_Iio.mpr hklt)
    _ = r - 1 := by simp


/-- **Pruned-slice ranks stay in the pre-slice `imgAlphaHat`:** every rank of a
    `prune` survivor is a pre-slice entry's rank or a `ranksAtEmpty` value. -/
lemma prune_slice_rank_mem_imgAlphaHat (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (r : ℕ)
    (hr : r ∈ (prune ps).slice.map (·.r)) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  rcases consolidated_rank_tracking ps r hr with hrae | ⟨e, he, _, her⟩
  · exact ranksAtEmpty_mem_imgAlphaHat ps r hrae
  · rw [← her]; exact imgAlphaHat_mem_of_mem ps e he

/-- **Origin of a pruned rank below `poolSize`:** a pruned-slice rank `r` with
    `r < s.poolSize` is an old rank `(s.comps i).rank m`. -/
lemma mPruneOf_pruned_lt_pool_origin (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (r : ℕ)
    (hr_mem : r ∈ (mPruneOf nba s x dec i).slice.map (·.r)) (hr_pool : r < s.poolSize) :
    ∃ m : Fin (s.comps i).arity, r = ((s.comps i).rank m : ℕ) := by
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hprune : mPruneOf nba s x dec i = prune ps (dec := dec) := by
    unfold mPruneOf MComponent.mPrune
    rw [hps, mReloc_toPreSlice]
  rw [hprune] at hr_mem
  have hhat : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat :=
    prune_slice_rank_mem_imgAlphaHat ps r hr_mem
  obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps r hhat
  rw [hps, mReloc_toPreSlice] at he_mem
  rcases List.mem_append.mp he_mem with hmap | hsingle
  · obtain ⟨e0, he0_mem, he0_eq⟩ := List.mem_map.mp hmap
    have he0_r : e0.r = r := (congrArg PreEntry.r he0_eq).trans he_r
    rcases mStep_preSlice_rank_shape nba s x i e0 he0_mem with hfresh | hold
    · rw [he0_r] at hfresh; omega
    · obtain ⟨m, hm⟩ := hold
      exact ⟨m, he0_r ▸ hm⟩
  · rw [List.mem_singleton] at hsingle
    rw [← he_r, hsingle] at hr_pool
    simp only [mStep, stepPool] at hr_pool
    omega


/-- **Merged-slice ranks are pruned-slice ranks:** a rank in
    `(mergedSlices i).map (·.r)` is a rank of tuple `i`'s pruned slice. -/
lemma mergedSlices_rank_mem_pruned (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mergedSlices nba s x dec σs i).map (·.r)) :
    r ∈ (mPruneOf nba s x dec i).slice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hm : 0 < (mPruneOf nba s x dec i).slice.length := by
    by_contra h0
    have hnil : mergedSlices nba s x dec σs i = [] := by
      unfold mergedSlices; rw [dite_eq_right h0]
    rw [hnil] at he; exact absurd he List.not_mem_nil
  rw [mergedSlices_pos nba s x dec σs i hm, mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨g, rfl⟩ := he
  obtain ⟨m, _, hmr⟩ := mergedEntry_rank_mem
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm) g
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, hmr.symm.trans her⟩

/-- **`k` (a dropped old rank of tuple `i`) is absent from `allRanks`:** since
    per-tuple rank sets are disjoint and `k < poolSize` is an old rank, `k` can
    only appear in `allRanks` as tuple `i`'s pruned rank — but `hMk` excludes
    that. -/
lemma k_not_mem_allRanks_of_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j₀ : Fin (s.comps i).arity)
    (hMk : ((s.comps i).rank j₀ : ℕ) ∉ (mPruneOf nba s x dec i).slice.map (·.r)) :
    ((s.comps i).rank j₀ : ℕ) ∉ allRanks nba s x dec σs := by
  intro hmem
  rw [allRanks, List.mem_flatten] at hmem
  obtain ⟨l, hl_mem, hk_l⟩ := hmem
  rw [List.mem_ofFn] at hl_mem
  obtain ⟨i', rfl⟩ := hl_mem
  have hk_pr : ((s.comps i).rank j₀ : ℕ) ∈ (mPruneOf nba s x dec i').slice.map (·.r) :=
    mergedSlices_rank_mem_pruned nba σ σs dec s x i' _ hk_l
  have hk_pool : ((s.comps i).rank j₀ : ℕ) < s.poolSize := ((s.comps i).rank j₀).isLt
  obtain ⟨m, hm⟩ := mPruneOf_pruned_lt_pool_origin nba σ s x dec i' _ hk_pr hk_pool
  have hii : i' = i := by
    by_contra hne
    have hdisj := s.rank_disjoint i' i hne
    have hki : (s.comps i).rank j₀ ∈ (s.comps i).rankSet := Set.mem_range.mpr ⟨j₀, rfl⟩
    have hki' : (s.comps i).rank j₀ ∈ (s.comps i').rankSet := by
      rw [show (s.comps i).rank j₀ = (s.comps i').rank m from Fin.ext hm]
      exact Set.mem_range.mpr ⟨m, rfl⟩
    exact Set.disjoint_left.mp hdisj hki' hki
  exact hMk (hii ▸ hk_pr)


set_option maxHeartbeats 3000000 in
-- Large merge/`finalComp` terms; elaboration needs more heartbeats.
/-- **Dense-rerank drop (modular `k_never_red_dropσ`):** the `finalComp` rank at
    the merged position of `n_s` (identified by `hpos_val`) is `≤ pr[n_s].r - 1`. -/
lemma mRun_k_never_red_dropσ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (hk_all : k ∉ allRanks nba s x dec σs)
    (hk_lt_merged : k < (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)
      ⟨(mergeSlotOf (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩⟩).r)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (hpos_val : (pos_i1 : ℕ) = (mergeSlotOf (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ)) :
    ((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r - 1 := by
  classical
  let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
  let g0 : Fin (σm.grpMax + 1) :=
    ⟨(mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ), mergeSlotOf_lt_grpMax σm ⟨n_s, hn_s⟩⟩
  have hg0v : (g0 : ℕ) = (mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ) := rfl
  let gj : Fin (mergedSlices nba s x dec σs i).length :=
    ⟨(g0 : ℕ), by
      have hms := mergedSlices_pos nba s x dec σs i hm
      rw [hms, mergeSlice_length]; exact g0.isLt⟩
  have hfin : (pos_i1 : Fin (mergedSlices nba s x dec σs i).length) = gj := by
    apply Fin.ext
    change (pos_i1 : ℕ) = (g0 : ℕ)
    rw [hpos_val, hg0v]
  have hkey : (mergedSlices nba s x dec σs i).get
        (pos_i1 : Fin (mergedSlices nba s x dec σs i).length)
      = (mergedSlices nba s x dec σs i).get gj :=
    congrArg (fun f => (mergedSlices nba s x dec σs i).get f) hfin
  have hrankval : ((finalComp nba s x dec σs i).rank pos_i1).val
      = rankShift (allRanks nba s x dec σs)
        (mergedEntry (mPruneOf nba s x dec i).slice σm g0).r := by
    rw [finalComp_rank_val, hkey,
      mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0]
  have hdrop : rankShift (allRanks nba s x dec σs)
      (mergedEntry (mPruneOf nba s x dec i).slice σm g0).r
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm g0).r - 1 :=
    rankShift_le_pred_of_missing (allRanks_nodup nba s x dec σs) hk_lt_merged hk_all
  have hle : (mergedEntry (mPruneOf nba s x dec i).slice σm g0).r
      ≤ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r :=
    mergedEntry_rank_le_of_grp' σm ⟨n_s, hn_s⟩ g0
      (by rw [hg0v]; exact (mergeSlotOf_val σm ⟨n_s, hn_s⟩).symm)
  rw [hrankval]
  exact hdrop.trans (Nat.pred_le_pred hle)


set_option maxHeartbeats 2000000 in
-- Large `finalComp`/`profileAtGlobal` terms; elaboration needs more heartbeats.
/-- **Landing engine (modular `k_never_red_landing`):** any node `v'` strictly
    right of `pos_i1` with rank below the old boundary forces a chain node `z`
    on the new σ-path (rank `< k`), using `walkUp_landing` + the boundary engine. -/
lemma mRun_k_never_red_landing (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (h_at_i1 : profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)
      = RankTuple.rankProfile
        (finalComp nba s x dec σs i).toRankTuple pos_i1)
    (h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))) :
    ∀ v' : Fin (finalComp nba s x dec σs i).arity,
      (pos_i1 : ℕ) < (v' : ℕ) →
      ((finalComp nba s x dec σs i).rank v').val
        < kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) →
      ∃ z : Fin (finalComp nba s x dec σs i).arity,
        ((finalComp nba s x dec σs i).rank z).val
          ∈ RankTuple.rankProfile
            (finalComp nba s x dec σs i).toRankTuple pos_i1 ∧
        ((z : ℕ) ≤ (v' : ℕ)) ∧
        ((finalComp nba s x dec σs i).rank z).val < k := by
  intro v' hv'_lt hv'_le
  have harity_pos : 1 ≤ (finalComp nba s x dec σs i).toRankTuple.arity := by
    have := pos_i1.isLt; omega
  have hfuel : (finalComp nba s x dec σs i).toRankTuple.arity
    - 1 + 1 = (finalComp nba s x dec σs i).toRankTuple.arity
    := by omega
  obtain ⟨z, hz_mem, hz_le, hz_rank⟩ :=
    RankTuple.walkUp_landing (finalComp nba s x dec σs i).toRankTuple v'
      ((finalComp nba s x dec σs i).toRankTuple.arity - 1) pos_i1 hv'_lt
      (by have h3 := h_fact3; have hme := h_meq; omega)
      (by have := v'.isLt; omega)
  rw [hfuel] at hz_mem
  have hmem_prof : ((finalComp nba s x dec σs i).toRankTuple.rank z).val ∈
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple pos_i1 := by
    rw [RankTuple.rankProfile, List.mem_reverse]; exact hz_mem
  have hlt_cut : ((finalComp nba s x dec σs i).toRankTuple.rank z).val
      < kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
    rw [← h_meq]; omega
  refine ⟨z, hmem_prof, hz_le, ?_⟩
  by_contra hge
  push Not at hge
  have hlt_k := RankTuple.rankProfile_lt_kcutLast_lt_k (finalComp nba s x dec σs i).toRankTuple
    pos_i1 k ((finalComp nba s x dec σs i).toRankTuple.rank z).val
    hmem_prof (by rw [← h_at_i1]; exact hlt_cut)
  omega


set_option maxHeartbeats 3000000 in
-- Large `mReloc`/`mPruneOf`/`profileAtGlobal` terms; elaboration needs heartbeats.
/-- **Case-3 residual of the k-never-red endgame (modular `k_never_red_res3`):**
    if the rank-`mᵢ` entry (slot `1+2B`) is empty and every entry strictly between
    an `e_star`-slot `lo < 1+2B` and `1+2B` includes a nonempty one, the maximal
    such nonempty entry's survivor is a witness for the recursive residual `h_res`. -/
lemma mRun_k_never_red_res3 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ) (s : MacroState Q σ) (x : Symbol)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (n_s : ℕ)
    (h_res : ∀ (t : ℕ)
      (ht : t < ((mReloc nba s x).comps i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : (((mReloc nba s x).comps i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < ((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
        dec))).slice.length) (_hnslt : n_s < n_v)
      (_hrle : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_v]'hnv).r
        ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
      (_hset : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_v]'hnv).s
        = (((mReloc nba s x).comps i).toPreSlice[t]'ht).s),
      False)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s : n_s < ((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice.length)
    (hn_s_eq : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s) = e_s)
    (hB_r : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).r
      = kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :
    ∀ lo : ℕ, lo < 1 + 2 * (B : ℕ) →
      (∃ hlo' : lo < ((mReloc nba s x).comps i).toPreSlice.length,
        (((mReloc nba s x).comps i).toPreSlice[lo]'hlo') = e_star) →
      ¬(((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty →
      (∃ m, lo < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < ((mReloc nba s x).comps i).toPreSlice.length,
          (((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty) → False := by
  intro lo hlo hlo_star hj_empty hbet
  have hdesc : ∀ k₀ : ℕ, k₀ ≤ 1 + 2 * (B : ℕ) →
      (∃ m, lo < m ∧ m ≤ k₀ ∧ ∃ hm : m < ((mReloc nba s x).comps i).toPreSlice.length, (((mReloc
        nba s x).comps i).toPreSlice[m]'hm).s.Nonempty) →
      ∃ m, lo < m ∧ m ≤ k₀ ∧ (∃ hm : m < ((mReloc nba s x).comps i).toPreSlice.length, (((mReloc
        nba s x).comps i).toPreSlice[m]'hm).s.Nonempty) ∧
        (∀ m', m < m' → m' ≤ k₀ → ∀ hm' : m' < ((mReloc nba s x).comps i).toPreSlice.length,
          ¬((((mReloc nba s x).comps i).toPreSlice[m']'hm').s.Nonempty)) :=
    fun k₀ _ hk => exists_max_nonempty_le ((mReloc nba s x).comps i).toPreSlice lo k₀ hk
  obtain ⟨m, hm1, hm2, ⟨hm, hmne⟩, hmaxi⟩ := hdesc (2 * (B : ℕ))
    (by have h := hB_slot_lt; omega)
    (by obtain ⟨m₀, hm01, hm02, hm03⟩ := hbet
        exact ⟨m₀, hm01, by omega, hm03⟩)
  obtain ⟨s', hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between ((mReloc nba s x).comps i).toPreSlice m (1 + 2 * (B : ℕ)) hm
      hB_slot_lt
      (by omega) hmne hj_empty
      (by intro m'' hm''1 hm''2 hm''len hcon
          exact hmaxi m'' hm''1 (by omega) hm''len hcon)
  have hs_prune : s' ∈ ((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice := by
    rw [prune_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hv''_ord : n_s < v'' := by
    have hstep_disj := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
    have hps_star : (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
      dec))).slice[n_s]'hn_s).s = e_star.s :=
      (congrArg PreEntry.s hn_s_eq).trans he_s_s
    obtain ⟨hlo'', hlo_get⟩ := hlo_star
    have hv''_set : (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
      dec))).slice[v'']'hv''_lt).s = (((mReloc nba s x).comps i).toPreSlice[m]'hm).s := by
      rw [hv''_eq]; exact hs_set
    exact prune_survivor_index_lt ((mReloc nba s x).comps i).toPreSlice hstep_disj hlo'' hm (by
      omega)
      (by rw [hlo_get]; exact hne_star) hmne hn_s hv''_lt
      (by rw [hps_star, hlo_get]) hv''_set
  have hrle'' : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[v'']'hv''_lt).r
      ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
    have h1 := hs_rle
    have h2 := hB_r
    have h3 : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[v'']'hv''_lt).r =
      s'.r := by rw [hv''_eq]
    omega
  exact (h_res m hm (by omega) hmne v'' hv''_lt hv''_ord hrle''
    (by rw [hv''_eq]; exact hs_set)).elim


set_option maxHeartbeats 2000000 in
-- Large `mReloc`/`mPruneOf`/`profileAtGlobal` terms; elaboration needs heartbeats.
/-- **Case 2 of the k-never-red endgame (modular `k_never_red_case2`):** if the
    `e_star`-slot `nE < 2B+1`, all entries strictly between `nE` and `2B+1` are
    empty, and the rank-`mᵢ` entry `2B+1` is empty, then False (the `α̃` chain
    `kcutLast ≤ α̃-new ≤ α̃-pruned − 1 ≤ kcutLast` contradicts itself). -/
lemma mRun_k_never_red_case2 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ) (s : MacroState Q σ) (x : Symbol)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_rho_star : u (n + 1) ∈ e_star.s)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (h_rho_pruned_ns : u (n + 1) ∈ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s)
    (hgrp_gt : ∀ (i' : Fin (mPruneOf nba s x dec i).slice.length),
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp i' =
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (hB_r : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).r =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (h_dropσ : ((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r - 1) :
    ∀ nE : ℕ, (hnE : nE < ((mReloc nba s x).comps i).toPreSlice.length) →
      (hnEj : nE < 1 + 2 * (B : ℕ)) →
      (((mReloc nba s x).comps i).toPreSlice[nE]'hnE) = e_star →
      (∀ m, nE < m → m < 1 + 2 * (B : ℕ) →
        ∀ hm : m < ((mReloc nba s x).comps i).toPreSlice.length,
          ¬ ((((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty)) →
      ¬ (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty →
      False := by
  intro nE hnE hnEj hgetE hbetween hemptyB
  obtain ⟨s', hs_mem, hs_set, hs_rle⟩ :=
    prune_survivor_le_of_empty_between ((mReloc nba s x).comps i).toPreSlice nE
      (1 + 2 * (B : ℕ)) hnE hB_slot_lt hnEj
      (by rw [hgetE]; exact hne_star) hemptyB hbetween
  rw [hgetE] at hs_set
  have hs_prune : s' ∈ (mPruneOf nba s x dec i).slice := by
    change s' ∈ (prune ((mReloc nba s x).comps i).toPreSlice).slice
    rw [prune_slice]; exact List.mem_reverse.mpr hs_mem
  obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp hs_prune
  have hsame2 : nE2 = n_s := by
    by_contra hne
    have hdisj := prune_slice_pairwise_disjoint ((mReloc nba s x).comps i).toPreSlice
      (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
    have hm1 : u (n + 1) ∈ ((mPruneOf nba s x dec i).slice[nE2]'hnE2).s := by
      rw [hnE2_eq, hs_set]; exact h_rho_star
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hd : Disjoint ((mPruneOf nba s x dec i).slice[nE2]'hnE2).s
          ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s :=
        List.pairwise_iff_get.mp hdisj _ _ hlt
      exact Set.disjoint_left.mp hd hm1 h_rho_pruned_ns
    · have hd : Disjoint ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s
          ((mPruneOf nba s x dec i).slice[nE2]'hnE2).s :=
        List.pairwise_iff_get.mp hdisj _ _ hgt
      exact Set.disjoint_left.mp hd h_rho_pruned_ns hm1
  have halpha_le : ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r
      ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
    have h1 : ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r
        = ((mPruneOf nba s x dec i).slice[nE2]'hnE2).r := by
      subst hsame2; rfl
    rw [h1, hnE2_eq]
    exact hs_rle.trans hB_r.le
  have h_alpha_gt : k < ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r :=
    hgrp_gt ⟨n_s, hn_s⟩ rfl
  have hme := h_meq
  have hf3 := h_fact3
  have hdr := h_dropσ
  omega


set_option maxHeartbeats 3000000 in
-- Large `mReloc`/`mPruneOf`/`profileAtGlobal` terms; elaboration needs heartbeats.
/-- **The `n_s < v''` order fact of the residual kill (modular
    `k_never_red_tail_ord`):** the run-successor slot `n_s` lies strictly left of
    the RC(`B`)-survivor slot `v''` (`prune_survivor_index_lt`; the `p = B` case
    is excluded by the skeleton-chain contradiction). -/
lemma mRun_k_never_red_tail_ord (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ) (s : MacroState Q σ) (x : Symbol)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (n_s : ℕ) (hn_s : n_s < ((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
      dec))).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ ((mReloc nba s x).comps i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s) = e_s)
    (h_rho_star : u (n + 1) ∈ e_star.s)
    (_hm : 0 < ((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice.length)
    (h_rho_pruned_ns : u (n + 1) ∈ (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
      dec))).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ ((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice, e'.s =
      e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (hB_r : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).r =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (pos_i : ℕ)
    (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length)
    (hrank_c : ((finalComp nba s x dec σs i).rank pos_i1).val
      = rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (h_dropσ : ((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : (((mReloc nba s x).comps i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (e_v : PreEntry Q)
    (he_v_set : e_v.s = (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s)
    (v'' : ℕ) (hv''_lt : v'' < ((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
      dec))).slice.length)
    (hv''_eq : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[v'']'hv''_lt) =
      e_v)
    (hRCB : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty) :
    n_s < v'' := by
  have hstep_disj := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hps_star : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).s
    = e_star.s :=
    (congrArg PreEntry.s hn_s_eq).trans he_s_s
  have hv''_set : (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
    dec))).slice[v'']'hv''_lt).s =
    (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s := by
    rw [hv''_eq]; exact he_v_set
  rcases h_slot with hE | hE
  · exact prune_survivor_index_lt ((mReloc nba s x).comps i).toPreSlice hstep_disj
      h2p hB_slot_lt (by have h1 := hp_le; have h2 := hB_ge; omega)
      (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt
      (by rw [hps_star, hE]) hv''_set
  · rcases Nat.lt_or_ge (p : ℕ) (B : ℕ) with hpb | hpB
    · exact prune_survivor_index_lt ((mReloc nba s x).comps i).toPreSlice hstep_disj
        h2p1 hB_slot_lt (by omega)
        (by rw [hE]; exact hne_star) hRCB hn_s hv''_lt
        (by rw [hps_star, hE]) hv''_set
    · -- p = B: e* = the mᵢ-entry itself; the skeleton chain kills
      have hpB_eq : (B : ℕ) = (p : ℕ) := by omega
      have hBp : B = p := Fin.ext hpB_eq
      subst hBp
      have he_r : e_star.r = kcutLast k (profileAtGlobal nba σ σs dec w u i
          hstart hrun hprt n) := by
        rw [← hE]; exact hB_r
      obtain ⟨e_s2, he_s2_mem, he_s2_set, he_s2_rle⟩ :=
        nonempty_entry_survives_prune_rank_le
          ((mReloc nba s x).comps i).toPreSlice e_star he_star hne_star
      have hps2 : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r
        = e_s2.r := by
        have hstep_pair := prune_slice_pairwise_disjoint
          ((mReloc nba s x).comps i).toPreSlice hstep_disj
        obtain ⟨nE2, hnE2, hnE2_eq⟩ := List.mem_iff_getElem.mp he_s2_mem
        have hsame2 : nE2 = n_s := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hd : Disjoint (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
            dec))).slice[nE2]'hnE2).s
                (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).s :=
              List.pairwise_iff_get.mp hstep_pair _ _ hlt
            have hm1 : u (n + 1) ∈ (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
              dec))).slice[nE2]'hnE2).s := by
              rw [hnE2_eq, he_s2_set]; exact h_rho_star
            exact Set.disjoint_left.mp hd hm1 h_rho_pruned_ns
          · have hd : Disjoint (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
            dec))).slice[n_s]'hn_s).s
                (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[nE2]'hnE2).s :=
              List.pairwise_iff_get.mp hstep_pair _ _ hgt
            have hm1 : u (n + 1) ∈ (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
              dec))).slice[nE2]'hnE2).s := by
              rw [hnE2_eq, he_s2_set]; exact h_rho_star
            exact Set.disjoint_left.mp hd h_rho_pruned_ns hm1
        subst hsame2
        have hpe2 : hnE2 = hn_s := Subsingleton.elim _ _
        rw [hpe2] at hnE2_eq
        rw [hnE2_eq]
      have hchain1 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) ≤
          rankShift (allRanks nba s x dec σs)
            ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'hn_n).r := by
        have h1' := h_fact3
        rw [hrank_c] at h1'
        rw [h_meq]
        exact h1'
      have h_dropσ' : rankShift (allRanks nba s x dec σs)
            ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'hn_n).r
          ≤ (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r - 1 :=
            by
        rw [← hrank_c]; exact h_dropσ
      have hchain2 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) ≤
          (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r - 1 :=
        hchain1.trans h_dropσ' 
      have hRpos : 0 < (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
        dec))).slice[n_s]'hn_s).r :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (h_gt _ (List.getElem_mem hn_s)
          ((congrArg PreEntry.s hn_s_eq).trans he_s_s))
      have h8 : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r ≤
          kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
        rw [hps2]
        exact le_trans he_s2_rle he_r.le
      have hcon : (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) <
          (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :=
        lt_of_le_of_lt hchain2
          (lt_of_lt_of_le (Nat.sub_lt hRpos (by omega)) h8)
      exact absurd hcon (Nat.lt_irrefl _)


/-- **`mPruneOf` is literally the `prune` of the relocated pre-slice. -/
lemma mPruneOf_eq_prune (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) :
    mPruneOf nba s x dec i
      = prune ((mReloc nba s x).comps i).toPreSlice (dec := dec) := rfl


/-- **Modular `k_never_red_res_jz_gt_B`:** the `< k` landing index `j_z` lies
    strictly root-side of the cut witness `B`.  A pure rank-profile argument:
    `rp j_z` is a prefix of `rp B`, so `j_z` is on `B`'s walk (hence `B ≤ j_z`);
    equality would force `kcutLast = rank j_z < k ≤ kcutLast`. -/
lemma mRun_k_never_red_res_jz_gt_B (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ) {poolSize : ℕ} (c : RankTuple Q poolSize)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (pos_i B j_z : Fin c.arity)
    (hB_rank : (c.rank B : ℕ) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (h_at' : profileAtGlobal nba σ σs dec w u i hstart hrun hprt n =
      RankTuple.rankProfile c pos_i)
    (h_mi_prof : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) ∈
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
    (hjz_prof : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c pos_i)
    (hjz_lt_k : (c.rank j_z : ℕ) < k) :
    (B : ℕ) < (j_z : ℕ) := by
  obtain ⟨restB, hrestB⟩ := RankTuple.rankProfile_prefix_of_mem c (i := pos_i) (u := B)
    (by rw [hB_rank, ← h_at']; exact h_mi_prof)
  obtain ⟨restz, hrestz⟩ := RankTuple.rankProfile_prefix_of_mem c (i := pos_i) (u := j_z)
    hjz_prof
  have hlastB := RankTuple.rankProfile_last c B
  have hlastz := RankTuple.rankProfile_last c j_z
  rcases Nat.le_total (RankTuple.rankProfile c B).length
    (RankTuple.rankProfile c j_z).length with hlen | hlen
  · exfalso
    have h1 : (RankTuple.rankProfile c j_z ++ restz).take (RankTuple.rankProfile c B).length
        = RankTuple.rankProfile c B := by
      rw [← hrestz, hrestB, List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
    have hpfx : RankTuple.rankProfile c B <+: RankTuple.rankProfile c j_z := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemB : (c.rank B : ℕ) ∈ RankTuple.rankProfile c B :=
      List.mem_of_getLast? hlastB
    have hmemB' : (c.rank B : ℕ) ∈ RankTuple.rankProfile c j_z := by
      rw [← ht']; exact List.mem_append_left _ hmemB
    have hmemB'' : (c.rank B : ℕ) ∈ RankTuple.walkUp c c.arity j_z := by
      simp only [RankTuple.rankProfile, List.mem_reverse] at hmemB'
      exact hmemB'
    have hle := RankTuple.walkUp_rank_le_head c c.arity j_z _ hmemB''
    rw [hB_rank] at hle
    have h1 := hjz_lt_k
    have h2 := h_step3_4
    omega
  · have h1 : (RankTuple.rankProfile c B ++ restB).take (RankTuple.rankProfile c j_z).length
        = RankTuple.rankProfile c j_z := by
      rw [← hrestB, hrestz, List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
    have hpfx : RankTuple.rankProfile c j_z <+: RankTuple.rankProfile c B := by
      rw [← h1, List.take_append_of_le_length hlen]
      exact List.take_prefix _ _
    obtain ⟨t', ht'⟩ := hpfx
    have hmemz : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c j_z :=
      List.mem_of_getLast? hlastz
    have hmemz' : (c.rank j_z : ℕ) ∈ RankTuple.rankProfile c B := by
      rw [← ht']; exact List.mem_append_left _ hmemz
    have hmemz'' : (c.rank j_z : ℕ) ∈ RankTuple.walkUp c c.arity B := by
      simp only [RankTuple.rankProfile, List.mem_reverse] at hmemz'
      exact hmemz'
    obtain ⟨u', hu_rk, hu_ge⟩ := RankTuple.walkUp_mem_rank_pos c c.arity B _ hmemz''
    have hueq : u' = j_z := c.rank_injective (Fin.ext (by rw [hu_rk]))
    have hne : (j_z : ℕ) ≠ (B : ℕ) := by
      intro hcon
      have hcon' : j_z = B := Fin.ext hcon
      subst hcon'
      have ha := hjz_lt_k
      have hb := hB_rank
      have hc := h_step3_4
      omega
    omega


/-- **Modular `hz_raw_lt`:** a `< k` `finalComp` rank has a `< k` merged raw rank
    (contrapositive of `finalComp_rank_ge_k_of_merged_ge`).  Used in the
    k-never-red residual to bring the landing rank below `k` before applying
    `finalComp_rank_eq_merged_of_lt_k`. -/
lemma finalComp_merged_rank_lt_of_rank_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : ((finalComp nba s x dec σs i).rank g).val < k) :
    ((mergedSlices nba s x dec σs i).get g).r < k := by
  by_contra hcon
  push Not at hcon
  have := finalComp_rank_ge_k_of_merged_ge nba s x dec σs i hdense g hcon
  omega


/-- **The `hrle'` rank bound of the modular k-never-red residual:** the merged
    group of the residual slot `n_v` lands at a `finalComp` rank `< kcutLast`.
    This is what lets the landing fire.  Strictness comes from the missing-`k`
    drop (`k ∉ allRanks`) or, when `kcutLast = k`, from `h_hat_not`. -/
lemma mRun_k_never_red_res_grp_rank_lt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (n_v : ℕ) (hnv : n_v < (mPruneOf nba s x dec i).slice.length)
    (hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (hbnd : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (mergedSlices nba s x dec σs i).length) :
    ((finalComp nba s x dec σs i).rank ⟨(σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val
      < kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
  have hpos_bnd' : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm).grpMax + 1 := by
    have h1 : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (mergeSlice (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm)).length := by
      rw [← mergedSlices_pos nba s x dec σs i hm]; exact hbnd
    have h2 := mergeSlice_length (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm)
    omega
  have hbndM : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (mergeSlice (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    rw [← mergedSlices_pos nba s x dec σs i hm]; exact hbnd
  have hkey : ((mergedSlices nba s x dec σs i).get (⟨(σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩
        : Fin (finalComp nba s x dec σs i).arity)).r =
      (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r := by
    have h1 : (mergedSlices nba s x dec σs i).get (⟨(σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩
        : Fin (finalComp nba s x dec σs i).arity) =
        (mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm))[(σs.choose (mPruneOf nba s x dec i).slice
            (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩]'hbndM :=
      List.getElem_of_eq (mergedSlices_pos nba s x dec σs i hm) _
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm)
      ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩ hbndM)
  have hMv : (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r ≤
      ((mPruneOf nba s x dec i).slice[n_v]'hnv).r :=
    mergedEntry_rank_le_of_grp' (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_v, hnv⟩
      ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩ rfl
  have hrank : ((finalComp nba s x dec σs i).rank ⟨(σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val =
      rankShift (allRanks nba s x dec σs) (mergedEntry (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
            (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r := by
    rw [finalComp_rank_val, hkey]
  have hE1 := rankShift_allRanks_le nba s x dec σs (mergedEntry (mPruneOf nba s x dec i).slice
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
  rcases Nat.lt_or_ge (((mPruneOf nba s x dec i).slice[n_v]'hnv).r)
    (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) with hlt | hge
  · omega
  · rcases Nat.lt_or_ge k (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun
        hprt n)) with hmik | hmike
    · by_cases hklt : k < (mergedEntry (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
            (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r
      · have hdrop : rankShift (allRanks nba s x dec σs) (mergedEntry (mPruneOf nba s x dec i).slice
            (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
              (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
                (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r ≤
            (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
              (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(σs.choose (mPruneOf nba s x dec i).slice
                (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hpos_bnd'⟩).r - 1 := by
          apply rankShift_le_pred_of_missing (allRanks_nodup nba s x dec σs) _ hk_not_allRanks
          omega
        omega
      · omega
    · have hm_eq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
          = k := by omega
      have hslice_eq : ((mPruneOf nba s x dec i).slice[n_v]'hnv).r = k := by omega
      have hmemk : k ∈ (mPruneOf nba s x dec i).slice.map (·.r) :=
        List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
      exact absurd hmemk h_hat_not

/-- **The `huv_gt` drop-chain of the modular k-never-red residual:** the residual
    slot `n_v > n_s` merges strictly right of `pos_i1`.  The same-group case dies:
    everything collapses onto `pos_i1`, forcing either the missing-`k` drop
    (`k ∉ allRanks`) or `k ∈ slice` (contradicting `h_hat_not`). -/
lemma mRun_k_never_red_res_grp_gt_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (n_s n_v : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (hnv : n_v < (mPruneOf nba s x dec i).slice.length) (hnslt : n_s < n_v)
    (hgrp_s : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) ≤
      ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :
    (pos_i1 : ℕ) < (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ := by
  by_contra hle
  push Not at hle
  have hmono := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm).mono ⟨n_s, hn_s⟩ ⟨n_v, hnv⟩ (Nat.le_of_lt hnslt)
  have heq : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ = (pos_i1 : ℕ) := by omega
  have hbndM : (pos_i1 : ℕ) < (mergeSlice (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    have h1 : (pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length := pos_i1.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    exact h1
  have hpos_bnd : (pos_i1 : ℕ) < (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm).grpMax + 1 := by
    have h2 := mergeSlice_length (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm)
    omega
  have hinf : (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r ≤
      ((mPruneOf nba s x dec i).slice[n_v]'hnv).r :=
    mergedEntry_rank_le_of_grp' (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_v, hnv⟩ ⟨(pos_i1 : ℕ), hpos_bnd⟩ heq
  have hkey : ((mergedSlices nba s x dec σs i).get pos_i1).r =
      (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    have h1 : (mergedSlices nba s x dec σs i).get pos_i1 =
        (mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm))[(pos_i1 : ℕ)]'hbndM :=
      List.getElem_of_eq (mergedSlices_pos nba s x dec σs i hm) pos_i1.isLt
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩ hbndM)
  have hrank_c : ((finalComp nba s x dec σs i).rank pos_i1).val =
      rankShift (allRanks nba s x dec σs) (mergedEntry (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r := by
    rw [finalComp_rank_val, hkey]
  have hE1 := rankShift_allRanks_le nba s x dec σs (mergedEntry (mPruneOf nba s x dec i).slice
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r
  have hme' := h_meq
  rcases Nat.lt_or_ge k (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun
      hprt n)) with hmik | hmike
  · have hdrop : rankShift (allRanks nba s x dec σs) (mergedEntry (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r ≤
        (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(pos_i1 : ℕ), hpos_bnd⟩).r - 1 := by
      apply rankShift_le_pred_of_missing (allRanks_nodup nba s x dec σs) _ hk_not_allRanks
      have hf3c := h_fact3
      rw [hrank_c] at hf3c
      omega
    have hf3c := h_fact3
    rw [hrank_c] at hf3c
    omega
  · have hm_eq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        = k := by omega
    have hslice_eq : ((mPruneOf nba s x dec i).slice[n_v]'hnv).r = k := by
      have hf3c := h_fact3
      rw [hrank_c] at hf3c
      omega
    have hmemk : k ∈ (mPruneOf nba s x dec i).slice.map (·.r) :=
      List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
    exact h_hat_not hmemk


/-- **The group member of `z` (modular `res` provenance, step 4σ):** the merged
    group of `z` contains a slice slot `n'` whose pruned rank is `z`'s raw.  This
    `n'` is the ψ-image the slot-order argument tracks. -/
lemma mRun_k_never_red_res_group_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_raw : ((mergedSlices nba s x dec σs i).get z).r < k) :
    ∃ n' : Fin (mPruneOf nba s x dec i).slice.length,
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp n' = (z : ℕ) ∧
      (((mPruneOf nba s x dec i).slice[n']'n'.isLt).r =
        ((mergedSlices nba s x dec σs i).get z).r) ∧
      (((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k) := by
  have hbndz : (z : ℕ) < (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1 := by
    have h1 : (z : ℕ) < (mergedSlices nba s x dec σs i).length := z.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    have h2 := mergeSlice_length (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm)
    omega
  have hbndzM : (z : ℕ) < (mergeSlice (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    have h1 : (z : ℕ) < (mergedSlices nba s x dec σs i).length := z.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    exact h1
  have hkey : ((mergedSlices nba s x dec σs i).get z).r =
      (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩).r := by
    have h1 : (mergedSlices nba s x dec σs i).get z =
        (mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm))[(z : ℕ)]'hbndzM :=
      List.getElem_of_eq (mergedSlices_pos nba s x dec σs i hm) _
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩ hbndzM)
  obtain ⟨n', hn'grp, hn'r⟩ := mergedEntry_rank_mem (σs.choose (mPruneOf nba s x dec i).slice
    (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩
  exact ⟨n', hn'grp, by rw [← hn'r, ← hkey], by rw [← hn'r, ← hkey]; exact hz_raw⟩


/-- **Provenance to a non-empty pre-slice entry (modular `res` step 4aσ):** a
    pruned rank `< k` comes from a non-empty relocated-pre-slice entry `e` (not
    from an emptied rank, which would be green `< k`, contradicting
    `k ≤ domRank`). -/
lemma mRun_k_never_red_res_provenance_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (n' : Fin (mPruneOf nba s x dec i).slice.length)
    (hn'lt : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k) :
    ∃ e ∈ ((mReloc nba s x).comps i).toPreSlice, e.s.Nonempty ∧
      e.r = ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r := by
  have hz_r_mem : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r ∈
      (mPruneOf nba s x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have htrack := consolidated_rank_tracking ((mReloc nba s x).comps i).toPreSlice
    _ hz_r_mem
  rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
  · exfalso
    have h_green : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r ∈
        (mPruneOf nba s x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice _).mpr
        ⟨hz_r_mem, h_rae⟩
    have hdom : (mPruneOf nba s x dec i).domRank ≤
        ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r :=
      domRank_le_of_green ((mReloc nba s x).comps i).toPreSlice _ h_green
    omega
  · exact ⟨e, he_mem, he_ne, he_r⟩


omit [Fintype Q] in
/-- **Relocated-pre-slice entries with the same set have the same rank**
    (modular `step_rank_eq_of_set_eq`): the relocated pre-slice is pairwise
    disjoint (`toPreSlice_pairwise_disjoint`), so a nonempty set determines its
    entry.  This is the `hunique` input of `prune_preserves_low_rank_nonempty`. -/
lemma mReloc_rank_eq_of_set_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (e₀ e' : PreEntry Q) (he₀ : e₀ ∈ ((mReloc nba s x).comps i).toPreSlice)
    (he' : e' ∈ ((mReloc nba s x).comps i).toPreSlice)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (((mReloc nba s x).comps i).toPreSlice) ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (((mReloc nba s x).comps i).toPreSlice) ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')


/-- **The survivor's set (modular `res` step 6σ):** the group member `n'` of `z`
    is the survivor of the provenance entry `e`, so its set is `e.s`.  Via
    `prune_preserves_low_rank_nonempty` (with the reloc `hunique`) and
    `mPrunedSlice_rank_inj` (the survivor slot is `n'`). -/
lemma mRun_k_never_red_res_survivor_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (n' : Fin (mPruneOf nba s x dec i).slice.length)
    (hn'lt : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k)
    (e : PreEntry Q) (he_mem : e ∈ ((mReloc nba s x).comps i).toPreSlice)
    (he_ne : e.s.Nonempty) (he_r : e.r = ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r) :
    ((mPruneOf nba s x dec i).slice[n']'n'.isLt).s = e.s := by
  have hunique : ∀ e' ∈ ((mReloc nba s x).comps i).toPreSlice, e'.s = e.s → e'.r = e.r :=
    fun e' he' hs' => mReloc_rank_eq_of_set_eq nba σ s x i e e' he_mem he' hs' he_ne
  have he_lt : e.r < (mPruneOf nba s x dec i).domRank := by
    rw [he_r]; exact lt_of_lt_of_le hn'lt kdom
  obtain ⟨ez, hez_mem, hez_s, hez_r⟩ := prune_preserves_low_rank_nonempty
    ((mReloc nba s x).comps i).toPreSlice e he_mem he_ne hunique he_lt
  obtain ⟨n_z, hn_z, hn_z_eq⟩ := List.mem_iff_getElem.mp
    (show ez ∈ (mPruneOf nba s x dec i).slice from hez_mem)
  have hnz_r : ((mPruneOf nba s x dec i).slice[n_z]'hn_z).r = e.r := by
    rw [hn_z_eq]; exact hez_r
  have hsame : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r =
      ((mPruneOf nba s x dec i).slice[n_z]'hn_z).r := (hnz_r.trans he_r).symm
  have hn_eq : n' = ⟨n_z, hn_z⟩ :=
    mPrunedSlice_rank_inj nba σ s x dec i hsame
  have hz_eq : ((mPruneOf nba s x dec i).slice[n']'n'.isLt) = ez := by
    rw [hn_eq]; exact hn_z_eq
  exact (congrArg PreEntry.s hz_eq).trans hez_s


/-- **Provenance assembly (modular `res`, steps 4σ–7):** from the landing `z` with
    `< k` merged raw, produce the group member `n'` and the right-child index
    `j_z` — the ψ-image of a `< k` old-chain member.  Packages:
    `grp n' = z`, `slice[n'].s = rightChild j_z \ Wᵢ`, and
    `rank j_z = z`'s raw (hence `< k`). -/
lemma mRun_k_never_red_res_provenance_jz (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hpool : k ≤ s.poolSize)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_raw : ((mergedSlices nba s x dec σs i).get z).r < k) :
    ∃ (n' : Fin (mPruneOf nba s x dec i).slice.length) (j_z : Fin (s.comps i).arity),
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp n' = (z : ℕ) ∧
      ((mPruneOf nba s x dec i).slice[n']'n'.isLt).s =
        (MComponent.rightChild nba (s.comps i) j_z x
          \ Relocate.Wi σ (mStep nba s x).comps i) ∧
      (((s.comps i).rank j_z : ℕ) = ((mergedSlices nba s x dec σs i).get z).r) ∧
      (((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k) := by
  obtain ⟨n', hn'grp, hn'r, hn'lt⟩ := mRun_k_never_red_res_group_mem nba σ σs dec s x i k
    hm z hz_raw
  obtain ⟨e, he_mem, he_ne, he_r⟩ := mRun_k_never_red_res_provenance_entry nba σ dec s x i k
    kdom n' hn'lt
  have he_pool : e.r < s.poolSize := by rw [he_r]; exact lt_of_lt_of_le hn'lt hpool
  obtain ⟨j_z, he_s, hjz_r⟩ := mReloc_rank_lt_pool_is_rightChild nba σ s x i e he_mem he_pool
  have hz_set := mRun_k_never_red_res_survivor_set nba σ dec s x i k kdom n' hn'lt e
    he_mem he_ne he_r
  exact ⟨n', j_z, hn'grp, by rw [hz_set]; exact he_s, by rw [← hjz_r, he_r, hn'r], hn'lt⟩


omit [Fintype Q] in
/-- **The relocated right-child entry's set:** the relocated pre-slice entry at
    `2 j_z + 1` (the right child of `j_z`) has set `MComponent.rightChild j_z \ Wᵢ`
    (the step entry `mStep_rightChild_set` mapped by `\ Wᵢ`, before the `S_new`). -/
lemma mReloc_toPreSlice_rightChild_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j_z : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j_z, (1 : Fin 2))).val
        < ((mReloc nba s x).comps i).toPreSlice.length),
      (((mReloc nba s x).comps i).toPreSlice[(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j_z, (1 : Fin 2))).val]'h).s =
        MComponent.rightChild nba (s.comps i) j_z x \ Relocate.Wi σ (mStep nba s x).comps i := by
  obtain ⟨hstep, hset⟩ := mStep_rightChild_set nba σ s x i j_z
  rw [mReloc_toPreSlice]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_singleton]
    have := hstep; omega
  · rw [List.getElem_append_left (by rw [List.length_map]; exact hstep), List.getElem_map]
    exact congrArg (· \ Relocate.Wi σ (mStep nba s x).comps i) hset


/-- **The slot-order endgame of the modular k-never-red residual:** the residual
    slot `n_v` (set `= toPreSlice[t].s`, `t ≤ 2B+1`) sits strictly left of `n'`
    (set `= toPreSlice[2 j_z+1].s`, `2B+1 < 2 j_z+1` since `B < j_z`), so
    `grp n_v < z` (C1-strictness via `lt_k_single`), contradicting the landing
    `z ≤ grp n_v`. -/
lemma mRun_k_never_red_res_slot_order (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (hdom : k ≤ mK nba s x dec)
    (B : Fin (s.comps i).arity) (t : ℕ)
    (ht : t < ((mReloc nba s x).comps i).toPreSlice.length)
    (htle : t ≤ 2 * (B : ℕ) + 1)
    (htne : (((mReloc nba s x).comps i).toPreSlice[t]'ht).s.Nonempty)
    (n_v : ℕ) (hnv : n_v < (mPruneOf nba s x dec i).slice.length)
    (hset : (((mPruneOf nba s x dec i).slice[n_v]'hnv).s) =
      (((mReloc nba s x).comps i).toPreSlice[t]'ht).s)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_le : (z : ℕ) ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩)
    (n' : Fin (mPruneOf nba s x dec i).slice.length)
    (hn'grp : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp n' = (z : ℕ))
    (hn'lt : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k)
    (j_z : Fin (s.comps i).arity)
    (hjz_gt_B : (B : ℕ) < (j_z : ℕ))
    (hz_set : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).s =
      MComponent.rightChild nba (s.comps i) j_z x \ Relocate.Wi σ (mStep nba s x).comps i) :
    False := by
  have hdisj := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨h21', hset_rc⟩ := mReloc_toPreSlice_rightChild_set nba σ s x i j_z
  have hval : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j_z, (1 : Fin 2))).val
      = 2 * (j_z : ℕ) + 1 := finProdFinEquiv_val_one j_z
  have h21 : 2 * (j_z : ℕ) + 1 < ((mReloc nba s x).comps i).toPreSlice.length := by
    rw [← hval]; exact h21'
  have hset21 : (((mReloc nba s x).comps i).toPreSlice[2 * (j_z : ℕ) + 1]'h21).s =
      MComponent.rightChild nba (s.comps i) j_z x \ Relocate.Wi σ (mStep nba s x).comps i := by
    have hget : ((mReloc nba s x).comps i).toPreSlice.get ⟨2 * (j_z : ℕ) + 1, h21⟩ =
        ((mReloc nba s x).comps i).toPreSlice.get ⟨(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j_z, (1 : Fin 2))).val, h21'⟩ := congrArg _ (Fin.ext hval.symm)
    exact (congrArg PreEntry.s hget).trans hset_rc
  have hne21 : (((mReloc nba s x).comps i).toPreSlice[2 * (j_z : ℕ) + 1]'h21).s.Nonempty := by
    rw [hset21, ← hz_set]
    exact prune_keeps_nonempty _ _ (List.getElem_mem _)
  have hm_s : ((mPruneOf nba s x dec i).slice[(n' : ℕ)]'n'.isLt).s =
      (((mReloc nba s x).comps i).toPreSlice[2 * (j_z : ℕ) + 1]'h21).s := by
    rw [hset21]; exact hz_set
  have hz_slot : (n' : ℕ) =
      ((((mReloc nba s x).comps i).toPreSlice.take (2 * (j_z : ℕ) + 1)).filter
        (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count _ hdisj _ h21 hne21 _ n'.isLt hm_s
  have hv_slot : (n_v : ℕ) =
      ((((mReloc nba s x).comps i).toPreSlice.take t).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count _ hdisj t ht htne _ hnv hset
  have hσ : ((((mReloc nba s x).comps i).toPreSlice.take t).filter (·.s.Nonempty)).length <
      ((((mReloc nba s x).comps i).toPreSlice.take (2 * (j_z : ℕ) + 1)).filter
        (·.s.Nonempty)).length :=
    filter_nonempty_position_lt _ t _ ht h21 (by omega) htne
  rw [← hz_slot, ← hv_slot] at hσ
  have hnslt2 : n_v < (n' : ℕ) := by omega
  have hmono2 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm).mono ⟨n_v, hnv⟩ n' (Nat.le_of_lt hnslt2)
  have hstrict : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (z : ℕ) := by
    rcases Nat.lt_or_ge ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩) (z : ℕ) with h | h
    · exact h
    · have hn'veq : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ = (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm).grp n' := by omega
      have hsing := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single n' (lt_of_lt_of_le hn'lt hdom) ⟨n_v, hnv⟩ hn'veq
      exact absurd hsing (Nat.ne_of_lt hnslt2)
  exact (Nat.not_le.mpr hstrict) hz_le


/-- **The modular k-never-red residual kill (`k_never_red_res`):** a residual slot
    `n_v > n_s` with rank `≤ kcutLast` and set `= toPreSlice[t].s` (`t ≤ 2B+1`)
    is impossible.  Assembles the phases: `huv_gt` (slot right of `pos_i1`),
    `hrle'` (rank `< kcutLast`), landing `z`, provenance (`n'`, `j_z`),
    `jz_gt_B` (`B < j_z`), and the slot-order endgame (`grp n_v < z`, contra the
    landing `z ≤ grp n_v`). -/
lemma mRun_k_never_red_res (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hdom : k ≤ mK nba s x dec)
    (hpool : k ≤ s.poolSize)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (hstable : profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (h_at' : profileAtGlobal nba σ σs dec w u i hstart hrun hprt n =
      RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_at_i1 : profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1) =
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple pos_i1)
    (h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) ≤
      ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (hgrp_s : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (h_mi_prof : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) ∈
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
    (B : Fin (s.comps i).arity)
    (hB_rank : ((s.comps i).rank B : ℕ) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :
    ∀ (t : ℕ) (ht : t < ((mReloc nba s x).comps i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : (((mReloc nba s x).comps i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (mPruneOf nba s x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
        kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
      (_hset : (((mPruneOf nba s x dec i).slice[n_v]'hnv).s) =
        (((mReloc nba s x).comps i).toPreSlice[t]'ht).s),
      False := by
  intro t ht _htle _htne n_v hnv _hnslt _hrle _hset
  have huv := mRun_k_never_red_res_grp_gt_pos nba σ σs dec w u i hstart hrun hprt k n s x
    hm pos_i1 n_s n_v hn_s hnv _hnslt hgrp_s _hrle h_hat_not hk_not_allRanks h_fact3 h_meq
    h_step3_4
  have hbnd : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (mergedSlices nba s x dec σs i).length := by
    have h1 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp_le_grpMax ⟨n_v, hnv⟩
    have h2 := mergeSlice_length (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm)
    have h3 := congrArg List.length (mergedSlices_pos nba s x dec σs i hm)
    omega
  have hrk := mRun_k_never_red_res_grp_rank_lt nba σ σs dec w u i hstart hrun hprt k n s x
    hm n_v hnv _hrle h_hat_not hk_not_allRanks h_step3_4 hbnd
  obtain ⟨z, hz_mem, hz_le, hz_rk⟩ := mRun_k_never_red_landing nba σ σs dec w u i hstart
    hrun hprt k n s x pos_i1 h_at_i1 h_fact3 h_meq
    ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩ huv hrk
  have hz_raw := finalComp_merged_rank_lt_of_rank_lt nba s x dec σs i hdense z hz_rk
  obtain ⟨n', j_z, hn'grp, hz_set, hjz_rank_m, hn'lt⟩ :=
    mRun_k_never_red_res_provenance_jz nba σ σs dec s x i k hm kdom hpool z hz_raw
  have hz_dense := finalComp_rank_eq_merged_of_lt_k nba s x dec σs i hdense z hz_raw
  have hjz_rank : ((s.comps i).rank j_z : ℕ) = ((finalComp nba s x dec σs i).rank z).val := by
    rw [hjz_rank_m, ← hz_dense]
  have hjz_prof : ((s.comps i).rank j_z : ℕ) ∈
      RankTuple.rankProfile (s.comps i).toRankTuple pos_i := by
    have hz_in_cut : ((finalComp nba s x dec σs i).rank z).val ∈
        kcut k (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple pos_i1) :=
      kcut_mem_lt (RankTuple.rankProfile_strictly_increasing _ pos_i1) hz_mem hz_rk
    rw [← h_at_i1] at hz_in_cut
    have hcut_eq := hstable.symm
    rw [hcut_eq, h_at'] at hz_in_cut
    have h1 := kcut_subset_self k _ _ hz_in_cut
    exact hjz_rank.symm ▸ h1
  have hjz_lt_k : ((s.comps i).rank j_z : ℕ) < k := by rw [hjz_rank]; exact hz_rk
  have hjz_gt_B := mRun_k_never_red_res_jz_gt_B nba σ σs dec w u i hstart hrun hprt k n
    (s.comps i).toRankTuple h_step3_4 pos_i B j_z hB_rank h_at' h_mi_prof hjz_prof hjz_lt_k
  exact mRun_k_never_red_res_slot_order nba σ σs dec s x i k hm hdom B t ht (by omega)
    _htne n_v hnv _hset z hz_le n' hn'grp hn'lt j_z hjz_gt_B hz_set


/-- **The modular k-never-red tail:** given the residual proposition `h_res` (from
    `mRun_k_never_red_res`), the case-2 proposition `h_case2` (from
    `mRun_k_never_red_case2`), and the run's successor entry `e*` with its slot,
    the mᵢ-entry at `1 + 2B` cannot exist — case-split on its nonemptiness and
    kill via the survivor (`tail_ord` + `h_res`), the closest-nonempty descent
    (`res3`), or the empty-between skeleton (`case2`). -/
lemma mRun_k_never_red_tail (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ) (s : MacroState Q σ) (x : Symbol)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ ((mReloc nba s x).comps i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((mPruneOf nba s x dec i).slice[n_s]'hn_s) = e_s)
    (h_rho_star : u (n + 1) ∈ e_star.s)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (h_rho_pruned_ns : u (n + 1) ∈ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (mPruneOf nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (hB_r : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).r =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (pos_i : ℕ)
    (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length)
    (hrank_c : ((finalComp nba s x dec σs i).rank pos_i1).val =
      rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) ≤
      ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (h_dropσ : ((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : (((mReloc nba s x).comps i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star ∨
      (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (h_case2 : ∀ nE : ℕ, (hnE : nE < ((mReloc nba s x).comps i).toPreSlice.length) →
      (hnEj : nE < 1 + 2 * (B : ℕ)) →
      (((mReloc nba s x).comps i).toPreSlice[nE]'hnE) = e_star →
      (∀ m, nE < m → m < 1 + 2 * (B : ℕ) → ∀ hm : m < ((mReloc nba s x).comps i).toPreSlice.length,
        ¬ ((((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty)) →
      ¬ (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty → False)
    (h_res : ∀ (t : ℕ) (ht : t < ((mReloc nba s x).comps i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : (((mReloc nba s x).comps i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (mPruneOf nba s x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
        kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
      (_hset : (((mPruneOf nba s x dec i).slice[n_v]'hnv).s) =
        (((mReloc nba s x).comps i).toPreSlice[t]'ht).s), False) :
    False := by
  have h_res3 := mRun_k_never_red_res3 nba σ σs dec w u i hstart hrun hprt k n s x B
    hB_slot_lt n_s h_res e_star hne_star e_s he_s_s hn_s hn_s_eq hB_r
  by_cases hRCB : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty
  · obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
      nonempty_entry_survives_prune_rank_le
        ((mReloc nba s x).comps i).toPreSlice
        (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt)
        (List.getElem_mem hB_slot_lt) hRCB
    obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp
      (show e_v ∈ (mPruneOf nba s x dec i).slice from he_v_mem)
    have hv''_ord := mRun_k_never_red_tail_ord nba σ σs dec w u i hstart hrun hprt k n s x
      pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hm h_rho_pruned_ns
      h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le h_slot
      e_v he_v_set v'' hv''_lt hv''_eq hRCB
    have hrle'' : (((mPruneOf nba s x dec i).slice[v'']'hv''_lt).r) ≤
        kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
      have h1 := he_v_rle
      have h2 := hB_r
      have h3 : (((mPruneOf nba s x dec i).slice[v'']'hv''_lt).r) = e_v.r := by rw [hv''_eq]
      omega
    exact (h_res (1 + 2 * (B : ℕ)) hB_slot_lt (Nat.le_refl _) hRCB v'' hv''_lt hv''_ord hrle''
      (by rw [hv''_eq]; exact he_v_set)).elim
  · rcases h_slot with hE | hE
    · by_cases hbet : ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧ ∃ hm : m <
        ((mReloc nba s x).comps i).toPreSlice.length,
          (((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) → ∀ hm : m <
          ((mReloc nba s x).comps i).toPreSlice.length,
            ¬ (((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (2 * (p : ℕ)) h2p (by omega) hE hbet2 hRCB).elim
    · have hpb : (p : ℕ) < (B : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hpeq : (B : ℕ) = (p : ℕ) := by have h1 := hp_le; have h2 := hB_ge; omega
        have hE4 : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt)
            = e_star := by
          have hBp : B = p := Fin.ext hpeq
          subst hBp
          exact hE
        exact hRCB (by rw [hE4]; exact hne_star)
      by_cases hbet : ∃ m, 1 + 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧ ∃ hm : m <
        ((mReloc nba s x).comps i).toPreSlice.length,
          (((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (1 + 2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p1, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 1 + 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) → ∀ hm : m <
          ((mReloc nba s x).comps i).toPreSlice.length,
            ¬ (((mReloc nba s x).comps i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (1 + 2 * (p : ℕ)) h2p1 (by omega) hE hbet2 hRCB).elim


omit [Fintype Q] in
/-- **The relocated left-child entry's set:** the relocated pre-slice entry at
    the left-child index of `j` has set `MComponent.leftChild j \ Wᵢ` (the step
    entry `mStep_leftChild_set` mapped by `\ Wᵢ`, before the `S_new`).  Left-twin
    of `mReloc_toPreSlice_rightChild_set`. -/
lemma mReloc_toPreSlice_leftChild_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        < ((mReloc nba s x).comps i).toPreSlice.length),
      (((mReloc nba s x).comps i).toPreSlice[(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j, (0 : Fin 2))).val]'h).s =
        MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  obtain ⟨hstep, hset⟩ := mStep_leftChild_set nba σ s x i j
  rw [mReloc_toPreSlice]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_singleton]
    have := hstep; omega
  · rw [List.getElem_append_left (by rw [List.length_map]; exact hstep), List.getElem_map]
    exact congrArg (· \ Relocate.Wi σ (mStep nba s x).comps i) hset


/-- **The rank-`k` entry (`e_k` construction, modular σ_lt_pool part 1):** from
    `domRank = k` and `k ∈ red` (tuple `i`), produce a rank-`k` relocated entry
    `e_k` — the right child of some `j₀`, with `e_k.r = rank j₀ = k`, which is
    **empty** (`mReloc_rank_k_entry_empty`). -/
lemma mRun_k_never_redσ_ek (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (i : Fin σ.m) (k n : ℕ)
    (hklt : k < (mRun nba σs dec (mInit nba σ) w n).poolSize)
    (hdom_eq : (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank = k)
    (hk_red : k ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) :
    ∃ (e_k : PreEntry Q) (j₀ : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity),
      e_k ∈ ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice ∧
      (e_k.s = (MComponent.rightChild nba ((mRun nba σs dec (mInit nba σ) w n).comps i) j₀ (w n)
          \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i)) ∧
      (e_k.r = (((mRun nba σs dec (mInit nba σ) w n).comps i).rank j₀ : ℕ)) ∧
      (e_k.r = k) ∧ ¬ e_k.s.Nonempty := by
  obtain ⟨h_hat, _⟩ := (red_iff ((mReloc nba (mRun nba σs dec (mInit nba σ) w n)
    (w n)).comps i).toPreSlice k).mp hk_red
  obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ((mReloc nba (mRun nba σs dec
    (mInit nba σ) w n) (w n)).comps i).toPreSlice k h_hat
  have he_k_pool : e_k.r < (mRun nba σs dec (mInit nba σ) w n).poolSize := by
    rw [hr_k]; exact hklt
  obtain ⟨j₀, hj₀s, hj₀r⟩ := mReloc_rank_lt_pool_is_rightChild nba σ
    (mRun nba σs dec (mInit nba σ) w n) (w n) i e_k he_k he_k_pool
  have h_empty := mReloc_rank_k_entry_empty nba σ (mRun nba σs dec (mInit nba σ) w n)
    (w n) dec i k hdom_eq hk_red e_k he_k hr_k
  exact ⟨e_k, j₀, he_k, hj₀s, hj₀r, hr_k, h_empty⟩


/-- **The run's successor entry (`e*` construction, modular σ_lt_pool part 2):**
    the run's successor `u (n+1)` lies in a left/right child of some `p ≤ pos`;
    that child's relocated pre-slice entry `e*` (slot `2p` / `1+2p`) is nonempty
    (it contains `u (n+1)`, which is in `prt i` hence not in `Wᵢ`), and every
    pruned survivor of `e*`'s set has rank `> k` (`survivor_gt`). -/
lemma mRun_k_never_redσ_estar (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (h34 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice.map
      (·.r)) :
    ∃ (e_star : PreEntry Q) (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
      (pos : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity),
      e_star ∈ ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice ∧
      e_star.s.Nonempty ∧ (u (n + 1) ∈ e_star.s) ∧ ((p : ℕ) ≤ (pos : ℕ)) ∧
      (u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos) ∧
      ((∃ h : 2 * (p : ℕ) <
          ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.length,
          ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice[2 * (p : ℕ)]'h
            = e_star) ∨
       (∃ h : 1 + 2 * (p : ℕ) <
          ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.length,
          ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice[
            1 + 2 * (p : ℕ)]'h = e_star)) ∧
      (∀ e' ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice,
        e'.s = e_star.s → k < e'.r) := by
  obtain ⟨pos, p, _hidx, hpos_mem, hp_le, hp_lr⟩ := mRun_succ_in_step_entry nba σ σs dec w u i
    hstart hrun hprt n
  have hprt' := hprt (n + 1)
  rcases hp_lr with hL | hR
  · obtain ⟨h_lc, hset_lc⟩ := mReloc_toPreSlice_leftChild_set nba σ
      (mRun nba σs dec (mInit nba σ) w n) (w n) i p
    have hval := finProdFinEquiv_val_zero p
    have h2p : 2 * (p : ℕ) <
        ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.length := by
      rw [← hval]; exact h_lc
    set e_star : PreEntry Q :=
      ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice[
        2 * (p : ℕ)]'h2p with he_star
    have he_s : e_star.s = (MComponent.leftChild nba ((mRun nba σs dec (mInit nba σ) w n).comps i) p
        (w n) \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) := by
      rw [he_star]
      have hget : ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.get
          ⟨2 * (p : ℕ), h2p⟩ =
        ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
            (n := 2) (p, (0 : Fin 2))).val, h_lc⟩ := congrArg _ (Fin.ext hval.symm)
      exact (congrArg PreEntry.s hget).trans hset_lc
    have hnotW : u (n + 1) ∉ Relocate.Wi σ
        (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i := by
      rw [Relocate.Wi_eq]; exact fun h => h.2 hprt'
    have hmem : u (n + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hL, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (n + 1), hmem⟩
    have h_gt : ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      mRun_k_never_red_survivor_gt nba σ σs dec w u i hstart hrun hprt k n hk hdense h34
        h_hat_not e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem h2p, hs_ne, hmem, hp_le, hpos_mem, 
      Or.inl ⟨h2p, rfl⟩, h_gt⟩
  · obtain ⟨h_rc, hset_rc⟩ := mReloc_toPreSlice_rightChild_set nba σ
      (mRun nba σs dec (mInit nba σ) w n) (w n) i p
    have hval := finProdFinEquiv_val_one p
    have h2p1 : 1 + 2 * (p : ℕ) <
        ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.length := by
      rw [hval] at h_rc; omega
    set e_star : PreEntry Q :=
      ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1 with he_star
    have he_s : e_star.s =
        (MComponent.rightChild nba ((mRun nba σs dec (mInit nba σ) w n).comps i) p
        (w n) \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) := by
      rw [he_star]
      have hget : ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.get
          ⟨1 + 2 * (p : ℕ), h2p1⟩ =
        ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
            (n := 2) (p, (1 : Fin 2))).val, h_rc⟩ :=
        congrArg _ (Fin.ext ((Nat.add_comm 1 (2 * (p : ℕ))).trans hval.symm))
      exact (congrArg PreEntry.s hget).trans hset_rc
    have hnotW : u (n + 1) ∉ Relocate.Wi σ
        (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i := by
      rw [Relocate.Wi_eq]; exact fun h => h.2 hprt'
    have hmem : u (n + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hR, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (n + 1), hmem⟩
    have h_gt : ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      mRun_k_never_red_survivor_gt nba σ σs dec w u i hstart hrun hprt k n hk hdense h34
        h_hat_not e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem h2p1, hs_ne, hmem, hp_le, hpos_mem, 
      Or.inr ⟨h2p1, rfl⟩, h_gt⟩


/-- **Profile facts (`σ_lt_pool` stage 1):** the run's positions `pos_i` (time `n`)
    and `pos_i1` (time `n+1`) with the global-profile equations, the `h_fact3`
    boundary bound (`kcutLast (n+1) ≤ finalComp.rank pos_i1`), and the cut
    stability `h_meq`.  Uses `(mRun … (n+1)).comps i = finalComp (mRun … n) (w n) i`
    (`mRun_succ` + `mTransition.comps`). -/
lemma mRun_k_never_redσ_profile (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hstable : profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))) :
    ∃ (pos_i : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
      (pos_i1 : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity),
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt n =
        RankTuple.rankProfile ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple pos_i ∧
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1) =
        RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple pos_i1 ∧
      (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) ≤
        ((finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).rank pos_i1).val) ∧
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) =
        kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  obtain ⟨pos_i, _hidx, h_at⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  obtain ⟨pos_i1, _hidx1, h_at1⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt (n + 1)
  refine ⟨pos_i, pos_i1, h_at, h_at1, ?_, ?_⟩
  · rw [h_at1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  · rw [kcutLast, kcutLast, hstable]


/-- **Residual config (`σ_lt_pool` stage 2):** the run successor's survivor `e_s`
    at slot `n_s`, with `grp n_s = pos_i1` (the run successor's finalComp
    position, via `finalComp.disjoint`), the pruned-slice membership, and the mᵢ
    holder `B` on the old profile (`comps i.rank B = kcutLast`). -/
lemma mRun_k_never_redσ_resconfig (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (h_at' : profileAtGlobal nba σ σs dec w u i hstart hrun hprt n =
      RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_rho_i1 : u (n + 1) ∈ (finalComp nba s x dec σs i).sets pos_i1)
    (e_star : PreEntry Q) (he_star : e_star ∈ ((mReloc nba s x).comps i).toPreSlice)
    (hne_star : e_star.s.Nonempty) (h_rho_star : u (n + 1) ∈ e_star.s) :
    ∃ (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length) (e_s : PreEntry Q),
      ((mPruneOf nba s x dec i).slice[n_s]'hn_s) = e_s ∧ e_s.s = e_star.s ∧
      ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ)) ∧
      (u (n + 1) ∈ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s) ∧
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        ∈ profileAtGlobal nba σ σs dec w u i hstart hrun hprt n ∧
      ∃ (B : Fin (s.comps i).arity),
        ((s.comps i).rank B : ℕ) =
          kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) ∧
        (pos_i : ℕ) ≤ (B : ℕ) := by
  obtain ⟨e_s, he_s_mem, he_s_s⟩ := nonempty_entry_survives_prune
    ((mReloc nba s x).comps i).toPreSlice e_star he_star hne_star
  obtain ⟨n_s, hn_s, hn_s_eq⟩ := List.mem_iff_getElem.mp
    (show e_s ∈ (mPruneOf nba s x dec i).slice from he_s_mem)
  have h_rho_pruned_ns : u (n + 1) ∈ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s := by
    rw [hn_s_eq]; rw [he_s_s]; exact h_rho_star
  let g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩, by
      have h1 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp_le_grpMax ⟨n_s, hn_s⟩
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]; omega⟩
  have h_rho_merged : u (n + 1) ∈ (finalComp nba s x dec σs i).sets g :=
    mRun_pruned_slot_mem_finalComp nba σ σs dec s x i hm n_s hn_s (u (n + 1)) h_rho_pruned_ns
  have hgrp_s : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ) := by
    have hfin_eq : g = pos_i1 := by
      by_contra hne
      have hd := (finalComp nba s x dec σs i).disjoint g pos_i1 hne
      rw [Set.disjoint_iff_inter_eq_empty] at hd
      have hmem : u (n + 1) ∈ (finalComp nba s x dec σs i).sets g ∩
          (finalComp nba s x dec σs i).sets pos_i1 := ⟨h_rho_merged, h_rho_i1⟩
      rw [hd] at hmem
      exact hmem
    exact congrArg Fin.val hfin_eq
  have hprof_ne : profileAtGlobal nba σ σs dec w u i hstart hrun hprt n ≠ [] := by
    rw [h_at']
    intro hnil
    have h := RankTuple.rankProfile_nonempty (s.comps i).toRankTuple pos_i
    rw [hnil] at h
    exact Nat.not_succ_le_zero 0 h
  have h_mi_prof : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      ∈ profileAtGlobal nba σ σs dec w u i hstart hrun hprt n := by
    have hne : kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) ≠ [] :=
      kcut_ne_nil_of_ne_nil hprof_ne
    have hmem : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        ∈ kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
      rw [kcutLast]
      cases hgl : (kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)).getLast? with
      | none => exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
      | some y => exact List.mem_of_getLast? hgl
    exact kcut_subset_self k _ _ hmem
  obtain ⟨B, hB_rank, hB_ge⟩ := RankTuple.rankProfile_mem_pos (s.comps i).toRankTuple pos_i
    (kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (by rw [← h_at']; exact h_mi_prof)
  exact ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, h_mi_prof,
    B, hB_rank, hB_ge⟩

omit [Fintype Q] in
/-- **The relocated right-child entry's rank:** the relocated pre-slice entry at
    the right-child index of `j` has rank `(s.comps i).rank j` (rank-twin of
    `mReloc_toPreSlice_rightChild_set`; the map preserves `.r`). -/
lemma mReloc_toPreSlice_rightChild_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val
        < ((mReloc nba s x).comps i).toPreSlice.length),
      (((mReloc nba s x).comps i).toPreSlice[(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j, (1 : Fin 2))).val]'h).r =
        ((s.comps i).rank j : ℕ) := by
  obtain ⟨hstep, hset⟩ := mStep_rightChild_rank nba σ s x i j
  rw [mReloc_toPreSlice]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_singleton]
    have := hstep; omega
  · rw [List.getElem_append_left (by rw [List.length_map]; exact hstep), List.getElem_map]
    exact hset

/-- **Tail config (`σ_lt_pool` stage 2b):** `hB_slot_lt`/`hB_r` (rank `kcutLast` at
    `1+2B`), the `finalComp` bound `hn_n`/`hrank_c`, and the drop `h_dropσ`. -/
lemma mRun_k_never_redσ_tailconfig (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m) (k n : ℕ)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (hk : k ≤ mK nba s x dec)
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (hgrp_s : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (mPruneOf nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (hs_set : ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s = e_star.s)
    (B : Fin (s.comps i).arity)
    (hB_rank : ((s.comps i).rank B : ℕ) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :
    (1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length) ∧
    ((((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'(by
        rw [MComponent.toPreSlice_length, show ((mReloc nba s x).comps i).arity
          = (s.comps i).arity * 2 + 1 from rfl]; have := B.isLt; omega)).r =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) ∧
    ((pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length) ∧
    (((finalComp nba s x dec σs i).rank pos_i1).val =
      rankShift (allRanks nba s x dec σs)
        ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'pos_i1.isLt).r) ∧
    (((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r - 1) := by
  have hB_slot_lt : 1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, show ((mReloc nba s x).comps i).arity
      = (s.comps i).arity * 2 + 1 from rfl]
    have := B.isLt; omega
  have hB_r : ((((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).r) =
      kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
    obtain ⟨h_rr, hB_r_rank⟩ := mReloc_toPreSlice_rightChild_rank nba σ s x i B
    have hidx : (1 + 2 * (B : ℕ)) =
        (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (B, (1 : Fin 2))).val := by
      rw [finProdFinEquiv_val_one]; omega
    have hget : ((mReloc nba s x).comps i).toPreSlice.get ⟨1 + 2 * (B : ℕ), hB_slot_lt⟩ =
        ((mReloc nba s x).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (B, (1 : Fin 2))).val, h_rr⟩ :=
      congrArg _ (Fin.ext hidx)
    exact (congrArg PreEntry.r hget).trans (hB_r_rank.trans hB_rank)
  have hn_n : (pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length := pos_i1.isLt
  have hrank_c : ((finalComp nba s x dec σs i).rank pos_i1).val =
      rankShift (allRanks nba s x dec σs)
        ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'pos_i1.isLt).r :=
    finalComp_rank_val nba s x dec σs i pos_i1
  have hgrp_gt := mRun_k_never_red_grp_gt nba σ σs dec s x i k hm hk h_hat_not
    e_star h_gt n_s hn_s hs_set
  have hk_lt_merged : k < (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)
      ⟨(mergeSlotOf (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩⟩).r := by
    obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)
      ⟨(mergeSlotOf (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩⟩
    rw [hi''r]
    exact hgrp_gt i'' (hi''grp.trans (mergeSlotOf_val (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩))
  have hpos_val : (pos_i1 : ℕ) = (mergeSlotOf (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ) :=
    hgrp_s.symm.trans (mergeSlotOf_val _ _).symm
  have h_dropσ : ((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).r - 1 :=
    mRun_k_never_red_dropσ nba σ σs dec s x i k hm n_s hn_s hk_not_allRanks
      hk_lt_merged pos_i1 hpos_val
  exact ⟨hB_slot_lt, hB_r, hn_n, hrank_c, h_dropσ⟩

/-- **`σ_lt_pool` assembly (modular `k_never_redσ_lt_pool`):** with `k < poolSize`,
    the config layer (`estar`/`ek`/`resconfig`/`tailconfig`) feeds the
    `res`/`case2`/`tail` residual killers, contradicting `hk_red`. -/
lemma mRun_k_never_redσ_lt_pool (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hm : 0 < (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice.length)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdom : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hpool : k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (hstable : profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).slice.map
      (·.r))
    (hk_not_allRanks : k ∉ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs) :
    False := by
  let s := mRun nba σs dec (mInit nba σ) w n
  let x := w n
  have h_meq : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
    rw [kcutLast, kcutLast, hstable]
  have h34 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
    rw [← h_meq]; exact h_step3_4
  obtain ⟨e_star, p, pos_i, he_star, hne_star, h_rho_star, hp_le, hpos_mem, h_slot, h_gt⟩ :=
    mRun_k_never_redσ_estar nba σ σs dec w u i hstart hrun hprt k n hdom hdense h34 h_hat_not
  obtain ⟨pos_i1, hidx_i1, h_at_i1⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt (n + 1)
  have h_at' : profileAtGlobal nba σ σs dec w u i hstart hrun hprt n
      = RankTuple.rankProfile (s.comps i).toRankTuple pos_i := by
    unfold profileAtGlobal
    exact RankTuple.rankProfileOf_eq_of_mem (c := (s.comps i).toRankTuple) (u n) _ pos_i hpos_mem
  have h_rho_i1 : u (n + 1) ∈ (finalComp nba s x dec σs i).sets pos_i1 := by
    have hqt : u (n + 1) ∈ (finalComp nba s x dec σs i).Qt :=
      (mRun_tracks nba σ σs dec hstart hrun).2 (n + 1) i (hprt (n + 1))
    rw [MComponent.mem_Qt] at hqt
    obtain ⟨p', hp'⟩ := hqt
    have hidx' : (finalComp nba s x dec σs i).idxOf (u (n + 1)) = some p' :=
      RankTuple.idxOf_eq_some_of_mem (c := (finalComp nba s x dec σs i).toRankTuple) hp'
    have heq : p' = pos_i1 := Option.some.inj (hidx'.symm.trans hidx_i1)
    rwa [heq] at hp'
  have h_fact3 : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val := by
    rw [h_at_i1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  obtain ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, h_mi_prof, B, hB_rank,
      hB_ge⟩ :=
    mRun_k_never_redσ_resconfig nba σ σs dec w u i hstart hrun hprt k n s x hm pos_i pos_i1
      h_at' h_rho_i1 e_star he_star hne_star h_rho_star
  have hs_set : ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s = e_star.s := by
    rw [hn_s_eq]; exact he_s_s
  obtain ⟨hB_slot_lt, hB_r, hn_n, hrank_c, h_dropσ⟩ :=
    mRun_k_never_redσ_tailconfig nba σ σs dec w u i k n hstart hrun hprt s x hm hdom
      h_hat_not n_s hn_s pos_i1 hgrp_s hk_not_allRanks e_star h_gt hs_set B hB_rank
  have h2p : 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, show ((mReloc nba s x).comps i).arity
      = (s.comps i).arity * 2 + 1 from rfl]
    have := p.isLt; omega
  have h2p1 : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, show ((mReloc nba s x).comps i).arity
      = (s.comps i).arity * 2 + 1 from rfl]
    have := p.isLt; omega
  have h_slot' : ((((mReloc nba s x).comps i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'h2p1) = e_star)) := by
    rcases h_slot with ⟨h, hEq⟩ | ⟨h, hEq⟩
    · exact Or.inl hEq
    · exact Or.inr hEq
  have hgrp_gt := mRun_k_never_red_grp_gt nba σ σs dec s x i k hm hdom h_hat_not
    e_star h_gt n_s hn_s hs_set
  have h_case2 := mRun_k_never_red_case2 nba σ σs dec w u i hstart hrun hprt k n s x pos_i1
    n_s hn_s e_star hne_star h_rho_star hm h_rho_pruned_ns hgrp_gt B hB_slot_lt hB_r
    h_fact3 h_meq h_dropσ
  have h_res := mRun_k_never_red_res nba σ σs dec w u i hstart hrun hprt k n s x hm kdom hdom
    hpool h_step3_4 hstable hdense h_hat_not hk_not_allRanks n_s hn_s pos_i pos_i1 h_at'
    h_at_i1 h_fact3 h_meq hgrp_s h_mi_prof B hB_rank
  exact mRun_k_never_red_tail nba σ σs dec w u i hstart hrun hprt k n s x pos_i1 n_s hn_s
    e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hm h_rho_pruned_ns h_gt B
    hB_slot_lt hB_r (pos_i : ℕ) hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
    h_slot' h_case2 h_res

/-- **`k_never_redσ` (modular wrapper):** for every `j ≥ i₀`, `k` cannot be a red
    rank of the pruned step. Case `k = poolSize` dies via `kcutLast < k`
    (`rankProfile_kcutLast_lt_of_rank_lt`) contradicting `h_step3_4`; case
    `k < poolSize` is `mRun_k_never_redσ_lt_pool`. -/
lemma mRun_k_never_redσ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hm_ev : ∀ j ≥ i₀,
      0 < (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).slice.length)
    (hstable_ev : ∀ j ≥ i₀, profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j)
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1)))
    (hdom_ev : ∀ j ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).domRank)
    (hpool_ev : ∀ j ≥ i₀, k ≤ (mRun nba σs dec (mInit nba σ) w j).poolSize)
    (h_step3_4_ev : ∀ j ≥ i₀,
      k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j))
    (hdense_ev : ∀ j ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs)
    (hdom_mK_ev : ∀ j ≥ i₀, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec) :
    ∀ j ≥ i₀,
      (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).domRank = k →
      k ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).red → False := by
  intro j hj hdom_eq hk_red
  by_cases hkpool : k = (mRun nba σs dec (mInit nba σ) w j).poolSize
  · exfalso
    obtain ⟨pos_i, _hidx, h_at'⟩ :=
      profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt j
    have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j) < k := by
      rw [h_at']
      have hri : ((((mRun nba σs dec (mInit nba σ) w j).comps i).toRankTuple).rank pos_i : ℕ) < k :=
        by rw [hkpool]; exact Fin.isLt _
      exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
        (c := ((mRun nba σs dec (mInit nba σ) w j).comps i).toRankTuple) pos_i hri
    have h34 := h_step3_4_ev j hj
    omega
  · have hklt : k < (mRun nba σs dec (mInit nba σ) w j).poolSize := by
      have := hpool_ev j hj; omega
    have h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).slice.map
        (·.r) :=
      ((red_iff (dec := dec)
        ((mReloc nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i).toPreSlice k).mp hk_red).2
    obtain ⟨_, j₀, _, _, he_k_r, h4, _⟩ :=
      mRun_k_never_redσ_ek nba σ σs dec w i k j hklt hdom_eq hk_red
    have hrank_j₀ : (((mRun nba σs dec (mInit nba σ) w j).comps i).rank j₀ : ℕ) = k :=
      he_k_r.symm.trans h4
    have hk_not_allRanks : k ∉ allRanks nba (mRun nba σs dec (mInit nba σ) w j)
        (w j) dec σs := by
      rw [← hrank_j₀]
      exact k_not_mem_allRanks_of_red nba σ σs dec _ _ i j₀ (by
        rw [hrank_j₀]
        exact h_hat_not)
    exact mRun_k_never_redσ_lt_pool nba σ σs dec w u i hstart hrun hprt k j
      (hm_ev j hj) (hdom_ev j hj) (hdom_mK_ev j hj) (hpool_ev j hj) (h_step3_4_ev j hj)
      (hstable_ev j hj) (hdense_ev j hj) h_hat_not hk_not_allRanks

/-- **Modular `k_never_red_pack` (mirror of `Soundness.k_never_red_packσ`):** given
    the eventual event bound `k ≤ mK`, the rank bound `k < 2|Q|+1`, the step-pool
    bound, a per-step `finalComp` position, and the eventual slice-nonempty /
    `k ∉ allRanks` facts, some threshold `N'` has `k ≤ domRank` and (whenever
    `domRank = k`) `k ∉ red` for tuple `i`.  Composes the modular Steps 1–4 with
    the `mRun_k_never_redσ` engine. -/
lemma mRun_k_never_red_pack (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [])
    (dlt : ∀ n, Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hm_ev : ∀ n, M ≤ n →
      0 < (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).slice.length)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ N', 1 ≤ N' ∧
      (∀ n ≥ N',
        k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank) ∧
      (∀ n ≥ N',
        (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank = k →
        k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red) := by
  have kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank :=
    fun n hn => le_trans (hk n hn)
      (mK_le_mPruneOf_domRank nba (mState nba σ σs w n) (w n) (ambientDec Q) i (hA_ev n hn))
  have hdom_lt : ∀ n, M ≤ n →
      (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank
        < (mState nba σ σs w n).stepPool + σ.m := by
    intro n hn
    obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.mp
      (List.length_pos_iff_ne_nil.mpr (hA_ev n hn))
    have hmem : (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank
        ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
          ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red :=
      LeanNbadet.Determinize.Completeness.domRank_mem_green_or_red_of_nonempty
        (dec := ambientDec Q) ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        ⟨r, (mem_pruneA (dec := ambientDec Q)
          ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice r).mp hr⟩
    have hEv : (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank
        ∈ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
      rw [mEvents, Set.mem_union, mGreen, mRed]
      rcases hmem with hg | hr'
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hr'⟩)
    exact mEvents_lt nba (mState nba σ σs w n) (w n) (ambientDec Q) hEv
  have hrB : ∀ n, M ≤ n → k < (mState nba σ σs w n).stepPool + σ.m :=
    fun n hn => lt_of_le_of_lt (kdom n hn) (hdom_lt n hn)
  have hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs :=
    fun n hn v hv =>
      allRanks_dense_below_of_mK nba σ σs w (by have := hM; omega) (hrB n hn) (hk n hn) v hv
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs (ambientDec Q) w u i
    hstart hrun hprt k M hk kdom hdense dlt
  obtain ⟨N₂, hpool⟩ := mRun_poolSize_ge_k_eventually nba σ σs (ambientDec Q) w u i
    hstart hrun hprt k M hk kdom hdense dlt hinf
  have h34 : ∀ n ≥ max i₁ (max M N₂),
      k ≤ kcutLast k (profileAtGlobal nba σ σs (ambientDec Q) w u i hstart hrun hprt n) :=
    mRun_step3_4 nba σ σs (ambientDec Q) w u i hstart hrun hprt k (max i₁ (max M N₂))
      (fun n hn => hstab n (by omega)) (fun n hn => hk n (by omega))
      (fun n hn => kdom n (by omega)) (fun n hn => hdense n (by omega))
      (fun n hn => hpool n (by omega)) hinf
  set i₀ := max (max i₁ (max M N₂)) 0 with hi₀
  have kill := mRun_k_never_redσ nba σ σs (ambientDec Q) w u i hstart hrun hprt k i₀
    (fun n hn => hm_ev n (by omega)) (fun n hn => hstab n (by omega))
    (fun n hn => kdom n (by omega)) (fun n hn => hpool n (by omega))
    (fun n hn => h34 n (by omega)) (fun n hn => hdense n (by omega))
    (fun n hn => hk n (by omega))
  refine ⟨max i₀ 1, le_max_right _ _, fun n hn => kdom n (by omega), ?_⟩
  intro n hn hdom_eq hred
  exact (kill n (by omega) hdom_eq hred).elim

/-- **`finalComp` arity is positive:** the modular pruned slice is always nonempty
    (`stepRegime_hlen`), so the merged successor component is nonempty. -/
lemma mRun_finalComp_arity_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity := by
  rw [finalComp_arity_eq_grpMax nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i
    (stepRegime_hlen nba σ σs w u i hstart hrun hprt n)]
  omega

/-- **The `dlt` density witness** (`∀ n, Fin (finalComp …).arity`). -/
noncomputable def mRunDlt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ n, Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity :=
  fun n => ⟨0, mRun_finalComp_arity_pos nba σ σs w u i hstart hrun hprt n⟩

/-- **Pack with `dlt`/`hm` discharged:** the per-step `finalComp` witness
    (`mRunDlt`) and pruned-slice nonemptiness (`stepRegime_hlen`) are supplied
    internally, so only the analytic bounds remain. -/
lemma mRun_k_never_red_pack_auto (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [])
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ N', 1 ≤ N' ∧
      (∀ n ≥ N',
        k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank) ∧
      (∀ n ≥ N',
        (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank = k →
        k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red) :=
  mRun_k_never_red_pack nba σ σs w u i hstart hrun hprt k M hM hk hA_ev
    (mRunDlt nba σ σs w u i hstart hrun hprt)
    (fun n _ => stepRegime_hlen nba σ σs w u i hstart hrun hprt n)
    hinf

/-- **Per-tuple never-red ⟹ global never-red:** if for every component `i`,
    `domRank_i = k` implies `k ∉ red_i` eventually, then `mK = k` implies
    `k ∉ mRed = ⋃ᵢ redᵢ` eventually.  At any step with `mK = k`, a red rank
    `k ∈ red_i` forces `k ∈ green_i ∪ red_i`, hence `domRank_i = k`
    (`mPruneOf_domRank_eq_mK`), contradicting the per-tuple fact. -/
lemma mRun_hnred_of_never_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k : ℕ)
    (hnr : ∀ i : Fin σ.m, ∀ᶠ n in Filter.atTop,
      (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank = k →
      k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      k ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
  have hnr' : ∀ᶠ n in Filter.atTop, ∀ i : Fin σ.m,
      (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank = k →
      k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red :=
    Filter.eventually_all.mpr hnr
  filter_upwards [hnr'] with n hn_all
  intro hmk hred
  rw [mRed, Set.mem_iUnion] at hred
  obtain ⟨i, hi⟩ := hred
  exact hn_all i
    (mPruneOf_domRank_eq_mK nba σ (mState nba σ σs w n) (w n) (ambientDec Q) i
      (by simpa using hmk) (Or.inr hi)) hi

/-- **Per-tuple never-red from the pack:** exposes `mRun_k_never_red_pack_auto`
    as an `∀ᶠ` statement for a fixed run tuple `i`. -/
lemma mRun_never_red_pack (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [])
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in Filter.atTop,
      (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank = k →
      k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red := by
  obtain ⟨N', _, _, hnr⟩ :=
    mRun_k_never_red_pack_auto nba σ σs w u i hstart hrun hprt k M hM hk hA_ev hinf
  exact Filter.eventually_atTop.2 ⟨N', fun n hn => hnr n hn⟩

/-- **Red ranks are relocated-slice ranks:** every `red` rank of `mPruneOf i` lies in
    the relocated pre-slice's rank list (via `imgAlphaHat`). -/
lemma mPruneOf_red_subset (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) :
    (mPruneOf nba s x dec i).red ⊆
      { r : ℕ | r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) } := by
  intro r hr
  have hri : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).red := hr
  rw [prune_red, Set.mem_ofPred_eq, List.mem_filter] at hri
  have hsub := pruneWalk_imgAlphaHat_subset ((mReloc nba s x).comps i).toPreSlice none []
    ⟨[], [], []⟩ (dec := dec) r hri.1
  rcases hsub with h | h
  · simp at h
  · exact h

/-- **Red ranks of distinct tuples are disjoint:** the relocated rank sets of
    different tuples are disjoint (`rank_disjoint`), and red ranks are relocated
    rank values. -/
lemma mPruneOf_red_disjoint (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {i j : Fin σ.m} (hij : i ≠ j) :
    Disjoint ((mPruneOf nba s x dec i).red) ((mPruneOf nba s x dec j).red) := by
  rw [Set.disjoint_left]
  intro r hri hrj
  have hi := mPruneOf_red_subset nba σ s x dec i hri
  have hj := mPruneOf_red_subset nba σ s x dec j hrj
  simp only [MComponent.toPreSlice, List.map_ofFn, List.mem_ofFn] at hi hj
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  have heq : ((mReloc nba s x).comps i).rank p = ((mReloc nba s x).comps j).rank q :=
    Fin.ext (hp.trans hq.symm)
  exact Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij)
    (Set.mem_range.mpr ⟨p, rfl⟩) (heq ▸ Set.mem_range.mpr ⟨q, rfl⟩)

/-- **A relocated rank of one tuple is never red in another:** red ranks of `j`
    are relocated ranks of `j`, and relocated rank sets of distinct tuples are
    disjoint. -/
lemma mPruneOf_red_not_mem_of_reloc_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {i j : Fin σ.m} (hij : i ≠ j) {r : ℕ}
    (hr : r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r)) :
    r ∉ (mPruneOf nba s x dec j).red := by
  intro hrj
  have hj := mPruneOf_red_subset nba σ s x dec j hrj
  simp only [MComponent.toPreSlice, List.map_ofFn, List.mem_ofFn] at hr hj
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hj
  have heq : ((mReloc nba s x).comps i).rank p = ((mReloc nba s x).comps j).rank q :=
    Fin.ext (hp.trans hq.symm)
  exact Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij)
    (Set.mem_range.mpr ⟨p, rfl⟩) (heq ▸ Set.mem_range.mpr ⟨q, rfl⟩)

/-- **A red rank disappears from the global rank pool:** every rank surviving
    into `allRanks` is a pruned rank of its tuple.  Rank-set disjointness forces
    that tuple to be the red rank's own tuple, contradicting `red_iff`. -/
lemma mPruneOf_red_not_mem_allRanks (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {i : Fin σ.m} {r : ℕ}
    (hr : r ∈ (mPruneOf nba s x dec i).red) :
    r ∉ allRanks nba s x dec σs := by
  intro hmem
  rw [allRanks, List.mem_flatten] at hmem
  obtain ⟨l, hl, hrl⟩ := hmem
  rw [List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  have hrpr : r ∈ (mPruneOf nba s x dec j).slice.map (·.r) :=
    mergedSlices_rank_mem_pruned nba σ σs dec s x j r hrl
  by_cases hji : j = i
  · subst j
    exact (red_iff ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hr |>.2 hrpr
  · have hrreloc : r ∈ ((mReloc nba s x).comps j).toPreSlice.map (·.r) :=
      prune_slice_ranks_subset _ (dec := dec) r hrpr
    exact mPruneOf_red_not_mem_of_reloc_mem nba σ s x dec hji hrreloc hr

/-- **A red rank lowers every larger surviving rank:** normalization removes a
    red rank from `allRanks`, so `rankShift` decreases every larger merged rank,
    regardless of which tuple carried the red event. -/
lemma finalComp_rank_le_pred_of_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {j : Fin σ.m} {r : ℕ}
    (hr : r ∈ (mPruneOf nba s x dec j).red) (i : Fin σ.m)
    (p : Fin (finalComp nba s x dec σs i).arity)
    (hlt : r < ((mergedSlices nba s x dec σs i).get p).r) :
    ((finalComp nba s x dec σs i).rank p).val
      ≤ ((mergedSlices nba s x dec σs i).get p).r - 1 := by
  rw [finalComp_rank_val]
  exact rankShift_le_pred_of_missing (allRanks_nodup nba s x dec σs) hlt
    (mPruneOf_red_not_mem_allRanks nba σ σs s x dec hr)

/-- **Global `k`-never-red engine:** a red event in any tuple disappears from
    `allRanks`.  Rank disjointness then excludes it from the run tuple's pruned
    slice, so the residual engine applies to the run profile without any
    same-tuple hypothesis. -/
lemma mRun_k_never_red_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hm_ev : ∀ j ≥ i₀,
      0 < (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).slice.length)
    (hstable_ev : ∀ j ≥ i₀, profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j)
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1)))
    (hdom_ev : ∀ j ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i).domRank)
    (hpool_ev : ∀ j ≥ i₀, k ≤ (mRun nba σs dec (mInit nba σ) w j).poolSize)
    (h_step3_4_ev : ∀ j ≥ i₀,
      k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j))
    (hdense_ev : ∀ j ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs)
    (hdom_mK_ev : ∀ j ≥ i₀, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec) :
    ∀ j ≥ i₀, k ∉ mRed nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec := by
  intro n hn hred
  rw [mRed, Set.mem_iUnion] at hred
  obtain ⟨j, hredj⟩ := hred
  have h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n)
      (w n) dec i).slice.map (·.r) := by
    intro hmem
    have hreloc := prune_slice_ranks_subset _ (dec := dec) k hmem
    by_cases hji : j = i
    · subst j
      exact (red_iff ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice
        (dec := dec) k).mp hredj |>.2 hmem
    · exact mPruneOf_red_not_mem_of_reloc_mem nba σ _ _ dec (Ne.symm hji) hreloc hredj
  exact mRun_k_never_redσ_lt_pool nba σ σs dec w u i hstart hrun hprt k n
    (hm_ev n hn) (hdom_ev n hn) (hdom_mK_ev n hn) (hpool_ev n hn)
    (h_step3_4_ev n hn) (hstable_ev n hn) (hdense_ev n hn) h_hat_not
    (mPruneOf_red_not_mem_allRanks nba σ σs _ _ dec hredj)

/-- **Density forces the next pool bound:** if every natural below `k` occurs
    in `allRanks`, nodupness gives at least `k` entries, and the successor pool
    size is exactly that list's length. -/
lemma mRun_poolSize_succ_ge_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n k : ℕ)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) :
    k ≤ (mState nba σ σs w (n + 1)).poolSize := by
  let ranks := allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
  have hsub : (Finset.Iio k) ⊆ ranks.toFinset := by
    intro v hv
    rw [Finset.mem_Iio] at hv
    exact List.mem_toFinset.mpr (hdense v hv)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Iio, List.toFinset_card_of_nodup (allRanks_nodup nba
    (mState nba σ σs w n) (w n) (ambientDec Q) σs)] at hc
  simpa only [mState, mRun_succ, mTransition, mPool] using hc

/-- **Global never-red pack:** the usual Steps 1–4 for the accepting run's
    tuple, followed by `mRun_k_never_red_global`.  The conclusion covers red
    events in every tuple and needs no same-tuple property. -/
lemma mRun_k_never_red_global_pack (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [])
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in Filter.atTop,
      k ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
  have kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank :=
    fun n hn => le_trans (hk n hn)
      (mK_le_mPruneOf_domRank nba (mState nba σ σs w n) (w n) (ambientDec Q) i (hA_ev n hn))
  have hdom_lt : ∀ n, M ≤ n →
      (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank
        < (mState nba σ σs w n).stepPool + σ.m := by
    intro n hn
    obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.mp
      (List.length_pos_iff_ne_nil.mpr (hA_ev n hn))
    have hmem : (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank
        ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green
          ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red :=
      LeanNbadet.Determinize.Completeness.domRank_mem_green_or_red_of_nonempty
        (dec := ambientDec Q) ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        ⟨r, (mem_pruneA (dec := ambientDec Q)
          ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice r).mp hr⟩
    have hEv : (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank
        ∈ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
      rw [mEvents, Set.mem_union, mGreen, mRed]
      rcases hmem with hg | hr'
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hr'⟩)
    exact mEvents_lt nba (mState nba σ σs w n) (w n) (ambientDec Q) hEv
  have hrB : ∀ n, M ≤ n → k < (mState nba σ σs w n).stepPool + σ.m :=
    fun n hn => lt_of_le_of_lt (kdom n hn) (hdom_lt n hn)
  have hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs :=
    fun n hn v hv =>
      allRanks_dense_below_of_mK nba σ σs w (by have := hM; omega) (hrB n hn) (hk n hn) v hv
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs (ambientDec Q) w u i
    hstart hrun hprt k M hk kdom hdense (mRunDlt nba σ σs w u i hstart hrun hprt)
  have hpool : ∀ n ≥ M + 1, k ≤ (mState nba σ σs w n).poolSize := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact mRun_poolSize_succ_ge_of_dense nba σ σs w m k (hdense m (by omega))
  have h34 : ∀ n ≥ max i₁ (max M (M + 1)),
      k ≤ kcutLast k (profileAtGlobal nba σ σs (ambientDec Q) w u i hstart hrun hprt n) :=
    mRun_step3_4 nba σ σs (ambientDec Q) w u i hstart hrun hprt k (max i₁ (max M (M + 1)))
      (fun n hn => hstab n (by omega)) (fun n hn => hk n (by omega))
      (fun n hn => kdom n (by omega)) (fun n hn => hdense n (by omega))
      (fun n hn => hpool n (by omega)) hinf
  set i₀ := max i₁ (max M (M + 1))
  have kill := mRun_k_never_red_global nba σ σs (ambientDec Q) w u i hstart hrun hprt k i₀
    (fun n _ => stepRegime_hlen nba σ σs w u i hstart hrun hprt n)
    (fun n hn => hstab n (by omega)) (fun n hn => kdom n (by omega))
    (fun n hn => hpool n (by omega)) (fun n hn => h34 n (by omega))
    (fun n hn => hdense n (by omega)) (fun n hn => hk n (by omega))
  exact Filter.eventually_atTop.mpr ⟨i₀, kill⟩

/-- **Global never-red pack from the pool bound:** the pool bound supplies
    `k < stepPool + m` and, after the first step, `k < 2|Q|+1`.  The latter
    handles inactive tuples through `mK_domRank_ge`, so no prune-activity
    hypothesis is needed. -/
lemma mRun_k_never_red_global_pack_of_pool (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hpool : ∀ n, M ≤ n → k ≤ (mState nba σ σs w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in Filter.atTop,
      k ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
  have hkbound : k < 2 * Fintype.card Q + 1 := by
    have hle := mRun_poolSize_le nba σ σs (ambientDec Q) w (n := M) hM
    have hkM := hpool M le_rfl
    change k ≤ (mRun nba σs (ambientDec Q) (mInit nba σ) w M).poolSize at hkM
    omega
  have kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank :=
    fun n hn => mK_domRank_ge nba (mState nba σ σs w n) (w n) (ambientDec Q) i
      (hk n hn) hkbound
  have hrB : ∀ n, M ≤ n → k < (mState nba σ σs w n).stepPool + σ.m := by
    intro n hn
    have hp := hpool n hn
    have hi := i.isLt
    rw [MacroState.stepPool]
    omega
  have hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs :=
    fun n hn v hv =>
      allRanks_dense_below_of_mK nba σ σs w (by have := hM; omega) (hrB n hn) (hk n hn) v hv
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs (ambientDec Q) w u i
    hstart hrun hprt k M hk kdom hdense (mRunDlt nba σ σs w u i hstart hrun hprt)
  have h34 : ∀ n ≥ max i₁ M,
      k ≤ kcutLast k (profileAtGlobal nba σ σs (ambientDec Q) w u i hstart hrun hprt n) :=
    mRun_step3_4 nba σ σs (ambientDec Q) w u i hstart hrun hprt k (max i₁ M)
      (fun n hn => hstab n (by omega)) (fun n hn => hk n (by omega))
      (fun n hn => kdom n (by omega)) (fun n hn => hdense n (by omega))
      (fun n hn => hpool n (by omega)) hinf
  set i₀ := max i₁ M
  have kill := mRun_k_never_red_global nba σ σs (ambientDec Q) w u i hstart hrun hprt k i₀
    (fun n _ => stepRegime_hlen nba σ σs w u i hstart hrun hprt n)
    (fun n hn => hstab n (by omega)) (fun n hn => kdom n (by omega))
    (fun n hn => hpool n (by omega)) (fun n hn => h34 n (by omega))
    (fun n hn => hdense n (by omega)) (fun n hn => hk n (by omega))
  exact Filter.eventually_atTop.mpr ⟨i₀, kill⟩

/-- **Weak `hnred` (modulo the same-tuple property):** if the pack gives
    `domRank_{i₀} = k → k ∉ red_{i₀}` and, whenever `mK = k`, the rank `k` is a
    relocated rank of the run tuple `i₀`, then `mK = k → k ∉ mRed`. -/
lemma mRun_hnred (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i₀ : Fin σ.m) (k : ℕ)
    (hnr : ∀ᶠ n in Filter.atTop,
      (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i₀).domRank = k →
      k ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i₀).red)
    (hk_in_run : ∀ᶠ n in Filter.atTop,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      k ∈ ((mReloc nba (mState nba σ σs w n) (w n)).comps i₀).toPreSlice.map (·.r)) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      k ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
  filter_upwards [hnr, hk_in_run] with n hnr_n hkin_n
  intro hmk hred
  rw [mRed, Set.mem_iUnion] at hred
  obtain ⟨j, hredj⟩ := hred
  by_cases hji : j = i₀
  · rw [hji] at hredj
    exact hnr_n
      (mPruneOf_domRank_eq_mK nba σ (mState nba σ σs w n) (w n) (ambientDec Q) i₀ hmk
        (Or.inr hredj)) hredj
  · exact (mPruneOf_red_not_mem_of_reloc_mem nba σ (mState nba σ σs w n) (w n)
      (ambientDec Q) (Ne.symm hji) (hkin_n hmk)) hredj

/-- **Weak `hnred` from the global pack:** global red elimination is stronger
    than the required implication at `mK = k`; no same-tuple property is used. -/
lemma mRun_hnred_of_pack (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hA_ev : ∀ n, M ≤ n →
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice
        (dec := ambientDec Q) ≠ [])
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q)
        ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
  filter_upwards [mRun_k_never_red_global_pack nba σ σs w u i hstart hrun hprt k M hM hk
    hA_ev hinf] with n hn
  intro hmk
  rw [hmk]
  exact hn

/-- **`hev` from an active component:** if some tuple's `pruneA` is nonempty
    (`green ∪ red ≠ ∅`), then the global event set `mEvents = mGreen ∪ mRed` is
    nonempty.  So `hev` reduces to the active-component hypothesis `hA_ev`. -/
lemma mRun_hev_of_active (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i₀ : Fin σ.m)
    (hA : ∀ᶠ n in Filter.atTop,
      pruneA ((mReloc nba (mState nba σ σs w n) (w n)).comps i₀).toPreSlice
        (dec := ambientDec Q) ≠ []) :
    ∀ᶠ n in Filter.atTop,
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty := by
  filter_upwards [hA] with n hn
  obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff_ne_nil.mpr hn)
  have hmem : r ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i₀).green
      ∪ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i₀).red :=
    (mem_pruneA (dec := ambientDec Q)
      ((mReloc nba (mState nba σ σs w n) (w n)).comps i₀).toPreSlice r).mp hr
  refine ⟨r, ?_⟩
  rw [mEvents, Set.mem_union, mGreen, mRed]
  rcases hmem with hg | hr'
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i₀, hg⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i₀, hr'⟩)

/-- **Event nonemptiness at hits from the pool bound:** if `k ≤ poolSize`,
    the empty-event sentinel `stepPool + m + 1` is strictly larger than `k`.
    Thus a step with `mK = k` must have a genuine event. -/
lemma mRun_hev_at_hits_of_pool (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k N : ℕ)
    (hpool : ∀ n ≥ N, k ≤ (mState nba σ σs w n).poolSize) :
    ∀ᶠ n in Filter.atTop, mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty := by
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn hmk => ?_⟩
  by_contra hev
  unfold mK at hmk
  rw [dite_eq_right hev] at hmk
  have hle := hpool n hn
  simp only [MacroState.stepPool] at hmk
  omega

/-- **Global event activity from an empty fresh set:** if some tuple has empty
    `Snew` eventually, its fresh rank is a red event, so the global event set is
    nonempty. -/
lemma mRun_hev_of_fresh_empty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hfresh : ∀ᶠ n in Filter.atTop, ∃ i : Fin σ.m,
      Relocate.Snew σ (mStep nba (mState nba σ σs w n) (w n)).comps
        (nba.setImage (mState nba σ σs w n).buffer (w n)) i = ∅) :
    ∀ᶠ n in Filter.atTop,
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty := by
  filter_upwards [hfresh] with n hn
  obtain ⟨i, hi⟩ := hn
  exact mEvents_nonempty_of_Snew_eq_empty nba σ (mState nba σ σs w n) (w n)
    (ambientDec Q) i hi

/-- **The pool bound follows from event activity at hits:** once `k` is a
    genuine event at one late hit, `k < stepPool + σ.m`, so rank density gives
    `k ≤ poolSize` at the next step.  The pool bound then bootstraps itself:
    `poolSize ≤ stepPool` keeps density valid forever. -/
lemma mRun_poolSize_ge_of_hev_hits (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hk : ∀ᶠ n in Filter.atTop, k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hhits : ∃ᶠ n in Filter.atTop,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k)
    (hev : ∀ᶠ n in Filter.atTop,
      mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty) :
    ∃ N, ∀ n ≥ N, k ≤ (mState nba σ σs w n).poolSize := by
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
  have hmem := mK_mem_mEvents nba σ (mState nba σ σs w j) (w j) (ambientDec Q) hevj
  have hrlt := mEvents_lt nba (mState nba σ σs w j) (w j) (ambientDec Q) hmem
  have hmkle := mK_le_of_mem_events nba (mState nba σ σs w j) (w j) (ambientDec Q) hmem
  have hrB : k < (mState nba σ σs w j).stepPool + σ.m := by omega
  have hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mState nba σ σs w j) (w j) (ambientDec Q) σs :=
    allRanks_dense_below_of_mK nba σ σs w hjpos hrB (hN₀ j hjN₀)
  have hpoolj : k ≤ (mState nba σ σs w (j + 1)).poolSize :=
    mRun_poolSize_succ_ge_of_dense nba σ σs w j k hdense
  have hstep : ∀ n ≥ j + 1, k ≤ (mState nba σ σs w n).poolSize →
      k ≤ (mState nba σ σs w (n + 1)).poolSize := by
    intro n hn hp
    have hrBn : k < (mState nba σ σs w n).stepPool + σ.m := by
      have hle : (mState nba σ σs w n).poolSize ≤ (mState nba σ σs w n).stepPool := by
        rw [MacroState.stepPool]; omega
      have hmpos : 0 < σ.m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    have hdn : ∀ v : ℕ, v < k →
        v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs :=
      allRanks_dense_below_of_mK nba σ σs w (by omega) hrBn
        (hN₀ n (le_trans hjN₀ (by omega)))
    exact mRun_poolSize_succ_ge_of_dense nba σ σs w n k hdn
  have hmono : ∀ d, k ≤ (mState nba σ σs w (j + 1 + d)).poolSize := by
    intro d
    induction d with
    | zero => simpa using hpoolj
    | succ d ih =>
      simpa only [Nat.add_assoc] using hstep (j + 1 + d) (by omega) ih
  refine ⟨j + 1, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
  exact hmono d

/-- **Zero-red finiteness for any tracked run tuple:** instantiate the general
    `k`-never-red engine at `k = 0`.  The event, domination, density, pool and
    Step-3 bounds are all trivial, so no accepting visits are needed.  At a
    red-zero step, `mK = 0` and `domRank_i = 0`, contradicting the engine. -/
lemma mPruneOf_zero_not_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ᶠ n in Filter.atTop,
      0 ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red := by
  have kdom : ∀ n, 1 ≤ n →
      0 ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank :=
    fun _ _ => Nat.zero_le _
  have hdense : ∀ n, 1 ≤ n → ∀ v : ℕ, v < 0 →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs :=
    fun _ _ v hv => absurd hv (Nat.not_lt_zero v)
  have hk : ∀ n, 1 ≤ n → 0 ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q) :=
    fun _ _ => Nat.zero_le _
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs (ambientDec Q) w u i
    hstart hrun hprt 0 1 hk kdom hdense (mRunDlt nba σ σs w u i hstart hrun hprt)
  set i₀ := max i₁ 1
  have kill := mRun_k_never_redσ nba σ σs (ambientDec Q) w u i hstart hrun hprt 0 i₀
    (fun n _ => stepRegime_hlen nba σ σs w u i hstart hrun hprt n)
    (fun n hn => hstab n (by omega)) (fun n hn => kdom n (by omega))
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun n hn => hdense n (by omega)) (fun n hn => hk n (by omega))
  refine Filter.eventually_atTop.mpr ⟨i₀, ?_⟩
  intro n hn hred
  have hmK : mK nba (mState nba σ σs w n) (w n) (ambientDec Q) = 0 := by
    have hEv : 0 ∈ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
      rw [mEvents, Set.mem_union, mRed]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩)
    unfold mK
    rw [dite_eq_left (show (mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)).Nonempty
      from ⟨0, hEv⟩)]
    exact le_antisymm (Nat.sInf_le hEv) (Nat.zero_le _)
  exact (kill n (by omega)
    (mPruneOf_domRank_eq_mK nba σ (mState nba σ σs w n) (w n) (ambientDec Q) i hmK
      (Or.inr hred)) hred).elim

/-- **Global zero-red finiteness from any tracked run:** instantiate the global
    engine at `k = 0`.  All analytic bounds are trivial and red events in every
    tuple are covered directly, without a same-tuple or acceptance hypothesis. -/
lemma mRun_zero_not_mem_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ᶠ n in Filter.atTop,
      0 ∉ mRed nba (mState nba σ σs w n) (w n) (ambientDec Q) := by
  have kdom : ∀ n, 1 ≤ n →
      0 ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank :=
    fun _ _ => Nat.zero_le _
  have hdense : ∀ n, 1 ≤ n → ∀ v : ℕ, v < 0 →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs :=
    fun _ _ v hv => absurd hv (Nat.not_lt_zero v)
  have hk : ∀ n, 1 ≤ n → 0 ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q) :=
    fun _ _ => Nat.zero_le _
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs (ambientDec Q) w u i
    hstart hrun hprt 0 1 hk kdom hdense (mRunDlt nba σ σs w u i hstart hrun hprt)
  set i₀ := max i₁ 1
  exact Filter.eventually_atTop.mpr ⟨i₀,
    mRun_k_never_red_global nba σ σs (ambientDec Q) w u i hstart hrun hprt 0 i₀
      (fun n _ => stepRegime_hlen nba σ σs w u i hstart hrun hprt n)
      (fun n hn => hstab n (by omega)) (fun n hn => kdom n (by omega))
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun n hn => hdense n (by omega)) (fun n hn => hk n (by omega))⟩

/-- **The `hzero_red` interface from a tracked run:** once global red zero is
    eventually absent, every tuple satisfies the green-zero implication
    required by `modular_language` (its premise is unused). -/
lemma mRun_hzero_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i₀ : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i₀) :
    ∀ i : Fin σ.m,
      (∃ᶠ n in Filter.atTop,
        0 ∈ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).green) →
      ∀ᶠ n in Filter.atTop,
        0 ∉ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).red := by
  have hz := mRun_zero_not_mem_mRed nba σ σs w u i₀ hstart hrun hprt
  intro i _
  refine hz.mono fun n hn hr => hn ?_
  rw [mRed, Set.mem_iUnion]
  exact ⟨i, hr⟩

end LeanNbadet.Determinize
