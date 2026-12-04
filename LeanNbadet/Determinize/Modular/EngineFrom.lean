/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileFrom
public import LeanNbadet.Determinize.Modular.ProfileMonoKNeverRed

/-!
# Arbitrary-start global never-red engine

The global never-red residual engine and pack for an arbitrary start
macro-state `s0`, under the tracking hypotheses `u 0 ∈ s0.Qs` and
`∀ j, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt`.  This is the primary engine:
`Language` obtains the `mInit` versions by instantiating it.  The shared
pruning utilities live in `ProfileMonoKNeverRed`; the shifted-run profile
helpers live in `ProfileFrom`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*} [Fintype Q]

namespace EngineFrom

open LeanNbadet.Determinize

/-- **Run successor lies in a step entry (modular `run_succ_in_step_entryσ`):**
    the run's position `pos` has index `idxOf (u n)`, and the successor
    `u (n+1)` lies in `leftChild` or `rightChild` of a claimer `p ≤ pos`. -/
lemma mRun_succ_in_step_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos p : Fin ((mRun nba σs dec (s0) w n).comps i).arity,
      ((mRun nba σs dec (s0) w n).comps i).idxOf (u n) = some pos ∧
      u n ∈ ((mRun nba σs dec (s0) w n).comps i).sets pos ∧
      (p : ℕ) ≤ (pos : ℕ) ∧
      (u (n + 1) ∈ MComponent.leftChild nba
          ((mRun nba σs dec (s0) w n).comps i) p (w n)
        ∨ u (n + 1) ∈ MComponent.rightChild nba
          ((mRun nba σs dec (s0) w n).comps i) p (w n)) := by
  have h_rc_qt : u n ∈ ((mRun nba σs dec (s0) w n).comps i).Qt :=
    (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 n i (hprt n)
  have h_rc_i := h_rc_qt
  rw [MComponent.mem_Qt] at h_rc_i
  obtain ⟨pos, hpos⟩ := h_rc_i
  have hidx : ((mRun nba σs dec (s0) w n).comps i).idxOf (u n) = some pos :=
    RankTuple.idxOf_eq_some_of_mem
      (c := ((mRun nba σs dec (s0) w n).comps i).toRankTuple) hpos
  have h_img_pos : u (n + 1) ∈ nba.setImage
      (((mRun nba σs dec (s0) w n).comps i).sets pos) (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, hpos, hrun n⟩
  have h_img_qt : u (n + 1) ∈ nba.setImage
      ((mRun nba σs dec (s0) w n).comps i).Qt (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, h_rc_qt, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((mRun nba σs dec (s0) w n).comps i) (w n)] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos : ℕ) := by
    by_contra hnot
    have hp_gt : (pos : ℕ) < (p : ℕ) := by omega
    have h_subset : ((mRun nba σs dec (s0) w n).comps i).sets pos
        ⊆ ((mRun nba σs dec (s0) w n).comps i).leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage
        (((mRun nba σs dec (s0) w n).comps i).sets pos) (w n)
        ⊆ nba.setImage (((mRun nba σs dec (s0) w n).comps i).leftUnion p) (w n) := by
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
-- Large explicit run/profile terms; elaboration needs more heartbeats.


/-- **k-never-red survivor floor (modular `k_never_red_survivor_gt`):** for a
    step entry `e_star` containing the run successor `u (i+1)`, every pruned
    survivor of `e_star`'s set has rank `> k` (given Step-3/4 at `i+1`, `k ≤ mK`,
    density below `k`, and `k` absent from the slice). -/
lemma mRun_k_never_red_survivor_gt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (s0) w n) (w n) dec)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (s0) w n) (w n) dec σs)
    (h34 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (h_not_mem : k ∉ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice.map
      (·.r))
    (e_star : PreEntry Q) (h_rho_star : u (n + 1) ∈ e_star.s) :
    ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice,
      e'.s = e_star.s → k < e'.r := by
  intro e' he' hs'
  have hne : e'.r ≠ k := fun hr => h_not_mem (List.mem_map.mpr ⟨e', he', hr⟩)
  rcases Nat.lt_or_ge e'.r k with hlt | hge
  · exfalso
    obtain ⟨n₀, hn₀, hn₀_eq⟩ := List.mem_iff_getElem.mp he'
    have hm : 0 < (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e', he'⟩
    have h_rho_n : u (n + 1)
        ∈ ((mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice[n₀]'hn₀).s := by
      rw [hn₀_eq, hs']; exact h_rho_star
    have hrk : (((mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice[n₀]'hn₀).r)
        < k := by
      rw [hn₀_eq]; exact hlt
    have hdeath := mRun_death_survivor nba σ σs dec
      (mRun nba σs dec (s0) w n) (w n) i hk hdense hm n₀ hn₀ hrk
    set gfin : Fin (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).arity :=
      ⟨(σs.choose (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice
          (mK nba (mRun nba σs dec (s0) w n) (w n) dec)
          (mGreen nba (mRun nba σs dec (s0) w n) (w n) dec) hm).grp ⟨n₀, hn₀⟩,
        by
          have h1 := (σs.choose (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice
            (mK nba (mRun nba σs dec (s0) w n) (w n) dec)
            (mGreen nba (mRun nba σs dec (s0) w n) (w n) dec) hm).grp_le_grpMax ⟨n₀, hn₀⟩
          rw [finalComp_arity_eq_grpMax nba _ _ dec σs i hm]; omega⟩ with hgfin
    have hdeath' : kcutLast k
        (RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).toRankTuple
          gfin) < k := hdeath
    -- profileAtGlobal (i+1) = the profile at g(n)
    set σm := σs.choose (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice
      (mK nba (mRun nba σs dec (s0) w n) (w n) dec)
      (mGreen nba (mRun nba σs dec (s0) w n) (w n) dec) hm with hσm
    have hgtop : (σm.grp ⟨n₀, hn₀⟩) < σm.grpMax + 1 :=
      Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n₀, hn₀⟩)
    have hq_me : u (n + 1) ∈ (mergedEntry
        (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice σm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩).s := by
      rw [mem_mergedEntry_s]; exact ⟨⟨n₀, hn₀⟩, rfl, h_rho_n⟩
    have hq_fin : u (n + 1) ∈
        (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).sets
        ⟨σm.grp ⟨n₀, hn₀⟩, by rw [finalComp_arity_eq_grpMax nba _ _ dec σs i hm]; exact hgtop⟩ :=
      finalComp_sets_mergedEntry nba σ σs dec (mRun nba σs dec (s0) w n) (w n) i hm
        ⟨σm.grp ⟨n₀, hn₀⟩, hgtop⟩ hq_me
    obtain ⟨h', heq'⟩ := profileAtGlobalFrom_succ_eq nba σ σs dec s0 w u i hQs hinit hrun hprt n
    have hprof : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)
        = RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).toRankTuple
          gfin := by
      rw [heq']
      exact RankTuple.rankProfileOf_eq_of_mem
        (c := (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).toRankTuple)
        (u (n + 1)) h' gfin (by rw [hgfin]; exact hq_fin)
    rw [hprof] at h34
    omega
  · omega



/-- **Landing engine (modular `k_never_red_landing`):** any node `v'` strictly
    right of `pos_i1` with rank below the old boundary forces a chain node `z`
    on the new σ-path (rank `< k`), using `walkUp_landing` + the boundary engine. -/
lemma mRun_k_never_red_landing (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (h_at_i1 : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)
      = RankTuple.rankProfile
        (finalComp nba s x dec σs i).toRankTuple pos_i1)
    (h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      = kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))) :
    ∀ v' : Fin (finalComp nba s x dec σs i).arity,
      (pos_i1 : ℕ) < (v' : ℕ) →
      ((finalComp nba s x dec σs i).rank v').val
        < kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) →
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
      < kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
    rw [← h_meq]; omega
  refine ⟨z, hmem_prof, hz_le, ?_⟩
  by_contra hge
  push Not at hge
  have hlt_k := RankTuple.rankProfile_lt_kcutLast_lt_k (finalComp nba s x dec σs i).toRankTuple
    pos_i1 k ((finalComp nba s x dec σs i).toRankTuple.rank z).val
    hmem_prof (by rw [← h_at_i1]; exact hlt_cut)
  omega


set_option maxHeartbeats 3000000 in
-- Large explicit run/profile terms; elaboration needs more heartbeats.


/-- **Case-3 residual of the k-never-red endgame (modular `k_never_red_res3`):**
    if the rank-`mᵢ` entry (slot `1+2B`) is empty and every entry strictly between
    an `e_star`-slot `lo < 1+2B` and `1+2B` includes a nonempty one, the maximal
    such nonempty entry's survivor is a witness for the recursive residual `h_res`. -/
lemma mRun_k_never_red_res3 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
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
        ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
      (_hset : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_v]'hnv).s
        = (((mReloc nba s x).comps i).toPreSlice[t]'ht).s),
      False)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s : n_s < ((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice.length)
    (hn_s_eq : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s) = e_s)
    (hB_r : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).r
      = kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) :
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
      ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
    have h1 := hs_rle
    have h2 := hB_r
    have h3 : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[v'']'hv''_lt).r =
      s'.r := by rw [hv''_eq]
    omega
  exact (h_res m hm (by omega) hmne v'' hv''_lt hv''_ord hrle''
    (by rw [hv''_eq]; exact hs_set)).elim


set_option maxHeartbeats 2000000 in
-- Large explicit run/profile terms; elaboration needs more heartbeats.


/-- **Case 2 of the k-never-red endgame (modular `k_never_red_case2`):** if the
    `e_star`-slot `nE < 2B+1`, all entries strictly between `nE` and `2B+1` are
    empty, and the rank-`mᵢ` entry `2B+1` is empty, then False (the `α~` chain
    `kcutLast ≤ α~-new ≤ α~-pruned − 1 ≤ kcutLast` contradicts itself). -/
lemma mRun_k_never_red_case2 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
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
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      = kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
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
      ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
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
-- Large explicit run/profile terms; elaboration needs more heartbeats.


/-- **The `n_s < v''` order fact of the residual kill (modular
    `k_never_red_tail_ord`):** the run-successor slot `n_s` lies strictly left of
    the RC(`B`)-survivor slot `v''` (`prune_survivor_index_lt`; the `p = B` case
    is excluded by the skeleton-chain contradiction). -/
lemma mRun_k_never_red_tail_ord (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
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
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (pos_i : ℕ)
    (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length)
    (hrank_c : ((finalComp nba s x dec σs i).rank pos_i1).val
      = rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      = kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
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
      have he_r : e_star.r =
          kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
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
      have hchain1 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) ≤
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
      have hchain2 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) ≤
          (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r - 1 :=
        hchain1.trans h_dropσ'
      have hRpos : 0 < (((prune ((mReloc nba s x).comps i).toPreSlice (dec :=
        dec))).slice[n_s]'hn_s).r :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (h_gt _ (List.getElem_mem hn_s)
          ((congrArg PreEntry.s hn_s_eq).trans he_s_s))
      have h8 : (((prune ((mReloc nba s x).comps i).toPreSlice (dec := dec))).slice[n_s]'hn_s).r ≤
          kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
        rw [hps2]
        exact le_trans he_s2_rle he_r.le
      have hcon : (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) <
          (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) :=
        lt_of_le_of_lt hchain2
          (lt_of_lt_of_le (Nat.sub_lt hRpos (by omega)) h8)
      exact absurd hcon (Nat.lt_irrefl _)



/-- **Modular `k_never_red_res_jz_gt_B`:** the `< k` landing index `j_z` lies
    strictly root-side of the cut witness `B`.  A pure rank-profile argument:
    `rp j_z` is a prefix of `rp B`, so `j_z` is on `B`'s walk (hence `B ≤ j_z`);
    equality would force `kcutLast = rank j_z < k ≤ kcutLast`. -/
lemma mRun_k_never_red_res_jz_gt_B (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ) {poolSize : ℕ} (c : RankTuple Q poolSize)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (pos_i B j_z : Fin c.arity)
    (hB_rank : (c.rank B : ℕ) =
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (h_at' : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n =
      RankTuple.rankProfile c pos_i)
    (h_mi_prof : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) ∈
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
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



/-- **The `hrle'` rank bound of the modular k-never-red residual:** the merged
    group of the residual slot `n_v` lands at a `finalComp` rank `< kcutLast`.
    This is what lets the landing fire.  Strictness comes from the missing-`k`
    drop (`k ∉ allRanks`) or, when `kcutLast = k`, from `h_hat_not`. -/
lemma mRun_k_never_red_res_grp_rank_lt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (n_v : ℕ) (hnv : n_v < (mPruneOf nba s x dec i).slice.length)
    (hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (hbnd : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (mergedSlices nba s x dec σs i).length) :
    ((finalComp nba s x dec σs i).rank ⟨(σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩).val
      < kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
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
    (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) with hlt | hge
  · omega
  · rcases Nat.lt_or_ge k
      (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
      with hmik | hmike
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
    · have hm_eq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (n_s n_v : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (hnv : n_v < (mPruneOf nba s x dec i).slice.length) (hnslt : n_s < n_v)
    (hgrp_s : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) ≤
      ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) =
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) :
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
  rcases Nat.lt_or_ge k
      (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
      with hmik | hmike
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
  · have hm_eq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        = k := by omega
    have hslice_eq : ((mPruneOf nba s x dec i).slice[n_v]'hnv).r = k := by
      have hf3c := h_fact3
      rw [hrank_c] at hf3c
      omega
    have hmemk : k ∈ (mPruneOf nba s x dec i).slice.map (·.r) :=
      List.mem_map.mpr ⟨_, List.getElem_mem hnv, hslice_eq⟩
    exact h_hat_not hmemk



/-- **The modular k-never-red residual kill (`k_never_red_res`):** a residual slot
    `n_v > n_s` with rank `≤ kcutLast` and set `= toPreSlice[t].s` (`t ≤ 2B+1`)
    is impossible.  Assembles the phases: `huv_gt` (slot right of `pos_i1`),
    `hrle'` (rank `< kcutLast`), landing `z`, provenance (`n'`, `j_z`),
    `jz_gt_B` (`B < j_z`), and the slot-order endgame (`grp n_v < z`, contra the
    landing `z ≤ grp n_v`). -/
lemma mRun_k_never_red_res (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hdom : k ≤ mK nba s x dec)
    (hpool : k ≤ s.poolSize)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (hstable : profileEqk k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (h_hat_not : k ∉ (mPruneOf nba s x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ allRanks nba s x dec σs)
    (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (h_at' : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n =
      RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_at_i1 : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1) =
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple pos_i1)
    (h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) ≤
      ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) =
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (hgrp_s : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (h_mi_prof : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) ∈
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
    (B : Fin (s.comps i).arity)
    (hB_rank : ((s.comps i).rank B : ℕ) =
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) :
    ∀ (t : ℕ) (ht : t < ((mReloc nba s x).comps i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : (((mReloc nba s x).comps i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (mPruneOf nba s x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : (((mPruneOf nba s x dec i).slice[n_v]'hnv).r) ≤
        kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
      (_hset : (((mPruneOf nba s x dec i).slice[n_v]'hnv).s) =
        (((mReloc nba s x).comps i).toPreSlice[t]'ht).s),
      False := by
  intro t ht _htle _htne n_v hnv _hnslt _hrle _hset
  have huv := mRun_k_never_red_res_grp_gt_pos nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x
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
  have hrk := mRun_k_never_red_res_grp_rank_lt nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x
    hm n_v hnv _hrle h_hat_not hk_not_allRanks h_step3_4 hbnd
  obtain ⟨z, hz_mem, hz_le, hz_rk⟩ :=
    mRun_k_never_red_landing nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x
      pos_i1 h_at_i1 h_fact3 h_meq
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
  have hjz_gt_B := mRun_k_never_red_res_jz_gt_B nba σ σs dec w u i s0 hQs hinit hrun hprt k n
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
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
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (pos_i : ℕ)
    (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (mergedSlices nba s x dec σs i).length)
    (hrank_c : ((finalComp nba s x dec σs i).rank pos_i1).val =
      rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i)[(pos_i1 : ℕ)]'hn_n).r)
    (h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) ≤
      ((finalComp nba s x dec σs i).rank pos_i1).val)
    (h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) =
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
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
        kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
      (_hset : (((mPruneOf nba s x dec i).slice[n_v]'hnv).s) =
        (((mReloc nba s x).comps i).toPreSlice[t]'ht).s), False) :
    False := by
  have h_res3 := mRun_k_never_red_res3 nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x B
    hB_slot_lt n_s h_res e_star hne_star e_s he_s_s hn_s hn_s_eq hB_r
  by_cases hRCB : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty
  · obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
      nonempty_entry_survives_prune_rank_le
        ((mReloc nba s x).comps i).toPreSlice
        (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'hB_slot_lt)
        (List.getElem_mem hB_slot_lt) hRCB
    obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp
      (show e_v ∈ (mPruneOf nba s x dec i).slice from he_v_mem)
    have hv''_ord := mRun_k_never_red_tail_ord nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x
      pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hm h_rho_pruned_ns
      h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le h_slot
      e_v he_v_set v'' hv''_lt hv''_eq hRCB
    have hrle'' : (((mPruneOf nba s x dec i).slice[v'']'hv''_lt).r) ≤
        kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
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




/-- **The rank-`k` entry (`e_k` construction, modular σ_lt_pool part 1):** from
    `domRank = k` and `k ∈ red` (tuple `i`), produce a rank-`k` relocated entry
    `e_k` — the right child of some `j₀`, with `e_k.r = rank j₀ = k`, which is
    **empty** (`mReloc_rank_k_entry_empty`). -/
lemma mRun_k_never_redσ_ek (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (s0 : MacroState Q σ) (i : Fin σ.m) (k n : ℕ)
    (hklt : k < (mRun nba σs dec (s0) w n).poolSize)
    (hdom_eq : (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).domRank = k)
    (hk_red : k ∈ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).red) :
    ∃ (e_k : PreEntry Q) (j₀ : Fin ((mRun nba σs dec (s0) w n).comps i).arity),
      e_k ∈ ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice ∧
      (e_k.s = (MComponent.rightChild nba ((mRun nba σs dec (s0) w n).comps i) j₀ (w n)
          \ Relocate.Wi σ (mStep nba (mRun nba σs dec (s0) w n) (w n)).comps i)) ∧
      (e_k.r = (((mRun nba σs dec (s0) w n).comps i).rank j₀ : ℕ)) ∧
      (e_k.r = k) ∧ ¬ e_k.s.Nonempty := by
  obtain ⟨h_hat, _⟩ := (red_iff ((mReloc nba (mRun nba σs dec (s0) w n)
    (w n)).comps i).toPreSlice k).mp hk_red
  obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ((mReloc nba (mRun nba σs dec
    (s0) w n) (w n)).comps i).toPreSlice k h_hat
  have he_k_pool : e_k.r < (mRun nba σs dec (s0) w n).poolSize := by
    rw [hr_k]; exact hklt
  obtain ⟨j₀, hj₀s, hj₀r⟩ := mReloc_rank_lt_pool_is_rightChild nba σ
    (mRun nba σs dec (s0) w n) (w n) i e_k he_k he_k_pool
  have h_empty := mReloc_rank_k_entry_empty nba σ (mRun nba σs dec (s0) w n)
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (s0) w n) (w n) dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba (mRun nba σs dec (s0) w n) (w n) dec σs)
    (h34 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice.map
      (·.r)) :
    ∃ (e_star : PreEntry Q) (p : Fin ((mRun nba σs dec (s0) w n).comps i).arity)
      (pos : Fin ((mRun nba σs dec (s0) w n).comps i).arity),
      e_star ∈ ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice ∧
      e_star.s.Nonempty ∧ (u (n + 1) ∈ e_star.s) ∧ ((p : ℕ) ≤ (pos : ℕ)) ∧
      (u n ∈ ((mRun nba σs dec (s0) w n).comps i).sets pos) ∧
      ((∃ h : 2 * (p : ℕ) <
          ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.length,
          ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice[2 * (p : ℕ)]'h
            = e_star) ∨
       (∃ h : 1 + 2 * (p : ℕ) <
          ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.length,
          ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice[
            1 + 2 * (p : ℕ)]'h = e_star)) ∧
      (∀ e' ∈ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice,
        e'.s = e_star.s → k < e'.r) := by
  obtain ⟨pos, p, _hidx, hpos_mem, hp_le, hp_lr⟩ := mRun_succ_in_step_entry nba σ σs dec w u i
    s0 hQs hinit hrun hprt n
  have hprt' := hprt (n + 1)
  rcases hp_lr with hL | hR
  · obtain ⟨h_lc, hset_lc⟩ := mReloc_toPreSlice_leftChild_set nba σ
      (mRun nba σs dec (s0) w n) (w n) i p
    have hval := finProdFinEquiv_val_zero p
    have h2p : 2 * (p : ℕ) <
        ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.length := by
      rw [← hval]; exact h_lc
    set e_star : PreEntry Q :=
      ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice[
        2 * (p : ℕ)]'h2p with he_star
    have he_s : e_star.s = (MComponent.leftChild nba ((mRun nba σs dec (s0) w n).comps i) p
        (w n) \ Relocate.Wi σ (mStep nba (mRun nba σs dec (s0) w n) (w n)).comps i) := by
      rw [he_star]
      have hget : ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.get
          ⟨2 * (p : ℕ), h2p⟩ =
        ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := ((mRun nba σs dec (s0) w n).comps i).arity)
            (n := 2) (p, (0 : Fin 2))).val, h_lc⟩ := congrArg _ (Fin.ext hval.symm)
      exact (congrArg PreEntry.s hget).trans hset_lc
    have hnotW : u (n + 1) ∉ Relocate.Wi σ
        (mStep nba (mRun nba σs dec (s0) w n) (w n)).comps i := by
      rw [Relocate.Wi_eq]; exact fun h => h.2 hprt'
    have hmem : u (n + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hL, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (n + 1), hmem⟩
    have h_gt : ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      mRun_k_never_red_survivor_gt nba σ σs dec w u i s0 hQs hinit hrun hprt k n hk hdense h34
        h_hat_not e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem h2p, hs_ne, hmem, hp_le, hpos_mem,
      Or.inl ⟨h2p, rfl⟩, h_gt⟩
  · obtain ⟨h_rc, hset_rc⟩ := mReloc_toPreSlice_rightChild_set nba σ
      (mRun nba σs dec (s0) w n) (w n) i p
    have hval := finProdFinEquiv_val_one p
    have h2p1 : 1 + 2 * (p : ℕ) <
        ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.length := by
      rw [hval] at h_rc; omega
    set e_star : PreEntry Q :=
      ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1 with he_star
    have he_s : e_star.s =
        (MComponent.rightChild nba ((mRun nba σs dec (s0) w n).comps i) p
        (w n) \ Relocate.Wi σ (mStep nba (mRun nba σs dec (s0) w n) (w n)).comps i) := by
      rw [he_star]
      have hget : ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.get
          ⟨1 + 2 * (p : ℕ), h2p1⟩ =
        ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := ((mRun nba σs dec (s0) w n).comps i).arity)
            (n := 2) (p, (1 : Fin 2))).val, h_rc⟩ :=
        congrArg _ (Fin.ext ((Nat.add_comm 1 (2 * (p : ℕ))).trans hval.symm))
      exact (congrArg PreEntry.s hget).trans hset_rc
    have hnotW : u (n + 1) ∉ Relocate.Wi σ
        (mStep nba (mRun nba σs dec (s0) w n) (w n)).comps i := by
      rw [Relocate.Wi_eq]; exact fun h => h.2 hprt'
    have hmem : u (n + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hR, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (n + 1), hmem⟩
    have h_gt : ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      mRun_k_never_red_survivor_gt nba σ σs dec w u i s0 hQs hinit hrun hprt k n hk hdense h34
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hstable : profileEqk k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))) :
    ∃ (pos_i : Fin ((mRun nba σs dec (s0) w n).comps i).arity)
      (pos_i1 : Fin (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).arity),
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n =
        RankTuple.rankProfile ((mRun nba σs dec (s0) w n).comps i).toRankTuple pos_i ∧
      profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1) =
        RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).toRankTuple pos_i1 ∧
      (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) ≤
        ((finalComp nba (mRun nba σs dec (s0) w n) (w n) dec σs i).rank pos_i1).val) ∧
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) =
        kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
  obtain ⟨pos_i, _hidx, h_at⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt n
  obtain ⟨pos_i1, _hidx1, h_at1⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (s : MacroState Q σ) (x : Symbol)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (h_at' : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n =
      RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_rho_i1 : u (n + 1) ∈ (finalComp nba s x dec σs i).sets pos_i1)
    (e_star : PreEntry Q) (he_star : e_star ∈ ((mReloc nba s x).comps i).toPreSlice)
    (hne_star : e_star.s.Nonempty) (h_rho_star : u (n + 1) ∈ e_star.s) :
    ∃ (n_s : ℕ) (hn_s : n_s < (mPruneOf nba s x dec i).slice.length) (e_s : PreEntry Q),
      ((mPruneOf nba s x dec i).slice[n_s]'hn_s) = e_s ∧ e_s.s = e_star.s ∧
      ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ)) ∧
      (u (n + 1) ∈ ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s) ∧
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        ∈ profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n ∧
      ∃ (B : Fin (s.comps i).arity),
        ((s.comps i).rank B : ℕ) =
          kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) ∧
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
  have hprof_ne : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n ≠ [] := by
    rw [h_at']
    intro hnil
    have h := RankTuple.rankProfile_nonempty (s.comps i).toRankTuple pos_i
    rw [hnil] at h
    exact Nat.not_succ_le_zero 0 h
  have h_mi_prof : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      ∈ profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n := by
    have hne : kcut k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) ≠ [] :=
      kcut_ne_nil_of_ne_nil hprof_ne
    have hmem : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
        ∈ kcut k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
      rw [kcutLast]
      cases hgl :
          (kcut k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)).getLast?
        with
      | none => exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
      | some y => exact List.mem_of_getLast? hgl
    exact kcut_subset_self k _ _ hmem
  obtain ⟨B, hB_rank, hB_ge⟩ := RankTuple.rankProfile_mem_pos (s.comps i).toRankTuple pos_i
    (kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (by rw [← h_at']; exact h_mi_prof)
  exact ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, h_mi_prof,
    B, hB_rank, hB_ge⟩



/-- **Tail config (`σ_lt_pool` stage 2b):** `hB_slot_lt`/`hB_r` (rank `kcutLast` at
    `1+2B`), the `finalComp` bound `hn_n`/`hrank_c`, and the drop `h_dropσ`. -/
lemma mRun_k_never_redσ_tailconfig (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m) (k n : ℕ)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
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
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) :
    (1 + 2 * (B : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length) ∧
    ((((mReloc nba s x).comps i).toPreSlice[1 + 2 * (B : ℕ)]'(by
        rw [MComponent.toPreSlice_length, show ((mReloc nba s x).comps i).arity
          = (s.comps i).arity * 2 + 1 from rfl]; have := B.isLt; omega)).r =
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)) ∧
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
      kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n) := by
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k n : ℕ)
    (hm : 0 < (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice.length)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).domRank)
    (hdom : k ≤ mK nba (mRun nba σs dec (s0) w n) (w n) dec)
    (hpool : k ≤ (mRun nba σs dec (s0) w n).poolSize)
    (h_step3_4 : k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n))
    (hstable : profileEqk k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)))
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (s0) w n) (w n) dec σs)
    (h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (s0) w n) (w n) dec i).slice.map
      (·.r))
    (hk_not_allRanks : k ∉ allRanks nba (mRun nba σs dec (s0) w n) (w n) dec σs) :
    False := by
  let s := mRun nba σs dec (s0) w n
  let x := w n
  have h_meq : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n)
      = kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
    rw [kcutLast, kcutLast, hstable]
  have h34 :
      k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)) := by
    rw [← h_meq]; exact h_step3_4
  obtain ⟨e_star, p, pos_i, he_star, hne_star, h_rho_star, hp_le, hpos_mem, h_slot, h_gt⟩ :=
    mRun_k_never_redσ_estar nba σ σs dec w u i s0 hQs hinit hrun hprt k n hdom hdense h34 h_hat_not
  obtain ⟨pos_i1, hidx_i1, h_at_i1⟩ :=
    profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1)
  have h_at' : profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt n
      = RankTuple.rankProfile (s.comps i).toRankTuple pos_i := by
    unfold profileAtGlobalFrom
    exact RankTuple.rankProfileOf_eq_of_mem (c := (s.comps i).toRankTuple) (u n) _ pos_i hpos_mem
  have h_rho_i1 : u (n + 1) ∈ (finalComp nba s x dec σs i).sets pos_i1 := by
    have hqt : u (n + 1) ∈ (finalComp nba s x dec σs i).Qt :=
      (mRun_tracks_from nba σ σs dec s0 hQs hinit hrun).2 (n + 1) i (hprt (n + 1))
    rw [MComponent.mem_Qt] at hqt
    obtain ⟨p', hp'⟩ := hqt
    have hidx' : (finalComp nba s x dec σs i).idxOf (u (n + 1)) = some p' :=
      RankTuple.idxOf_eq_some_of_mem (c := (finalComp nba s x dec σs i).toRankTuple) hp'
    have heq : p' = pos_i1 := Option.some.inj (hidx'.symm.trans hidx_i1)
    rwa [heq] at hp'
  have h_fact3 : kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (n + 1))
      ≤ ((finalComp nba s x dec σs i).rank pos_i1).val := by
    rw [h_at_i1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  obtain ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, h_mi_prof, B, hB_rank,
      hB_ge⟩ :=
    mRun_k_never_redσ_resconfig nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x hm pos_i pos_i1
      h_at' h_rho_i1 e_star he_star hne_star h_rho_star
  have hs_set : ((mPruneOf nba s x dec i).slice[n_s]'hn_s).s = e_star.s := by
    rw [hn_s_eq]; exact he_s_s
  obtain ⟨hB_slot_lt, hB_r, hn_n, hrank_c, h_dropσ⟩ :=
    mRun_k_never_redσ_tailconfig nba σ σs dec w u i k n s0 hQs hinit hrun hprt s x hm hdom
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
  have h_case2 := mRun_k_never_red_case2 nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x pos_i1
    n_s hn_s e_star hne_star h_rho_star hm h_rho_pruned_ns hgrp_gt B hB_slot_lt hB_r
    h_fact3 h_meq h_dropσ
  have h_res := mRun_k_never_red_res nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x hm kdom hdom
    hpool h_step3_4 hstable hdense h_hat_not hk_not_allRanks n_s hn_s pos_i pos_i1 h_at'
    h_at_i1 h_fact3 h_meq hgrp_s h_mi_prof B hB_rank
  exact mRun_k_never_red_tail nba σ σs dec w u i s0 hQs hinit hrun hprt k n s x pos_i1 n_s hn_s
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
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hm_ev : ∀ j ≥ i₀,
      0 < (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).slice.length)
    (hstable_ev : ∀ j ≥ i₀,
      profileEqk k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j)
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (j + 1)))
    (hdom_ev : ∀ j ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).domRank)
    (hpool_ev : ∀ j ≥ i₀, k ≤ (mRun nba σs dec (s0) w j).poolSize)
    (h_step3_4_ev : ∀ j ≥ i₀,
      k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j))
    (hdense_ev : ∀ j ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (s0) w j) (w j) dec σs)
    (hdom_mK_ev : ∀ j ≥ i₀, k ≤ mK nba (mRun nba σs dec (s0) w j) (w j) dec) :
    ∀ j ≥ i₀,
      (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).domRank = k →
      k ∈ (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).red → False := by
  intro j hj hdom_eq hk_red
  by_cases hkpool : k = (mRun nba σs dec (s0) w j).poolSize
  · exfalso
    obtain ⟨pos_i, _hidx, h_at'⟩ :=
      profileAtGlobalFrom_eq_rankProfile nba σ σs dec s0 w u i hQs hinit hrun hprt j
    have hlt :
        kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j) < k := by
      rw [h_at']
      have hri : ((((mRun nba σs dec (s0) w j).comps i).toRankTuple).rank pos_i : ℕ) < k :=
        by rw [hkpool]; exact Fin.isLt _
      exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
        (c := ((mRun nba σs dec (s0) w j).comps i).toRankTuple) pos_i hri
    have h34 := h_step3_4_ev j hj
    omega
  · have hklt : k < (mRun nba σs dec (s0) w j).poolSize := by
      have := hpool_ev j hj; omega
    have h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).slice.map
        (·.r) :=
      ((red_iff (dec := dec)
        ((mReloc nba (mRun nba σs dec (s0) w j) (w j)).comps i).toPreSlice k).mp hk_red).2
    obtain ⟨_, j₀, _, _, he_k_r, h4, _⟩ :=
      mRun_k_never_redσ_ek nba σ σs dec w s0 i k j hklt hdom_eq hk_red
    have hrank_j₀ : (((mRun nba σs dec (s0) w j).comps i).rank j₀ : ℕ) = k :=
      he_k_r.symm.trans h4
    have hk_not_allRanks : k ∉ allRanks nba (mRun nba σs dec (s0) w j)
        (w j) dec σs := by
      rw [← hrank_j₀]
      exact k_not_mem_allRanks_of_red nba σ σs dec _ _ i j₀ (by
        rw [hrank_j₀]
        exact h_hat_not)
    exact mRun_k_never_redσ_lt_pool nba σ σs dec w u i s0 hQs hinit hrun hprt k j
      (hm_ev j hj) (hdom_ev j hj) (hdom_mK_ev j hj) (hpool_ev j hj) (h_step3_4_ev j hj)
      (hstable_ev j hj) (hdense_ev j hj) h_hat_not hk_not_allRanks


/-- **Global `k`-never-red engine:** a red event in any tuple disappears from
    `allRanks`.  Rank disjointness then excludes it from the run tuple's pruned
    slice, so the residual engine applies to the run profile without any
    same-tuple hypothesis. -/
lemma mRun_k_never_red_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hm_ev : ∀ j ≥ i₀,
      0 < (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).slice.length)
    (hstable_ev : ∀ j ≥ i₀,
      profileEqk k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j)
      (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt (j + 1)))
    (hdom_ev : ∀ j ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec (s0) w j) (w j) dec i).domRank)
    (hpool_ev : ∀ j ≥ i₀, k ≤ (mRun nba σs dec (s0) w j).poolSize)
    (h_step3_4_ev : ∀ j ≥ i₀,
      k ≤ kcutLast k (profileAtGlobalFrom nba σ σs dec s0 w u i hQs hinit hrun hprt j))
    (hdense_ev : ∀ j ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (s0) w j) (w j) dec σs)
    (hdom_mK_ev : ∀ j ≥ i₀, k ≤ mK nba (mRun nba σs dec (s0) w j) (w j) dec) :
    ∀ j ≥ i₀, k ∉ mRed nba (mRun nba σs dec (s0) w j) (w j) dec := by
  intro n hn hred
  rw [mRed, Set.mem_iUnion] at hred
  obtain ⟨j, hredj⟩ := hred
  have h_hat_not : k ∉ (mPruneOf nba (mRun nba σs dec (s0) w n)
      (w n) dec i).slice.map (·.r) := by
    intro hmem
    have hreloc := prune_slice_ranks_subset _ (dec := dec) k hmem
    by_cases hji : j = i
    · subst j
      exact (red_iff ((mReloc nba (mRun nba σs dec (s0) w n) (w n)).comps i).toPreSlice
        (dec := dec) k).mp hredj |>.2 hmem
    · exact mPruneOf_red_not_mem_of_reloc_mem nba σ _ _ dec (Ne.symm hji) hreloc hredj
  exact mRun_k_never_redσ_lt_pool nba σ σs dec w u i s0 hQs hinit hrun hprt k n
    (hm_ev n hn) (hdom_ev n hn) (hdom_mK_ev n hn) (hpool_ev n hn)
    (h_step3_4_ev n hn) (hstable_ev n hn) (hdense_ev n hn) h_hat_not
    (mPruneOf_red_not_mem_allRanks nba σ σs _ _ dec hredj)


/-- **Global zero-red finiteness from any tracked run:** instantiate the global
    engine at `k = 0`.  All analytic bounds are trivial and red events in every
    tuple are covered directly, without a same-tuple or acceptance hypothesis. -/
lemma mRun_zero_not_mem_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ᶠ n in Filter.atTop,
      0 ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) := by
  have kdom : ∀ n, 1 ≤ n →
      0 ≤ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) i).domRank :=
    fun _ _ => Nat.zero_le _
  have hdense : ∀ n, 1 ≤ n → ∀ v : ℕ, v < 0 →
      v ∈ allRanks nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) σs :=
    fun _ _ v hv => absurd hv (Nat.not_lt_zero v)
  have hk : ∀ n, 1 ≤ n → 0 ≤ mK nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) :=
    fun _ _ => Nat.zero_le _
  obtain ⟨i₁, hstab⟩ := profileAtGlobalFrom_stabilizes_of_dense nba σ σs (ambientDec Q)
    s0 w u i hQs hinit hrun hprt 0 1 hk kdom hdense
      (mRunDltFrom nba σ σs (ambientDec Q) s0 w u i hQs hinit hrun hprt)
  set i₀ := max i₁ 1
  exact Filter.eventually_atTop.mpr ⟨i₀,
    mRun_k_never_red_global nba σ σs (ambientDec Q) w u i s0 hQs hinit hrun hprt 0 i₀
      (fun n _ => stepRegime_hlen_from nba σ σs (ambientDec Q) s0 w u i hQs hinit hrun hprt n)
      (fun n hn => hstab n (by omega)) (fun n hn => kdom n (by omega))
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun n hn => hdense n (by omega)) (fun n hn => hk n (by omega))⟩


/-- **The `hzero_red` interface from a tracked run:** once global red zero is
    eventually absent, every tuple satisfies the green-zero implication
    required by `modular_language` (its premise is unused). -/
lemma mRun_hzero_red (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i₀ : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i₀) :
    ∀ i : Fin σ.m,
      (∃ᶠ n in Filter.atTop,
        0 ∈ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) i).green) →
      ∀ᶠ n in Filter.atTop,
        0 ∉ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) i).red := by
  have hz := mRun_zero_not_mem_mRed nba σ σs w u i₀ s0 hQs hinit hrun hprt
  intro i _
  refine hz.mono fun n hn hr => hn ?_
  rw [mRed, Set.mem_iUnion]
  exact ⟨i, hr⟩



set_option maxHeartbeats 5000000 in
-- Large shifted-run/profile terms; elaboration needs more heartbeats.
/-- **Global never-red pack from the pool bound, arbitrary start.** -/
lemma mRun_k_never_red_global_pack_of_pool (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs (ambientDec Q) s0 w n) (w n)
      (ambientDec Q))
    (hpool : ∀ n, M ≤ n → k ≤ (mRun nba σs (ambientDec Q) s0 w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in Filter.atTop,
      k ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) := by
  have hkbound : k < 2 * Fintype.card Q + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hkM := hpool (m + 1) le_rfl
    have hle := mTransition_poolSize_le_card nba
      (mRun nba σs (ambientDec Q) s0 w m) (w m) (ambientDec Q) σs
    rw [mRun_succ] at hkM
    omega
  have kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs (ambientDec Q) s0 w n) (w n)
        (ambientDec Q) i).domRank :=
    fun n hn => mK_domRank_ge nba (mRun nba σs (ambientDec Q) s0 w n) (w n)
      (ambientDec Q) i (hk n hn) hkbound
  have hrB : ∀ n, M ≤ n →
      k < (mRun nba σs (ambientDec Q) s0 w n).stepPool + σ.m := by
    intro n hn
    have hp := hpool n hn
    have hmpos : 0 < σ.m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rw [MacroState.stepPool]
    omega
  have hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs (ambientDec Q) s0 w n) (w n)
        (ambientDec Q) σs :=
    fun n hn v hv =>
      allRanks_dense_below_of_mK_from nba σ σs w s0 (by have := hM; omega)
        (hrB n hn) (hk n hn) v hv
  obtain ⟨i₁, hstab⟩ := profileAtGlobalFrom_stabilizes_of_dense nba σ σs (ambientDec Q)
    s0 w u i hQs hinit hrun hprt k M hk kdom hdense
      (mRunDltFrom nba σ σs (ambientDec Q) s0 w u i hQs hinit hrun hprt)
  obtain ⟨i₂, h34all⟩ :=
    mRun_step3_4_of_dense_from nba σ σs (ambientDec Q) s0 w u i hQs hinit hrun hprt
      k M hk kdom hdense
      (mRunDltFrom nba σ σs (ambientDec Q) s0 w u i hQs hinit hrun hprt)
      hpool hinf
  set i₀ := max i₁ (max i₂ M)
  exact Filter.eventually_atTop.mpr ⟨i₀,
    mRun_k_never_red_global nba σ σs (ambientDec Q) w u i s0 hQs hinit hrun hprt k i₀
      (fun n _ => stepRegime_hlen_from nba σ σs (ambientDec Q) s0 w u i hQs hinit hrun
        hprt n)
      (fun n hn => hstab n (by omega)) (fun n hn => kdom n (by omega))
      (fun n hn => hpool n (by omega)) (fun n hn => h34all n (by omega))
      (fun n hn => hdense n (by omega)) (fun n hn => hk n (by omega))⟩

/-- **Weak `hnred` from the arbitrary-start global pack.** -/
lemma mRun_hnred_of_pack (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (s0 : MacroState Q σ) (hQs : u 0 ∈ s0.Qs)
    (hinit : ∀ j : Fin σ.m, u 0 ∈ σ.prt j → u 0 ∈ (s0.comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs (ambientDec Q) s0 w n) (w n)
      (ambientDec Q))
    (hpool : ∀ n, M ≤ n → k ≤ (mRun nba σs (ambientDec Q) s0 w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ᶠ n in Filter.atTop,
      mK nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) = k →
      mK nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q)
        ∉ mRed nba (mRun nba σs (ambientDec Q) s0 w n) (w n) (ambientDec Q) := by
  filter_upwards [mRun_k_never_red_global_pack_of_pool nba σ σs w u i s0 hQs hinit
    hrun hprt k M hM hk hpool hinf] with n hn
  intro hmk
  rw [hmk]
  exact hn

end EngineFrom

end LeanNbadet.Determinize
