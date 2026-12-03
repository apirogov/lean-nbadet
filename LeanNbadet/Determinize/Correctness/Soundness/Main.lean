/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.KNeverRed

/-!
# Soundness: room bound and main theorems (det:1508–1537)

## Contents
- The regime-kill suppliers (`regkill_hvalσ`, `regkill_m_lt_kσ`).
- `poolSize_ge_k_eventuallyσ` (thesis step 3, det:1508–1516).
- `soundness_green_pre` and `soundnessσ` (steps 3+4 assembly).
- `nba_to_dpaσ`: the σ-general soundness theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **Regime-kill supplier (the `h_val` density at a late step):** at a step
    `j ≥ 1` with `k ≤ domRank` (E1), every value below any `< k` component
    rank occurs as a pruned-slice rank.  Mechanism: `v < c.rank l < poolSize
    = arity` (pool equals arity from step 1), `macroStateSeq_rank_surjective`
    exhibits the position `n` with `c.rank n = v`, and the `RC(n)` step entry
    (rank `v < k ≤ domRank`) survives `prune` with EXACT rank `v`
    (`rc_survives_position_exact`).  This is the density hypothesis consumed
    by the `hpsi` transport. -/
private lemma regkill_hvalσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k j : ℕ) (hj1 : 0 < j)
    (hdom : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
      (w j))).domRank)
    (l : Fin (macroStateSeqσ nba σs ms0 w htrans j).comp.arity)
    (hlk : ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank l : ℕ) < k)
    (v : ℕ) (hv : v < ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank l : ℕ)) :
    v ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
      (w j))).slice.map (·.r) := by
  -- v < poolSize (the rank l is a Fin poolSize value)
  have hv_pool : v < (macroStateSeqσ nba σs ms0 w htrans j).poolSize :=
    hv.trans (Fin.isLt ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank l))
  -- poolSize = arity at j ≥ 1, so v < arity
  have hpar : (macroStateSeqσ nba σs ms0 w htrans j).comp.arity
      = (macroStateSeqσ nba σs ms0 w htrans j).poolSize :=
    macroStateSeqσ_poolSize_eq_arity nba σs ms0 w htrans j hj1
  have hv_arity : v < (macroStateSeqσ nba σs ms0 w htrans j).comp.arity := by
    rw [hpar]; exact hv_pool
  -- surjectivity: some position n has rank v
  obtain ⟨n, hn⟩ := macroStateSeqσ_rank_density nba σs ms0 w htrans
    j hj1 v hv_arity
  -- the RC(n) step entry has rank v < k ≤ domRank, so it survives with
  -- EXACT rank v
  have hvk : ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank n : ℕ) < k := by
    rw [hn]; exact hv.trans hlk
  obtain ⟨idx, hidx_len, _hset, hrk⟩ :=
    rc_survives_position_exact nba (macroStateSeqσ nba σs ms0 w htrans j).comp
      (w j) k n hdom hvk
  exact List.mem_map.mpr
    ⟨(prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))).slice.get ⟨idx, hidx_len⟩,
      List.get_mem _ ⟨idx, hidx_len⟩, hrk.trans hn⟩

/-- **Regime-kill key lemma (mᵢ < k at EVERY late step):** if `poolSize < k`
    holds at ONE step `j₀` after the stabilization threshold `i₀`, then the
    k-cut of the run's profile is `< k`-terminated at EVERY step `≥ i₀` (not
    just at `poolSize < k` steps — this is what dissolves the
    visits-i.o.-vs-poolSize-i.o. intersection worry).  Mechanism: at `j₀` the
    run's slot rank is `< poolSize < k` (`Fin.isLt`), so
    `rankProfile_kcutLast_lt_of_rank_lt` gives `kcutLast k (profileAt j₀) < k`;
    the k-cut is CONSTANT for `i ≥ i₀` (`hstable` is literally k-cut equality,
    chained in both directions along the tail), and
    `kcutLast_eq_of_profileEqk` transports the bound. -/
private lemma regkill_m_lt_kσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ : ℕ)
    (_hdomrank : ∀ i ≥ i₀, k ≤ (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank)
    (hstable : ∀ i ≥ i₀, profileEqk k
      (profileAtσ nba σs w haccept ms0 hinit htrans i)
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)))
    (j₀ : ℕ) (hj₀i₀ : i₀ ≤ j₀)
    (hj₀pool : (macroStateSeqσ nba σs ms0 w htrans j₀).poolSize < k) :
    ∀ i ≥ i₀, kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans i) < k := by
  -- the k-cut is constant along the stabilized tail (both directions)
  have h_step : ∀ i, i₀ ≤ i →
      kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i)
        = kcut k (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) :=
    fun i hi => hstable i hi
  have h_const : ∀ (d : ℕ) (i : ℕ), i₀ ≤ i →
      kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i)
        = kcut k (profileAtσ nba σs w haccept ms0 hinit htrans (i + d)) := by
    intro d
    induction d with
    | zero => intro i _hi; rfl
    | succ d ih =>
      intro i hi
      rw [Nat.add_succ, h_step i hi]
      rw [ih (i + 1) (by omega)]
      rw [show (i + 1) + d = i + d + 1 from by omega]
  have h_to_j₀ : ∀ i ≥ i₀,
      kcut k (profileAtσ nba σs w haccept ms0 hinit htrans i)
        = kcut k (profileAtσ nba σs w haccept ms0 hinit htrans j₀) := by
    intro i hi
    rcases Nat.lt_or_ge i j₀ with hlt | hge
    · rw [h_const (j₀ - i) i hi, show i + (j₀ - i) = j₀ from by omega]
    · rw [h_const (i - j₀) j₀ hj₀i₀, show j₀ + (i - j₀) = i from by omega]
  -- at j₀: the run's slot rank is < poolSize < k, so the k-cut last is < k
  have h_rc := run_containmentσ nba σs w haccept ms0 hinit htrans j₀
  obtain ⟨pos, hidx, hmem⟩ :
      ∃ pos : Fin (macroStateSeqσ nba σs ms0 w htrans j₀).comp.arity,
        (macroStateSeqσ nba σs ms0 w htrans j₀).comp.idxOf
            (acceptingRun nba w haccept j₀) = some pos ∧
        acceptingRun nba w haccept j₀
          ∈ (macroStateSeqσ nba σs ms0 w htrans j₀).comp.sets pos := by
    rw [RankTuple.Qt, Set.mem_iUnion] at h_rc
    obtain ⟨pos, hpos⟩ := h_rc
    refine ⟨pos, ?_, hpos⟩
    have h : ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans j₀).comp.arity,
        acceptingRun nba w haccept j₀
          ∈ (macroStateSeqσ nba σs ms0 w htrans j₀).comp.sets j :=
      ⟨pos, hpos⟩
    change (if h : ∃ j : Fin (macroStateSeqσ nba σs ms0 w htrans j₀).comp.arity,
          acceptingRun nba w haccept j₀
            ∈ (macroStateSeqσ nba σs ms0 w htrans j₀).comp.sets j
          then some (Classical.choose h) else none) = some pos
    rw [dite_eq_left h]
    apply congrArg
    exact (macroStateSeqσ nba σs ms0 w htrans j₀).comp.idxOf_unique
      (Classical.choose_spec h) hpos
  have h_at : profileAtσ nba σs w haccept ms0 hinit htrans j₀
      = rankProfile (macroStateSeqσ nba σs ms0 w htrans j₀).comp pos := by
    unfold profileAtσ rankProfileOf
    rw [hidx]
  have hrank_lt : ((macroStateSeqσ nba σs ms0 w htrans j₀).comp.rank pos : ℕ) < k := by
    have h1 := Fin.isLt ((macroStateSeqσ nba σs ms0 w htrans j₀).comp.rank pos)
    omega
  have h_lt₀ : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans j₀) < k := by
    rw [h_at]
    exact rankProfile_kcutLast_lt_of_rank_lt pos hrank_lt
  intro i hi
  rw [kcutLast_eq_of_profileEqk (h_to_j₀ i hi)]
  exact h_lt₀

/-- **The regime kill (thesis step 3, det:1508–1516):** the rank pool is
    eventually `≥ k` — the bound the step-4 engine consumes.

    *Proof:* By contraposition, `poolSize < k` holds infinitely often.  The
    profile tail stabilizes (room-free: `hmono_step` needs only the eventual
    `domRank ≥ k`, plus the automatic boundedness), so by the key lemma
    (`regkill_m_lt_k`) `kcutLast k (profileAt i) < k` at EVERY late step —
    the run's whole old chain is `< k` at every late step.  Now take any late
    step `j` where the run's successor `ρ (j+1)` is accepting (infinitely
    often), and let `p ≤ pos_j` claim it (`run_succ_in_step_entry`; the
    right-child case is excluded by acceptance).  Dichotomy on the RUN'S OWN
    position's right child `RC(pos_j)`, whose step-entry rank
    `r* = c_j.rank pos_j` is a member of the all-`< k` old profile, hence
    `< k`:
    (a) `RC(pos_j) = ∅`: the step entry has rank `r* < k ≤ domRank` (E1 at
        the late step), so `nonempty_of_rank_lt_domRank` is an immediate
        contradiction.
    (b) `RC(pos_j) ≠ ∅`: it survives with EXACT rank `r*`
        (`rc_survives_position_exact`) at slot `u_rc = ψ(pos_j)`; the run's
        new slot is the `LC(p)`-survivor `u_lc`, and `u_lc < u_rc` (the
        pruned-index filter-count is monotone in the step index, and the two
        slots are distinct since their disjoint sets differ at `ρ (j+1)`).
        `rp_idx` in the next component gives
        `profileLT (profileAt (j+1)) (rankProfile comp_{j+1} ⟨u_rc⟩)`, and
        the u_rc-profile equals the OLD profile by the `hpsi_rankProfile_eq`
        transport at `pos_j` (whose hypotheses — the all-`< k` chain, the
        density `h_val` from `regkill_hval`, the pruned-rank injectivity —
        all hold at the late step).  So
        `profileLT (profileAt (j+1)) (profileAt j)`, while stability at `j`
        plus `kcutLast k (profileAt j) < k` force
        `profileAt j = profileAt (j+1)`
        (`profile_eq_of_profileEqk_of_kcutLast_lt`) — contradicting
        `profileLT_irrefl`. -/
theorem poolSize_ge_k_eventuallyσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∃ N, ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).domRank) :
    ∃ N, ∀ i ≥ N, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize := by
  by_contra hcontra
  -- poolSize < k infinitely often
  have hpool_io : ∀ N, ∃ i, N ≤ i ∧
      (macroStateSeqσ nba σs ms0 w htrans i).poolSize < k := by
    intro N
    by_contra h
    push Not at h
    exact hcontra ⟨N, h⟩
  obtain ⟨N₁, hdom_ev⟩ := hdomrank_ge_k
  -- the stabilization threshold (room-free)
  obtain ⟨M, hM_N₁, hM_one⟩ : ∃ M, N₁ ≤ M ∧ 1 ≤ M :=
    ⟨max N₁ 1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have hmono_ev : ∀ i, profileLEk k
      (profileAtσ nba σs w haccept ms0 hinit htrans (M + i + 1))
      (profileAtσ nba σs w haccept ms0 hinit htrans (M + i)) := by
    intro i
    exact hmono_stepσ nba σs w haccept ms0 hinit htrans k (M + i) (by omega)
      (hdom_ev (M + i) (by omega))
  obtain ⟨bound, hbounded⟩ := profileAt_hboundedσ nba σs w haccept ms0 hinit htrans k
  obtain ⟨i₀_shift, hstable_shift⟩ :=
    profile_stabilizes (fun i => profileAtσ nba σs w haccept ms0 hinit htrans (M + i))
      k bound hmono_ev (fun i => hbounded (M + i))
  obtain ⟨i₀, hi₀_stab, hi₀_one⟩ : ∃ i₀, M + i₀_shift ≤ i₀ ∧ 1 ≤ i₀ :=
    ⟨max (M + i₀_shift) 1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have hstable : ∀ i ≥ i₀, profileEqk k
      (profileAtσ nba σs w haccept ms0 hinit htrans i)
      (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) := by
    intro i hi
    have hge : M + i₀_shift ≤ i := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
    have h := hstable_shift (i₀_shift + t) (by omega)
    rw [show M + i₀_shift + t = M + (i₀_shift + t) from by omega]
    exact h
  have hdom_ev' : ∀ i ≥ i₀, k ≤ (prune (step nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank :=
    fun i hi => hdom_ev i (by omega)
  -- the key lemma: m_i < k at EVERY late step
  obtain ⟨j₀, hj₀i₀, hj₀pool⟩ := hpool_io i₀
  have hm := regkill_m_lt_kσ nba σs w haccept ms0 hinit htrans k i₀ hdom_ev' hstable
    j₀ hj₀i₀ hj₀pool
  -- a late accepting-successor step
  have h_acc_freq := acceptingRun_inf_accept nba w haccept
  have h_acc_succ : ∃ᶠ i in Filter.atTop,
      (acceptingRun nba w haccept) (i + 1) ∈ nba.accept := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨t, ht_ge, ht_acc⟩ := (Filter.frequently_atTop.mp h_acc_freq) (N + 1)
    refine ⟨t - 1, ?_, ?_⟩
    · omega
    · have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel (by omega)
      rw [ht1]; exact ht_acc
  obtain ⟨j, hj_ge, hj_acc⟩ :=
    (Filter.frequently_atTop.mp h_acc_succ) (max i₀ N₁)
  have hj_i₀ : i₀ ≤ j := by omega
  have hj_one : 0 < j := by omega
  -- the run's transition position at j: pos_j, claimer p ≤ pos_j
  obtain ⟨pos_j, p, hidx_pos, h_rho_in_pos, hp_le, hp_lr⟩ :=
    run_succ_in_step_entryσ nba σs w haccept ms0 hinit htrans j
  have h_lc : (acceptingRun nba w haccept) (j + 1)
      ∈ leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp p (w j) := by
    rcases hp_lr with h | h
    · exact h
    · exfalso
      rw [rightChild, Set.mem_sdiff] at h
      exact h.2 hj_acc
  -- the old profile at j is all-< k
  have hm_j := hm j hj_i₀
  have hall_j : ∀ v ∈ profileAtσ nba σs w haccept ms0 hinit htrans j, v < k := by
    intro v hv
    by_contra hvk
    have hdrop_ne : (profileAtσ nba σs w haccept ms0 hinit htrans j).dropWhile
        (· < k) ≠ [] := by
      intro hnil
      rw [List.dropWhile_eq_nil_iff] at hnil
      have := hnil v hv
      rw [decide_eq_true_iff] at this
      omega
    obtain ⟨hd, tl, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hhd_ge : k ≤ hd := by
      have hnot := head_dropWhile_not_lt hdrop_eq
      omega
    have hkcut : kcut k (profileAtσ nba σs w haccept ms0 hinit htrans j)
        = (profileAtσ nba σs w haccept ms0 hinit htrans j).takeWhile (· < k) ++ [hd] := by
      rw [kcut, hdrop_eq]
    have hlast : kcutLast k (profileAtσ nba σs w haccept ms0 hinit htrans j) = hd := by
      rw [kcutLast, hkcut, List.getLast?_append]
      simp
    rw [hlast] at hm_j
    omega
  -- the run's rank r* at j is < k (it sits in the all-< k old profile)
  have h_at_j : profileAtσ nba σs w haccept ms0 hinit htrans j
      = rankProfile (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j := by
    unfold profileAtσ rankProfileOf
    rw [hidx_pos]
  have hr_star_lt : ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank pos_j : ℕ) < k := by
    have hmem : ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank pos_j : ℕ)
        ∈ profileAtσ nba σs w haccept ms0 hinit htrans j := by
      rw [h_at_j]
      have hlast := rankProfile_last (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      rw [hys]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    exact hall_j _ hmem
  have hchain : ∀ v ∈ walkUp (macroStateSeqσ nba σs ms0 w htrans j).comp
      (macroStateSeqσ nba σs ms0 w htrans j).comp.arity pos_j, v < k := by
    intro v hv
    have hrv : v ∈ rankProfile (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j :=
      List.mem_reverse.mpr hv
    rw [← h_at_j] at hrv
    exact hall_j v hrv
  -- the ψ machinery at the late step j
  have hpos_j := htrans j (macroStateSeqσ nba σs ms0 w htrans j)
  have hdom_j := hdom_ev' j hj_i₀
  have hps_nodup : ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
      (w j)).map (·.r)).Nodup :=
    step_ranks_nodup_gen nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)
  have h_inj := ranks_injective_of_map_nodup (prune_ranks_nodup _ hps_nodup)
  have hval := regkill_hvalσ nba σs ms0 w htrans k j hj_one hdom_j
  -- the dichotomy on RC(pos_j)
  by_cases h_rc_ne : (rightChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp
      pos_j (w j)).Nonempty
  · -- (b) RC(pos_j) nonempty: transport + rp_idx contradiction
    exfalso
    -- the surviving RC(pos_j) slot with EXACT rank r*
    obtain ⟨u_rc, hu_rc_len, hset_rc, hrk_rc⟩ :=
      rc_survives_position_exact nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) k pos_j hdom_j hr_star_lt
    have hset_rc' : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))).slice[u_rc]'hu_rc_len).s
        = rightChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j (w j) := by
      rw [List.get_eq_getElem] at hset_rc
      exact hset_rc
    -- the canonical survivor coincides with the u_rc slot (both pruned
    -- slots carry RC(pos_j); the STEP slice is the disjointness carrier)
    have hsurv := rc_survives_position nba (macroStateSeqσ nba σs ms0 w htrans j).comp
      (w j) k pos_j hdom_j hr_star_lt
    have hcanon : (hsurv.choose : ℕ) = u_rc :=
      prune_slice_set_injective (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)) (step_pairwise_disjoint nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)) hsurv.choose u_rc hsurv.choose_spec.choose hu_rc_len
        (by
          have h1 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
              (w j))).slice[hsurv.choose]'hsurv.choose_spec.choose).s
              = rightChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j (w j) :=
            hsurv.choose_spec.choose_spec.1
          rw [h1, hset_rc'])
    -- the chain transport at pos_j (the σ-engine: the C1-singleton groups
    -- carry the survivor ranks, hpsiσ_parent transports the chain)
    have hprof1 : rankProfile (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp
        (hpsiσ nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs hpos_j
          k hdom_j pos_j)
      = rankProfile (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j :=
      hpsiσ_rankProfile_eq nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs
        hpos_j k hdom_j h_inj hr_star_lt hval hchain
    -- the next component's index space is the merged-normalized slice
    have hne_j : 0 < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))).slice.length := by
      have h3 := normalize_length (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))).slice
      omega
    -- the LC(p) step entry (index 2p) is nonempty and survives at u_lc
    have hlen_step : (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)).length = 2 * (macroStateSeqσ nba σs ms0 w htrans j).comp.arity :=
      step_length nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)
    have h2p : 2 * (p : ℕ) < (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)).length := by rw [hlen_step]; have := p.isLt; omega
    have h_lc_step : (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))[2 * (p : ℕ)]'h2p
        = ⟨leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp p (w j),
          (macroStateSeqσ nba σs ms0 w htrans j).poolSize + (p : ℕ)⟩ := by
      obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp
        (step_getElem?_leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) p)
      exact hget
    have h_lc_ne : ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))[2 * (p : ℕ)]'h2p).s.Nonempty := by
      rw [h_lc_step]; exact ⟨_, h_lc⟩
    obtain ⟨u_lc, hu_lc_len, hu_lc_s, hu_lc_cnt⟩ :=
      prune_slice_getElem_of_nonempty (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)) (2 * (p : ℕ)) h2p h_lc_ne
    -- the RC(pos_j) step entry (index 2·pos_j+1) is nonempty (case b)
    have h2p1 : 2 * (pos_j : ℕ) + 1 < (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)).length := by rw [hlen_step]; have := pos_j.isLt; omega
    have h_rc_step : (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))[2 * (pos_j : ℕ) + 1]'h2p1
        = ⟨rightChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j (w j),
          ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank pos_j : ℕ)⟩ := by
      obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp
        (step_getElem?_rightChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) pos_j)
      exact hget
    have h_rc_ps_ne : ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j))[2 * (pos_j : ℕ) + 1]'h2p1).s.Nonempty := by
      rw [h_rc_step]; exact h_rc_ne
    obtain ⟨u_rc', hu_rc'_len, hu_rc'_s, hu_rc'_cnt⟩ :=
      prune_slice_getElem_of_nonempty (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)) (2 * (pos_j : ℕ) + 1) h2p1 h_rc_ps_ne
    have hu_rc_eq : u_rc' = u_rc :=
      prune_slice_set_injective (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)) (step_pairwise_disjoint nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j)) u_rc' u_rc hu_rc'_len hu_rc_len (by
        rw [hu_rc'_s, h_rc_step, hset_rc'])
    -- u_lc ≤ u_rc (the filter-count is monotone in the step index)
    have hsplit : (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take
        (2 * (pos_j : ℕ) + 1)
        = (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take (2 * (p : ℕ))
          ++ ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take
            (2 * (pos_j : ℕ) + 1)).drop (2 * (p : ℕ)) := by
      have h1 : (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take
          (2 * (pos_j : ℕ) + 1)
          = ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take
            (2 * (pos_j : ℕ) + 1)).take (2 * (p : ℕ))
            ++ ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take
              (2 * (pos_j : ℕ) + 1)).drop (2 * (p : ℕ)) :=
        (List.take_append_drop (2 * (p : ℕ))
          ((step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j)).take
            (2 * (pos_j : ℕ) + 1))).symm
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      exact h1
    have hfilter := congrArg
      (fun l : PreSlice Q => (l.filter (fun e : PreEntry Q => e.s.Nonempty)).length)
      hsplit
    rw [List.filter_append, List.length_append] at hfilter
    have hle : u_lc ≤ u_rc := by omega
    -- the slots are distinct: their disjoint sets differ at ρ(j+1)
    have hne : u_lc ≠ u_rc := by
      intro heq
      have hfin : (⟨u_lc, hu_lc_len⟩ : Fin (List.length
          (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j))).slice))
          = ⟨u_rc, hu_rc_len⟩ := Fin.ext heq
      have h1 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j))).slice.get ⟨u_lc, hu_lc_len⟩).s
          = leftChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp p (w j) := by
        rw [List.get_eq_getElem]; exact hu_lc_s.trans (by rw [h_lc_step])
      have h3 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j))).slice.get ⟨u_lc, hu_lc_len⟩).s
          = ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j))).slice.get ⟨u_rc, hu_rc_len⟩).s := by rw [hfin]
      have hlc_in : (acceptingRun nba w haccept) (j + 1)
          ∈ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j))).slice.get ⟨u_rc, hu_rc_len⟩).s := by
        rw [← h3, h1]; exact h_lc
      rw [hset_rc, rightChild, Set.mem_sdiff] at hlc_in
      exact hlc_in.2 hj_acc
    have hult : u_lc < u_rc := by omega
    -- the u_lc merged slot: bounds and the strict merged-slot order
    have hu_lcσ_bnd : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩
        < (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j))).length := by
      rw [normalize_length, mergeSlice_length]
      exact Nat.lt_succ_of_le ((stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp_le_grpMax ⟨u_lc, hu_lc_len⟩)
    have hu_lcσ_ar : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩
        < (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp.arity := by
      have h1 : (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp.arity
          = (normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j))).length := rfl
      rw [h1]
      exact hu_lcσ_bnd
    -- the merged-slot order: mono gives ≤; the C1-singleton of the
    -- RC-survivor's group (< k) forces strictness
    have hultσ : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩
        < (hpsiσ nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs hpos_j
          k hdom_j pos_j : ℕ) := by
      rw [hpsiσ_val nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs hpos_j
        k hdom_j (j := pos_j) hr_star_lt]
      have hu_lt_c : (u_lc : ℕ) < hsurv.choose := by omega
      have hmono2 := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).mono ⟨u_lc, hu_lc_len⟩
        ⟨hsurv.choose, hsurv.choose_spec.choose⟩ (Nat.le_of_lt hu_lt_c)
      rcases Nat.lt_or_ge ((stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩)
        ((stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨hsurv.choose, hsurv.choose_spec.choose⟩) with h | h
      · exact h
      · have hsurv_lt : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j))).slice[hsurv.choose]'hsurv.choose_spec.choose).r < k := by
          have hget5 : ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
              (w j))).slice[hsurv.choose]'hsurv.choose_spec.choose).r
              = ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
                (w j))).slice.get ⟨hsurv.choose, hsurv.choose_spec.choose⟩).r := rfl
          rw [hget5, rc_survivor_rank nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) k hdom_j hr_star_lt]
          exact hr_star_lt
        have hsingle := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).lt_k_single ⟨hsurv.choose, hsurv.choose_spec.choose⟩
          (Nat.lt_of_lt_of_le hsurv_lt hdom_j) ⟨u_lc, hu_lc_len⟩
          (Nat.le_antisymm hmono2 h)
        have hsingle' : (u_lc : ℕ) = hsurv.choose := hsingle
        omega
    -- the run's new slot: ρ(j+1) ∈ LC(p) lives in the u_lc-group's merged set
    have hmem_lc : (acceptingRun nba w haccept) (j + 1)
        ∈ (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp.sets
          ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_ar⟩ := by
      have hd1 : (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp.sets
          ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_ar⟩
          = ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs
            hpos_j).get
            ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_bnd⟩).s := rfl
      have hbnd2 : (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩
          < (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j)).length := by
        have h := mergeSlice_length (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j)
        have h2 := (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp_le_grpMax ⟨u_lc, hu_lc_len⟩
        omega
      have hd2 : ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs
            hpos_j).get
            ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_bnd⟩).s
          = ((mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j))[
            (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩]'hbnd2).s := by
        have hd3 : ((transSliceM nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs
              hpos_j).get
              ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
              (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_bnd⟩).s
            = ((normalize (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
              (w j))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
              (w j) σs hne_j)))[
              (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
              (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩]'
              (by rw [normalize_length]; exact hbnd2)).s := rfl
        rw [hd3, normalize_get_s (mergeSlice (prune (step nba (macroStateSeqσ nba σs ms0 w htrans
            j).comp
          (w j))).slice (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j))
          ((stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩) hbnd2]
      have hd4 := mergeSlice_getElem (stepMergeSpec nba
        (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs hne_j)
        ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩,
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j) ⟨u_lc, hu_lc_len⟩⟩ hbnd2
      rw [hd1, hd2, congrArg PreEntry.s hd4]
      have h1 := mem_mergedEntry_s (stepMergeSpec nba
        (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs hne_j)
        ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩,
        mergeSlotOf_lt_grpMax (stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j) ⟨u_lc, hu_lc_len⟩⟩
        (acceptingRun nba w haccept (j + 1))
      rw [h1]
      exact ⟨⟨u_lc, hu_lc_len⟩, rfl, by
        change (acceptingRun nba w haccept) (j + 1)
            ∈ ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
            (w j))).slice[u_lc]'hu_lc_len).s
        rw [hu_lc_s, h_lc_step]
        exact h_lc⟩
    have hidx_lc : (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp.idxOf
        (acceptingRun nba w haccept (j + 1))
        = some ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_ar⟩ :=
      (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp.idxOf_eq_some_of_mem hmem_lc
    have h_at_j1 : profileAtσ nba σs w haccept ms0 hinit htrans (j + 1)
        = rankProfile (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp
          ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_ar⟩ := by
      unfold profileAtσ rankProfileOf
      rw [hidx_lc]
    -- rp_idx in the next component + the transport = the strict decrease
    have hstep : profileLT (rankProfile (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp
        ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_ar⟩)
        (rankProfile (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j) := by
      have hmem := (rp_idx (macroStateSeqσ nba σs ms0 w htrans (j + 1)).comp
        (p := ⟨(stepMergeSpec nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        (w j) σs hne_j).grp ⟨u_lc, hu_lc_len⟩, hu_lcσ_ar⟩)
        (q := hpsiσ nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) σs hpos_j
          k hdom_j pos_j)).mp hultσ
      rw [hprof1] at hmem
      exact hmem
    have hprof_eq : profileAtσ nba σs w haccept ms0 hinit htrans j
        = profileAtσ nba σs w haccept ms0 hinit htrans (j + 1) :=
      profile_eq_of_profileEqk_of_kcutLast_lt (hstable j hj_i₀) hm_j
    rw [← h_at_j1, ← h_at_j] at hstep
    rw [hprof_eq] at hstep
    exact profileLT_irrefl _ hstep
  · -- (a) RC(pos_j) empty: the step entry has rank r* < k ≤ domRank
    exfalso
    have h_rc_mem : (⟨rightChild nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        pos_j (w j), ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank pos_j : ℕ)⟩ :
        PreEntry Q) ∈ step nba (macroStateSeqσ nba σs ms0 w htrans j).comp (w j) :=
      rightChild_rank_is_original nba (macroStateSeqσ nba σs ms0 w htrans j).comp
        pos_j (w j)
    have hr_lt_dom : ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank pos_j : ℕ)
        < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans j).comp
          (w j))).domRank := by omega
    exact h_rc_ne (nonempty_of_rank_lt_domRank _ ⟨rightChild nba
      (macroStateSeqσ nba σs ms0 w htrans j).comp pos_j (w j),
      ((macroStateSeqσ nba σs ms0 w htrans j).comp.rank pos_j : ℕ)⟩ h_rc_mem
      hr_lt_dom)


/-- **The priority pre-property of `soundnessσ`:** after `i₀`, (1)
    `domRank = k` with some active rank gives priority `2k`, and (2) any
    priority `≠ 2k` is `> 2k`.  Extracted from `soundnessσ`. -/
private lemma soundness_green_pre (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : Cslib.ωSequence Symbol)
    (ms0 : MacroStateAt Q)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k i₀ : ℕ) (hi₀_pos : 1 ≤ i₀)
    (h_kill_red_gen : ∀ i ≥ i₀,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
      k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red →
      False)
    (hdom_ev : ∀ i ≥ i₀, k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank)
    (hpool_ev : ∀ i ≥ i₀, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize)
    (priority : ℕ → ℕ)
    (hpriority : ∀ i, priority i =
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority) :
    ∃ i₀', ∀ i ≥ i₀',
      ((prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red ≠ ∅ →
        priority i = 2 * k) ∧
      (priority i ≠ 2 * k → priority i > 2 * k) := by
    refine ⟨i₀, fun i hi => ?_⟩
    have hprio_i : priority i =
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority := by
        rw [hpriority i]
    have hdom : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank :=
        hdom_ev i (by omega)
    have h_kill_red := h_kill_red_gen i hi
    refine ⟨?_, ?_⟩
    · -- GOAL 1: domRank = k with some active rank (red ≠ ∅) → priority = 2k.
      intro hdomeq hredne
      by_cases hgreen : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank
          ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green
      · rw [hpriority i]
        rw [priority_eq_2_domRank_of_green (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w
            i)) hgreen, hdomeq]
      · rcases red_or_A_empty_of_domRank_eq
          (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) k hdomeq
            (by rw [← hdomeq]; exact hgreen) with hk_red | hAempty
        · exact (h_kill_red hdomeq hk_red).elim
        · obtain ⟨hgE, hrE, hk1⟩ := hAempty
          exact absurd hrE hredne
    · -- GOAL 2: after i₀, if priority ≠ 2k then priority > 2k.
      intro hne
      rw [hpriority i] at hne ⊢
      -- The A = ∅ case first: there domRank is the default 2|Q|+1, and the
      -- A = ∅ priority branch 2·(max img(α̂)+1)+1 exceeds 2·poolSize ≥ 2k
      -- (hpool_ev, since i ≥ i₀ ≥ N₂).
      by_cases hAe : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green = ∅
          ∧ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red = ∅
      · have hprio_gt : 2 * (macroStateSeqσ nba σs ms0 w htrans i).poolSize
            < (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority :=
          priority_gt_double_poolSize_of_A_empty nba
            (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) hAe.1 hAe.2
        have hpool := hpool_ev i (by omega)
        omega
      · -- A ≠ ∅: the dominating rank is an active rank (min A ∈ A), hence a
        -- step rank < poolSize + arity ≤ 2|Q| — off the default.
        have hD : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank < 2 *
            Fintype.card Q + 1 := by
          by_cases hG0 : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green
              = ∅
          · -- green empty: red must be nonempty (else hAe is contradicted)
            have hRne :
                (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red.Nonempty :=
                by
              by_contra hR0
              exact hAe ⟨hG0, Set.not_nonempty_iff_eq_empty.mp hR0⟩
            obtain ⟨v, hv⟩ := hRne
            have hvlt := active_rank_lt_step nba
              (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) v (Or.inr hv)
            have hle :=
                domRank_le_of_red (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) v hv
            have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i (by omega)
            have har := Component.arity_le_card
              (macroStateSeqσ nba σs ms0 w htrans i).comp
            omega
          · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hG0
            have hvlt := active_rank_lt_step nba
              (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) v (Or.inl hv)
            have hle :=
                domRank_le_of_green (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) v
                    hv
            have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i (by omega)
            have har := Component.arity_le_card
              (macroStateSeqσ nba σs ms0 w htrans i).comp
            omega
        by_cases hdom_eq :
            (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k
        · -- domRank = k. If green: priority = 2*k (contradicts hne). If red: h_kill_red.
          by_cases hgreen :
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank ∈
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).green
          · -- Green: priority = 2*k, contradicting hne
            exfalso
            have hprio :
                (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority = 2 *
                k :=
              (priority_eq_2_domRank_of_green (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
                  (w i)) hgreen).trans (congrArg (fun r => 2 * r) hdom_eq)
            exact hne hprio
          · -- Red: k = 0 trivial; else h_kill_red or the A-∅ edge (k = 2|Q|+1,
            -- contradicting hD since domRank = k there).
            by_cases hkz : k = 0
            · have hprio_lb : 2 *
                (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank - 1 ≤
                (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority :=
                priority_ge_2_domRank_minus_1
                    (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hD
              omega
            · rcases red_or_A_empty_of_domRank_eq
                (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) k hdom_eq
                  (by rw [← hdom_eq]; exact hgreen) with hk_red | hAempty
              · exact (h_kill_red hdom_eq hk_red).elim
              · -- A = ∅ edge: k = 2|Q|+1 contradicts hD (domRank = k there).
                obtain ⟨hgE, hrE, hk1⟩ := hAempty
                omega
        · -- domRank > k: priority ≥ 2*domRank - 1 ≥ 2 * (k+1) - 1 = 2*k + 1 > 2*k
          have hdom_gt : k <
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank := by
              omega
          have hprio_lb : 2 *
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank - 1 ≤
              (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority :=
            priority_ge_2_domRank_minus_1
                (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) hD
          omega


/-- **The never-red half of soundness, packaged:** the k-never-red core
    (`det:1518–1532`) together with its profile-stabilization and room setup,
    exported for reuse by the modular Layer-3 transfer.  Given the smallest
    i.o. dominating rank `k` (eventual domination + i.o. hits), from some
    `N' ≥ 1` on, `k` dominates the dominating rank and no step with
    `domRank = k` has `k` in the red signal. -/
lemma k_never_red_packσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∃ N, ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank) :
    ∃ N', 1 ≤ N' ∧
      (∀ i ≥ N', k ≤
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank) ∧
      (∀ i ≥ N',
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
        k ∉ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red) := by
  have ⟨N₁, hdom_ev⟩ := hdomrank_ge_k
  -- the regime kill: poolSize ≥ k eventually (thesis step 3)
  have hpool := poolSize_ge_k_eventuallyσ nba σs w haccept ms0 hinit htrans
    k hdomrank_ge_k
  have ⟨N₂, hpool_ev⟩ := hpool
  -- the frozen count from the pool bound (frozen_of_arity_geσ)
  have hfrozen : ∃ N, ∀ i ≥ N, k ≤
      List.length (List.filter (fun e => e.r < k)
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).slice) := by
    refine ⟨max (max N₂ 1) N₁, fun i hi => ?_⟩
    have hi1 : 1 ≤ i := by omega
    have har : k ≤ (macroStateSeqσ nba σs ms0 w htrans i).comp.arity := by
      rw [macroStateSeqσ_poolSize_eq_arity nba σs ms0 w htrans i hi1]
      exact hpool_ev i (by omega)
    exact frozen_of_arity_geσ nba σs ms0 w htrans k i hi1
      (hdom_ev i (by omega)) har
  have ⟨N₃, hfrozen_ev⟩ := hfrozen
  -- The three bounds are eventual (thesis det:1441's k only dominates the
  -- dominating-rank sequence from some point on). Unpack the thresholds and
  -- run the machinery on the tail: per-step monotonicity from M on, then
  -- profile stabilization along `fun i => profileAt (M + i)`.
  -- A tail threshold dominating all three thresholds.  Introduced as a plain
  -- fvar with linear facts (`max` appears only in the witness term; `omega`
  -- cannot see through `max` atoms).
  obtain ⟨M, hM_dom, hM_pool, hM_frz, hM_pos⟩ :
      ∃ M, N₁ ≤ M ∧ N₂ ≤ M ∧ N₃ ≤ M ∧ 1 ≤ M :=
    ⟨max (max N₁ N₂) (max N₃ 1),
      Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.le_max_left N₃ 1) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right N₃ 1) (Nat.le_max_right _ _)⟩
  -- Per-step monotonicity (hmono_step) at every step i ≥ M: the eventual
  -- hypotheses fire since M bounds all three thresholds.
  have hmono_ev : ∀ i ≥ M,
      profileLEk k
        (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1))
        (profileAtσ nba σs w haccept ms0 hinit htrans i) := by
    intro i hi
    exact hmono_stepσ nba σs w haccept ms0 hinit htrans k i (by omega)
      (hdom_ev i (by omega))
  -- Discharge hbounded automatically via profileAt_hbounded.
  obtain ⟨bound, hbounded⟩ := profileAt_hboundedσ nba σs w haccept ms0 hinit htrans k
  -- Step 2: Profile stabilization → ∃ i₀, profiles k-cut stable for i ≥ i₀.
  -- Apply `profile_stabilizes` to the tail sequence `fun i => profileAt (M + i)`:
  -- monotonicity for the tail is `hmono_ev (M + i)`, which holds since
  -- `M + i ≥ M`.
  obtain ⟨i₀_shift, hstable_shift⟩ :=
    profile_stabilizes (fun i => profileAtσ nba σs w haccept ms0 hinit htrans (M + i))
      k bound (fun i => hmono_ev (M + i) (by omega))
      (fun i => hbounded (M + i))
  -- Shift back: stability from `M + i₀_shift` onward.  The extra `N₃ + 1`
  -- bound below ensures `hfrozen` fires at `i - 1` too (used by the
  -- arity-≥k derivation inside the k-never-red engine).
  obtain ⟨i₀, hi₀_stab, hi₀_frz'⟩ : ∃ i₀, M + i₀_shift ≤ i₀ ∧ N₃ + 1 ≤ i₀ :=
    ⟨max (M + i₀_shift) (N₃ + 1), Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have hi₀_pos : 1 ≤ i₀ := by omega
  have hi₀_dom : N₁ ≤ i₀ := by omega
  have hi₀_pool : N₂ ≤ i₀ := by omega
  have hi₀_frz : N₃ ≤ i₀ := by omega
  have hi₀_M : M ≤ i₀ := by omega
  have hstable : ∀ i ≥ i₀,
      profileEqk k (profileAtσ nba σs w haccept ms0 hinit htrans i)
                 (profileAtσ nba σs w haccept ms0 hinit htrans (i + 1)) := by
    intro i hi
    have hi_ge : M + i₀_shift ≤ i := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
    have h := hstable_shift (i₀_shift + j) (by omega)
    rw [show M + i₀_shift + j = M + (i₀_shift + j) from by omega]
    exact h
  -- Step 3+4: After stabilization, kcutLast k (profileAt i) ≥ k for i ≥ i₀.
  have h_step3_4 := step3_4_combinedσ nba σs w haccept ms0 hinit htrans k i₀
    hstable (fun i hi => hmono_ev i (by omega)) hi₀_pos
    (fun i hi => hdom_ev i (by omega))
    (fun i hi => hpool_ev i (by omega))
    (fun i hi => hfrozen_ev i (by omega))
  -- Step 4 (green i.o.): rank k is active i.o. → priority 2k i.o.
  -- From h_step3_4: kcutLast ≥ k → k is active.
  -- From C1 + accepting run: k is visited i.o. → priority 2k appears i.o.
  -- Bridge: hgreen_io (no priority < 2k after i₀) + hgreen (priority 2k i.o.)
  -- → soundness_conclusion.

  -- hgreen_pre: after i₀, (1) domRank = k with some active rank → priority = 2k,
  -- and (2) if priority ≠ 2k then priority > 2k.
  -- The k-never-red core (det:1518–1532), GENERALIZED over i so that the
  -- i.o.-hit witnesses below can invoke it at arbitrary late steps.
  have h_kill_red_gen := k_never_redσ nba σs w haccept ms0 hinit htrans k i₀ hi₀_pos
    hstable (fun i hi => hdom_ev i (by omega))
      (fun i hi => hpool_ev i (by omega))
      (fun i hi => hfrozen_ev i (by omega)) h_step3_4
  exact ⟨max i₀ N₁, by omega, fun i hi => hdom_ev i (by omega),
    fun i hi hdom hred => h_kill_red_gen i (by omega) hdom hred⟩

/-- **The full k-package for obligation #1:** the smallest i.o. dominating rank
    `k` of the σ-general sequence, with a common threshold `N ≥ 1` for eventual
    domination and never-red-when-dominant, plus i.o. hits.  k-free: the
    extraction is `exists_domRank_kσ`, the never-red core is
    `k_never_red_packσ`. -/
theorem exists_k_never_redσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ k N, 1 ≤ N ∧
      (∀ i ≥ N, k ≤
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank) ∧
      (∀ d, ∃ i ≥ d,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k) ∧
      (∀ i ≥ N,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
        k ∉ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red) := by
  obtain ⟨k, ⟨N, hdom⟩, hhits⟩ := exists_domRank_kσ nba σs w haccept ms0 hinit htrans
  obtain ⟨N', hN'pos, hdom', hnr⟩ :=
    k_never_red_packσ nba σs w haccept ms0 hinit htrans k ⟨N, hdom⟩
  exact ⟨k, N', hN'pos, hdom', hhits, hnr⟩

/-- **Soundness (det:1454–1536): if the NBA accepts `w`, the DPA accepts `w`.**

    This theorem assembles the four proof steps:
    1. Profile monotonicity (`hmono`): profiles get lex-smaller at each step.
    2. Profile stabilization (`profileAt_stabilizes`): k-cuts stabilize after `i₀`.
    3. Last rank ≥ k (`step3_4_combined`): after stabilization, the last rank
       in the k-cut is ≥ k (the rank is "active").
    4. Conclusion (`soundness_conclusion`): rank `k` is active i.o. and never
       red → priority `2k` is the smallest i.o. priority → DPA accepts.

    `hmono` is discharged from `hmono_lemma` (room-free: needs only
    `hdomrank_ge_k`); the two room bounds are supplied INSIDE (thesis step 3:
    `poolSize_ge_k_eventuallyσ` — the regime kill — derives the pool bound
    from the eventual domination, and `frozen_of_arity_geσ` converts it to
    the frozen count), so the
    remaining hypotheses are exactly the thesis's: the eventual
    `domRank ≥ k` and `k` being the *smallest infinitely-occurring dominating
    rank* (det:1441).  No positivity hypothesis on `k` is needed — the engine
    is uniform in `k` (the thesis's 1-based ranks make `k ≥ 1` definitional
    there; our 0-based model covers `k = 0` through the same machinery).
    The "k is active i.o." half runs on the i.o.-hits: at a hit, `A = ∅`
    would force the default `2|Q|+1` dominating rank (≠ k, since a hit at
    `i ≥ 1` bounds `k ≤ 2|Q|`), so `k = min A ∈ A`; `k ∈ red` is killed by
    the k-never-red engine; hence `k ∈ green` and priority `2k`.
    The theorem is kernel-checked; see `scripts/check-quality.sh` for the
    pinned build and linter gate. -/
theorem soundnessσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ)
    (hdomrank_ge_k : ∃ N, ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank)
    -- k is the smallest infinitely-occurring dominating rank (thesis
    -- det:1441): it occurs as the dominating rank infinitely often.
    (hk_hits : ∀ d, ∃ i ≥ d,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k) :
    -- The smallest infinitely-often priority is even.
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority ≠ m' := by
  obtain ⟨N₁, hN₁_pos, hdom_ev, hnr_ev⟩ :=
    k_never_red_packσ nba σs w haccept ms0 hinit htrans k hdomrank_ge_k
  obtain ⟨N₂, hpool_ev⟩ := poolSize_ge_k_eventuallyσ nba σs w haccept ms0 hinit htrans
    k hdomrank_ge_k
  obtain ⟨i₀, hi₀_N₁, hi₀_N₂⟩ : ∃ i₀, N₁ ≤ i₀ ∧ N₂ ≤ i₀ :=
    ⟨max N₁ N₂, le_max_left _ _, le_max_right _ _⟩
  have hi₀_pos : 1 ≤ i₀ := by omega
  have hdom_ev' : ∀ i ≥ i₀, k ≤
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank :=
    fun i hi => hdom_ev i (by omega)
  have hpool_ev' : ∀ i ≥ i₀, k ≤ (macroStateSeqσ nba σs ms0 w htrans i).poolSize :=
    fun i hi => hpool_ev i (by omega)
  have h_kill_red_gen : ∀ i ≥ i₀,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).domRank = k →
      k ∈ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).red →
      False :=
    fun i hi hdom hred => hnr_ev i (by omega) hdom hred
  let priority :=
      fun i => (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i))).priority
  have hgreen_pre := soundness_green_pre nba σs w ms0 htrans k i₀ hi₀_pos
    h_kill_red_gen (fun i hi => hdom_ev' i (by omega)) (fun i hi => hpool_ev' i (by omega))
    priority (fun i => rfl)
  obtain ⟨i₀', hpre⟩ := hgreen_pre
  -- hgreen: priority 2k appears infinitely often — at a late HIT
  -- (domRank = k): A = ∅ would force the default dominating rank 2|Q|+1,
  -- but a hit at i ≥ 1 bounds k ≤ poolSize + arity ≤ 2|Q| — so A ≠ ∅,
  -- k = min A ∈ A; k ∈ red is impossible (h_kill_red); hence k ∈ green
  -- and priority = 2k (GOAL 1's first clause).
  -- k ≤ 2|Q|: at a red ≠ ∅ step i ≥ max(N₁, 1), the eventual domination
  -- gives k ≤ domRank_i, and a red rank is an active rank < poolSize + arity
  -- ≤ 2|Q| (the default-disjunct is excluded by red ≠ ∅).
  have hA_io := red_ne_empty_ioσ nba σs w haccept ms0 hinit htrans
  have hk_le_card : k ≤ 2 * Fintype.card Q := by
    obtain ⟨i, hi_ge, hredne⟩ := hA_io (max N₁ 1)
    have hi1 : 1 ≤ i := by omega
    have hdom := hdom_ev i (by omega)
    have hle := domRank_le_poolSize_plus_arity_of_red_ne nba
      (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) hredne
    have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i hi1
    have har := Component.arity_le_card (macroStateSeqσ nba σs ms0 w htrans i).comp
    omega
  have hgreen : ∀ j, ∃ i ≥ j, priority i = 2 * k := by
    intro j
    obtain ⟨i, hi_ge, hdom_eq⟩ := hk_hits (max (max j i₀) i₀')
    refine ⟨i, Nat.le_trans (Nat.le_max_left j i₀)
      (Nat.le_trans (Nat.le_max_left (max j i₀) i₀') hi_ge), ?_⟩
    set psi := step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) with hpsi
    by_cases hgreen : (prune psi).domRank ∈ (prune psi).green
    · unfold priority
      rw [priority_eq_2_domRank_of_green psi hgreen, hdom_eq]
    · rcases red_or_A_empty_of_domRank_eq psi k hdom_eq
          (by rw [← hdom_eq]; exact hgreen) with hk_red | hAempty
      · exact absurd (h_kill_red_gen i (by omega) hdom_eq hk_red)
          (by intro h; exact h.elim)
      · -- A = ∅ edge: k = 2|Q|+1 contradicts k ≤ 2|Q|
        obtain ⟨hgE, hrE, hkD⟩ := hAempty
        omega
  have hgreen_io : ∃ i₀', ∀ i ≥ i₀', priority i ≠ 2 * k → priority i > 2 * k :=
    ⟨i₀', fun i hi => (hpre i hi).2⟩
  exact soundness_conclusion priority k hgreen_io hgreen


/-- **NBA → DPA soundness (lem:nba_to_dpa), k-free:** the deliverable-level
    assembly.  The dominating rank `k` is EXTRACTED (`exists_domRank_kσ`,
    det:1441: the dominating-rank sequence is bounded, so the smallest
    infinitely-occurring value exists with eventual domination + i.o.-hits)
    and fed to `soundnessσ` — no `k`, `hdomrank_ge_k`, or `hk_hits` left for
    the caller.  Hypotheses: an accepting NBA run, the initial containment,
    and the transition-arity premise.  Strategies are pluggable by type
    (`identityMergeStrategy`, `maxCollapseStrategy`, …).

    `htrans` makes the thesis's implicit "the pruned slice is nonempty"
    premise explicit (`det:1308–1313` does not discuss the degenerate case):
    it is a theorem for total NBAs, and non-total NBAs are handled by
    `totalize` in the packaging layer (`DEVIATIONS.md`). -/
theorem nba_to_dpaσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Qt)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ m, (∀ j, ∃ i ≥ j,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).priority = m) ∧
      Even m ∧
      ∀ m' < m, ∃ i₀, ∀ i ≥ i₀,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).priority ≠ m' := by
  obtain ⟨k, ⟨N, hdom⟩, hhits⟩ := exists_domRank_kσ nba σs w haccept ms0 hinit
    htrans
  exact soundnessσ nba σs w haccept ms0 hinit htrans k ⟨N, hdom⟩ hhits


end LeanNbadet.Determinize.Soundness
