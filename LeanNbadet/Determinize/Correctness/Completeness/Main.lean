/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E3
public import LeanNbadet.Determinize.Correctness.Completeness.E3σ
public import LeanNbadet.Determinize.StateCount

/-!
# completeness — main theorems (`lem:dpa_to_nba`, det:1536–1953)

## Contents
- `arity_succ_gt_of`/`regime_of_witness`: the witness → regime bridge, and
  their σ-general forms `arity_succ_gt_ofσ`/`regime_of_witnessσ`.
- `determinizeE_complete` (`lem:dpa_to_nba`) and `determinizeE_accepts_iff`.
- `determinizeG_complete` (generic over `StrategyCorr`) and the Safra /
  max-collapse completeness instances.
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

universe u v

attribute [local instance] Classical.propDecidable

lemma arity_succ_gt_of [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi1 : 1 ≤ i)
    (hno : ∀ r, r < k → r ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red)
    (hk_nred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red)
    (hk_lt : k < (pipeSeq nba hne htotal w i).comp.arity) :
    k < (pipeSeq nba hne htotal w (i + 1)).comp.arity := by
  have hk_bound : k < 2 * Fintype.card Q + 1 := by
    have := Component.arity_le_card (pipeSeq nba hne htotal w i).comp
    omega
  have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank :=
    le_domRank_of_not_active_below _ hno hk_bound
  have hfrozen := frozen_of_arity_geσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
    (htrans_of_total nba htotal w) k i hi1 hdom (le_of_lt hk_lt)
  have hfrozen' : k ≤ ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length := by
    simpa only [pipeSeq] using hfrozen
  -- k ∈ img(α̂) (the rank-k right child is a step entry)
  obtain ⟨j, hj⟩ := macroStateSeqσ_rank_density nba (identityMergeStrategy Q) (initialMacroState nba hne)
    w (htrans_of_total nba htotal w) i hi1 k hk_lt
  have hk_hat : k ∈ (pruneWalk (step nba ((pipeSeq nba hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat := by
    have hentry := rightChild_rank_is_original nba ((pipeSeq nba hne htotal w i).comp) j (w i)
    have hmem := imgAlphaHat_mem_of_mem (step nba ((pipeSeq nba hne htotal w i).comp) (w i)) _ hentry
    rw [show ((pipeSeq nba hne htotal w i).comp.rank j : ℕ) = k from hj] at hmem
    exact hmem
  -- k survives (not red)
  have hk_slice : k ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.map (·.r) := by
    by_contra hcon
    exact hk_nred ((red_iff (step nba ((pipeSeq nba hne htotal w i).comp) (w i)) k).mpr ⟨hk_hat, hcon⟩)
  -- the filter is strictly shorter (the rank-k entry is dropped)
  have hfilter_lt : ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length
      < (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.length := by
    by_contra hcon
    push Not at hcon
    have heq : ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.filter
        (fun e : PreEntry Q => e.r < k)).length
        = (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.length := by
      have hle := List.length_filter_le (fun e : PreEntry Q => e.r < k)
        ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice)
      omega
    rw [List.length_filter_eq_length_iff] at heq
    obtain ⟨e, he, her⟩ := List.mem_map.mp hk_slice
    have h1 := heq e he
    rw [decide_eq_true_iff] at h1
    omega
  -- the next arity is the pruned length
  have har_succ : (pipeSeq nba hne htotal w (i + 1)).comp.arity
      = (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.length := by
    rw [pipeSeq_comp_succ]
    rw [msComponentTransition_arity_eq]
    simp only [pipeSpec, identityMergeStrategy, mergeSlice_identity]
  omega

/-- **The Regime from the DPA-acceptance witness** (the E0 → E2/E3 bridge):
    the smallest i.o.-green/finitely-red rank `k` of
    `exists_rank_witness`, taken at a GREEN time `i₀`, is a component rank
    (`green_lt_poolSize`), and it persists by the `arity_succ_gt_of`
    induction. -/
theorem regime_of_witness [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k : ℕ}
    (hgreen_io : ∃ᶠ n in atTop, (pipePrune nba hne htotal w n).domRank = k
      ∧ k ∈ (pipePrune nba hne htotal w n).green)
    (hno_ev : ∀ᶠ n in atTop, ∀ r, r ∈ (pipePrune nba hne htotal w n).green
      ∪ (pipePrune nba hne htotal w n).red → k ≤ r)
    (hred0 : k = 0 → ∀ n, k ∉ (pipePrune nba hne htotal w n).red)
    (hred_ev : 0 < k → ∀ᶠ n in atTop, k ∉ (pipePrune nba hne htotal w n).red) :
    ∃ i₀, Regime nba hne htotal w k i₀ := by
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hno_ev
  obtain ⟨N₄, hN₄⟩ : ∃ N, ∀ n ≥ N, k ∉ (pipePrune nba hne htotal w n).red := by
    by_cases hk0 : k = 0
    · exact ⟨0, fun n _ => hred0 hk0 n⟩
    · exact Filter.eventually_atTop.mp (hred_ev (Nat.pos_of_ne_zero hk0))
  have hfreq : ∃ᶠ n in atTop, ((pipePrune nba hne htotal w n).domRank = k
      ∧ k ∈ (pipePrune nba hne htotal w n).green) ∧ max (max N₂ N₄) 1 ≤ n :=
    hgreen_io.and_eventually (Filter.eventually_atTop.mpr ⟨max (max N₂ N₄) 1, fun n hn => hn⟩)
  obtain ⟨i₀, ⟨hdom0, hgreen0⟩, hi₀_ge⟩ := hfreq.exists
  have hi₀ : 1 ≤ i₀ := le_trans (Nat.le_max_right (max N₂ N₄) 1) hi₀_ge
  have hi₀N₂ : N₂ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_left N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hi₀N₄ : N₄ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_right N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hk_pool : k < (pipeSeq nba hne htotal w i₀).poolSize :=
    green_lt_poolSize nba ((pipeSeq nba hne htotal w i₀).comp) (w i₀)
      (by simpa only [pipePrune] using hgreen0)
  have hpar : (pipeSeq nba hne htotal w i₀).comp.arity
      = (pipeSeq nba hne htotal w i₀).poolSize := by
    simpa only [pipeSeq] using macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
      (initialMacroState nba hne) w (htrans_of_total nba htotal w) i₀ hi₀
  have hk_card : k < Fintype.card Q := by
    have hle := Component.arity_le_card (pipeSeq nba hne htotal w i₀).comp
    omega
  have hlt0 : k < (pipeSeq nba hne htotal w i₀).comp.arity := by
    omega
  have hlt : ∀ i ≥ i₀, k < (pipeSeq nba hne htotal w i).comp.arity := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = i₀ + d := ⟨i - i₀, by omega⟩
    induction d with
    | zero => simpa using hlt0
    | succ d ih =>
      have hno : ∀ r, r < k → r ∉ (pipePrune nba hne htotal w (i₀ + d)).green
          ∪ (pipePrune nba hne htotal w (i₀ + d)).red := by
        intro r hr hmem
        have := hN₂ (i₀ + d) (by omega) r (by simpa only [pipePrune] using hmem)
        omega
      have hk_nred : k ∉ (pipePrune nba hne htotal w (i₀ + d)).red :=
        hN₄ (i₀ + d) (by omega)
      have hstep := arity_succ_gt_of nba hne htotal w (k := k) (i := i₀ + d) (by omega)
        (by simpa only [pipePrune] using hno) (by simpa only [pipePrune] using hk_nred)
        (ih (by omega))
      simpa only [Nat.add_succ] using hstep
  exact ⟨i₀,
    { hi₀ := hi₀
    , hlt := hlt
    , hk_card := hk_card
    , hno_small := fun i hi r hr hmem => by
        have := hN₂ i (by omega) r (by simpa only [pipePrune] using hmem)
        omega
    , hk_nred := fun i hi => hN₄ i (by omega)
    , hgreen := hgreen_io.mono (fun n hn => by simpa only [pipePrune] using hn.2) }⟩

/-- **`lem:dpa_to_nba`** (det:1916): every word accepted by the determinized
    DPA is accepted by the NBA.  The nonempty-pruned-slice premise is `htrans`;
    here it is derived from `htotal` (NBA totality) by `htrans_of_total`
    (`DEVIATIONS.md`); the corresponding thesis statement is
    `thm:det_correctness` (det:1308–1313). -/
theorem determinizeE_complete [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_rank_witness nba hne htotal w hacc
  obtain ⟨i₀, R⟩ := regime_of_witness nba hne htotal w h1 h2 h3 h4
  exact exists_accepting_run nba hne htotal w R

/-- **The determinization correctness (automaton level):** for a total NBA with
    nonempty start, the DPA `determinizeE` accepts exactly the NBA's words
    (`thm:det_correctness`, det:1308–1313; `lem:dpa_to_nba`, det:1916). -/
theorem determinizeE_accepts_iff [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    ωAcceptor.Accepts (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)) w
      ↔ ωAcceptor.Accepts nba w :=
  ⟨determinizeE_complete nba hne htotal w, fun h => determinizeE_accepts nba htotal w h⟩

lemma arity_succ_gt_ofσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi1 : 1 ≤ i)
    (hno : ∀ r, r < k → r ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).red)
    (hk_nred : k ∉ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).red)
    (hk_lt : k < (pipeSeqσ nba σs hne htotal w i).comp.arity) :
    k < (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity := by
  have hk_bound : k < 2 * Fintype.card Q + 1 := by
    have := Component.arity_le_card (pipeSeqσ nba σs hne htotal w i).comp
    omega
  have hdom : k ≤ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).domRank :=
    le_domRank_of_not_active_below _ hno hk_bound
  have hfrozen := frozen_of_arity_geσ nba (σs) (initialMacroState nba hne) w
    (htrans_of_total nba htotal w) k i hi1 hdom (le_of_lt hk_lt)
  have hfrozen' : k ≤ ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length := by
    simpa only [pipeSeqσ] using hfrozen
  -- k ∈ img(α̂) (the rank-k right child is a step entry)
  obtain ⟨j, hj⟩ := macroStateSeqσ_rank_density nba (σs) (initialMacroState nba hne)
    w (htrans_of_total nba htotal w) i hi1 k hk_lt
  have hk_hat : k ∈ (pruneWalk (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat := by
    have hentry := rightChild_rank_is_original nba ((pipeSeqσ nba σs hne htotal w i).comp) j (w i)
    have hmem := imgAlphaHat_mem_of_mem (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)) _ hentry
    rw [show ((pipeSeqσ nba σs hne htotal w i).comp.rank j : ℕ) = k from hj] at hmem
    exact hmem
  -- k survives (not red)
  have hk_slice : k ∈ (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.map (·.r) := by
    by_contra hcon
    exact hk_nred ((red_iff (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)) k).mpr ⟨hk_hat, hcon⟩)
  -- the filter is strictly shorter (the rank-k entry is dropped)
  have hfilter_lt : ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.filter
      (fun e : PreEntry Q => e.r < k)).length
      < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length := by
    by_contra hcon
    push Not at hcon
    have heq : ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.filter
        (fun e : PreEntry Q => e.r < k)).length
        = (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length := by
      have hle := List.length_filter_le (fun e : PreEntry Q => e.r < k)
        ((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)
      omega
    rw [List.length_filter_eq_length_iff] at heq
    obtain ⟨e, he, her⟩ := List.mem_map.mp hk_slice
    have h1 := heq e he
    rw [decide_eq_true_iff] at h1
    omega
  -- the merged threshold and the frozen density below `k`
  have hposN : 0 < (normalize (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice).length :=
    htrans_of_total nba htotal w i ((pipeSeqσ nba σs hne htotal w i))
  let σK := pipeSpecσ nba σs ((pipeSeqσ nba σs hne htotal w i).comp) (w i) hposN
  have hdist : ∀ (a b : ℕ)
      (ha : a < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length)
      (hb : b < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length),
      a ≠ b →
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)[a]'ha).r
        ≠ (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)[b]'hb).r :=
    prune_slice_rank_ne nba _ (w i)
  have h_all : ∀ v, v < k → ∃ (l : ℕ)
      (hl : l < (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice.length),
      (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice).get
        ⟨l, hl⟩).r = v := by
    intro v hv
    obtain ⟨l, hl, hlr⟩ := all_below_of_count
      (prune_ranks_nodup _ (step_ranks_nodup_gen nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i)))
      hfrozen' v hv
    exact ⟨l, hl, by rw [List.get_eq_getElem]; exact hlr⟩
  have hcount : ((mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).filter (fun e : PreEntry Q => e.r < k)).length = k :=
    merged_lt_k_count_eq σK hdom hdist h_all
  -- the surviving rank-`k` entry makes the merged list longer than the filter
  obtain ⟨e_k, he_k, her_k⟩ := k_mem_prunedσ nba σs hne htotal w hi1 hk_lt hk_nred
  obtain ⟨p', hp', hpe'⟩ := List.mem_iff_getElem.mp he_k
  have hslot : (((prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp) (w i))).slice)[
      p']'hp').r = k := by rw [hpe']; exact her_k
  have hk_merged : k ∈ (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).map (·.r) :=
    List.mem_map.mpr ⟨mergedEntry (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice σK
      ⟨σK.grp ⟨p', hp'⟩, mergeSlotOf_lt_grpMax σK ⟨p', hp'⟩⟩,
      by rw [mergeSlice_eq]; exact List.mem_ofFn.mpr ⟨_, rfl⟩,
      mergedEntry_rank_eq_of_member σK hdom ⟨p', hp'⟩ hslot⟩
  have hlen_lt : ((mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).filter (fun e : PreEntry Q => e.r < k)).length
      < (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).length := by
    by_contra hcon
    push Not at hcon
    have heq : ((mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice σK).filter (fun e : PreEntry Q => e.r < k)).length
        = (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
        (w i))).slice σK).length :=
      le_antisymm (List.length_filter_le _ _) hcon
    rw [List.length_filter_eq_length_iff] at heq
    obtain ⟨e, he, her⟩ := List.mem_map.mp hk_merged
    have h1 := heq e he
    rw [decide_eq_true_iff] at h1
    omega
  have har : (pipeSeqσ nba σs hne htotal w (i + 1)).comp.arity
      = (mergeSlice (prune (step nba ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i))).slice σK).length := by
    rw [pipeSeqσ_comp_succ]
    exact msComponentTransition_arity_eqσ nba σs ((pipeSeqσ nba σs hne htotal w i).comp)
      (w i) hposN
  rw [har]
  omega

/-- **The Regime from the DPA-acceptance witness** (the E0 → E2/E3 bridge):
    the smallest i.o.-green/finitely-red rank `k` of
    `exists_rank_witness`, taken at a GREEN time `i₀`, is a component rank
    (`green_lt_poolSize`), and it persists by the `arity_succ_gt_of`
    induction. -/
theorem regime_of_witnessσ [Fintype Q] (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k : ℕ}
    (hgreen_io : ∃ᶠ n in atTop, (pipePruneσ nba σs hne htotal w n).domRank = k
      ∧ k ∈ (pipePruneσ nba σs hne htotal w n).green)
    (hno_ev : ∀ᶠ n in atTop, ∀ r, r ∈ (pipePruneσ nba σs hne htotal w n).green
      ∪ (pipePruneσ nba σs hne htotal w n).red → k ≤ r)
    (hred0 : k = 0 → ∀ n, k ∉ (pipePruneσ nba σs hne htotal w n).red)
    (hred_ev : 0 < k → ∀ᶠ n in atTop, k ∉ (pipePruneσ nba σs hne htotal w n).red) :
    ∃ i₀, Regimeσ nba σs hne htotal w k i₀ := by
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hno_ev
  obtain ⟨N₄, hN₄⟩ : ∃ N, ∀ n ≥ N, k ∉ (pipePruneσ nba σs hne htotal w n).red := by
    by_cases hk0 : k = 0
    · exact ⟨0, fun n _ => hred0 hk0 n⟩
    · exact Filter.eventually_atTop.mp (hred_ev (Nat.pos_of_ne_zero hk0))
  have hfreq : ∃ᶠ n in atTop, ((pipePruneσ nba σs hne htotal w n).domRank = k
      ∧ k ∈ (pipePruneσ nba σs hne htotal w n).green) ∧ max (max N₂ N₄) 1 ≤ n :=
    hgreen_io.and_eventually (Filter.eventually_atTop.mpr ⟨max (max N₂ N₄) 1, fun n hn => hn⟩)
  obtain ⟨i₀, ⟨hdom0, hgreen0⟩, hi₀_ge⟩ := hfreq.exists
  have hi₀ : 1 ≤ i₀ := le_trans (Nat.le_max_right (max N₂ N₄) 1) hi₀_ge
  have hi₀N₂ : N₂ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_left N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hi₀N₄ : N₄ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_right N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hk_pool : k < (pipeSeqσ nba σs hne htotal w i₀).poolSize :=
    green_lt_poolSize nba ((pipeSeqσ nba σs hne htotal w i₀).comp) (w i₀)
      (by simpa only [pipePruneσ] using hgreen0)
  have hpar : (pipeSeqσ nba σs hne htotal w i₀).comp.arity
      = (pipeSeqσ nba σs hne htotal w i₀).poolSize := by
    simpa only [pipeSeqσ] using macroStateSeqσ_poolSize_eq_arity nba (σs)
      (initialMacroState nba hne) w (htrans_of_total nba htotal w) i₀ hi₀
  have hk_card : k < Fintype.card Q := by
    have hle := Component.arity_le_card (pipeSeqσ nba σs hne htotal w i₀).comp
    omega
  have hlt0 : k < (pipeSeqσ nba σs hne htotal w i₀).comp.arity := by
    omega
  have hlt : ∀ i ≥ i₀, k < (pipeSeqσ nba σs hne htotal w i).comp.arity := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = i₀ + d := ⟨i - i₀, by omega⟩
    induction d with
    | zero => simpa using hlt0
    | succ d ih =>
      have hno : ∀ r, r < k → r ∉ (pipePruneσ nba σs hne htotal w (i₀ + d)).green
          ∪ (pipePruneσ nba σs hne htotal w (i₀ + d)).red := by
        intro r hr hmem
        have := hN₂ (i₀ + d) (by omega) r (by simpa only [pipePruneσ] using hmem)
        omega
      have hk_nred : k ∉ (pipePruneσ nba σs hne htotal w (i₀ + d)).red :=
        hN₄ (i₀ + d) (by omega)
      have hstep := arity_succ_gt_ofσ nba σs hne htotal w (k := k) (i := i₀ + d) (by omega)
        (by simpa only [pipePruneσ] using hno) (by simpa only [pipePruneσ] using hk_nred)
        (ih (by omega))
      simpa only [Nat.add_succ] using hstep
  exact ⟨i₀,
    { hi₀ := hi₀
    , hlt := hlt
    , hk_card := hk_card
    , hno_small := fun i hi r hr hmem => by
        have := hN₂ i (by omega) r (by simpa only [pipePruneσ] using hmem)
        omega
    , hk_nred := fun i hi => hN₄ i (by omega)
    , hgreen := hgreen_io.mono (fun n hn => by simpa only [pipePruneσ] using hn.2) }⟩

/-- **The σ-general `lem:dpa_to_nba`:** if the executable DPA for a
    `StrategyCorr` pair accepts `w`, then the NBA accepts `w`. -/
theorem determinizeG_complete [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)) w) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨e, heven, hio, hno⟩ := hacc
  have hprio := prioSeq_eq_pipeline_G nba σs σsAbs hσ htotal hne w
  have hprioP : ∀ n, (pipePruneσ nba σsAbs hne htotal w n).priority
      = (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n :=
    fun n => by simpa only [pipePruneσ, pipeSeqσ] using (hprio n).symm
  have haccP : ∃ e : ℕ, Even e
      ∧ (∃ᶠ n in atTop, (pipePruneσ nba σsAbs hne htotal w n).priority = e)
      ∧ ∀ p < e, ¬ ∃ᶠ n in atTop, (pipePruneσ nba σsAbs hne htotal w n).priority = p :=
    ⟨e, heven,
      hio.mono (fun n hn => by rw [hprioP n]; exact hn),
      fun p hp hf => hno p hp (hf.mono (fun n hn => by rw [← hprioP n]; exact hn))⟩
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_rank_witnessσ nba σsAbs hne htotal w haccP
  obtain ⟨i₀, R⟩ := regime_of_witnessσ nba σsAbs hne htotal w h1 h2 h3 h4
  exact exists_accepting_runσ nba σsAbs hne htotal w R

/-- **Executable Safra determinization is complete.** -/
theorem determinizeSafra_complete [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts
      (determinizeG nba (safraEMergeStrategy Q) (startSlice nba) (startSlice_rank_lt nba)) w) :
    ωAcceptor.Accepts nba w :=
  determinizeG_complete nba (safraEMergeStrategy Q) (safraStrategy Q) strategyCorr_safra
    hne htotal w hacc

/-- **Executable max-collapse determinization is complete.** -/
theorem determinizeMaxCollapse_complete [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol)
    (hacc : ωAcceptor.Accepts
      (determinizeG nba (maxCollapseEMergeStrategy (Q := Q)) (startSlice nba)
        (startSlice_rank_lt nba)) w) :
    ωAcceptor.Accepts nba w :=
  determinizeG_complete nba (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q)
    strategyCorr_maxCollapse hne htotal w hacc



/-- **Language equality for the identity executable DPA** (`thm:muller-schupp`,
    det:453; `thm:det_correctness`, det:1308–1313). -/
theorem determinizeE_language [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.language (determinizeE nba (startSlice nba) (startSlice_rank_lt nba))
      = ωAcceptor.language nba := by
  ext w
  exact determinizeE_accepts_iff nba hne htotal w

/-- **Language equality for the generic executable DPA** (any `StrategyCorr`
    pair; `thm:det_correctness`, det:1308–1313). -/
theorem determinizeG_language [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q) (hσ : StrategyCorr σs σsAbs)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.language (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba))
      = ωAcceptor.language nba := by
  ext w
  exact ⟨determinizeG_complete nba σs σsAbs hσ hne htotal w,
    fun h => determinizeG_accepts nba σs σsAbs hσ htotal w h⟩

/-- **Language equality for the executable Safra determinization**
    (`prp:emulate-safra`, det:1289–1294). -/
theorem determinizeSafra_language [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.language
        (determinizeG nba (safraEMergeStrategy Q) (startSlice nba) (startSlice_rank_lt nba))
      = ωAcceptor.language nba :=
  determinizeG_language nba (safraEMergeStrategy Q) (safraStrategy Q) strategyCorr_safra
    hne htotal

/-- **Language equality for the executable max-collapse determinization**
    (det:1262–1265). -/
theorem determinizeMaxCollapse_language [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.language
        (determinizeG nba (maxCollapseEMergeStrategy (Q := Q)) (startSlice nba)
          (startSlice_rank_lt nba))
      = ωAcceptor.language nba :=
  determinizeG_language nba (maxCollapseEMergeStrategy (Q := Q)) (maxCollapseStrategy Q)
    strategyCorr_maxCollapse hne htotal


/-- **The finite-state DPA accepts exactly the NBA's language.** -/
theorem determinizeEFin_accepts_iff [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    ωAcceptor.Accepts (determinizeEFin nba hne) w ↔ ωAcceptor.Accepts nba w := by
  change (∃ e : ℕ, Even e
      ∧ (∃ᶠ n in atTop, (determinizeEFin nba hne).prioSeq w n = e)
      ∧ ∀ p < e, ¬ ∃ᶠ n in atTop, (determinizeEFin nba hne).prioSeq w n = p)
    ↔ ωAcceptor.Accepts nba w
  rw [show (determinizeEFin nba hne).prioSeq w
      = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w
      from determinizeEFin_prioSeq nba hne htotal w]
  exact determinizeE_accepts_iff nba hne htotal w

/-- **The thesis's existence statement, with a genuinely finite state type:**
    every total NBA with nonempty start has an equivalent DPA over a finite
    state space (the slices of length at most `|Q|`). -/
theorem exists_finite_dpa [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∃ B : DPA {c : DState Q // c.1.length ≤ Fintype.card Q} Symbol,
      ωAcceptor.language B = ωAcceptor.language nba :=
  ⟨determinizeEFin nba hne, by
    ext w
    exact determinizeEFin_accepts_iff nba hne htotal w⟩


/-! ## Degenerate NBAs (WP-DEG)

Non-total NBAs are totalized over `Option Q` (a non-accepting sink); empty
start gives the one-state empty DPA. Together with `exists_finite_dpa` this
covers every NBA, with no hypotheses. -/

/-- **Non-total NBAs:** the totalized NBA has an equivalent finite DPA over
    `DState (Option Q)`. -/
theorem exists_finite_dpa_nonTotal [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty) :
    ∃ B : DPA {c : DState (Option Q) // c.1.length ≤ Fintype.card (Option Q)} Symbol,
      ωAcceptor.language B = ωAcceptor.language nba := by
  obtain ⟨B, hB⟩ := exists_finite_dpa (Q := Option Q) (totalize nba)
    (totalize_start_nonempty nba hne) (totalize_total nba)
  refine ⟨B, ?_⟩
  rw [hB]
  ext w
  exact totalize_accepts_iff nba w

/-- **Empty-start NBAs:** the one-state DPA with odd priority accepts exactly
    the same (empty) language. -/
theorem exists_finite_dpa_emptyStart [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    (hemp : ¬ nba.start.Nonempty) :
    ∃ B : DPA PUnit Symbol, ωAcceptor.language B = ωAcceptor.language nba :=
  ⟨emptyDPA Symbol, by
    ext w
    constructor
    · intro h
      exact absurd h (emptyDPA_accepts_false Symbol w)
    · intro h
      exact absurd h (by
        rintro ⟨ss, hrun, -⟩
        exact hemp ⟨ss 0, hrun.start⟩)⟩

/-- **The thesis's existence statement, unconditionally:** every NBA has an
    equivalent DPA over a finite state type. -/
theorem exists_finite_dpa_all {Q : Type u} {Symbol : Type v} [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol) :
    ∃ (S : Type u) (_ : Fintype S) (_ : Nonempty S) (B : DPA S Symbol),
      ωAcceptor.language B = ωAcceptor.language nba := by
  by_cases hne : nba.start.Nonempty
  · by_cases htot : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q'
    · obtain ⟨B, hB⟩ := exists_finite_dpa nba hne htot
      exact ⟨_, inferInstance, ⟨B.start⟩, B, hB⟩
    · obtain ⟨B, hB⟩ := exists_finite_dpa_nonTotal nba hne
      exact ⟨_, inferInstance, ⟨B.start⟩, B, hB⟩
  · obtain ⟨B, hB⟩ := exists_finite_dpa_emptyStart nba hne
    exact ⟨PUnit, inferInstance, ⟨⟨⟩⟩, B, hB⟩


/-- **The executable DPA's priorities are bounded by `4|Q| + 3`.**  A direct
    corollary of `prune_priority_le`: every reachable macro state has
    `poolSize = arity ≤ |Q|` (the initial one has `poolSize = 1`). -/
theorem determinizeE_prioSeq_le [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w n
      ≤ 4 * Fintype.card Q + 3 := by
  rw [prioSeq_eq_pipeline nba htotal hne w n]
  refine prune_priority_le nba ((macroStateSeqσ nba (identityMergeStrategy Q)
    (initialMacroState nba hne) w (htrans_of_total nba htotal w)) n).comp (w n) ?_
  rcases n with _ | m
  · change (initialMacroState nba hne).poolSize ≤ Fintype.card Q
    rw [initialMacroState_poolSize]
    have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
    simp only [startSlice, List.length_cons, List.length_nil]
    omega
  · rw [← macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
      (initialMacroState nba hne) w (htrans_of_total nba htotal w) (m + 1) (by omega)]
    exact Component.arity_le_card _



/-! ## Size bounds

`card_validState_le` (`StateCount.lean`) bounds the number of bounded valid states
by `(n²+1)^n` with `n = |Q|` — the `2^{O(n log n)}` class.  The automaton
below is over that subtype, so the bound applies to the delivered DPA.

**This is weaker than the bound in the thesis.**  `thm:det_correctness`
(`determinization.tex:1308–1313`) proves the optimal `O(n!²)` bound, derived
there from Schewe's upper bound (`schewe2009tighter`, Proposition 2), Schewe's
lower bound (`schewe2014determinising`) and the ranked-slices ↔
ranked-Safra-trees bijection.  The `(n²+1)^n` bound here has the same
exponent order (`2^{O(n log n)}`) but a larger polynomial factor; reaching
the literal `n!²` would require formalizing that bijection and Schewe's
count. -/

/-- The bounded valid states, the finite carrier of the size-bounded DPA. -/
abbrev VState (Q : Type*) (n : ℕ) :=
  {c : DState Q // c.1.length ≤ n ∧ SliceValid c.1}

/-- **The size-bounded executable DPA:** `determinizeE` restricted to the
    bounded valid states, with a total fallback (never taken on runs). -/
noncomputable def determinizeVFin [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty) :
    DPA (VState Q (Fintype.card Q)) Symbol where
  tr c x :=
    if h : (dtr (succImage nba) (acceptE nba) c.1 x).1.length ≤ Fintype.card Q ∧
        SliceValid (dtr (succImage nba) (acceptE nba) c.1 x).1 then
      ⟨dtr (succImage nba) (acceptE nba) c.1 x, h⟩
    else c
  start := ⟨⟨startSlice nba, startSlice_rank_lt nba⟩, by
    constructor
    · have hcard : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
      change (startSlice nba).length ≤ Fintype.card Q
      simp only [startSlice, List.length_cons, List.length_nil]
      omega
    · constructor
      · intro i
        have hi : (i : ℕ) = 0 := by
          have hlt : (i : ℕ) < 1 := by
            have := i.isLt
            simpa only [startSlice, List.length_cons, List.length_nil] using this
          omega
        have hfin : i = ⟨0, by simp [startSlice]⟩ := Fin.ext hi
        rw [hfin]
        change (nba.start.toFinset).Nonempty
        exact Finset.coe_nonempty.mp (by simpa using hne)
      · exact List.pairwise_singleton _ _⟩
  prio c x := dprio (succImage nba) (acceptE nba) c.1 x

/-- **The size-bounded DPA's run is the executable DPA's run** (the fallback
    branch is never taken, by the run bound and run validity). -/
lemma determinizeVFin_run [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (n : ℕ) :
    (determinizeVFin nba hne).run' w n
      = ⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n,
          determinizeE_run_length_le nba hne htotal w n,
          run_sliceValid nba hne htotal w n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (determinizeVFin nba hne).tr ((determinizeVFin nba hne).run' w n) (w n)
      = ⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w (n + 1),
          determinizeE_run_length_le nba hne htotal w (n + 1),
          run_sliceValid nba hne htotal w (n + 1)⟩
    rw [ih]
    have hb : (dtr (succImage nba) (acceptE nba)
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)).1.length
          ≤ Fintype.card Q ∧
        SliceValid (dtr (succImage nba) (acceptE nba)
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)).1 :=
      ⟨determinizeE_run_length_le nba hne htotal w (n + 1),
       run_sliceValid nba hne htotal w (n + 1)⟩
    change (if h : (dtr (succImage nba) (acceptE nba)
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)).1.length
          ≤ Fintype.card Q ∧
        SliceValid (dtr (succImage nba) (acceptE nba)
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)).1
        then (⟨dtr (succImage nba) (acceptE nba)
            ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n), h⟩ :
              VState Q (Fintype.card Q))
        else (⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n,
          determinizeE_run_length_le nba hne htotal w n,
          run_sliceValid nba hne htotal w n⟩ : VState Q (Fintype.card Q)))
      = ⟨(determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w (n + 1),
          determinizeE_run_length_le nba hne htotal w (n + 1),
          run_sliceValid nba hne htotal w (n + 1)⟩
    rw [dite_eq_left hb]
    rfl

/-- The size-bounded and executable DPA have the same priority sequence. -/
lemma determinizeVFin_prioSeq [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    (determinizeVFin nba hne).prioSeq w
      = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  change (determinizeVFin nba hne).prio ((determinizeVFin nba hne).run' w n) (w n)
    = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prio
        ((determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).run' w n) (w n)
  rw [determinizeVFin_run nba hne htotal w n]
  rfl

/-- **The size-bounded DPA accepts exactly the NBA's language.** -/
theorem determinizeVFin_accepts_iff [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) :
    ωAcceptor.Accepts (determinizeVFin nba hne) w ↔ ωAcceptor.Accepts nba w := by
  change (∃ e : ℕ, Even e
      ∧ (∃ᶠ n in atTop, (determinizeVFin nba hne).prioSeq w n = e)
      ∧ ∀ p < e, ¬ ∃ᶠ n in atTop, (determinizeVFin nba hne).prioSeq w n = p)
    ↔ ωAcceptor.Accepts nba w
  rw [show (determinizeVFin nba hne).prioSeq w
      = (determinizeE nba (startSlice nba) (startSlice_rank_lt nba)).prioSeq w
      from determinizeVFin_prioSeq nba hne htotal w]
  exact determinizeE_accepts_iff nba hne htotal w

/-- **The size-bounded finite DPA, with the `2^{O(n log n)}` state count.**
    The thesis proves the stronger optimal `O(n!²)` bound
    (`thm:det_correctness`, determinization.tex:1308–1313; Schewe
    `schewe2009tighter` Prop. 2, `schewe2014determinising`, via the
    ranked-slices ↔ ranked-Safra-trees bijection).  The bound below has the
    same exponent order but a larger polynomial factor. -/
theorem exists_finite_dpa_card [Fintype Q] [DecidableEq Q] (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∃ B : DPA (VState Q (Fintype.card Q)) Symbol,
      ωAcceptor.language B = ωAcceptor.language nba ∧
      Fintype.card (VState Q (Fintype.card Q))
        ≤ ((Fintype.card Q) ^ 2 + 1) ^ Fintype.card Q := by
  refine ⟨determinizeVFin nba hne, ?_, ?_⟩
  · ext w
    exact determinizeVFin_accepts_iff nba hne htotal w
  · have h := card_validState_le (Q := Q) (Fintype.card Q)
    simpa [VState, pow_two] using h

end LeanNbadet.Determinize.Completeness
