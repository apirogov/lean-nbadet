/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Correctness
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.TimeShift
public import LeanNbadet.Determinize.Modular.GoodSet
public import LeanNbadet.Determinize.Modular.BufferDag
public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.Soundness.BoundedMinimum
public import LeanNbadet.Prelim.Konig
public import LeanNbadet.Automata.Acceptance

/-!
# Direct modular run analysis: events, profiles, and transfer

Shared modular run and event facts, rank-profile density, soundness and
completeness transfer conditions, and the checkpoint-König transfer for the
direct modular correctness proof.  The global-dense rank-profile monotonicity
and left-child group machinery continue in `DirectProof/ProfileMono.lean` and
`DirectProof/ChildSlot.lean`.  This direct chain does not go through the
generic heuristic family analysis.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open MacroState
open LeanNbadet.Determinize.Soundness

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]


/-- A green rank of a tuple's prune is the rank of a nonempty entry of the
    pruned slice (the rank survives and marked an emptied position). -/
lemma exists_slice_entry_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (h : r ∈ (pruneTuple nba s x dec i).green) :
    ∃ e ∈ (pruneTuple nba s x dec i).slice, e.r = r ∧ e.s.Nonempty := by
  have hgi : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).green := h
  have hslice := (green_iff_in_slice_and_ranksAtEmpty
    ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hgi |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  exact ⟨e, he, her, prune_keeps_nonempty _ (dec := dec) e he⟩

/-- Every modular priority is positive. -/
lemma mPrio_pos (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : 0 < mPrio nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : dominantRank nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]; omega
  · rw [ite_eq_right hg]; omega

/-- **`dominantRank` is at least `k` from the emitted priority:** if `2k+2 ≤ mPrio`
    then `k ≤ dominantRank`.  The `+2` is the faithful green offset at the dominating
    rank; the red branch is `2·dominantRank + 1`, which is even stronger. -/
lemma le_dominantRank_of_mPrio_ge (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : 2 * k + 2 ≤ mPrio nba s x dec) : k ≤ dominantRank nba s x dec := by
  unfold mPrio at h
  dsimp only at h
  by_cases hg : dominantRank nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg] at h; omega
  · rw [ite_eq_right hg] at h; omega


end MacroState

/-! ## The `MacroState.single` bridge

For the one-tuple setup (`MacroState.single`, `prt 0 = univ`, empty buffer) the
modular transition reproduces the basic pipeline
`step → prune → merge → normalize` (`macroTransition`).  This section proves
the correspondence brick by brick: first `MComponent.step` against the base
`step` (opt:216, det:389–400), then `relocate` (no-op here), then the
per-tuple pipeline against `prune`/`mergeSlice`/`normalize`. -/

variable {Symbol : Type*}


namespace MacroState

/-- **The modular run is time-shift invariant:** after `N` steps, the remaining
    run is the run from the current macro-state on the dropped word. -/
lemma mRun_shift (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s0 : MacroState Q σ)
    (w : ωSequence Symbol) (N : ℕ) :
    ∀ t, mRun nba σs dec s0 w (N + t)
      = mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N + (t + 1) = (N + t) + 1 from by omega, mRun_succ, ih, mRun_succ,
      ωSequence.drop]
    congr 1
    exact congrArg w (Nat.add_comm N t)

/-- **The dominating rank is time-shift invariant.** -/
lemma dominantRank_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    dominantRank nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = dominantRank nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

/-- **The global red signal is time-shift invariant.** -/
lemma mRed_shift (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) (N t : ℕ) :
    mRed nba (mRun nba σs dec s0 w (N + t)) (w (N + t)) dec
      = mRed nba (mRun nba σs dec (mRun nba σs dec s0 w N) (ωSequence.drop N w) t)
          ((ωSequence.drop N w) t) dec := by
  rw [mRun_shift]
  simp [ωSequence.drop, Nat.add_comm]

end MacroState


/-- **The final tuple (Layer 1):** under SCC preservation, an NBA run
    eventually stays inside one tuple's tracked set `Qt`. -/
theorem mRun_final_tuple (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hSCC : SCCPreserving nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N,
      u n ∈ ((MacroState.mRun nba σs dec (MacroState.mInit nba σ) w n).comps i).Qt := by
  obtain ⟨N, i, hN⟩ := eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩
  exact ⟨N, i, fun n hn => (mRun_tracks nba σ σs dec hstart hrun).2 n i (hN n hn)⟩

/-- **The final responsibility part (Layer 1):** under SCC preservation, an NBA
    run is eventually contained in one responsibility set `prt i`.  This is the
    eventual `hprt` form of `mRun_final_tuple`. -/
theorem mRun_final_prt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Finite Q]
    (hSCC : SCCPreserving nba σ) {u : ℕ → Q} {w : ωSequence Symbol}
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i :=
  eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩

/-- **Not-red means carried:** if a rank `r` of tuple `i`'s relocated component
    is not red at step `n`, then the rank-`r` set is a non-empty survivor in the
    pruned slice.  So `r ∉ red_i` eventually (the `CompletenessCondition` conjunct) says
    the rank-`r` entry stays tracked. -/
lemma not_red_mem_slice_of_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {r : ℕ} (hr : r ∈ (((mReloc nba s x).comps i).toPreSlice.map (·.r)))
    (h : r ∉ (pruneTuple nba s x dec i).red) :
    r ∈ (pruneTuple nba s x dec i).slice.map (·.r) := by
  by_contra hc
  refine h ((red_iff _ r).mpr ⟨?_, hc⟩)
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hmem := imgAlphaHat_mem_of_mem ((mReloc nba s x).comps i).toPreSlice e he
  rwa [her] at hmem

/-- The good set is non-empty: it contains the rank-`k` set. -/
lemma mGoodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k)
    (hne : ∀ j, (((mRun nba σs dec (mInit nba σ) w t).comps i).sets j).Nonempty) :
    (mGoodSet nba σ σs dec w t i k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (mRankIdx nba σ σs dec w t i k hk)
  exact ⟨q, mRankIdx nba σ σs dec w t i k hk,
    fun l hl => goodLeftBoundary_lt nba σ σs dec w t i k hk hl, le_rfl, hq⟩

/-- **The successor ranks are globally dense:** `finalComp`'s ranks, over all
    tuples, are exactly `0..poolSize-1` (since `finalComp.rank = rankShift
    allRanks` is a bijection and `rank_disjoint` keeps them distinct). -/
lemma finalComp_ranks_globally_dense [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    {v : ℕ} (hv : v < mPool nba s x dec σs) :
    ∃ (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity),
      ((finalComp nba s x dec σs i).rank j).val = v := by
  classical
  have hnod : (allRanks nba s x dec σs).Nodup := allRanks_nodup nba s x dec σs
  obtain ⟨r, hr, hrv⟩ := rankShift_surj hnod v hv
  rw [allRanks, List.mem_flatten] at hr
  obtain ⟨l, hl, hrl⟩ := hr
  rw [List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rw [List.mem_map] at hrl
  obtain ⟨e, he, her⟩ := hrl
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, ⟨j, hj⟩, ?_⟩
  change rankShift (allRanks nba s x dec σs)
    ((mergedSlices nba s x dec σs i).get ⟨j, hj⟩).r = v
  rw [List.get_eq_getElem, hje, her]
  exact hrv

/-- **Component ranks are dense/contiguous at every positive time:** for `n > 0`
and every `v < poolSize`, some component of the run has rank `v` (the
normalized ranks are exactly `0 … poolSize-1`).  This is the `runMacroState`-level form
of `finalComp_ranks_globally_dense`, and underlies "ranks below the important
rank are all present". -/
lemma comps_rank_dense [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {n v : ℕ} (hn : 0 < n)
    (hv : v < (runMacroState nba σ σs w n).poolSize) :
    ∃ (i : Fin σ.m) (j : Fin ((runMacroState nba σ σs w n).comps i).arity),
      (((runMacroState nba σ σs w n).comps i).rank j).val = v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv' : v < mPool nba (runMacroState nba σ σs w m) (w m) (ambientDec Q) σs := by
    simpa only [runMacroState, mRun_succ, mTransition] using hv
  obtain ⟨i, j, hj⟩ :=
    finalComp_ranks_globally_dense nba σ σs (ambientDec Q) (runMacroState nba σ σs w m) (w m) hv'
  exact ⟨i, j, by simpa only [runMacroState, mRun_succ, mTransition] using hj⟩

/-- **Modular step left-child rank:** the `MComponent.step` pre-slice entry at
    flat position `finProdFinEquiv (j, 0)` (the left child of position `j`)
    carries the fresh rank `poolSize + offset i + j`. -/
lemma mStep_leftChild_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length),
      (((mStep nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'h).r
        = s.poolSize + s.offset i + (j : ℕ) := by
  let p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (0 : Fin 2))
  have hp : p.val < ((mStep nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    exact p.isLt
  refine ⟨hp, ?_⟩
  rw [toPreSlice_getElem]
  change ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val
    = s.poolSize + s.offset i + (j : ℕ)
  have hsplit : (s.comps i).stepSplit p = (j, (0 : Fin 2)) := by
    simp only [MComponent.stepSplit, p]
    exact Equiv.symm_apply_apply _ _
  simp only [MComponent.stepRank, hsplit]
  simp

/-- Every set of a run component is nonempty (the modular pipeline only keeps
    nonempty entries; for `n ≥ 1` this is `finalComp_sets_nonempty`). -/
lemma runMacroState_comps_sets_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (n : ℕ) (hn : 0 < n)
    (j : Fin ((runMacroState nba σ σs w n).comps i).arity) :
    (((runMacroState nba σ σs w n).comps i).sets j).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact finalComp_sets_nonempty nba (runMacroState nba σ σs w m) (w m) (ambientDec Q) σs i j

/-- **`dominantRank` is the minimum event** when the event set is nonempty (so it is a
    green or red rank of some tuple's prune). -/
lemma dominantRank_mem_mEvents (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : (mEvents nba s x dec).Nonempty) :
    dominantRank nba s x dec ∈ mEvents nba s x dec := by
  unfold dominantRank
  rw [dite_eq_left h]
  exact Nat.sInf_mem h

/-- **Green step of `SoundnessCondition`:** if the minimum event `dominantRank` equals `k` and `k`
    is not red, then `k` is green (the event set is nonempty).  Generalizes the
    `hgen` step of `soundnessCondition_single`. -/
lemma mem_mGreen_of_dominantRank_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {k : ℕ} (hmk : dominantRank nba s x dec = k) (hred : k ∉ mRed nba s x dec)
    (hev : (mEvents nba s x dec).Nonempty) :
    k ∈ mGreen nba s x dec := by
  have hmem : k ∈ mEvents nba s x dec := by
    rw [← hmk]; exact dominantRank_mem_mEvents nba σ s x dec hev
  rw [mEvents, Set.mem_union] at hmem
  rcases hmem with hg | hr
  · exact hg
  · exact absurd hr hred

/-- Every state of a tracked component at time `t` is reachable from an NBA
    start state, with a buffer-aware reverse run-DAG argument. -/
lemma mReachFromStart_of_Qs [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (t : ℕ)
    {q : Q} {i : Fin σ.m}
    {j : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity}
    (hq : q ∈ ((mRun nba σs dec (mInit nba σ) w t).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs t = q ∧
      ∀ r < t, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  classical
  let G : ℕ → Set Q := fun r => (mRun nba σs dec (mInit nba σ) w r).Qs
  let RR : ℕ → Q → Q → Prop := fun r p q' => nba.Tr p (w r) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    exact exists_predecessor_mRun_of_mem_Qs_next nba σ σs dec w r
      (by simpa only [G] using hq')
  have hqG : q ∈ G t := by
    dsimp only [G]
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hq⟩⟩)
  obtain ⟨pf, hpf0, hpft, hpfIP⟩ := ancestor G RR hR t q hqG 0 (by omega)
  refine ⟨pf 0, ?_, pf, rfl, hpft, ?_⟩
  · have h0 : G 0 = nba.start := by
      dsimp only [G]
      rw [mRun_zero, mInit_Qs]
    rw [← h0]
    exact hpf0
  · intro r hr
    simpa only [Nat.zero_add] using hpfIP.step r (by omega) hr


namespace Soundness

/-- **Shifted profile stabilization:** `profile_stabilizes` when the per-step
    monotonicity only holds from `M` on.  The stabilized index is returned in the
    original time coordinate. -/
lemma profile_stabilizes_of_eventually (profiles : ℕ → List ℕ) (k M bound : ℕ)
    (hmono : ∀ n, M ≤ n → profileLEk k (profiles (n + 1)) (profiles n))
    (hbounded : ∀ n, (kcut k (profiles n)).length ≤ bound ∧
      ∀ r ∈ kcut k (profiles n), r ≤ bound + k) :
    ∃ i₀, ∀ n ≥ i₀, profileEqk k (profiles n) (profiles (n + 1)) := by
  obtain ⟨i₀, hstab⟩ := profile_stabilizes (fun t => profiles (M + t)) k bound
    (fun t => hmono (M + t) (by omega)) (fun t => hbounded (M + t))
  refine ⟨M + i₀, fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = M + t := ⟨n - M, by omega⟩
  exact hstab t (by omega)

/-! ### Append/Lex helpers for the ≥k parent case -/

end Soundness



namespace MacroState

variable [Fintype Q]

/-- **Parity of the modular priority** (opt:241–244, the acceptance-relevant
    statement): the priority is even exactly when the global dominating rank
    `k` is green. -/
lemma mPrio_even_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    Even (mPrio nba s x dec) ↔ dominantRank nba s x dec ∈ mGreen nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : dominantRank nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    exact ⟨fun _ => hg, fun _ => ⟨dominantRank nba s x dec + 1, by omega⟩⟩
  · rw [ite_eq_right hg]
    refine ⟨fun he => absurd he ?_, fun h => absurd h hg⟩
    obtain ⟨m, hm⟩ := he
    have hge : 1 ≤ max 1 (dominantRank nba s x dec) := Nat.le_max_left 1 _
    omega

/-- The modular priority when `k` is green: `2k+2`. -/
lemma mPrio_eq_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : dominantRank nba s x dec ∈ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * dominantRank nba s x dec + 2 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_left h]

/-- A red rank of a component's prune is the rank of one of its positions. -/
lemma mPrune_red_rank_of (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).red) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ (pruneWalk c.toPreSlice none [] ⟨[], [], []⟩).imgAlphaHat := by
    rw [MComponent.mPrune, prune_red, Set.mem_ofPred_eq] at hr
    exact (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry c.toPreSlice r hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A green rank of a component's prune is the rank of one of its positions. -/
lemma mPrune_green_rank_of (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).green) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ c.toPreSlice.map (·.r) := by
    rw [MComponent.mPrune, prune_green, Set.mem_ofPred_eq] at hr
    exact prune_slice_ranks_subset c.toPreSlice r (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- **Cross-tuple green/red disjointness** (general σ): a rank red in tuple `i`
    is never green in a different tuple `j`, because both would be ranks of
    positions in the two relocated components, whose rank sets are disjoint. -/
lemma pruneTuple_not_green_of_red_of_ne (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) {i j : Fin σ.m} (hij : i ≠ j)
    {r : ℕ} (hred : r ∈ (pruneTuple nba s x dec i).red) :
    r ∉ (pruneTuple nba s x dec j).green := by
  intro hgreen
  obtain ⟨a, ha⟩ := mPrune_red_rank_of ((mReloc nba s x).comps i) hred
  obtain ⟨b, hb⟩ := mPrune_green_rank_of ((mReloc nba s x).comps j) hgreen
  have heq : ((mReloc nba s x).comps i).rank a = ((mReloc nba s x).comps j).rank b := by
    apply Fin.ext
    omega
  exact (Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij))
    (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)

/-- **Per-tuple green/red disjointness** (general σ): a rank cannot be both
    green and red in the same tuple's prune (the relocated component's
    pre-slice). -/
lemma pruneTuple_not_mem_green_of_mem_red (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (h : r ∈ (pruneTuple nba s x dec i).red) :
    r ∉ (pruneTuple nba s x dec i).green :=
  not_mem_green_of_mem_red ((mReloc nba s x).comps i).toPreSlice h

/-- The global dominating rank is at most any event rank (it is the infimum of
    the event set). -/
lemma dominantRank_le_of_mem_events (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ mEvents nba s x dec) :
    dominantRank nba s x dec ≤ r := by
  unfold dominantRank
  rw [dite_eq_left ⟨r, h⟩]
  exact Nat.sInf_le h

/-- The global dominating rank is at most tuple `i`'s own dominating rank
    (a genuine event, i.e. the `A ≠ ∅` regime). -/
lemma dominantRank_le_pruneTuple_domRank (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hA : pruneA ((mReloc nba s x).comps i).toPreSlice ≠ []) :
    dominantRank nba s x dec ≤ (pruneTuple nba s x dec i).domRank := by
  apply dominantRank_le_of_mem_events
  rw [mEvents, Set.mem_union, mGreen, mRed]
  have hmem : (pruneTuple nba s x dec i).domRank
      ∈ (pruneTuple nba s x dec i).green ∪ (pruneTuple nba s x dec i).red := by
    have h1 : (pruneTuple nba s x dec i).domRank
        ∈ pruneA ((mReloc nba s x).comps i).toPreSlice := by
      rw [show (pruneTuple nba s x dec i).domRank
          = (pruneA ((mReloc nba s x).comps i).toPreSlice).minD (2 * Fintype.card Q + 1)
          from prune_domRank' _]
      exact minD_mem_of_ne_nil hA
    exact (mem_pruneA ((mReloc nba s x).comps i).toPreSlice _).mp h1
  rcases hmem with hg | hr
  · left; rw [Set.mem_iUnion]; exact ⟨i, hg⟩
  · right; rw [Set.mem_iUnion]; exact ⟨i, hr⟩

/-- An event rank below `k` yields a priority at most `2k+2` (so it can never
    be the even min-i.o. witness `2r+2` with `r > k`). -/
lemma mPrio_le_two_mul_add_two_of_mem_events (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {r : ℕ} (h : r ∈ mEvents nba s x dec) :
    mPrio nba s x dec ≤ 2 * r + 2 := by
  have hk := dominantRank_le_of_mem_events nba s x dec h
  have hm : max 1 (dominantRank nba s x dec) ≤ max 1 r := max_le_max_left _ hk
  have hr : max 1 r ≤ r + 1 := by omega
  unfold mPrio
  dsimp only
  by_cases hg : dominantRank nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    omega
  · rw [ite_eq_right hg]
    omega

/-- The modular priority when `k` is not green: `2k+1` (odd). -/
lemma mPrio_eq_of_not_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : dominantRank nba s x dec ∉ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * dominantRank nba s x dec + 1 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_right h]

end MacroState


/-- Frequent existence over a finite index set yields a frequently-occurring
    index (finite pigeonhole, index version). -/
private lemma exists_frequently_of_frequently_exists_finset {ι : Type*} (s : Finset ι)
    {p : ι → ℕ → Prop} (h : ∃ᶠ n in atTop, ∃ i ∈ s, p i n) :
    ∃ i ∈ s, ∃ᶠ n in atTop, p i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨n, hn⟩ := h.exists
    simp at hn
  | insert a t _ ih =>
    have h' : ∃ᶠ n in atTop, p a n ∨ (∃ i ∈ t, p i n) :=
      h.mono fun n hn => by
        obtain ⟨i, hi, hpi⟩ := hn
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact Or.inl hpi
        · exact Or.inr ⟨i, hit, hpi⟩
    rcases Filter.frequently_or_distrib.mp h' with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hf⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hf⟩

/-- **The modular transition preserves `Qs`-nonemptiness**: any state of `s.Qs`
    has a successor (totality) which is tracked in the successor's tuples or
    buffer (`mTransition_tracks`). -/
lemma mTransition_Qs_nonempty (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h : s.Qs.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mTransition nba s x dec σs).Qs.Nonempty := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', htr⟩ := htotal q x
  have ht := mTransition_tracks nba s x dec σs hq htr
  by_cases hU : q' ∈ Relocate.U σ
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    exact ⟨q', Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, ht.1 j hj⟩)⟩
  · exact ⟨q', Set.mem_union_left _ (ht.2 hU)⟩

/-- **The modular run's `Qs` is always nonempty** (from the nonempty start set
    by the transition invariant). -/
theorem mRun_Qs_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ((mRun nba σs dec (mInit nba σ) w n).Qs).Nonempty := by
  intro n
  induction n with
  | zero =>
    have hinit : (mInit nba σ).Qs = nba.start := by
      ext q
      rw [MacroState.mem_Qs]
      constructor
      · rintro (hb | ⟨i, hi⟩)
        · exact hb.1
        · obtain ⟨k, hk⟩ := (MComponent.mem_Qt (c := (mInit nba σ).comps i)).mp hi
          simp only [MacroState.mInit] at hk
          exact hk.1
      · intro hq
        by_cases hU : q ∈ Relocate.U σ
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
          exact Or.inr ⟨i, (MComponent.mem_Qt (c := (mInit nba σ).comps i)).mpr
            ⟨⟨0, by simp only [MacroState.mInit]; omega⟩, by
              simp only [MacroState.mInit]
              exact ⟨hq, hi⟩⟩⟩
        · exact Or.inl ⟨hq, hU⟩
    change (mInit nba σ).Qs.Nonempty
    rw [hinit]
    exact hne
  | succ n ih =>
    rw [MacroState.mRun_succ]
    exact mTransition_Qs_nonempty nba _ (w n) dec σs ih htotal

/-- **Soundness-analysis reduction:** under SCC preservation, `SoundnessCondition` reduces
    to the event conjunct (the accepting run supplies tracking via
    `mRun_final_tuple`).  This isolates `Accepts nba w → ∃ i N, SoundnessCondition` to
    producing the `dominantRank`/`mGreen` event facts. -/
lemma soundnessCondition_of_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ)
    (haccept : ωAcceptor.Accepts nba w)
    (hevent : ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)) :
    ∃ i : Fin σ.m, ∃ N : ℕ, SoundnessCondition nba σ dec σs w i N := by
  obtain ⟨N, i, htrack⟩ := mRun_final_tuple nba σ σs dec hSCC
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n)
  exact ⟨i, N, ⟨⟨Soundness.acceptingRun nba w haccept,
    Soundness.acceptingRun_start nba w haccept,
    fun n => Soundness.acceptingRun_trans nba w haccept n,
    Soundness.acceptingRun_inf_accept nba w haccept, htrack⟩, hevent⟩⟩

/-- **Event-conjunct, first half:** the modular dominating-rank sequence has an
    eventual lower bound `k < rankBound` that it attains infinitely often
    (`exists_smallest_io_of_bounded` on the bounded `dominantRank` sequence). -/
lemma exists_dominantRank_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) := by
  have hlt : ∀ n, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec < rankBound Q σ :=
    fun n => Nat.lt_succ_of_le (dominantRank_run_le nba σ σs dec w n)
  obtain ⟨k, hdom, hhits⟩ := LeanNbadet.Determinize.Soundness.exists_smallest_io_of_bounded
    (fun n => dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) (rankBound Q σ) hlt
  refine ⟨k, ?_, (Filter.eventually_atTop).2 hdom, (Filter.frequently_atTop).2 hhits⟩
  obtain ⟨N, hN⟩ := hdom
  exact lt_of_le_of_lt (hN N le_rfl) (hlt N)

/-- **Event conjunct from eventual non-redness.**  Given that the minimum event
    `dominantRank` is eventually not red and the event set is nonempty at its `k`-hits,
    the whole event conjunct follows from `exists_dominantRank_event` and
    `mem_mGreen_of_dominantRank_eq`.  Event nonemptiness is needed only at hits. -/
lemma hEvent_of_eventually_not_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (k : ℕ)
    (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hhits : ∃ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k)
    (hnred : ∀ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hev : ∀ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) := by
  refine ⟨k, hklt, hdom, hhits, ?_⟩
  refine (hnred.and hev).mono ?_
  rintro n ⟨hnr, hnev⟩ hmk
  exact mem_mGreen_of_dominantRank_eq nba σ _ (w n) dec hmk (hmk ▸ (hnr hmk)) (hnev hmk)

/-- If the emitted priority is `2r+2`, the dominating rank is exactly `r`
    (and green). -/
lemma dominantRank_eq_of_mPrio_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : mPrio nba s x dec = 2 * r + 2) :
    dominantRank nba s x dec = r ∧ dominantRank nba s x dec ∈ mGreen nba s x dec := by
  have heven : Even (mPrio nba s x dec) := ⟨r + 1, by omega⟩
  have hg := (mPrio_even_iff nba s x dec).mp heven
  have h2 := mPrio_eq_of_green nba s x dec hg
  exact ⟨by omega, hg⟩

/-- **Completeness analysis, parity part**: if the modular DPA accepts `w`,
    then the even min-i.o. priority is `2r+2` where the dominating rank `r`
    is globally green infinitely often, and every smaller priority occurs only
    finitely often. -/
theorem exists_green_frequently_of_accepts (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) [Fintype Q] (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (mDPA nba σ dec σs) w) :
    ∃ r : ℕ,
      (∃ᶠ n in atTop,
        dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
        dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
          ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) := by
  obtain ⟨e, heven, hefreq, hemin⟩ := hacc
  obtain ⟨R, hR⟩ := heven
  have hRpos : 0 < R := by
    obtain ⟨n, hnprio⟩ := hefreq.exists
    have hpos : 0 < (mDPA nba σ dec σs).prioSeq w n := by
      rw [MacroState.mDPA_prioSeq]
      exact mPrio_pos nba _ (w n) dec
    omega
  let r := R - 1
  have hprio_eq : 2 * r + 2 = 2 * R := by omega
  have hfreq : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2 := by
    apply hefreq.mono
    intro n hn
    rw [MacroState.mDPA_prioSeq] at hn
    omega
  refine ⟨r, ?_, ?_⟩
  · apply hfreq.mono
    intro n hn
    exact dominantRank_eq_of_mPrio_eq nba σ _ (w n) dec hn
  · intro p hp hf
    apply hemin p (by omega)
    apply hf.mono
    intro n hn
    rwa [← MacroState.mDPA_prioSeq] at hn

/-- If the dominating rank `r` is globally green infinitely often, one tuple
    carries it as a green rank infinitely often (finitely many tuples). -/
lemma exists_tuple_green_frequently (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {r : ℕ}
    (h : ∃ᶠ n in atTop,
      r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) :
    ∃ i : Fin σ.m, ∃ᶠ n in atTop,
      r ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
  have h' : ∃ᶠ n in atTop, ∃ i ∈ (Finset.univ : Finset (Fin σ.m)),
      r ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green :=
    h.mono fun n hn => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
      exact ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨i, _, hfreq⟩ := exists_frequently_of_frequently_exists_finset _ h'
  exact ⟨i, hfreq⟩

/-- **Soundness transfer** (one of the four Layer-2 obligations): eventual
    eventual-always-green dominating rank ⟹ the min-i.o. priority is even. -/
theorem accepts_of_soundnessCondition (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {N : ℕ}
    (h : SoundnessCondition nba σ dec σs w i N) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w := by
  obtain ⟨⟨u, _hstart, _hrun, _hacc, _htrack⟩, k, hk_lt, hdom, hhits, hgen⟩ := h
  refine ⟨2 * k + 2, ⟨k + 1, by omega⟩, ?_, ?_⟩
  · -- the even priority `2k+2` occurs infinitely often
    have hfreq2 : ∃ᶠ n in atTop,
        dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
          ∧ k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      (hhits.and_eventually hgen).mono (fun n hn => ⟨hn.1, hn.2 hn.1⟩)
    refine hfreq2.mono ?_
    rintro n ⟨hmeq, hg⟩
    rw [MacroState.mDPA_prioSeq,
      MacroState.mPrio_eq_of_green nba _ (w n) dec (hmeq ▸ hg), hmeq]
  · -- no smaller priority occurs infinitely often
    intro p hp hp_freq
    have hevent : ∀ᶠ n in atTop,
        (mDPA nba σ dec σs).prioSeq w n ≠ p := by
      refine (hdom.and hgen).mono ?_
      rintro n ⟨hdomn, hgenn⟩ hpeq
      rw [MacroState.mDPA_prioSeq] at hpeq
      by_cases hkg : dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
          ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      · rw [MacroState.mPrio_eq_of_green nba _ (w n) dec hkg] at hpeq
        omega
      · rw [MacroState.mPrio_eq_of_not_green nba _ (w n) dec hkg] at hpeq
        by_cases hmk : dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
        · rw [hmk] at hkg
          exact absurd (hgenn hmk) hkg
        · omega
    obtain ⟨n, hn1, hn2⟩ := (hp_freq.and_eventually hevent).exists
    exact hn2 hn1

/-- **General red stabilization (`0 < r`)** for obligation #3: for a fixed tuple
    `i`, if no priority below `2r` occurs infinitely often (`r > 0`), then the
    rank `r` is red only finitely often in tuple `i`. -/
lemma red_fin_of_no_smaller (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {r : ℕ} (_hrpos : 0 < r)
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∀ᶠ n in atTop,
      r ∉ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red := by
  classical
  have hno_small : ∀ s < r, ¬ ∃ᶠ n in atTop,
      s ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
    intro s hsr hf
    have hshort : ∃ᶠ n in atTop,
        mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec < 2 * r + 2 := by
      refine hf.mono ?_
      intro n hn
      have hle := mPrio_le_two_mul_add_two_of_mem_events nba
        (mRun nba σs dec (mInit nba σ) w n) (w n) dec hn
      omega
    have hge := Completeness.eventually_ge_of_no_iio
      (fun n => mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) (2 * r + 2) hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop,
      ∀ s, s ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec → r ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) →
        ∀ᶠ n in atTop,
          ∀ s < m, s ∉ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop,
            m ∉ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key r hno_small).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      r ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 1 := by
    refine (hfreq.and_eventually hno_active).mono ?_
    intro n hn
    obtain ⟨hred, hna⟩ := hn
    have hmem : r ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [mEvents, Set.mem_union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩)
    have hmkeq : dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r := by
      unfold dominantRank
      rw [dite_eq_left (show (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n)
          dec).Nonempty from ⟨r, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨r, hmem⟩ (fun b hb => hna b hb))
    have hnotg : dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [hmkeq]
      intro hg
      rw [mGreen, Set.mem_iUnion] at hg
      obtain ⟨j, hj⟩ := hg
      by_cases hji : j = i
      · rw [hji] at hj
        exact pruneTuple_not_mem_green_of_mem_red nba
          (mRun nba σs dec (mInit nba σ) w n) (w n) dec i hred hj
      · exact pruneTuple_not_green_of_red_of_ne nba
          (mRun nba σs dec (mInit nba σ) w n) (w n) dec (Ne.symm hji) hred hj
    rw [mPrio_eq_of_not_green nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec hnotg, hmkeq]
  exact hno (2 * r + 1) (by omega) hodd

/-- **General obligation #3, green-witness case `0 < r`**: if the even min-i.o.
    rank `r` is green infinitely often and no smaller priority occurs i.o.,
    then `CompletenessCondition` holds for a tuple `i` (chosen by finite pigeonhole) and
    `r`.  The `r = 0` case is handled separately (rank-0 non-increasingness). -/
theorem completenessCondition_of_green_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype
    Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {r : ℕ} (hrpos : 0 < r)
    (hgreen_io : ∃ᶠ n in atTop,
      dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
      r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ i : Fin σ.m, ∃ j : ℕ, CompletenessCondition nba σ dec σs w i j r := by
  classical
  have hfreq : ∃ᶠ n in atTop, ∃ i : Fin σ.m,
      r ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
    refine hgreen_io.mono ?_
    rintro n ⟨-, hg⟩
    rw [mGreen, Set.mem_iUnion] at hg
    exact hg
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreq
  have hr_lt : r < rankBound Q σ := by
    obtain ⟨n, hn⟩ := hgreen_io.exists
    have hle := dominantRank_run_le nba σ σs dec w n
    rw [hn.1] at hle
    have hb : rankBound Q σ
        = 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hred := red_fin_of_no_smaller nba σ σs dec w (i := i) hrpos hno
  have hprio : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2 := by
    refine hgreen_io.mono ?_
    rintro n ⟨hmeq, hg⟩
    rw [mPrio_eq_of_green nba _ (w n) dec (hmeq ▸ hg), hmeq]
  have hQs := mRun_Qs_nonempty nba σ σs dec w hne htotal
  exact ⟨i, 0, hr_lt, fun n _ => hQs n, hred, hi, hprio, hno⟩

/-- **General obligation #3, green-witness case `r = 0`**: if rank `0` is green
    in tuple `i` infinitely often (with `dominantRank = 0`) and rank `0` is red in tuple
    `i` only finitely often, then `CompletenessCondition` holds for `i`, `r = 0`.  The
    red-finite hypothesis is the part not derivable from DPA acceptance alone
    (see the PLAN note); it is supplied by the settled-tuple argument. -/
theorem completenessCondition_of_green_zero_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup
    Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (i : Fin σ.m)
    (hgreen_i : ∃ᶠ n in atTop,
      dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
      0 ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green)
    (hred : ∀ᶠ n in atTop,
      0 ∉ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red)
    (hno0 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ j : ℕ, CompletenessCondition nba σ dec σs w i j 0 := by
  classical
  have hr_lt : 0 < rankBound Q σ := by
    obtain ⟨n, hn⟩ := hgreen_i.exists
    have hle := dominantRank_run_le nba σ σs dec w n
    rw [hn.1] at hle
    have hb : rankBound Q σ
        = 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hQs := mRun_Qs_nonempty nba σ σs dec w hne htotal
  have hgreen' : ∃ᶠ n in atTop,
      0 ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green :=
    hgreen_i.mono (fun _ hn => hn.2)
  have hprio : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * 0 + 2 := by
    refine hgreen_i.mono ?_
    rintro n ⟨hmk, hg⟩
    have hmg : dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [hmk]; exact Set.mem_iUnion.mpr ⟨i, hg⟩
    rw [mPrio_eq_of_green nba _ (w n) dec hmg, hmk]
  exact ⟨0, hr_lt, fun n _ => hQs n, hred, hgreen', hprio, hno0⟩

/-- **Obligation #3 (completeness analysis), fully packaged:** if the modular
    DPA accepts `w`, then `CompletenessCondition` holds for some tuple, rank and time —
    *given* the `r = 0` red-finiteness hypothesis `hzero_red` (for any tuple in
    which rank `0` is green i.o., rank `0` is red only finitely often; supplied
    by the settled-tuple argument).  For `r > 0` the red-finiteness is proven
    (`completenessCondition_of_green_pos`), so only the `r = 0` fact is assumed. -/
theorem completenessCondition_of_accepts_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hzero_red : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) :
    ∃ i : Fin σ.m, ∃ j r : ℕ, CompletenessCondition nba σ dec σs w i j r := by
  classical
  obtain ⟨r, hgreen_io, hno⟩ := exists_green_frequently_of_accepts nba σ σs dec w hacc
  rcases Nat.eq_zero_or_pos r with hr | hrpos
  · subst hr
    have hgreen0 : ∃ᶠ n in atTop,
        0 ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      hgreen_io.mono (fun _ hn => hn.1 ▸ hn.2)
    obtain ⟨i, hgi⟩ := exists_tuple_green_frequently nba σ σs dec w hgreen0
    have hri := hzero_red i hgi
    have hgi' : ∃ᶠ n in atTop,
        dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
        0 ∈ (pruneTuple nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
      refine hgi.mono ?_
      intro n hg
      refine ⟨?_, hg⟩
      have hmem : 0 ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
        rw [mEvents, Set.mem_union]
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
      unfold dominantRank
      rw [dite_eq_left (show (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n)
        dec).Nonempty from ⟨0, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
    obtain ⟨j, hT⟩ :=
      completenessCondition_of_green_zero_of_settled nba σ σs dec w hne htotal i hgi' hri
        (by simpa using hno)
    exact ⟨i, j, 0, hT⟩
  · have hgreen_io' : ∃ᶠ n in atTop,
        dominantRank nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
        r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      hgreen_io.mono (fun _ hn => ⟨hn.1, hn.1 ▸ hn.2⟩)
    obtain ⟨i, j, hT⟩ :=
      completenessCondition_of_green_pos nba σ σs dec w hne htotal hrpos hgreen_io' hno
    exact ⟨i, j, r, hT⟩

/-- **The capstone** (thesis modular correctness theorem, opt:273–276): the modular DPA accepts
    exactly the NBA's words, *given* the four Layer-3 obligations
    (`hSoundAnalysis`, `hSoundTransfer`, `hCompleteAnalysis`,
    `hCompleteTransfer`). -/
theorem modular_complete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w → ∃ i : Fin σ.m, ∃ N : ℕ,
      SoundnessCondition nba σ dec σs w i N)
    (hSoundTransfer : ∀ (i : Fin σ.m) (N : ℕ), SoundnessCondition nba σ dec σs w i N →
      ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, CompletenessCondition nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      CompletenessCondition nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · intro hacc
    obtain ⟨i, j, r, hT⟩ := hCompleteAnalysis hacc
    exact hCompleteTransfer i j r hT
  · intro hacc
    obtain ⟨i, N, hS⟩ := hSoundAnalysis hacc
    exact hSoundTransfer i N hS

section

variable [Fintype Q]

end

/-- **Existence of the rank-`r` successor position**: a rank-`r` entry of the
pruned slice yields a `finalComp` position of rank `r`, provided `r ≤ dominantRank`
(the merge threshold) and `r` is frozen (`rankShift … r = r`). -/
lemma finalComp_exists_rank_of_slice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length) {r : ℕ}
    (hk_le : r ≤ dominantRank nba s x dec)
    (hfrozen : rankShift (allRanks nba s x dec σs) r = r)
    (sl : Fin (pruneTuple nba s x dec i).slice.length)
    (hsl : ((pruneTuple nba s x dec i).slice.get sl).r = r) :
    ∃ p : Fin (finalComp nba s x dec σs i).arity,
      ((finalComp nba s x dec σs i).rank p).val = r := by
  classical
  let sp := σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
    (mGreen nba s x dec) hm
  have hsl' : ((pruneTuple nba s x dec i).slice[sl.val]'sl.isLt).r = r := by
    have h := hsl; rw [List.get_eq_getElem] at h; exact h
  have hmerged : (mergedEntry (pruneTuple nba s x dec i).slice sp
      ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩).r = r :=
    mergedEntry_rank_eq_of_member sp hk_le sl hsl'
  have hgK_lt : (sp.grp sl : ℕ) < (finalComp nba s x dec σs i).arity := by
    rw [show (finalComp nba s x dec σs i).arity
        = (mergedSlices nba s x dec σs i).length from rfl,
      mergedSlices_pos nba s x dec σs i hm, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax sl)
  refine ⟨⟨sp.grp sl, hgK_lt⟩, ?_⟩
  have hraw : ((mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r := by
    have hms := mergedSlices_pos nba s x dec σs i hm
    have hget : (mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩
        = mergedEntry (pruneTuple nba s x dec i).slice sp
            ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩ := by
      rw [List.get_of_eq hms, List.get_eq_getElem]
      exact mergeSlice_getElem sp (j := ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩)
        (by rw [mergeSlice_length]; exact Nat.lt_succ_of_le (sp.grp_le_grpMax sl))
    rw [hget]; exact hmerged
  change rankShift (allRanks nba s x dec σs)
    ((mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r
  rw [hraw, hfrozen]

/-- **Every current component rank reappears in the next step's relocated
pre-slice.**  Each component slot spawns a right child inheriting its rank
(`mStep_rightChild_rank`), so the rank is present before `prune`.  This is the
"smaller ranks are all still there" pool used to show the important rank is
`≤ poolSize` and renormalization fixes it (thesis: the minimum event rank is
stable). -/
lemma mem_reloc_preSlice_of_comp_rank (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
  classical
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  rw [mReloc_toPreSlice, List.map_append]
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩),
    List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
  change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = ((s.comps i).rank j).val
  rw [List.get_eq_getElem, hrank]

/-- **Existence persists across a step:** if rank `r` is a component rank at
state `s` and `r` is not red at the step (`r ∉ red_i`), then rank `r` is again a
component rank of `finalComp` (the successor component), using `r ≤ dominantRank` and
frozenness.  (The right child inherits the rank `r`; `r ∉ red` keeps it in the
pruned slice.) -/
lemma exists_comp_rank_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (pruneTuple nba s x dec i).red)
    (hk_le : r ≤ dominantRank nba s x dec)
    (hfrozen : rankShift (allRanks nba s x dec σs) r = r) :
    ∃ p : Fin (finalComp nba s x dec σs i).arity,
      ((finalComp nba s x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  have hreloc : r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
    rw [mReloc_toPreSlice, List.map_append]
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩),
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
    change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = r
    rw [List.get_eq_getElem, hrank, hj]
  have hsl_mem := not_red_mem_slice_of_rank nba σ s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (pruneTuple nba s x dec i).slice.length := ⟨sl, hsl_idx⟩
  have hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((pruneTuple nba s x dec i).slice.get slF).r = r := by
    change ((pruneTuple nba s x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact finalComp_exists_rank_of_slice nba σ σs dec s x i hm hk_le hfrozen slF hsl_r

/-- **Offset covering:** every `q < totalArity` is `offset i + j` for a position
`j` in tuple `i`. -/
lemma offset_cover {s : MacroState Q σ} {q : ℕ} (hq : q < s.totalArity) :
    ∃ (i : Fin σ.m) (j : Fin (s.comps i).arity), s.offset i + (j : ℕ) = q := by
  have aux : ∀ (n : ℕ) (hn : n ≤ σ.m), ∀ q, q < s.offsetNat n hn →
      ∃ (i : Fin σ.m) (_ : (i : ℕ) < n) (j : Fin (s.comps i).arity),
        s.offset i + (j : ℕ) = q := by
    intro n
    induction n with
    | zero =>
      intro hn q hq
      simp only [MacroState.offsetNat_zero] at hq
      exact absurd hq (Nat.not_lt_zero q)
    | succ n ih =>
      intro hn q hq
      rw [MacroState.offsetNat_succ] at hq
      set O := s.offsetNat n (Nat.le_of_succ_le hn) with hO
      set A := (s.comps ⟨n, Nat.lt_of_succ_le hn⟩).arity with hA
      by_cases hqn : q < O
      · obtain ⟨i, hin, j, h⟩ := ih (Nat.le_of_succ_le hn) q (hO ▸ hqn)
        exact ⟨i, Nat.lt_succ_of_lt hin, j, h⟩
      · have hqn' : O ≤ q := not_lt.mp hqn
        have harm : q - O < A := by omega
        refine ⟨⟨n, Nat.lt_of_succ_le hn⟩, Nat.lt_succ_self n, ⟨q - O, harm⟩, ?_⟩
        have hoff : s.offset ⟨n, Nat.lt_of_succ_le hn⟩ = O := by
          rw [MacroState.offset, hO]
        rw [hoff]
        change O + (q - O) = q
        omega
  obtain ⟨i, -, j, h⟩ := aux σ.m le_rfl q (by simpa [MacroState.totalArity] using hq)
  exact ⟨i, j, h⟩

/-- **Every rank below `stepPool + σ.m` occurs in the relocated pre-slice.** Old
component ranks (`< poolSize`), fresh left-child ranks (`< stepPool`), and the
`S_new` ranks (`< stepPool + σ.m`) together cover `0 … stepPool+σ.m-1`. -/
lemma mReloc_preSlice_rank_mem [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) {v : ℕ}
    (hv : v < (runMacroState nba σ σs w n).stepPool + σ.m) :
    ∃ i : Fin σ.m, v ∈ ((mReloc nba (runMacroState nba σ σs w n) (w n)).comps i).toPreSlice.map
      (·.r) := by
  classical
  let s := runMacroState nba σ σs w n
  let x := w n
  rcases Nat.lt_or_ge v s.poolSize with hvold | hvnew
  · obtain ⟨i, j, hj⟩ := comps_rank_dense nba σ σs w hn (n := n) hvold
    refine ⟨i, ?_⟩
    have h := mem_reloc_preSlice_of_comp_rank (nba := nba) (σ := σ) s x i j
    rw [hj] at h
    simpa only [s, x] using h
  · have hvq : s.poolSize + (v - s.poolSize) = v := by
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvnew
    rcases Nat.lt_or_ge v s.stepPool with hvfresh | hvsnew
    · obtain ⟨i, j, hoff⟩ := offset_cover (s := s) (q := v - s.poolSize) (by
        rw [Nat.sub_lt_iff_lt_add hvnew]
        have hsp : s.stepPool = s.poolSize + s.totalArity := rfl
        exact Nat.add_comm s.poolSize s.totalArity ▸ (hsp ▸ hvfresh))
      obtain ⟨hpos, hrank⟩ := mStep_leftChild_rank nba σ s x i j
      refine ⟨i, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      left
      have hsr : (((mStep nba s x).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩).r
          = v := by
        rw [List.get_eq_getElem, hrank]
        calc s.poolSize + s.offset i + (j : ℕ)
            = s.poolSize + (s.offset i + (j : ℕ)) := by omega
          _ = s.poolSize + (v - s.poolSize) := by rw [hoff]
          _ = v := hvq
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨_, List.get_mem _
            ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩,
          rfl⟩, ?_⟩
      simpa using hsr
    · have hi : v - s.stepPool < σ.m := by
        rw [Nat.sub_lt_iff_lt_add hvsnew]
        exact Nat.add_comm s.stepPool σ.m ▸ hv
      refine ⟨⟨v - s.stepPool, hi⟩, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      right
      refine List.mem_map.mpr ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      change s.stepPool + (v - s.stepPool) = v
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvsnew

/-- **Density of `allRanks` below `r` from "no event below `r`"** (the
stabilization argument): if `r ≤ dominantRank` and no rank `< r` is an event, then every
`v < r` is a present global rank.  Unlike `allRanks_dense_below_k` this needs no
`r ≤ poolSize` hypothesis (fresh and `S_new` ranks are covered by
`mReloc_preSlice_rank_mem`). -/
lemma allRanks_dense_below_of_no_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n r : ℕ}
    (hn : 0 < n) (hrB : r < (runMacroState nba σ σs w n).stepPool + σ.m)
    (hk_le : r ≤ dominantRank nba (runMacroState nba σ σs w n) (w n) (ambientDec Q))
    (hno : ∀ v < r, v ∉ mEvents nba (runMacroState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < r, v ∈ allRanks nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) σs := by
  intro v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let s : MacroState Q σ := runMacroState nba σ σs w (m + 1)
  let x : Symbol := w (m + 1)
  have hvr : v < s.stepPool + σ.m := lt_trans hv (by simpa only [s] using hrB)
  obtain ⟨i, hmem⟩ := mReloc_preSlice_rank_mem nba σ σs w (n := m + 1) (by omega) (v := v)
    (by simpa only [s, x] using hvr)
  have hvred : v ∉ (pruneTuple nba s x (ambientDec Q) i).red := by
    intro hred
    exact (hno v hv) (Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩))
  have hsl : v ∈ (pruneTuple nba s x (ambientDec Q) i).slice.map (·.r) :=
    not_red_mem_slice_of_rank nba σ s x (ambientDec Q) i hmem hvred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  obtain ⟨sl, hsl_slice, hsl_e⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (pruneTuple nba s x (ambientDec Q) i).slice.length := ⟨sl, hsl_slice⟩
  have hsl_r : ((pruneTuple nba s x (ambientDec Q) i).slice[sl]'hsl_slice).r = v := by
    rw [hsl_e]; exact her
  have hpos : 0 < (pruneTuple nba s x (ambientDec Q) i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg := σs.choose (pruneTuple nba s x (ambientDec Q) i).slice (dominantRank nba s x (ambientDec
      Q))
    (mGreen nba s x (ambientDec Q)) hpos
  have hvk : v < dominantRank nba s x (ambientDec Q) := lt_of_lt_of_le hv (by simpa only [s, x]
      using hk_le)
  have hmerged : (mergedEntry (pruneTuple nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := slF) σg hsl_r hvk
  have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
  have hmm : v ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r) := by
    rw [hms]
    refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
    rw [mergeSlice_eq]
    exact List.mem_ofFn.mpr ⟨⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩, rfl⟩
  rw [allRanks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmm⟩

/-- **The important rank is stabilized:** if `r ≤ dominantRank` and no rank `< r` is an
event, then the global renumbering fixes `r` (`rankShift (allRanks) r = r`). -/
lemma rankShift_allRanks_eq_of_no_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n r : ℕ}
    (hn : 0 < n) (hrB : r < (runMacroState nba σ σs w n).stepPool + σ.m)
    (hk_le : r ≤ dominantRank nba (runMacroState nba σ σs w n) (w n) (ambientDec Q))
    (hno : ∀ v < r, v ∉ mEvents nba (runMacroState nba σ σs w n) (w n) (ambientDec Q)) :
    rankShift (allRanks nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) σs) r = r :=
  rankShift_allRanks_eq_of_density nba _ (w n) (ambientDec Q) σs
    (allRanks_dense_below_of_no_events nba σ σs w hn hrB hk_le hno)

end LeanNbadet.Determinize
