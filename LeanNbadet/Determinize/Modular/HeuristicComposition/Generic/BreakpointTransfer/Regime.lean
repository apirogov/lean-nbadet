/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.BreakpointTransfer.Core

/-!
# Breakpoint transfer: unmarked-run regime and final transfer

Marked-edge analysis, the unmarked-run regime, and the final
`TailCompleteFam` transfer for breakpoint tuples.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

/-- **Every same-tuple run-DAG edge of an all-accepting breakpoint tuple is
marked:** its states are tracked by the tuple at the next time, hence lie in
the accepting responsibility set. -/
lemma heuristicBreakpointDagMarkedXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m)
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (j : ℕ) (hj : j < ((heuristicRun nba dec σs w t).comps i).arity)
    (j' : ℕ) (hj' : j' < ((heuristicRun nba dec σs w (t + 1)).comps i).arity) :
    heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w t) (w t)
      i j hj i j' (by
        have h := hj'
        rwa [heuristicRun_succ, RawState.finalStepFam, RawState.finalStepOf] at h) := by
  intro q hq
  have hq' : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).sets
      ⟨j', by
        have h := hj'
        rwa [heuristicRun_succ, RawState.finalStepFam, RawState.finalStepOf] at h⟩ := hq.2
  have hQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt :=
    Set.mem_iUnion.mpr ⟨_, hq'⟩
  exact hacc (heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) hQt)

/-- **No positive-length unmarked run exists in an all-accepting breakpoint
tuple:** every edge is marked. -/
lemma heuristicBreakpointNotUnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t S : ℕ) (i : Fin (extSetup nba).m)
    (hacc : (extSetup nba).prt i ⊆ nba.accept) (p : ℕ → ℕ) (hS : 0 < S) :
    ¬ heuristicUnmarkedRun nba dec σs w t S i p := by
  rintro ⟨hp, -, hnm⟩
  exact hnm 0 hS
    (heuristicBreakpointDagMarkedXN nba dec σs w t i hacc (p 0) (hp 0 (by omega))
      (p 1) (hp 1 (by omega)))

/-- **König extraction from eventual nonemptiness of a breakpoint track set:**
an eventually nonempty all-accepting breakpoint tuple contains an infinite
tracked accepting run. -/
theorem heuristicBreakpointTrackedRunOfEventuallyNonempty [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {N : ℕ} (hne : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps i).Qt.Nonempty) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
      (∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt) ∧
      (∀ n ≥ N, u n ∈ nba.accept) := by
  have hstep : ∀ n ≥ N,
      ((heuristicRun nba dec σs w n).stepCompFam
        (heuristicFamily nba) nba (w n) i).Qt.Nonempty := by
    intro n hn
    obtain ⟨q, hq⟩ := hne n hn
    obtain ⟨q', htr⟩ := htotal q (w n)
    refine ⟨q', ?_⟩
    rw [heuristicStepCompQt_eq_image]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  exact heuristicBreakpointTrackedRunOfNoBreakpoints nba dec σs w i N hbrk hne hstep hacc


/-- **Breakpoint transfer from eventual track-set nonemptiness:** an
all-accepting breakpoint tuple that tracks states from some time on yields an
accepting NBA run. -/
theorem heuristicBreakpointAcceptsOfEventuallyNonempty [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {N : ℕ} (hne : ∀ n ≥ N, ((heuristicRun nba dec σs w n).comps i).Qt.Nonempty) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨u, hstart, hrun, -, huacc⟩ :=
    heuristicBreakpointTrackedRunOfEventuallyNonempty nba dec σs w i hbrk hacc htotal hne
  exact ⟨u, ⟨hstart, hrun⟩, (Filter.eventually_atTop.2 ⟨N, huacc⟩).frequently⟩




/-- **Green slice entry for the breakpoint rule:** a green rank of a
breakpoint tuple has a nonempty pruned-slice entry of that rank. -/
lemma heuristicBreakpointExistsSliceEntryOfGreen [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) {r : ℕ}
    (h : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e.r = r ∧ e.s.Nonempty := by
  rw [hbrk, acceptingBreakpointComponentRule] at h
  simp only [deterministicComponentRule, Set.mem_ofPred_eq] at h
  obtain ⟨e, he, her, q, hq, -⟩ := h
  exact ⟨e, he, her, ⟨q, hq⟩⟩

/-- **Breakpoint rank persistence:** a component rank `r` that is present, not
red, below the dominating rank, and frozen survives to the next component. -/
lemma heuristicBreakpointExistsCompRankSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i)) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨pk, hpk, -, hrank⟩ :=
    heuristicBreakpointRelocRightChildRankK nba s x i hbrk j
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    refine List.mem_map.mpr ⟨_, List.getElem_mem hpk, ?_⟩
    rw [hrank, hj]
  have hslice := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  have hmem : e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := he
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp hmem
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, hmem⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk_le hfrozen slF hsl_r

/-- **Breakpoint transfer from a rank regime:** if the all-accepting breakpoint
tuple has a component rank `r` at every step of a tail (as captured by the
family regime), then the DPA accepts the word only if the NBA does. -/
theorem heuristicBreakpointAcceptsOfRegime [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) {r : ℕ}
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hreg : ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨t0, hreg⟩ := hreg
  refine heuristicBreakpointAcceptsOfEventuallyNonempty nba dec σs w i hbrk hacc htotal
    (N := t0 + 1) ?_
  intro n hn
  obtain ⟨-, -, -, -, -, hex, -⟩ := hreg n (by omega)
  obtain ⟨p, -⟩ := hex
  have hset : (((heuristicRun nba dec σs w n).comps i).sets p).Nonempty :=
    heuristicRunCompsSetsNonempty nba dec σs w n (by omega) i p
  obtain ⟨q, hq⟩ := hset
  exact ⟨q, Set.mem_iUnion.mpr ⟨p, hq⟩⟩




/-- **Old-rank breakpoint regime.** If the important rank `r` of a breakpoint
tuple is an old component rank at arbitrarily late green steps, then the
family regime holds from some time on.  Fresh restart ranks are excluded by
the hypothesis; the hypothesis is discharged separately (normalized-cut
analysis). -/
theorem heuristicBreakpointRegimeOfTailCompleteFamOld [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hgreen_old : ∀ T : ℕ, ∃ n ≥ T,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ r < (heuristicRun nba dec σs w n).poolSize) :
    ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  obtain ⟨n0, hn0T, hg0, hlt0⟩ := hgreen_old T
  have hk_le0 : r ≤ (heuristicRun nba dec σs w n0).mKFam
      (heuristicFamily nba) nba (w n0) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ (hT' n0 hn0T).1
  have hno0 : ∀ v < r, v ∉ (heuristicRun nba dec σs w n0).eventsFam
      (heuristicFamily nba) nba (w n0) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hpoolEq0 : (heuristicRun nba dec σs w n0).poolSize
      = (heuristicRun nba dec σs w n0).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n0
  have hfrozen0 := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n0) dec σs
    hpoolEq0 (le_of_lt hlt0) hk_le0 hno0
  obtain ⟨e, he, her, -⟩ :=
    heuristicBreakpointExistsSliceEntryOfGreen nba _ (w n0) dec i hbrk hg0
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin ((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.length := ⟨sl, hsl_idx⟩
  have hm : 0 < ((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : (((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.get slF).r = r := by
    change (((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq, her]
  have hex_succ := heuristicFinalCompExistsRankOfSlice nba _ (w n0) dec σs i
    hm hk_le0 hfrozen0 slF hsl_r
  have hex0 : ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1)).comps i).rank p).val = r := by
    rw [heuristicRun_succ]
    exact hex_succ
  have hexAll : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1 + d)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1 + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex0
    | succ d hd =>
      have hge : T ≤ n0 + 1 + d := by omega
      have hstep := hT' (n0 + 1 + d) hge
      have hk_le : r ≤ (heuristicRun nba dec σs w (n0 + 1 + d)).mKFam
          (heuristicFamily nba) nba (w (n0 + 1 + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w (n0 + 1 + d)).eventsFam
          (heuristicFamily nba) nba (w (n0 + 1 + d)) dec := by
        intro v hv hmem
        have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
        omega
      have hd' := hd
      obtain ⟨p, hp⟩ := hd'
      have hk_pool : r ≤ (heuristicRun nba dec σs w (n0 + 1 + d)).poolSize := by
        rw [← hp]
        exact le_of_lt (((heuristicRun nba dec σs w (n0 + 1 + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w (n0 + 1 + d)).poolSize
          = (heuristicRun nba dec σs w (n0 + 1 + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (n0 + 1 + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w (n0 + 1 + d)) dec σs
        hpoolEq hk_pool hk_le hno
      have hsucc := heuristicBreakpointExistsCompRankSucc nba _ (w (n0 + 1 + d)) dec σs i
        hbrk hd hstep.2 hk_le hfrozen
      rw [show n0 + 1 + (d + 1) = (n0 + 1 + d) + 1 from by omega, heuristicRun_succ]
      exact hsucc
  refine ⟨n0 + 1, ?_⟩
  intro n hn
  have hsum : n0 + 1 + (n - (n0 + 1)) = n := by omega
  have hexn : ∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = r := by
    rw [← hsum]
    exact hexAll (n - (n0 + 1))
  have hstep := hT' n (by omega)
  have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
  have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hexn' := hexn
  obtain ⟨p, hp⟩ := hexn'
  have hk_pool : r ≤ (heuristicRun nba dec σs w n).poolSize := by
    rw [← hp]
    exact le_of_lt (((heuristicRun nba dec σs w n).comps i).rank p).isLt
  have hpoolEq : (heuristicRun nba dec σs w n).poolSize
      = (heuristicRun nba dec σs w n).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
  have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n) dec σs
    hpoolEq hk_pool hk_le hno
  have hklt : r < (heuristicRun nba dec σs w n).stepPool + (i : ℕ) := by
    have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
    omega
  exact ⟨hk_le, hk_pool, hno, hstep.2, hfrozen, hexn, hklt⟩




/-- A state of a pruned-slice entry lies in the relocated component. -/
lemma heuristicPruneEntryMemRelocQt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    {e : PreEntry Q} (he : e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice)
    {q : Q} (hq : q ∈ e.s) :
    q ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  let c := s.relocCompFam (heuristicFamily nba) nba x i
  have he' : e ∈ (prune c.toPreSlice).slice := by
    simpa only [RawState.pruneCompFam, c] using he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he'
  have hsub := prune_slice_entry_s_subset c.toPreSlice (dec := dec) ⟨k, hk⟩
  have hqpre : q ∈ ⋃ j : Fin c.toPreSlice.length, (c.toPreSlice.get j).s := by
    refine hsub ?_
    rw [List.get_eq_getElem, hget]
    exact hq
  have hqQt : q ∈ c.Qt := by
    rw [← MacroState.toPreSlice_Qt]
    exact hqpre
  exact hqQt

/-- **Every old component rank of a breakpoint tuple is an event.**  The
right-child entry of rank `r` occurs in the relocated pre-slice, so `r` is
either red (removed) or green (a surviving nonempty set, all of whose states
lie in the accepting responsibility set). -/
lemma heuristicBreakpointEventOfCompRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r) :
    r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1
    ∨ r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).2 := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨pk, hpk, -, hrank⟩ := heuristicBreakpointRelocRightChildRankK nba s x i hbrk j
  have hreloc : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    refine List.mem_map.mpr ⟨_, List.getElem_mem hpk, ?_⟩
    rw [hrank, hj]
  by_cases hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red
  · exact Or.inr (by rwa [heuristicSignalRedEq nba i])
  refine Or.inl ?_
  have hslice := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  have hne : e.s.Nonempty := prune_keeps_nonempty _ (dec := dec) e he
  obtain ⟨q, hq⟩ := hne
  have hqreloc := heuristicPruneEntryMemRelocQt nba s x dec i he hq
  have hqacc := hacc (heuristicRelocCompQtSubsetPrt nba s x i hqreloc)
  rw [hbrk, acceptingBreakpointComponentRule]
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨e, he, her, q, hq, hqacc⟩

/-- **A green rank below the pool size is an old component rank** of the
breakpoint tuple. -/
lemma heuristicBreakpointOldRankOfGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hsp : s.poolSize ≤ s.stepPool) {r : ℕ}
    (hg : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1)
    (hpool : r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r := by
  obtain ⟨e, he, her, -⟩ := heuristicBreakpointExistsSliceEntryOfGreen nba s x dec i hbrk hg
  have hr : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  have hcomp := pruneCompFam_rank_origin (heuristicFamily nba) nba s x dec i hsp hr hpool
  obtain ⟨e', he', her'⟩ := List.mem_map.mp hcomp
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp he'
  exact ⟨j, by rw [← hj] at her'; exact her'⟩

/-- **Fresh green ranks descend to a bounded rank at the next step.**  If the
breakpoint tuple is empty and `r` is green, the next component is nonempty and
has a rank `K ≤ r`. -/
lemma heuristicBreakpointNextRankLeOfEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (h0 : (s.comps i).arity = 0) {r : ℕ}
    (hg : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    ∃ K ≤ r, ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val = K := by
  classical
  let p := heuristicFamily nba
  obtain ⟨e, he, her, -⟩ := heuristicBreakpointExistsSliceEntryOfGreen nba s x dec i hbrk hg
  have hcompQt : (s.comps i).Qt = ∅ := by
    by_contra hne
    have hpos := MComponent.arity_pos_of_Qt_nonempty (c := s.comps i)
      (Set.nonempty_iff_ne_empty.mpr hne)
    omega
  have hQt : (s.stepCompFam p nba x i).Qt = ∅ := by
    rw [heuristicStepCompQt_eq_image, hcompQt, LTS.setImage_empty]
  have hpre : (s.relocCompFam p nba x i).toPreSlice
      = [(⟨s.SnewFam p nba x i ∪ (s.stepStoreFam p nba x ∩ (extSetup nba).prt i),
          s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
    have h := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hmap : (s.stepCompFam p nba x i).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam p nba x i, e.r⟩ : PreEntry Q)) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_map,
        MComponent.toPreSlice_length,
        RawState.stepCompFam,
        RawState.stepCompOf, hbrk,
        acceptingBreakpointComponentRule]
      simp [MComponent.step, h0]
    rw [hmap] at h
    simpa using h
  have hlen_le : (s.pruneCompFam p nba x dec i).slice.length ≤ 1 := by
    rw [RawState.pruneCompFam, prune_slice_length_eq_filter, hpre]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hlen_pos : 0 < (s.pruneCompFam p nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hlen : (s.pruneCompFam p nba x dec i).slice.length = 1 := by omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  have hea : e = a := by
    rw [ha] at he
    simpa using he
  subst hea
  have hms : s.mergedFam p nba x dec σs i = [e] := by
    rw [RawState.mergedPosFam s p nba x dec σs i hlen_pos]
    rw [mergeSlice_transport ha]
    exact mergeSliceSingleton e _
  have har : 0 < (s.mergedFam p nba x dec σs i).length := by rw [hms]; simp
  refine ⟨rankShift (s.allRanksFam p nba x dec σs) e.r, ?_, ⟨0, by
    change 0 < (s.mergedFam p nba x dec σs i).length
    exact har⟩, ?_⟩
  · simpa only [her] using
      (rankShift_le_self_of_nodup (RawState.allRanksFam_nodup p nba s x dec σs) e.r)
  · change rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get ⟨0, har⟩).r
      = rankShift (s.allRanksFam p nba x dec σs) e.r
    have hget : (s.mergedFam p nba x dec σs i).get ⟨0, har⟩ = e := by
      rw [List.get_eq_getElem]
      have h2 := List.getElem_of_eq hms har
      simpa using h2
    rw [hget]


/-- **Regime from one old-rank witness.**  If `r` is a component rank of the
breakpoint tuple at `n0`, and from `n0` on the priority is at least
`2 * (r + 1)` and `r` is never red, then the family regime holds from `n0`. -/
lemma heuristicBreakpointRegimeFromExists [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (r n0 : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hT' : ∀ n ≥ n0,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec
      ∧ r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red)
    (hex : ∃ p : Fin ((heuristicRun nba dec σs w n0).comps i).arity,
      (((heuristicRun nba dec σs w n0).comps i).rank p).val = r) :
    ∀ n ≥ n0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hexAll : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w (n0 + d)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex
    | succ d hd =>
      have hd' := hd
      obtain ⟨p, hp⟩ := hd'
      have hstep := hT' (n0 + d) (by omega)
      have hk_le : r ≤ (heuristicRun nba dec σs w (n0 + d)).mKFam
          (heuristicFamily nba) nba (w (n0 + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w (n0 + d)).eventsFam
          (heuristicFamily nba) nba (w (n0 + d)) dec := by
        intro v hv hmem
        have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
        omega
      have hk_pool : r ≤ (heuristicRun nba dec σs w (n0 + d)).poolSize := by
        rw [← hp]
        exact le_of_lt (((heuristicRun nba dec σs w (n0 + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w (n0 + d)).poolSize
          = (heuristicRun nba dec σs w (n0 + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (n0 + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w (n0 + d)) dec σs
        hpoolEq hk_pool hk_le hno
      have hsucc := heuristicBreakpointExistsCompRankSucc nba _ (w (n0 + d)) dec σs i
        hbrk hd hstep.2 hk_le hfrozen
      rw [show n0 + (d + 1) = (n0 + d) + 1 from by omega, heuristicRun_succ]
      exact hsucc
  intro n hn
  have hsum : n0 + (n - n0) = n := by omega
  have hexn : ∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = r := by
    rw [← hsum]
    exact hexAll (n - n0)
  have hexn' := hexn
  obtain ⟨p, hp⟩ := hexn'
  have hstep := hT' n hn
  have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
  have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hk_pool : r ≤ (heuristicRun nba dec σs w n).poolSize := by
    rw [← hp]
    exact le_of_lt (((heuristicRun nba dec σs w n).comps i).rank p).isLt
  have hpoolEq : (heuristicRun nba dec σs w n).poolSize
      = (heuristicRun nba dec σs w n).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
  have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n) dec σs
    hpoolEq hk_pool hk_le hno
  have hklt : r < (heuristicRun nba dec σs w n).stepPool + (i : ℕ) := by
    have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
    omega
  exact ⟨hk_le, hk_pool, hno, hstep.2, hfrozen, hexn, hklt⟩

/-- The faithful priority is strictly below `2 * (v + 1)` when the dominating
rank is below `v`. -/
lemma heuristicPrioLtOfMKLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {v : ℕ}
    (hv : s.mKFam (heuristicFamily nba) nba x dec < v) :
    s.prioFamFaithful (heuristicFamily nba) nba x dec < 2 * (v + 1) := by
  unfold RawState.prioFamFaithful
  dsimp only
  split <;> omega

/-- A green or red rank of a tuple bounds the dominating rank from below. -/
lemma heuristicMKLeOfTupleEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {v : ℕ}
    (hv : v ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1
      ∨ v ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        (s.pruneCompFam (heuristicFamily nba) nba x dec i)).2) :
    s.mKFam (heuristicFamily nba) nba x dec ≤ v := by
  have hev : v ∈ s.eventsFam (heuristicFamily nba) nba x dec := by
    rw [RawState.eventsFam_eq, Set.mem_union]
    rcases hv with h | h
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)
  exact RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hev

/-- **The accepting-breakpoint completeness transfer.**  An all-accepting
breakpoint tuple with a `TailCompleteFam` witness yields an accepting NBA run,
with no old-rank side condition: at a minimal green witness either the old
rank is present, or the fresh next rank must be `r` itself (a smaller rank
would emit a smaller priority, contradicting the tail minimality). -/
theorem heuristicBreakpointTailCompleteTransferFam [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hacc : (extSetup nba).prt i ⊆ nba.accept)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ωAcceptor.Accepts nba w := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  have hwit : ∃ᶠ n in atTop,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ 2 * r + 2 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    hT.2.2.1.and_eventually hprio
  obtain ⟨n, ⟨hg, hge⟩, hnT⟩ := (hwit.and_eventually
    (Filter.eventually_atTop.2 ⟨T, fun m hm => hm⟩)).exists
  have hmk_le : (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec ≤ r :=
    heuristicMKLeOfTupleEvent nba _ (w n) dec i (Or.inl hg)
  have hmk : (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec = r := by
    by_contra hne
    have hlt : (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec < r := by omega
    have hlt' := heuristicPrioLtOfMKLt nba _ (w n) dec hlt
    omega
  by_cases har : 0 < ((heuristicRun nba dec σs w n).comps i).arity
  · have hk_lt := (((heuristicRun nba dec σs w n).comps i).rank ⟨0, har⟩).isLt
    have hev := heuristicBreakpointEventOfCompRank nba _ (w n) dec i hbrk hacc
      ⟨⟨0, har⟩, rfl⟩
    have hmk_le_k := heuristicMKLeOfTupleEvent nba _ (w n) dec i hev
    rw [hmk] at hmk_le_k
    have hr_pool : r < (heuristicRun nba dec σs w n).poolSize := by omega
    have hsp : (heuristicRun nba dec σs w n).poolSize
        ≤ (heuristicRun nba dec σs w n).stepPool := by
      have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
      omega
    have hexr := heuristicBreakpointOldRankOfGreen nba _ (w n) dec i hbrk hsp hg hr_pool
    have hreg := heuristicBreakpointRegimeFromExists nba dec σs w i r n hbrk
      (fun m hm => hT' m (by omega)) hexr
    exact heuristicBreakpointAcceptsOfRegime nba dec σs w i hbrk hacc htotal ⟨n, hreg⟩
  · have h0 : ((heuristicRun nba dec σs w n).comps i).arity = 0 := by omega
    obtain ⟨K, hKle, pK, hpK⟩ :=
      heuristicBreakpointNextRankLeOfEmpty nba _ (w n) dec σs i hbrk h0 hg
    have hexK : ∃ p : Fin ((heuristicRun nba dec σs w (n + 1)).comps i).arity,
        (((heuristicRun nba dec σs w (n + 1)).comps i).rank p).val = K := by
      rw [heuristicRun_succ]
      exact ⟨pK, hpK⟩
    by_cases hKr : K = r
    · rw [hKr] at hexK
      have hreg := heuristicBreakpointRegimeFromExists nba dec σs w i r (n + 1) hbrk
        (fun m hm => hT' m (by omega)) hexK
      exact heuristicBreakpointAcceptsOfRegime nba dec σs w i hbrk hacc htotal ⟨n + 1, hreg⟩
    · exfalso
      have hKlt : K < r := by omega
      have hexK' := hexK
      obtain ⟨pK', hpK'⟩ := hexK'
      have hev := heuristicBreakpointEventOfCompRank nba _ (w (n + 1)) dec i hbrk hacc
        ⟨pK', hpK'⟩
      have hmk_le_K := heuristicMKLeOfTupleEvent nba _ (w (n + 1)) dec i hev
      have hlt : (heuristicRun nba dec σs w (n + 1)).mKFam
          (heuristicFamily nba) nba (w (n + 1)) dec < r := by omega
      have hprio_lt := heuristicPrioLtOfMKLt nba _ (w (n + 1)) dec hlt
      have hge' := (hT' (n + 1) (by omega)).1
      omega










end LeanNbadet.Determinize.GenericHeuristic
