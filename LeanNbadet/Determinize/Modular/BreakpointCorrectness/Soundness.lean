/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure

/-!
# Breakpoint reach and soundness

Reachability and the accepting-breakpoint soundness layer, separated from the
relocation/tracking infrastructure and the final merge/priority assembly.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

namespace BreakpointSound

open Filter

variable {Q Symbol : Type*}

/-- Reachability truncates to earlier times. -/
lemma reachAt_truncate (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    {n m : ℕ} {q : Q} (h : BreakpointReach.ReachAt nba w m q) (hn : n ≤ m) :
    ∃ q', BreakpointReach.ReachAt nba w n q' := by
  obtain ⟨u, hu0, hustep, hum⟩ := h
  refine ⟨u n, u, hu0, ?_, rfl⟩
  intro k hk
  exact hustep k (lt_of_lt_of_le hk hn)

/-- If a reachable state occurs at arbitrarily late times, then every time has
    a reachable state (truncate a longer run prefix). -/
lemma reachable_nonempty_all (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (hfreq : ∃ᶠ m in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q) :
    ∀ n, ∃ q : Q, BreakpointReach.ReachAt nba w n q := by
  intro n
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨m, hm, q, hq⟩ := hfreq n
  exact reachAt_truncate nba w hq hm

/-- Infinitely many reachable times yield an infinite NBA run on the word. -/
lemma exists_infinite_run_of_frequently_reach [Finite Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol)
    (hfreq : ∃ᶠ m in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q) :
    ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
      ∀ n, nba.Tr (u n) (w n) (u (n + 1)) := by
  obtain ⟨f, hfS, hfR⟩ := konig_finite
    (fun n => {q : Q | BreakpointReach.ReachAt nba w n q})
    (fun n q q' => nba.Tr q (w n) q')
    (reachable_nonempty_all nba w hfreq)
    (fun n => Set.toFinite _)
    (by
      intro i q' hq'
      obtain ⟨u, hu0, hustep, hum⟩ := hq'
      refine ⟨u i, ?_, ?_⟩
      · exact ⟨u, hu0, fun k hk => hustep k (Nat.lt_of_lt_of_le hk (Nat.le_succ i)), rfl⟩
      · simpa [hum] using hustep i (Nat.lt_succ_self i))
  refine ⟨f, ?_, hfR⟩
  obtain ⟨u, hu0, _hustep, hum⟩ := hfS 0
  simpa [hum] using hu0

/-- **Soundness of the breakpoint DPA for an all-accepting NBA.**  If every NBA
    state is accepting, any infinite run is accepting, so it suffices to turn
    infinitely many DPA green events into infinitely many reachable states and
    apply König's lemma. -/
theorem breakpointDPA_sound_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ)
    (h : ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨e, heven, hinf, _hmin⟩ := h
  have hgreenfreq : ∃ᶠ n in atTop, (((RawState.runFam (acceptingBreakpointFamily σ A)
      nba dec σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).greenFam
        (acceptingBreakpointFamily σ A) nba (w n) dec)).Nonempty := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    obtain ⟨n, hn, hpn⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpn' : RawState.prioFamFaithful
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        (acceptingBreakpointFamily σ A) nba (w n) dec = e := by
      rw [← breakpointDPA_prioSeq]
      exact hpn
    have heven' : Even (RawState.prioFamFaithful
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        (acceptingBreakpointFamily σ A) nba (w n) dec) := by
      rw [hpn']
      exact heven
    exact Set.nonempty_of_mem
      ((RawState.even_prioFamFaithful_iff (acceptingBreakpointFamily σ A) nba
        (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
        (w n) dec).mp heven')
  have hreachfreq : ∃ᶠ n in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q :=
    hgreenfreq.mono (fun n hn => RawState.exists_reach_of_greenFam_run nba A dec σs w n hn)
  have hreachfreq' : ∃ᶠ m in atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q := by
    rw [Filter.frequently_atTop] at hreachfreq ⊢
    intro N
    obtain ⟨n, hn, q, hq⟩ := hreachfreq (N + 1)
    exact ⟨n + 1, by omega, q, hq⟩
  obtain ⟨u, hu0, hustep⟩ := exists_infinite_run_of_frequently_reach nba w hreachfreq'
  refine ⟨u, ⟨hu0, hustep⟩, ?_⟩
  exact Filter.Frequently.of_forall (fun n => by simp [hacc])


end BreakpointSound

/-- Two-head green form: if the first entry has positive rank and is nonempty,
    and the second entry is an empty rank-0 entry, then rank `0` is green. -/
lemma prune_zero_green_of_two_head (e0 e1 : PreEntry Q) (rest : PreSlice Q)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (he0 : e0.r ≠ 0) (h : e0.s.Nonempty ∨ e1.s.Nonempty)
    (he1r : e1.r = 0) (he1 : ¬ e1.s.Nonempty) :
    0 ∈ (prune (e0 :: e1 :: rest)).green := by
  have hnotred := prune_zero_not_red_of_two_head e0 e1 rest he0 h
  have hhat : 0 ∈ (pruneWalk (e0 :: e1 :: rest) none [] ⟨[], [], []⟩).imgAlphaHat := by
    simpa [he1r] using imgAlphaHat_mem_of_mem (e0 :: e1 :: rest) e1
      (List.mem_cons_of_mem _ (List.mem_cons_self))
  rw [green_iff_in_slice_and_ranksAtEmpty]
  constructor
  · by_contra hs
    exact hnotred ((red_iff _ 0).mpr ⟨hhat, hs⟩)
  · have hmem := ranksAtEmpty_mem_of_empty (e0 :: e1 :: rest) e1
      (List.mem_cons_of_mem _ (List.mem_cons_self)) he1
    simpa [he1r] using hmem

/-- Two-head green form using the first two positions of a list. -/
lemma prune_zero_green_of_get_two (ps : PreSlice Q) (h2 : 2 ≤ ps.length)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0r : (ps.get ⟨0, by omega⟩).r ≠ 0)
    (hne : (ps.get ⟨0, by omega⟩).s.Nonempty ∨ (ps.get ⟨1, by omega⟩).s.Nonempty)
    (h1r : (ps.get ⟨1, by omega⟩).r = 0)
    (h1empty : ¬ (ps.get ⟨1, by omega⟩).s.Nonempty) :
    0 ∈ (prune ps).green := by
  obtain ⟨e0, e1, rest, hps⟩ : ∃ e0 e1 rest, ps = e0 :: e1 :: rest := by
    cases ps with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b rest => exact ⟨a, b, rest, rfl⟩
  subst hps
  exact prune_zero_green_of_two_head e0 e1 rest (by simpa using h0r)
    (by simpa using hne) (by simpa using h1r) (by simpa using h1empty)

namespace MComponent

variable {poolSize : ℕ}

lemma stepSplit_zero (c : MComponent Q poolSize) (h : 0 < c.arity) :
    c.stepSplit ⟨0, by omega⟩ = (⟨0, h⟩, (0 : Fin 2)) := by
  simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat]

lemma stepSplit_one (c : MComponent Q poolSize) (h : 0 < c.arity) :
    c.stepSplit ⟨1, by omega⟩ = (⟨0, h⟩, (1 : Fin 2)) := by
  simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat]

end MComponent

/-- On a total all-accepting NBA, the stepped component's pruned pre-slice has
    rank 0 green whenever the first set is nonempty and has rank 0. -/
lemma step_prune_green_zero (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < c.arity)
    (hne : (c.sets ⟨0, har⟩).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    0 ∈ (prune (c.step nba x off poolSize' h).toPreSlice).green := by
  let s := c.step nba x off poolSize' h
  have h2 : 2 ≤ s.toPreSlice.length := by
    simp only [s, MComponent.toPreSlice_length, MComponent.step]
    omega
  apply prune_zero_green_of_get_two s.toPreSlice h2
  · -- first rank is the fresh positive rank
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_zero c har,
      Fin.val_zero, add_zero]
    have hpool : 0 < poolSize := by
      have := (c.rank ⟨0, har⟩).isLt
      omega
    simp only [ite_true]
    omega
  · -- first set is nonempty (left child of the leftmost set)
    left
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
      Fin.val_zero, ite_true]
    have hred := c.reducedSucc_zero_nonempty nba har x hne htotal
    simpa [MComponent.leftChild, hacc] using hred
  · -- second rank is the inherited rank 0
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_one c har]
    exact hr0
  · -- second set is the empty right child
    rw [List.get_eq_getElem, toPreSlice_getElem]
    simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_one c har]
    simp [MComponent.rightChild, hacc]
/-- If the first tuple set is nonempty and has rank 0, and the NBA is total and
    all-accepting, then rank 0 is green in the family signal of that tuple. -/
lemma greenFam_zero_of_first_rank_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    0 ∈ s.greenFam (acceptingBreakpointFamily σ A) nba x dec := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨q', htr⟩ := htotal q x
    have hqQt : q ∈ (s.comps i).Qt := Set.mem_iUnion.mpr ⟨⟨0, har⟩, hq⟩
    have := RawState.mem_stepCompFam_of_mem_comp nba s A x i hqQt htr
    exact Set.Nonempty.ne_empty ⟨q', this⟩
  have hgreenStep :
      0 ∈ (prune (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).toPreSlice).green := by
    simpa only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
      acceptingBreakpointComponentRule] using step_prune_green_zero nba (s.comps i) x (s.offset i)
      s.stepPool (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      hacc htotal har hne hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hgreenPrune : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).green := by
    rw [RawState.pruneCompFam, RawState.pruneCompOf_eq, hpre]
    exact hgreenStep
  have himg : 0 ∈ (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.map (·.r) :=
    (green_iff_in_slice_and_ranksAtEmpty _ 0).mp hgreenPrune |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp himg
  have hene : e.s.Nonempty := prune_keeps_nonempty _ e he
  obtain ⟨q, hq⟩ := hene
  have hqacc : q ∈ nba.accept := by rw [hacc]; exact Set.mem_univ q
  have hsig : 0 ∈ ((acceptingBreakpointComponentRule A).signals nba
      (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i)).1 := by
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
    exact ⟨e, he, her, q, hq, hqacc⟩
  rw [RawState.greenFam_eq]
  exact Set.mem_iUnion.mpr ⟨i, by simpa [acceptingBreakpointFamily_ruleOf] using hsig⟩


namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- If rank 0 is green, the faithful priority is exactly 2. -/
lemma prioFamFaithful_eq_two_of_green_zero (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h0green : 0 ∈ s.greenFam p nba x dec) :
    s.prioFamFaithful p nba x dec = 2 := by
  classical
  have h0ev : 0 ∈ s.eventsFam p nba x dec := by
    rw [eventsFam]
    exact Set.mem_union_left _ h0green
  have hne : (s.eventsFam p nba x dec).Nonempty := ⟨0, h0ev⟩
  have hk : s.mKFam p nba x dec = 0 := by
    unfold mKFam
    rw [dite_eq_left hne]
    exact le_antisymm (Nat.sInf_le h0ev) (Nat.zero_le _)
  unfold prioFamFaithful
  rw [hk]
  simp only [h0green, ite_true]

end RawState

namespace RawState

variable {σ : ModularSetup Q} [Fintype Q]

/-- Under the single-tuple all-accepting total invariant, the faithful priority
    at the state is exactly 2. -/
lemma prioFamFaithful_eq_two_of_first_rank_zero (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (A : Set Q) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    s.prioFamFaithful (acceptingBreakpointFamily σ A) nba x dec = 2 :=
  RawState.prioFamFaithful_eq_two_of_green_zero _ _ _ _ _
    (greenFam_zero_of_first_rank_zero nba s A x dec i hprt hacc htotal har hne hr0)

end RawState
/-- **Completeness reduction for the total all-accepting case.**  If the
    first-position invariant holds at every step, the priority is constantly
    `2`, hence the breakpoint DPA accepts. -/
theorem breakpointDPA_accepts_of_invariant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hInv : ∀ n, ∃ har : 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).sets
            ⟨0, har⟩).Nonempty ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).rank
            ⟨0, har⟩).val = 0) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  have hprio : ∀ n, (breakpointDPA nba σ A dec σs).prioSeq w n = 2 := by
    intro n
    obtain ⟨har, hne, hr0⟩ := hInv n
    rw [breakpointDPA_prioSeq]
    exact RawState.prioFamFaithful_eq_two_of_first_rank_zero nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec i hprt hacc htotal har hne hr0
  refine ⟨2, ⟨1, by omega⟩, ?_, ?_⟩
  · exact Filter.Frequently.of_forall hprio
  · intro p hp hf
    obtain ⟨n, hn⟩ := hf.exists
    rw [hprio n] at hn
    omega

/-- The first pruned slot of a two-head pre-slice is the first set itself, with
    consolidated rank `0`. -/
lemma prune_slice_head_two_head (e0 e1 : PreEntry Q) (rest : PreSlice Q)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (he0 : e0.s.Nonempty) (he1 : ¬ e1.s.Nonempty) (he1r : e1.r = 0)
    (hdisj : (e0 :: e1 :: rest).Pairwise (fun a b => Disjoint a.s b.s)) :
    ∃ h0 : 0 < (prune (e0 :: e1 :: rest)).slice.length,
      ((prune (e0 :: e1 :: rest)).slice[0]'h0).s = e0.s ∧
      ((prune (e0 :: e1 :: rest)).slice[0]'h0).r = 0 := by
  have hlen : 0 < (e0 :: e1 :: rest).length := by simp
  obtain ⟨a, ha, has, ha0⟩ :=
    prune_slice_getElem_of_nonempty (e0 :: e1 :: rest) 0 hlen he0
  obtain ⟨e', he', hes, her⟩ :=
    prune_absorb_empty_rank_le (e0 :: e1 :: rest) 0 1 e0 e1
      (by simp) (by simp) (by omega)
      (by intro i hi0 hi1 x hx; exfalso; omega)
      he0 he1
  have he'r : e'.r = 0 := by omega
  obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp he'
  have hset : ((prune (e0 :: e1 :: rest)).slice[a]'ha).s
      = ((prune (e0 :: e1 :: rest)).slice[b]'hb).s := by
    rw [has, hbe]
    exact hes.symm
  have hab : a = b := prune_slice_set_injective _ hdisj a b ha hb hset
  have ha0' : a = 0 := by simpa using ha0
  have hb0 : b = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [ha0'] using ha
  · simpa [ha0'] using has
  · have hbr : ((prune (e0 :: e1 :: rest)).slice[b]'hb).r = 0 := by
      rw [hbe]
      exact he'r
    simpa [hb0] using hbr

/-- The first merged entry is nonempty and has rank `0` when the first input
    entry is nonempty with rank `0`. -/
lemma mergeSlice_head (ps : PreSlice Q) {k : ℕ} (σ : MergeSpec ps k) (hne : 0 < ps.length)
    (h0ne : (ps[0]'hne).s.Nonempty) (h0r : (ps[0]'hne).r = 0) :
    ∃ h0 : 0 < (mergeSlice ps σ).length,
      ((mergeSlice ps σ)[0]'h0).s.Nonempty ∧ ((mergeSlice ps σ)[0]'h0).r = 0 := by
  have hgrp0 : σ.grp ⟨0, hne⟩ = 0 := σ.start0
  have hlen : 0 < (mergeSlice ps σ).length := by
    rw [mergeSlice_length]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := h0ne
    refine ⟨q, ?_⟩
    rw [mergeSlice_getElem σ ⟨0, by omega⟩ hlen]
    rw [mem_mergedEntry_s]
    exact ⟨⟨0, hne⟩, hgrp0, hq⟩
  · rw [mergeSlice_getElem σ ⟨0, by omega⟩ hlen]
    have hvK : (0:ℕ) ≤ k := Nat.zero_le k
    have := mergedEntry_rank_eq_of_member σ hvK ⟨0, hne⟩ h0r
    simpa [hgrp0] using this

/-- The identity merge strategy leaves the pruned slice unchanged. -/
lemma mergedFam_identity [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (hne : 0 < (s.pruneCompFam p nba x dec i).slice.length) :
    s.mergedFam p nba x dec (identityMergeStrategy Q) i
      = (s.pruneCompFam p nba x dec i).slice := by
  rw [RawState.mergedPosFam s p nba x dec (identityMergeStrategy Q) i hne]
  exact mergeSlice_identity hne

/-- The first final-tuple entry is nonempty with rank 0 if the first pruned
    entry is, under the identity merge strategy. -/
lemma finalCompCFam_head_identity [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    {h0 : 0 < (s.pruneCompFam p nba x dec i).slice.length}
    (hne : ((s.pruneCompFam p nba x dec i).slice[0]'h0).s.Nonempty)
    (hr : ((s.pruneCompFam p nba x dec i).slice[0]'h0).r = 0) :
    ∃ har : 0 < (s.finalCompCFam p nba x dec (identityMergeStrategy Q) i).arity,
      ((s.finalCompCFam p nba x dec (identityMergeStrategy Q) i).sets ⟨0, har⟩).Nonempty ∧
      ((s.finalCompCFam p nba x dec (identityMergeStrategy Q) i).rank ⟨0, har⟩).val = 0 := by
  have hmerged := mergedFam_identity p nba s x dec i h0
  have hlen : 0 < (s.mergedFam p nba x dec (identityMergeStrategy Q) i).length := by
    rw [hmerged]; exact h0
  refine ⟨by simp [RawState.finalCompCFam, RawState.finalCompCOf, hlen], ?_, ?_⟩
  · change ((s.mergedFam p nba x dec (identityMergeStrategy Q) i).get ⟨0, hlen⟩).s.Nonempty
    simpa [hmerged, List.get_eq_getElem] using hne
  · have hr0e : ((s.mergedFam p nba x dec (identityMergeStrategy Q) i)[0]'(by
        simp [hlen])).r = 0 := by
      simpa [hmerged] using hr
    simp [RawState.finalCompCFam, RawState.finalCompCOf, rankShift, hr0e,
      List.sum_ofFn]

/-- First-pruned-slot form of the two-head lemma, using the first two list
    positions. -/
lemma prune_slice_head_get_two (ps : PreSlice Q) (h2 : 2 ≤ ps.length)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0ne : (ps.get ⟨0, by omega⟩).s.Nonempty)
    (h1empty : ¬ (ps.get ⟨1, by omega⟩).s.Nonempty)
    (h1r : (ps.get ⟨1, by omega⟩).r = 0)
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    ∃ h0 : 0 < (prune ps).slice.length,
      ((prune ps).slice.get ⟨0, h0⟩).s = (ps.get ⟨0, by omega⟩).s ∧
      ((prune ps).slice.get ⟨0, h0⟩).r = 0 := by
  obtain ⟨e0, e1, rest, hps⟩ : ∃ e0 e1 rest, ps = e0 :: e1 :: rest := by
    cases ps with
    | nil => simp at h2
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b rest => exact ⟨a, b, rest, rfl⟩
  subst hps
  have h := prune_slice_head_two_head e0 e1 rest (by simpa using h0ne)
    (by simpa using h1empty) (by simpa using h1r) (by simpa using hdisj)
  simpa [List.get_eq_getElem] using h

/-- On a total all-accepting NBA, the first pruned entry of the step is the
    leftmost left child, nonempty, with consolidated rank `0`. -/
lemma step_prune_head (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < c.arity)
    (hne : (c.sets ⟨0, har⟩).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∃ h0 : 0 < (prune (c.step nba x off poolSize' h).toPreSlice).slice.length,
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).s.Nonempty ∧
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).r = 0 := by
  let s := c.step nba x off poolSize' h
  have h2 : 2 ≤ s.toPreSlice.length := by
    simp only [s, MComponent.toPreSlice_length, MComponent.step]
    omega
  obtain ⟨h0, hs, hr⟩ := prune_slice_head_get_two s.toPreSlice h2
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
        Fin.val_zero, ite_true]
      have hred := c.reducedSucc_zero_nonempty nba har x hne htotal
      simpa [MComponent.leftChild, hacc] using hred)
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_one c har]
      simp [MComponent.rightChild, hacc])
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_one c har]
      exact hr0)
    (by simpa only [s] using toPreSlice_pairwise_disjoint s)
  refine ⟨h0, ?_, hr⟩
  rw [hs]
  rw [List.get_eq_getElem, toPreSlice_getElem]
  simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
    Fin.val_zero, ite_true]
  have hred := c.reducedSucc_zero_nonempty nba har x hne htotal
  simpa [MComponent.leftChild, hacc] using hred


lemma step_prune_head_of_left (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hacc : nba.accept = Set.univ)
    (har : 0 < c.arity)
    (hleft : (c.leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : (c.rank ⟨0, har⟩).val = 0) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∃ h0 : 0 < (prune (c.step nba x off poolSize' h).toPreSlice).slice.length,
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).s.Nonempty ∧
      ((prune (c.step nba x off poolSize' h).toPreSlice).slice.get ⟨0, h0⟩).r = 0 := by
  let s := c.step nba x off poolSize' h
  have h2 : 2 ≤ s.toPreSlice.length := by
    simp only [s, MComponent.toPreSlice_length, MComponent.step]
    omega
  obtain ⟨h0, hs, hr⟩ := prune_slice_head_get_two s.toPreSlice h2
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
        Fin.val_zero, ite_true]
      exact hleft)
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_one c har]
      simp [MComponent.rightChild, hacc])
    (by
      rw [List.get_eq_getElem, toPreSlice_getElem]
      simp only [s, MComponent.step, MComponent.stepRank, MComponent.stepSplit_one c har]
      exact hr0)
    (by simpa only [s] using toPreSlice_pairwise_disjoint s)
  refine ⟨h0, ?_, hr⟩
  rw [hs]
  rw [List.get_eq_getElem, toPreSlice_getElem]
  simp only [s, MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero c har,
    Fin.val_zero, ite_true]
  exact hleft

/-- The first final-tuple entry is nonempty with rank 0 if the first pruned
    entry is, for an arbitrary merge strategy. -/
lemma finalCompCFam_head [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    {h0 : 0 < (s.pruneCompFam p nba x dec i).slice.length}
    (hne : ((s.pruneCompFam p nba x dec i).slice[0]'h0).s.Nonempty)
    (hr : ((s.pruneCompFam p nba x dec i).slice[0]'h0).r = 0) :
    ∃ har : 0 < (s.finalCompCFam p nba x dec σs i).arity,
      ((s.finalCompCFam p nba x dec σs i).sets ⟨0, har⟩).Nonempty ∧
      ((s.finalCompCFam p nba x dec σs i).rank ⟨0, har⟩).val = 0 := by
  have hmerged := RawState.mergedPosFam s p nba x dec σs i h0
  obtain ⟨hm, hms, hmr⟩ := mergeSlice_head
    (s.pruneCompFam p nba x dec i).slice
    (σs.choose (s.pruneCompFam p nba x dec i).slice (s.mKFam p nba x dec)
      (s.greenFam p nba x dec) h0) h0 hne hr
  have hlen : 0 < (s.mergedFam p nba x dec σs i).length := by
    rw [hmerged]
    exact hm
  refine ⟨by simp [RawState.finalCompCFam, RawState.finalCompCOf, hlen], ?_, ?_⟩
  · change ((s.mergedFam p nba x dec σs i).get ⟨0, hlen⟩).s.Nonempty
    simpa [hmerged, List.get_eq_getElem] using hms
  · have hr0e : ((s.mergedFam p nba x dec σs i)[0]'(by simp [hlen])).r = 0 := by
      simpa [hmerged] using hmr
    simp [RawState.finalCompCFam, RawState.finalCompCOf, rankShift, hr0e,
      List.sum_ofFn]


/-- Preservation of the first-position invariant for one transition, under the
    identity merge strategy. -/
lemma first_inv_finalStep [Fintype Q] (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    ∃ har' : 0 < ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec
        σs).comps i).arity,
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).sets
        ⟨0, har'⟩).Nonempty ∧
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).rank
        ⟨0, har'⟩).val = 0 := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨q', htr⟩ := htotal q x
    have hqQt : q ∈ (s.comps i).Qt := Set.mem_iUnion.mpr ⟨⟨0, har⟩, hq⟩
    have := RawState.mem_stepCompFam_of_mem_comp nba s A x i hqQt htr
    exact Set.Nonempty.ne_empty ⟨q', this⟩
  obtain ⟨h0, hs, hr⟩ := step_prune_head nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    hacc htotal har hne hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hhead :
      ∃ h0' : 0 < (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length,
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).s.Nonempty ∧
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).r = 0 := by
    simpa [RawState.pruneCompFam, hpre] using ⟨h0, hs, hr⟩
  obtain ⟨h0', hs', hr'⟩ := hhead
  simpa only [RawState.finalStepFam, RawState.finalStepOf] using
    finalCompCFam_head (acceptingBreakpointFamily σ A) nba s x dec σs i
      (h0 := h0') hs' hr'


lemma first_inv_finalStep_of_left [Fintype Q] (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (A : Set Q) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (har : 0 < (s.comps i).arity)
    (hleft : ((s.comps i).leftChild nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    ∃ har' : 0 < ((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec
        σs).comps i).arity,
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).sets
        ⟨0, har'⟩).Nonempty ∧
      (((s.finalStepFam (acceptingBreakpointFamily σ A) nba x dec σs).comps i).rank
        ⟨0, har'⟩).val = 0 := by
  have hstepQt : (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).Qt ≠ ∅ := by
    obtain ⟨q, hq⟩ := hleft
    have h0lt : 0 < (s.stepCompFam (acceptingBreakpointFamily σ A) nba x i).arity := by
      simp only [RawState.stepCompFam, RawState.stepCompOf, acceptingBreakpointFamily_ruleOf,
        acceptingBreakpointComponentRule, MComponent.step]
      omega
    refine Set.Nonempty.ne_empty ⟨q, Set.mem_iUnion.mpr ⟨⟨0, h0lt⟩, ?_⟩⟩
    change q ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool _).sets ⟨0, h0lt⟩
    simp only [MComponent.step, MComponent.stepSet, MComponent.stepSplit_zero (s.comps i) har,
      Fin.val_zero, ite_true]
    exact hq
  obtain ⟨h0, hs, hr⟩ := step_prune_head_of_left nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
    hacc har hleft hr0
  have hpre := RawState.relocCompFam_toPreSlice_eq_step_of_nonbreakpoint nba s A x i hprt hstepQt
  have hhead :
      ∃ h0' : 0 < (s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.length,
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).s.Nonempty ∧
      ((s.pruneCompFam (acceptingBreakpointFamily σ A) nba x dec i).slice.get ⟨0, h0'⟩).r = 0 := by
    simpa [RawState.pruneCompFam, hpre] using ⟨h0, hs, hr⟩
  obtain ⟨h0', hs', hr'⟩ := hhead
  simpa only [RawState.finalStepFam, RawState.finalStepOf] using
    finalCompCFam_head (acceptingBreakpointFamily σ A) nba s x dec σs i
      (h0 := h0') hs' hr'

/-- The first-position invariant holds at every step of the run, under identity
    merge, for a total all-accepting NBA with nonempty start. -/
lemma first_inv_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (A : Set Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstart : nba.start.Nonempty) :
    ∀ n, ∃ har : 0 < ((RawState.runFam (acceptingBreakpointFamily σ A) nba dec
        σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
          nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec
          σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
            nba σ) w n).comps i).sets ⟨0, har⟩).Nonempty ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec
          σs (RawState.initFam (backgroundStoreRule (Set.univ : Set Q))
            nba σ) w n).comps i).rank ⟨0, har⟩).val = 0 := by
  intro n
  induction n with
  | zero =>
    have hi0 : i.val = 0 := by
      have := i.isLt
      omega
    refine ⟨by simp [RawState.initFam], ?_, ?_⟩
    · simpa [RawState.initFam, hprt] using hstart
    · simp [RawState.initFam, hi0]
  | succ n ih =>
    obtain ⟨har, hne, hr0⟩ := ih
    have hnext := first_inv_finalStep nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec σs i (hprt i) hacc htotal har hne hr0
    simpa only [RawState.runFam_succ] using hnext

/-- Completeness on the total all-accepting class with identity merge: the
    breakpoint DPA accepts every word (the NBA accepts every word because it is
    total, all-accepting, and has a nonempty start). -/
theorem breakpointDPA_accepts_of_total_all_accept [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstart : nba.start.Nonempty) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  refine breakpointDPA_accepts_of_invariant nba σ A dec σs w i
    (hprt i) hacc htotal ?_
  intro n
  exact first_inv_run nba σ A dec σs w i hσ hprt hacc htotal hstart n

/-- **Language theorem for the breakpoint heuristic on the total all-accepting
    class (identity merge).**  The breakpoint DPA recognizes exactly the NBA
    language. -/
theorem breakpointDPA_language_total_all_accept [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hstart : nba.start.Nonempty) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w
      ↔ ωAcceptor.Accepts nba w := by
  constructor
  · exact BreakpointSound.breakpointDPA_sound_of_all_accept nba σ A dec σs w hacc
  · intro _h
    exact breakpointDPA_accepts_of_total_all_accept nba σ A dec σs w i hσ hprt hacc
      htotal hstart


/-- **Completeness from an eventually-holding invariant.**  It is enough that
    the first-position invariant holds eventually; then the priority sequence
    is eventually `2` and the DPA accepts. -/
theorem breakpointDPA_accepts_of_eventually_invariant [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : σ.prt i = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hInv : ∀ᶠ n in Filter.atTop, ∃ har : 0 < ((RawState.runFam
        (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).arity,
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).sets
            ⟨0, har⟩).Nonempty ∧
      (((RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
          (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n).comps i).rank
            ⟨0, har⟩).val = 0) :
    ωAcceptor.Accepts (breakpointDPA nba σ A dec σs) w := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hInv
  have hprio : ∀ n, N ≤ n → (breakpointDPA nba σ A dec σs).prioSeq w n = 2 := by
    intro n hn
    obtain ⟨har, hne, hr0⟩ := hN n hn
    rw [breakpointDPA_prioSeq]
    exact RawState.prioFamFaithful_eq_two_of_first_rank_zero nba
      (RawState.runFam (acceptingBreakpointFamily σ A) nba dec σs
        (RawState.initFam (backgroundStoreRule (Set.univ : Set Q)) nba σ) w n)
      A (w n) dec i hprt hacc htotal har hne hr0
  have hev : ∀ᶠ n in Filter.atTop, (breakpointDPA nba σ A dec σs).prioSeq w n = 2 :=
    Filter.eventually_atTop.mpr ⟨N, hprio⟩
  refine ⟨2, ⟨1, by omega⟩, hev.frequently, ?_⟩
  intro p hp hf
  rw [Filter.frequently_atTop] at hf
  obtain ⟨n, hn, hpn⟩ := hf N
  rw [hprio n hn] at hpn
  omega


end LeanNbadet.Determinize
