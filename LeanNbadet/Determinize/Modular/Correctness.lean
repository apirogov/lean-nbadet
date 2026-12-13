/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.MergeTransport
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Determinize.Correctness.Soundness.Engine
public import LeanNbadet.Determinize.Correctness.Soundness.Basic
public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono
public import LeanNbadet.Determinize.Correctness.Completeness.E3
public import LeanNbadet.Determinize.Correctness.Completeness.E3σ
public import LeanNbadet.Determinize.Correctness.Completeness.ArityBridge
public import LeanNbadet.Determinize.Correctness.ExecCorr
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Prelim.Konig

/-!
# Shared modular correctness facts and the single-tuple bridge

This module retains the priority/event facts used by the generic profile
infrastructure and the single-tuple priority-sequence equality with the
executable base construction.  The former modular tail language engine has been
removed; the general language theorem is derived from the store-parametric
heuristic engine in `PoolFrom`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Completeness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

namespace MacroState

variable [Fintype Q]

/-- **Parity of the modular priority** (opt:241–244, the acceptance-relevant
    statement): the priority is even exactly when the global dominating rank
    `k` is green. -/
lemma mPrio_even_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    Even (mPrio nba s x dec) ↔ mK nba s x dec ∈ mGreen nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    exact ⟨fun _ => hg, fun _ => ⟨mK nba s x dec + 1, by omega⟩⟩
  · rw [ite_eq_right hg]
    refine ⟨fun he => absurd he ?_, fun h => absurd h hg⟩
    obtain ⟨m, hm⟩ := he
    have hge : 1 ≤ max 1 (mK nba s x dec) := Nat.le_max_left 1 _
    omega

/-- The modular priority when `k` is green: `2k+2`. -/
lemma mPrio_eq_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : mK nba s x dec ∈ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * mK nba s x dec + 2 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_left h]

/-- If every priority `< 2r+2` occurs only finitely often, then eventually the
    emitted priority is at least `2r+2`. -/
lemma eventually_two_mul_add_two_le_of_forall_lt_not_frequently (u : ℕ → ℕ) {r : ℕ}
    (h : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop, u n = p) :
    ∀ᶠ n in atTop, 2 * r + 2 ≤ u n := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, ∀ᶠ n in atTop, u n ≠ p) →
      ∀ᶠ n in atTop, ∀ p ∈ s, u n ≠ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hh
        rw [Finset.forall_mem_insert] at hh
        filter_upwards [hh.1, ih hh.2] with n h1 h2
        rw [Finset.forall_mem_insert]
        exact ⟨h1, h2⟩
  have hall := key (Finset.range (2 * r + 2))
    (fun p hp => Filter.not_frequently.mp (h p (Finset.mem_range.mp hp)))
  filter_upwards [hall] with n hn
  by_contra hlt
  push Not at hlt
  exact hn (u n) (Finset.mem_range.mpr hlt) rfl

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
lemma mPruneOf_not_green_of_red_of_ne (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) {i j : Fin σ.m} (hij : i ≠ j)
    {r : ℕ} (hred : r ∈ (mPruneOf nba s x dec i).red) :
    r ∉ (mPruneOf nba s x dec j).green := by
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
lemma mPruneOf_not_mem_green_of_mem_red (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (h : r ∈ (mPruneOf nba s x dec i).red) :
    r ∉ (mPruneOf nba s x dec i).green :=
  not_mem_green_of_mem_red ((mReloc nba s x).comps i).toPreSlice h

/-- **Green/red disjointness for the single setup**: the fresh rank left in red
    by `relocate` is not a base green rank (green ranks are ranks of the base
    step, all below `ps + arity`). -/
lemma single_not_mem_mGreen_of_mem_mRed (nba : NA.Buchi Q Symbol)
    (c : Component Q ps) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hred : r ∈ mRed nba (MacroState.single ps c) x dec) :
    r ∉ mGreen nba (MacroState.single ps c) x dec := by
  rw [single_mRed] at hred
  rw [single_mGreen]
  rw [Set.mem_union] at hred
  rcases hred with hbase | hfresh
  · exact not_mem_green_of_mem_red (LeanNbadet.Determinize.step nba c x) hbase
  · rw [Set.mem_singleton_iff] at hfresh
    rw [hfresh]
    intro hg
    have hmem : ps + c.arity
        ∈ (prune (LeanNbadet.Determinize.step nba c x)).slice.map (·.r) := by
      rw [prune_green] at hg
      rw [Set.mem_ofPred_eq] at hg
      exact (List.mem_filter.mp hg).1
    have hlt := prune_slice_ranks_lt (LeanNbadet.Determinize.step nba c x) (ps + c.arity)
      (step_ranks_lt nba c x) (ps + c.arity) hmem
    omega

/-- The global dominating rank is at most any event rank (it is the infimum of
    the event set). -/
lemma mK_le_of_mem_events (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ mEvents nba s x dec) :
    mK nba s x dec ≤ r := by
  unfold mK
  rw [dite_eq_left ⟨r, h⟩]
  exact Nat.sInf_le h

/-- The global dominating rank is at most tuple `i`'s own dominating rank
    (a genuine event, i.e. the `A ≠ ∅` regime). -/
lemma mK_le_mPruneOf_domRank (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hA : pruneA ((mReloc nba s x).comps i).toPreSlice ≠ []) :
    mK nba s x dec ≤ (mPruneOf nba s x dec i).domRank := by
  apply mK_le_of_mem_events
  rw [mEvents, Set.mem_union, mGreen, mRed]
  have hmem : (mPruneOf nba s x dec i).domRank
      ∈ (mPruneOf nba s x dec i).green ∪ (mPruneOf nba s x dec i).red := by
    have h1 : (mPruneOf nba s x dec i).domRank
        ∈ pruneA ((mReloc nba s x).comps i).toPreSlice := by
      rw [show (mPruneOf nba s x dec i).domRank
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
  have hk := mK_le_of_mem_events nba s x dec h
  have hm : max 1 (mK nba s x dec) ≤ max 1 r := max_le_max_left _ hk
  have hr : max 1 r ≤ r + 1 := by omega
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]
    omega
  · rw [ite_eq_right hg]
    omega

/-- The modular priority when `k` is not green: `2k+1` (odd). -/
lemma mPrio_eq_of_not_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : mK nba s x dec ∉ mGreen nba s x dec) :
    mPrio nba s x dec = 2 * mK nba s x dec + 1 := by
  unfold mPrio
  dsimp only
  rw [ite_eq_right h]

/-- The initial macro-state's total arity is at most `m * max 1 |Q|`. -/
lemma mInit_totalArity_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) :
    (mInit nba σ).totalArity ≤ σ.m * max 1 (Fintype.card Q) := by
  refine offsetNat_le_mul _ (fun i => ?_) σ.m le_rfl
  exact (le_of_eq (by simp [MacroState.mInit])).trans (le_max_left 1 _)

/-- **Arbitrary-start pool cardinality bound:** from step `1` on, the rank pool
    of the modular run is at most `|Q|`. -/
lemma mRun_poolSize_le_card_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s0 : MacroState Q σ) (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) :
    (mRun nba σs dec s0 w n).poolSize ≤ Fintype.card Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [mRun_succ]
  exact mTransition_poolSize_le_card nba _ (w k) dec σs

/-- Along the modular run (from step 1 on), the rank pool is at most `|Q|`. -/
lemma mRun_poolSize_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {n : ℕ} (hn : 1 ≤ n) :
    (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ Fintype.card Q :=
  mRun_poolSize_le_card_from nba σ σs dec (mInit nba σ) w (n := n) (by omega)

/-- **A uniform bound on the dominating rank along the run** (the finite
    priority range used by the soundness transfer). -/
theorem mK_run_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (n : ℕ) :
    mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      ≤ 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
  rcases n with _ | k
  · have hpool : (mInit nba σ).poolSize = σ.m := rfl
    have htot : (mInit nba σ).totalArity ≤ σ.m * max 1 (Fintype.card Q) :=
      mInit_totalArity_le nba σ
    have hN : max 1 (Fintype.card Q) ≤ Fintype.card Q + 1 := by omega
    have hstep : (mInit nba σ).stepPool + σ.m
        ≤ 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
      rw [MacroState.stepPool, hpool]
      have htot' : (mInit nba σ).totalArity ≤ σ.m * (Fintype.card Q + 1) :=
        htot.trans (Nat.mul_le_mul_left _ hN)
      nlinarith
    exact (mK_le nba (mInit nba σ) (w 0) dec).trans (by omega)
  · have hpool : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).poolSize
        ≤ Fintype.card Q := mTransition_poolSize_le_card nba _ (w k) dec σs
    have htot : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).totalArity
        ≤ σ.m * Fintype.card Q := mTransition_totalArity_le nba _ (w k) dec σs
    have hstep : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).stepPool
          + σ.m ≤ 3 * (σ.m + 1) * (Fintype.card Q + 1) := by
      rw [MacroState.stepPool]
      have htot' : (mTransition nba (mRun nba σs dec (mInit nba σ) w k) (w k) dec σs).totalArity
          ≤ σ.m * (Fintype.card Q + 1) := htot.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      nlinarith
    rw [MacroState.mRun_succ]
    exact (mK_le nba _ (w (k + 1)) dec).trans (by omega)

end MacroState

open MacroState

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

/-- A uniform bound on the modular dominating rank along a run: it exceeds the
    sentinel `s.stepPool + σ.m + 1` and every genuine event (cf. `mK_run_le`). -/
noncomputable def rankBound (Q : Type*) [Fintype Q] (σ : ModularSetup Q) : ℕ :=
  2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1

/-- **Soundness tail condition, base-engine form**: the accepting run stays in
    tuple `i` from `N` on, and there is an extracted rank `k` (below the
    uniform bound) with: the global dominating rank is eventually `≥ k`, equals
    `k` infinitely often, and whenever it equals `k` the rank `k` is green. -/
def TailSound (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ) : Prop :=
  (∃ u : ℕ → Q,
    (u 0 ∈ nba.start) ∧
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
    (∃ᶠ n in atTop, u n ∈ nba.accept) ∧
    (∀ n ≥ N, u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt))
  ∧ ∃ k : ℕ,
      k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
          k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)


/-- **Soundness-analysis reduction:** under SCC preservation, `TailSound` reduces
    to the event conjunct (the accepting run supplies tracking via
    `mRun_final_tuple`).  This isolates `Accepts nba w → ∃ i N, TailSound` to
    producing the `mK`/`mGreen` event facts. -/
lemma tailSound_of_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ)
    (haccept : ωAcceptor.Accepts nba w)
    (hevent : ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)) :
    ∃ i : Fin σ.m, ∃ N : ℕ, TailSound nba σ dec σs w i N := by
  obtain ⟨N, i, htrack⟩ := mRun_final_tuple nba σ σs dec hSCC
    (Soundness.acceptingRun_start nba w haccept)
    (fun n => Soundness.acceptingRun_trans nba w haccept n)
  exact ⟨i, N, ⟨⟨Soundness.acceptingRun nba w haccept,
    Soundness.acceptingRun_start nba w haccept,
    fun n => Soundness.acceptingRun_trans nba w haccept n,
    Soundness.acceptingRun_inf_accept nba w haccept, htrack⟩, hevent⟩⟩


/-- **Event-conjunct, first half:** the modular dominating-rank sequence has an
    eventual lower bound `k < rankBound` that it attains infinitely often
    (`exists_smallest_io_of_bounded` on the bounded `mK` sequence). -/
lemma exists_mK_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) := by
  have hlt : ∀ n, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec < rankBound Q σ :=
    fun n => Nat.lt_succ_of_le (mK_run_le nba σ σs dec w n)
  obtain ⟨k, hdom, hhits⟩ := LeanNbadet.Determinize.Soundness.exists_smallest_io_of_bounded
    (fun n => mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) (rankBound Q σ) hlt
  refine ⟨k, ?_, (Filter.eventually_atTop).2 hdom, (Filter.frequently_atTop).2 hhits⟩
  obtain ⟨N, hN⟩ := hdom
  exact lt_of_le_of_lt (hN N le_rfl) (hlt N)


/-- **Event conjunct from eventual non-redness.**  Given that the minimum event
    `mK` is eventually not red and the event set is nonempty at its `k`-hits,
    the whole event conjunct follows from `exists_mK_event` and
    `mem_mGreen_of_mK_eq`.  Event nonemptiness is needed only at hits. -/
lemma hEvent_of_eventually_not_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (k : ℕ)
    (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k)
    (hnred : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hev : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty) :
    ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) := by
  refine ⟨k, hklt, hdom, hhits, ?_⟩
  refine (hnred.and hev).mono ?_
  rintro n ⟨hnr, hnev⟩ hmk
  exact mem_mGreen_of_mK_eq nba σ _ (w n) dec hmk (hmk ▸ (hnr hmk)) (hnev hmk)

/-- **Completeness tail condition, base-engine form**: the rank `r` (below the
    sentinel) is carried by tuple `i` from time `j` on (green infinitely often,
    red only finitely often), every tail level tracks a state, and `2r+2` is
    the min-i.o. priority.  This mirrors the thesis's "the most important rank is
    green infinitely often and red only finitely often, hence from some point
    it is always assigned to a set inside the same tuple", without demanding
    greenness at every single step (which `rankShift` would not preserve). -/
def TailComplete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (j r : ℕ) : Prop :=
  r < rankBound Q σ ∧
  (∀ n ≥ j, ((mRun nba σs dec (mInit nba σ) w n).Qs).Nonempty) ∧
  (∀ᶠ n in atTop,
    r ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) ∧
  (∃ᶠ n in atTop,
    r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) ∧
  (∃ᶠ n in atTop, mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 2) ∧
  (∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p)

/-- If the emitted priority is `2r+2`, the dominating rank is exactly `r`
    (and green). -/
lemma mK_eq_of_mPrio_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : mPrio nba s x dec = 2 * r + 2) :
    mK nba s x dec = r ∧ mK nba s x dec ∈ mGreen nba s x dec := by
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
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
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
    exact mK_eq_of_mPrio_eq nba σ _ (w n) dec hn
  · intro p hp hf
    apply hemin p (by omega)
    apply hf.mono
    intro n hn
    rwa [← MacroState.mDPA_prioSeq] at hn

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

/-- If the dominating rank `r` is globally green infinitely often, one tuple
    carries it as a green rank infinitely often (finitely many tuples). -/
lemma exists_tuple_green_frequently (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {r : ℕ}
    (h : ∃ᶠ n in atTop,
      r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) :
    ∃ i : Fin σ.m, ∃ᶠ n in atTop,
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
  have h' : ∃ᶠ n in atTop, ∃ i ∈ (Finset.univ : Finset (Fin σ.m)),
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green :=
    h.mono fun n hn => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
      exact ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨i, _, hfreq⟩ := exists_frequently_of_frequently_exists_finset _ h'
  exact ⟨i, hfreq⟩

/-- `TailComplete`'s greenness makes the tracked set nonempty at every level of
    its tail. -/
lemma Qs_nonempty_of_tailComplete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {j r : ℕ}
    (hT : TailComplete nba σ dec σs w i j r) :
    ∀ k : ℕ, ((mRun nba σs dec (mInit nba σ) w (j + 1 + k)).Qs).Nonempty :=
  fun k => hT.2.1 (j + 1 + k) (by omega)


/-- **König extraction (completeness-transfer groundwork)**: if every level of
    the tail of the modular run tracks a state, then there is an NBA run along
    that tail whose states stay tracked. -/
theorem exists_tracked_run (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (n0 : ℕ)
    (hne : ∀ i, ((mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs).Nonempty) :
    ∃ u : ℕ → Q, (∀ k, nba.Tr (u k) (w (n0 + k)) (u (k + 1))) ∧
      ∀ k, u k ∈ (mRun nba σs dec (mInit nba σ) w (n0 + k)).Qs := by
  have hR : ∀ i q', q' ∈ (mRun nba σs dec (mInit nba σ) w (n0 + (i + 1))).Qs →
      ∃ q ∈ (mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs,
        nba.Tr q (w (n0 + i)) q' := by
    intro i q' hq'
    have hsub := mTransition_Qs_subset_image nba
      (mRun nba σs dec (mInit nba σ) w (n0 + i)) (w (n0 + i)) dec σs
    have hmem : q' ∈ nba.setImage
        ((mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs) (w (n0 + i)) := by
      apply hsub
      have hidx : n0 + (i + 1) = n0 + i + 1 := by omega
      rw [hidx, MacroState.mRun_succ] at hq'
      exact hq'
    rw [LTS.mem_setImage] at hmem
    obtain ⟨q, hq, htr⟩ := hmem
    exact ⟨q, hq, htr⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite
    (fun i => (mRun nba σs dec (mInit nba σ) w (n0 + i)).Qs)
    (fun i q q' => nba.Tr q (w (n0 + i)) q')
    hne
    (fun _ => (Set.finite_univ (α := Q)).subset (Set.subset_univ _))
    hR
  exact ⟨f, hfR, hfS⟩


/-- The tracked NBA run extracted from a `TailComplete` tail. -/
theorem exists_tracked_run_of_tailComplete (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) [Fintype Q] (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    {i : Fin σ.m} {j r : ℕ} (hT : TailComplete nba σ dec σs w i j r) :
    ∃ u : ℕ → Q, (∀ k, nba.Tr (u k) (w (j + 1 + k)) (u (k + 1))) ∧
      ∀ k, u k ∈ (mRun nba σs dec (mInit nba σ) w (j + 1 + k)).Qs :=
  exists_tracked_run nba σ σs dec w (j + 1)
    (Qs_nonempty_of_tailComplete nba σ σs dec w hT)


/-- **Soundness transfer** (one of the four Layer-2 obligations): eventual
    eventual-always-green dominating rank ⟹ the min-i.o. priority is even. -/
theorem accepts_of_tailSound (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {N : ℕ}
    (h : TailSound nba σ dec σs w i N) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w := by
  obtain ⟨⟨u, _hstart, _hrun, _hacc, _htrack⟩, k, hk_lt, hdom, hhits, hgen⟩ := h
  refine ⟨2 * k + 2, ⟨k + 1, by omega⟩, ?_, ?_⟩
  · -- the even priority `2k+2` occurs infinitely often
    have hfreq2 : ∃ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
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
      by_cases hkg : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
          ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
      · rw [MacroState.mPrio_eq_of_green nba _ (w n) dec hkg] at hpeq
        omega
      · rw [MacroState.mPrio_eq_of_not_green nba _ (w n) dec hkg] at hpeq
        by_cases hmk : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k
        · rw [hmk] at hkg
          exact absurd (hgenn hmk) hkg
        · omega
    obtain ⟨n, hn1, hn2⟩ := (hp_freq.and_eventually hevent).exists
    exact hn2 hn1

/-- The classical nonemptiness oracle, as a named function. -/
noncomputable def singleDec (Q : Type*) : ∀ s : Set Q, Decidable s.Nonempty :=
  fun s => Classical.propDecidable s.Nonempty

/-- The modular single run (identity strategy, classical oracle), as a named
    function, for compact statement terms. -/
noncomputable def singleRun (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) : ℕ → MacroState Q (ModularSetup.single (Q := Q)) :=
  fun n => mRun nba (identityMergeStrategy Q) (singleDec Q)
    (mInit nba (ModularSetup.single (Q := Q))) w n

/-- **Parity part for the single setup** (compact form of
    `exists_green_frequently_of_accepts`): an accepting modular single run has
    the even min-i.o. rank `r` green infinitely often, with no smaller
    priority infinitely often. -/
theorem single_green_frequently_of_accepts (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol)
    (hacc : ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q))
      (singleDec Q) (identityMergeStrategy Q)) w) :
    ∃ r : ℕ,
      (∃ᶠ n in atTop,
        mK nba (singleRun nba w n) (w n) (singleDec Q) = r ∧
        mK nba (singleRun nba w n) (w n) (singleDec Q)
          ∈ mGreen nba (singleRun nba w n) (w n) (singleDec Q)) ∧
      (∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
        mPrio nba (singleRun nba w n) (w n) (singleDec Q) = p) := by
  simpa only [singleRun, singleDec] using
    exists_green_frequently_of_accepts nba (ModularSetup.single (Q := Q))
      (identityMergeStrategy Q) (singleDec Q) w hacc

/-- **The base correspondence invariant** (part 2b): every modular single-setup
    run state (identity strategy, classical oracle) is the abstract base
    `macroStateSeqσ` state, with matching component data. -/
theorem mRun_single_corr (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba (identityMergeStrategy Q)
          (fun s => Classical.propDecidable s.Nonempty)
          (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c
      ∧ p = ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).poolSize)
      ∧ c.arity = ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w
          (Packaging.htrans_of_total nba htotal w) n).comp).arity
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          c.sets ⟨j, h₁⟩ = ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).sets ⟨j, h₂⟩)
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          (c.rank ⟨j, h₁⟩ : ℕ) = (((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).rank ⟨j, h₂⟩ : ℕ)) := by
  set base := Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) with hbase
  intro n
  induction n with
  | zero =>
    refine ⟨1, startComponent nba hne, mInit_single_eq nba hne, rfl, rfl, ?_, ?_⟩
    · intro j h₁ h₂; rfl
    · intro j h₁ h₂; rfl
  | succ n ih =>
    obtain ⟨p, c, hrun, hp, har, hsets, hrank⟩ := ih
    subst hp
    have hstepEq : LeanNbadet.Determinize.step nba c (w n)
        = LeanNbadet.Determinize.step nba (base n).comp (w n) :=
      step_eq_of_compData har hsets hrank (w n)
    have hposM : 0 < (prune (LeanNbadet.Determinize.step nba c (w n))
        (dec := fun s => Classical.propDecidable s.Nonempty)).slice.length := by
      have h := Packaging.htrans_of_total nba htotal w n (base n)
      rw [normalize_length, ← hstepEq] at h
      exact h
    obtain ⟨c', heq', hcomp'⟩ := mTransition_single_eq_single nba c (w n)
      (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) hposM
    have hbaseSucc : base (n + 1)
        = Soundness.macroTransition nba (base n) (w n) (identityMergeStrategy Q)
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hbase]
      exact Soundness.macroStateSeqσ_succ nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
    have hps : (MComponent.ofComponent c').toPreSlice
        = transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hcomp', single_finalComp_toPreSlice]
      have hsliceM := (single_mPruneOf_slice_green nba c (w n)
        (dec := fun s => Classical.propDecidable s.Nonempty)).1
      have hm : 0 < (mPruneOf nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) 0).slice.length := by
        rw [hsliceM]
        exact hposM
      rw [mergedSlices_pos nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0 hm,
        identityMergeStrategy_mergeSlice, hsliceM, hstepEq]
      unfold transSliceM
      rw [identityMergeStrategy_mergeSlice]
    have hlenT : (transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).length = c'.arity := by
      rw [← hps, MComponent.toPreSlice_length]
      rfl
    have hpoolEq : mPool nba (MacroState.single (base n).poolSize c) (w n)
        (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q)
        = (transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
          (Packaging.htrans_of_total nba htotal w n (base n))).length := by
      rw [MacroState.mPool, allRanks_single, List.length_map]
      have h2 : (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0).length
          = c'.arity := by
        rw [show (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
            (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0).length
            = (finalComp nba (MacroState.single (base n).poolSize c) (w n)
              (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) 0).arity
            from rfl,
          ← hcomp', MComponent.ofComponent_arity]
      rw [h2, hlenT]
    refine ⟨_, c', ?_, ?_, ?_, ?_, ?_⟩
    · rw [MacroState.mRun_succ, hrun, heq']
    · rw [hbaseSucc]
      exact hpoolEq
    · rw [hbaseSucc]
      change c'.arity = (transSliceM nba (base n).comp (w n) (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).length
      exact hlenT.symm
    · intro j h₁ h₂
      change c'.sets ⟨j, h₁⟩ = ((transSliceM nba (base n).comp (w n)
        (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).s
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            (identityMergeStrategy Q) (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.s hget
    · intro j h₁ h₂
      change (c'.rank ⟨j, h₁⟩ : ℕ) = (((transSliceM nba (base n).comp (w n)
        (identityMergeStrategy Q)
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).r : ℕ)
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            (identityMergeStrategy Q) (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.r hget

/-- **Single-setup tracking conjunct**: the accepting run's states are tracked
    by the single tuple of the modular run (identity strategy, classical
    oracle), at every step.  This is the run-containment part of
    `TailSound` for `σ = single`, via `mRun_single_corr` + `run_containmentσ`. -/
lemma single_tracks (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (haccept : ωAcceptor.Accepts nba w) :
    ∀ n, (Soundness.acceptingRun nba w haccept) n ∈
      ((mRun nba (identityMergeStrategy Q) (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n).comps 0).Qt := by
  intro n
  obtain ⟨p, c, hrun, -, har, hsets, -⟩ := mRun_single_corr nba w hne htotal n
  have hbase := Soundness.run_containmentσ nba (identityMergeStrategy Q) w haccept
    (Packaging.initialMacroState nba hne)
    (Packaging.initialMacroState_hinit nba hne (Soundness.acceptingRun_start nba w haccept))
    (Packaging.htrans_of_total nba htotal w) n
  rw [RankTuple.Qt, Set.mem_iUnion] at hbase
  rw [hrun, MComponent.mem_Qt]
  obtain ⟨j, hj⟩ := hbase
  have h₁ : (j : ℕ) < c.arity := by omega
  refine ⟨⟨(j : ℕ), h₁⟩, ?_⟩
  rw [← hsets (j : ℕ) h₁ j.isLt] at hj
  exact hj

/-- The base macro-state sequence for the single setup (identity strategy,
    initial macro-state, totalized transition oracle), as a named function. -/
noncomputable def singleBase (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ℕ → Soundness.MacroStateAt Q :=
  fun i => Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) i

/-- **Genuine-event ⟹ genuine dominating rank**: if the base transition has an
    event (`pruneA ≠ []`) and the rank range fits the sentinel
    (`poolSize + arity ≤ 2|Q|`), then `domRank < 2|Q|+1`. -/
lemma domRank_lt_sentinel_of_pruneA_ne_nil (nba : NA.Buchi Q Symbol)
    (c : Component Q ps) (x : Symbol) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hne : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [])
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    (prune (LeanNbadet.Determinize.step nba c x)).domRank < 2 * Fintype.card Q + 1 := by
  have hmem := minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hne
  have hgr := (mem_pruneA (LeanNbadet.Determinize.step nba c x) _).mp hmem
  have hlt := active_rank_lt_step nba c x _ hgr
  rw [prune_domRank']
  exact lt_of_le_of_lt (List.minD_le_of_mem _ _ _ hmem) (by omega)

/-- **Single-setup priority bridge (genuine-event regime)**: when the base
    transition has a genuine event, the modular single priority equals the base
    priority. -/
lemma single_mPrio_base (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    mPrio nba (MacroState.single ps c) x dec
      = (prune (LeanNbadet.Determinize.step nba c x)).priority := by
  unfold mPrio
  rw [single_mK nba c x (dec := dec) hnd, single_mGreen nba c x (dec := dec),
    prune_priority]
  have hnil : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [] := by
    intro h
    rw [prune_domRank', h] at hnd
    change 2 * Fintype.card Q + 1 < 2 * Fintype.card Q + 1 at hnd
    omega
  rw [ite_eq_right hnil]
  have hmem : (prune (LeanNbadet.Determinize.step nba c x)).domRank
        ∈ pruneG (LeanNbadet.Determinize.step nba c x)
      ↔ (prune (LeanNbadet.Determinize.step nba c x)).domRank
          ∈ (prune (LeanNbadet.Determinize.step nba c x)).green := by
    rw [prune_green, Set.mem_ofPred_eq]
  by_cases hg : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      ∈ (prune (LeanNbadet.Determinize.step nba c x)).green
  · rw [ite_eq_left hg, ite_eq_left (hmem.mpr hg)]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg (hmem.mp h))]

/-- **Single-setup `mK` in the `A = ∅` regime**: when the base transition has no
    genuine event (`pruneA = []`), the modular global `mK` is the fresh rank
    `ps + arity` left in red by `relocate`'s appended empty set. -/
lemma single_mK_of_A_empty (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hA : pruneA (LeanNbadet.Determinize.step nba c x) = []) :
    mK nba (MacroState.single ps c) x dec = ps + c.arity := by
  classical
  have hg : (prune (LeanNbadet.Determinize.step nba c x)).green = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨a, ha⟩
    have hmem := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a).mpr (Or.inl ha)
    rw [hA] at hmem
    exact nomatch hmem
  have hr : (prune (LeanNbadet.Determinize.step nba c x)).red = ∅ := by
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨a, ha⟩
    have hmem := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a).mpr (Or.inr ha)
    rw [hA] at hmem
    exact nomatch hmem
  have hgreen := single_mGreen nba c x (dec := dec)
  have hred := single_mRed nba c x (dec := dec)
  have hset : mEvents nba (MacroState.single ps c) x dec = {ps + c.arity} := by
    rw [mEvents, hgreen, hred, hg, hr]
    simp
  rw [mK]
  rw [dite_eq_left (show (mEvents nba (MacroState.single ps c) x dec).Nonempty from
      ⟨ps + c.arity, by rw [hset]; simp⟩)]
  rw [hset, csInf_singleton]

/-- At `A = ∅`, every lawful merge is the identity on both the base and the
modular single-tuple side, even though their merge keys differ. -/
lemma single_mergedSlices_of_A_empty (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hA : pruneA (LeanNbadet.Determinize.step nba c x) = [])
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    mergedSlices nba (MacroState.single ps c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  have hslice := (single_mPruneOf_slice_green nba c x (dec := dec)).1
  have hm : 0 < (mPruneOf nba (MacroState.single ps c) x dec 0).slice.length := by
    rw [hslice]
    exact hne
  have hmk := single_mK_of_A_empty nba c x (dec := dec) hA
  have hleft : mergedSlices nba (MacroState.single ps c) x dec σs 0
      = (mPruneOf nba (MacroState.single ps c) x dec 0).slice := by
    rw [mergedSlices_pos nba (MacroState.single ps c) x dec σs 0 hm]
    apply mergeSlice_eq_self_of_forall_lt
    intro i
    rw [hmk]
    have hentry := congrArg PreEntry.r (List.getElem_of_eq hslice i.isLt)
    have hi' : (i : ℕ) < (prune (LeanNbadet.Determinize.step nba c x)).slice.length := by
      simpa only [← hslice] using i.isLt
    have hb : ((prune (LeanNbadet.Determinize.step nba c x)).slice[i]'hi').r
        < ps + c.arity := by
      obtain ⟨e, he, her⟩ := List.mem_map.mp (prune_slice_ranks_subset
        (LeanNbadet.Determinize.step nba c x) _
        (List.mem_map.mpr ⟨_, List.getElem_mem hi', rfl⟩))
      exact Eq.subst (motive := fun r : ℕ => r < ps + c.arity) her
        (step_ranks_lt nba c x e he)
    exact Eq.subst (motive := fun r : ℕ => r < ps + c.arity) hentry.symm hb
  have hright : mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
      (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
        (prune (LeanNbadet.Determinize.step nba c x)).domRank
        (prune (LeanNbadet.Determinize.step nba c x)).green hne)
      = (prune (LeanNbadet.Determinize.step nba c x)).slice := by
    apply mergeSlice_eq_self_of_forall_lt
    intro i
    obtain ⟨e, he, her⟩ := List.mem_map.mp (prune_slice_ranks_subset
      (LeanNbadet.Determinize.step nba c x) _
      (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩))
    have hi := step_ranks_lt nba c x e he
    rw [prune_domRank', hA]
    exact Eq.subst (motive := fun r : ℕ => r < 2 * Fintype.card Q + 1) her (by omega)
  rw [hleft, hslice, hright]

/-- The modular single-tuple merge agrees with the base merge for any strategy. -/
lemma single_mergedSlices_any (nba : NA.Buchi Q Symbol) (c : Component Q ps)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hpa : ps + c.arity ≤ 2 * Fintype.card Q) :
    mergedSlices nba (MacroState.single ps c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  by_cases hA : pruneA (LeanNbadet.Determinize.step nba c x) = []
  · exact single_mergedSlices_of_A_empty nba c x σs hne hA hpa
  · exact single_mergedSlices nba c x σs hne
      (domRank_lt_sentinel_of_pruneA_ne_nil nba c x hA hpa)

lemma singleBase_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    (singleBase nba w hne htotal n).poolSize ≤ Fintype.card Q := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change (Packaging.initialMacroState nba hne).poolSize ≤ Fintype.card Q
    rw [Packaging.initialMacroState_poolSize]
    obtain ⟨q, -⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨q⟩
  · exact Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n hn

/-- The modular single-tuple run for an arbitrary merge strategy. -/
noncomputable def singleRunAny (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ℕ → MacroState Q (ModularSetup.single (Q := Q)) :=
  fun n => mRun nba σs (singleDec Q) (mInit nba (ModularSetup.single (Q := Q))) w n

/-- The base macro-state sequence for an arbitrary merge strategy. -/
noncomputable def singleBaseAny (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ℕ → Soundness.MacroStateAt Q :=
  fun n => Soundness.macroStateSeqσ nba σs (Packaging.initialMacroState nba hne) w
    (Packaging.htrans_of_total nba htotal w) n

/-- The pool size of any strategy's base run is bounded by the state count. -/
lemma singleBaseAny_poolSize_le_card (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (n : ℕ) : (singleBaseAny nba σs w hne htotal n).poolSize ≤ Fintype.card Q := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change (Packaging.initialMacroState nba hne).poolSize ≤ Fintype.card Q
    rw [Packaging.initialMacroState_poolSize]
    obtain ⟨q, -⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨q⟩
  · exact Soundness.macroStateSeqσ_poolSize_le_card nba σs
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n hn

theorem mRun_single_corr_any (nba : NA.Buchi Q Symbol) [Fintype Q] (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, ∃ (p : ℕ) (c : Component Q p),
      mRun nba σsAbs
          (fun s => Classical.propDecidable s.Nonempty)
          (mInit nba (ModularSetup.single (Q := Q))) w n
        = MacroState.single p c
      ∧ p = ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).poolSize)
      ∧ c.arity = ((Soundness.macroStateSeqσ nba σsAbs
          (Packaging.initialMacroState nba hne) w
          (Packaging.htrans_of_total nba htotal w) n).comp).arity
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          c.sets ⟨j, h₁⟩ = ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).sets ⟨j, h₂⟩)
      ∧ (∀ (j : ℕ) (h₁ : j < c.arity)
          (h₂ : j < ((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).arity),
          (c.rank ⟨j, h₁⟩ : ℕ) = (((Soundness.macroStateSeqσ nba σsAbs
            (Packaging.initialMacroState nba hne) w
            (Packaging.htrans_of_total nba htotal w) n).comp).rank ⟨j, h₂⟩ : ℕ)) := by
  set base := Soundness.macroStateSeqσ nba σsAbs
    (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) with hbase
  intro n
  induction n with
  | zero =>
    refine ⟨1, startComponent nba hne, mInit_single_eq nba hne, rfl, rfl, ?_, ?_⟩
    · intro j h₁ h₂; rfl
    · intro j h₁ h₂; rfl
  | succ n ih =>
    obtain ⟨p, c, hrun, hp, har, hsets, hrank⟩ := ih
    subst hp
    have hstepEq : LeanNbadet.Determinize.step nba c (w n)
        = LeanNbadet.Determinize.step nba (base n).comp (w n) :=
      step_eq_of_compData har hsets hrank (w n)
    have hposM : 0 < (prune (LeanNbadet.Determinize.step nba c (w n))
        (dec := fun s => Classical.propDecidable s.Nonempty)).slice.length := by
      have h := Packaging.htrans_of_total nba htotal w n (base n)
      rw [normalize_length, ← hstepEq] at h
      exact h
    obtain ⟨c', heq', hcomp'⟩ := mTransition_single_eq_single nba c (w n)
      (fun s => Classical.propDecidable s.Nonempty) σsAbs hposM
    have hbaseSucc : base (n + 1)
        = Soundness.macroTransition nba (base n) (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      rw [hbase]
      exact Soundness.macroStateSeqσ_succ nba σsAbs
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
    have hpcard : (base n).poolSize ≤ Fintype.card Q := by
      dsimp only [base]
      exact singleBaseAny_poolSize_le_card nba σsAbs w hne htotal n
    have harcard : (base n).comp.arity ≤ Fintype.card Q :=
      Component.arity_le_card (base n).comp
    have hpa : (base n).poolSize + c.arity ≤ 2 * Fintype.card Q := by
      rw [har]
      nlinarith
    have hps : (MComponent.ofComponent c').toPreSlice
        = transSliceM nba (base n).comp (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n)) := by
      classical
      rw [hcomp', single_finalComp_toPreSlice,
        single_mergedSlices_any nba c (w n)
          (dec := fun s => Classical.propDecidable s.Nonempty) σsAbs hposM hpa]
      unfold transSliceM
      exact congrArg normalize (choose_mergeSlice_congr
        (ps₁ := (prune (LeanNbadet.Determinize.step nba c (w n))).slice)
        (ps₂ := (prune (LeanNbadet.Determinize.step nba (base n).comp (w n))).slice)
        σsAbs (by rw [hstepEq]) (by rw [hstepEq]) (by rw [hstepEq]) hposM _)
    have hlenT : (transSliceM nba (base n).comp (w n) σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).length = c'.arity := by
      rw [← hps, MComponent.toPreSlice_length]
      rfl
    have hpoolEq : mPool nba (MacroState.single (base n).poolSize c) (w n)
        (fun s => Classical.propDecidable s.Nonempty) σsAbs
        = (transSliceM nba (base n).comp (w n) σsAbs
          (Packaging.htrans_of_total nba htotal w n (base n))).length := by
      rw [MacroState.mPool, allRanks_single, List.length_map]
      have h2 : (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
          (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).length
          = c'.arity := by
        rw [show (mergedSlices nba (MacroState.single (base n).poolSize c) (w n)
            (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).length
            = (finalComp nba (MacroState.single (base n).poolSize c) (w n)
              (fun s => Classical.propDecidable s.Nonempty) σsAbs 0).arity
            from rfl,
          ← hcomp', MComponent.ofComponent_arity]
      rw [h2, hlenT]
    refine ⟨_, c', ?_, ?_, ?_, ?_, ?_⟩
    · rw [MacroState.mRun_succ, hrun, heq']
    · rw [hbaseSucc]
      exact hpoolEq
    · rw [hbaseSucc]
      change c'.arity = (transSliceM nba (base n).comp (w n) σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).length
      exact hlenT.symm
    · intro j h₁ h₂
      change c'.sets ⟨j, h₁⟩ = ((transSliceM nba (base n).comp (w n)
        σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).s
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            σsAbs (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.s hget
    · intro j h₁ h₂
      change (c'.rank ⟨j, h₁⟩ : ℕ) = (((transSliceM nba (base n).comp (w n)
        σsAbs
        (Packaging.htrans_of_total nba htotal w n (base n))).get ⟨j, hlenT ▸ h₁⟩).r : ℕ)
      have hget := congrArg (fun l => l[j]?) hps
      rw [List.getElem?_eq_getElem (l := transSliceM nba (base n).comp (w n)
            σsAbs (Packaging.htrans_of_total nba htotal w n (base n)))
          (hlenT ▸ h₁),
        List.getElem?_eq_getElem (l := (MComponent.ofComponent c').toPreSlice)
          (by rw [MComponent.toPreSlice_length]; exact h₁),
        Option.some.injEq] at hget
      rw [LeanNbadet.Determinize.toPreSlice_getElem] at hget
      exact congrArg PreEntry.r hget

/-- **Single-setup priority bridge, all regimes:** the modular single priority
    equals the base pipeline priority at every step.  On genuine-event steps
    this is `single_mPrio_base`; on `A = ∅` steps both sides use the fresh-rank
    odd convention. -/
lemma single_mPrio_base_all (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    mPrio nba (singleRun nba w n) (w n) (singleDec Q)
      = (prune (step nba ((singleBase nba w hne htotal n).comp) (w n))
          (dec := singleDec Q)).priority := by
  classical
  let base : Soundness.MacroStateAt Q :=
    Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
  change mPrio nba (singleRun nba w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
  have hpool' : p = base.poolSize := hpool
  subst hpool'
  have hstep : step nba c (w n) = step nba base.comp (w n) :=
    step_eq_of_compData har hsets hrank (w n)
  have hpcard : base.poolSize ≤ Fintype.card Q := by
    dsimp only [base]
    exact singleBase_poolSize_le_card nba w hne htotal n
  have harcard : base.comp.arity ≤ Fintype.card Q := by
    dsimp only [base]
    exact Component.arity_le_card (singleBase nba w hne htotal n).comp
  have harc : c.arity ≤ Fintype.card Q := by rw [har]; exact harcard
  rw [singleRun]
  change mPrio nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  rw [hrun]
  by_cases hA : pruneA (step nba c (w n)) = []
  · have hA' : pruneA (step nba base.comp (w n)) = [] := by rw [← hstep]; exact hA
    have hgreenEq := single_mGreen nba c (w n) (dec := singleDec Q)
    have hgreen : mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) = ∅ := by
      rw [hgreenEq, hstep]
      exact prune_green_eq_empty_of_A_empty nba _ _ hA'
    have hmk := single_mK_of_A_empty nba c (w n) (dec := singleDec Q) hA
    unfold mPrio
    rw [hmk]
    have hnotgreen : base.poolSize + c.arity
        ∉ mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) := by
      rw [hgreen]; simp
    dsimp only
    rw [ite_eq_right hnotgreen]
    rw [prune_priority_of_A_empty nba base.comp (w n) (dec := singleDec Q) hA']
    rw [har]
  · have hpa : base.poolSize + c.arity ≤ 2 * Fintype.card Q := by
      nlinarith [hpcard, harc]
    have hdom := domRank_lt_sentinel_of_pruneA_ne_nil nba c (w n) hA hpa
    rw [single_mPrio_base nba c (w n) (dec := singleDec Q) hdom, hstep]

lemma single_mPrio_base_all_any (nba : NA.Buchi Q Symbol) [Fintype Q] (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    mPrio nba (singleRunAny nba σsAbs w n) (w n) (singleDec Q)
      = (prune (step nba ((singleBaseAny nba σsAbs w hne htotal n).comp) (w n))
          (dec := singleDec Q)).priority := by
  classical
  let base : Soundness.MacroStateAt Q :=
    Soundness.macroStateSeqσ nba σsAbs
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) n
  change mPrio nba (singleRunAny nba σsAbs w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr_any nba σsAbs w hne htotal n
  have hpool' : p = base.poolSize := hpool
  subst hpool'
  have hstep : step nba c (w n) = step nba base.comp (w n) :=
    step_eq_of_compData har hsets hrank (w n)
  have hpcard : base.poolSize ≤ Fintype.card Q := by
    dsimp only [base]
    exact singleBaseAny_poolSize_le_card nba σsAbs w hne htotal n
  have harcard : base.comp.arity ≤ Fintype.card Q := by
    dsimp only [base]
    exact Component.arity_le_card (singleBaseAny nba σsAbs w hne htotal n).comp
  have harc : c.arity ≤ Fintype.card Q := by rw [har]; exact harcard
  rw [singleRunAny]
  change mPrio nba (mRun nba σsAbs
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q)
    = (prune (step nba base.comp (w n)) (dec := singleDec Q)).priority
  rw [hrun]
  by_cases hA : pruneA (step nba c (w n)) = []
  · have hA' : pruneA (step nba base.comp (w n)) = [] := by rw [← hstep]; exact hA
    have hgreenEq := single_mGreen nba c (w n) (dec := singleDec Q)
    have hgreen : mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) = ∅ := by
      rw [hgreenEq, hstep]
      exact prune_green_eq_empty_of_A_empty nba _ _ hA'
    have hmk := single_mK_of_A_empty nba c (w n) (dec := singleDec Q) hA
    unfold mPrio
    rw [hmk]
    have hnotgreen : base.poolSize + c.arity
        ∉ mGreen nba (MacroState.single base.poolSize c) (w n) (singleDec Q) := by
      rw [hgreen]; simp
    dsimp only
    rw [ite_eq_right hnotgreen]
    rw [prune_priority_of_A_empty nba base.comp (w n) (dec := singleDec Q) hA']
    rw [har]
  · have hpa : base.poolSize + c.arity ≤ 2 * Fintype.card Q := by
      nlinarith [hpcard, harc]
    have hdom := domRank_lt_sentinel_of_pruneA_ne_nil nba c (w n) hA hpa
    rw [single_mPrio_base nba c (w n) (dec := singleDec Q) hdom, hstep]

/-- **Single-tuple priority sequence equality:** the modular single DPA and the
    executable base `determinizeG` emit the same priority at every step. -/
theorem mDPA_single_prioSeq_eq_determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)).prioSeq w
      = (determinizeG nba (identityEMergeStrategy (Q := Q))
          (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  rw [mDPA_prioSeq]
  rw [prioSeq_eq_pipeline_G nba (identityEMergeStrategy (Q := Q))
    (identityMergeStrategy Q) strategyCorr_identity htotal hne w n]
  exact single_mPrio_base_all nba w hne htotal n

/-- The modular single-tuple DPA and executable base DPA have identical
priority sequences for every compatible strategy pair. -/
theorem mDPA_single_prioSeq_eq_determinizeG_any [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q) σsAbs).prioSeq w
      = (determinizeG nba σs (startSlice nba) (startSlice_rank_lt nba)).prioSeq w := by
  funext n
  rw [mDPA_prioSeq]
  rw [prioSeq_eq_pipeline_G nba σs σsAbs hσ htotal hne w n]
  exact single_mPrio_base_all_any nba σsAbs w hne htotal n

end LeanNbadet.Determinize
