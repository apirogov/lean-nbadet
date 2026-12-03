/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.RankZero
public import LeanNbadet.Determinize.Modular.Settled
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Determinize.Correctness.Packaging
public import LeanNbadet.Prelim.Konig
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# The tail interface (M5 Layer 2, opt:252–273)

The correctness theorem of the modular construction
(`optimizations.tex` theorem p.273) decomposes into four obligations that all
speak about the *tail* of a run, once the run has settled into a single
tuple.  This module states that interface and proves the capstone
`modular_complete` from it, so that filling in the four obligations (Layer 3,
plus the per-instance `SCCPreserving` of Layer 4) does not change the
capstone.

The four obligations:

* soundness analysis (`Accepts nba w → ∃ i N, TailSound …`): an accepting NBA
  run eventually stays in one tuple `i` (Layer 1: `mRun_final_tuple`) and the
  global dominating rank becomes eventually always green (Layer 3);
* soundness transfer (`TailSound … → Accepts (mDPA …) w`): eventual-always
  green dominating rank ⟹ the emitted priorities are eventually even, hence
  the min-i.o. priority is even (Layer 3, needs the priority bound);
* completeness analysis (`Accepts (mDPA …) w → ∃ i j r, TailComplete …`): the
  even min-i.o. priority `2r` is emitted by the green rank `r`, which is
  carried by one tuple `i` from some time `j` on (Layer 3, rank stabilization);
* completeness transfer (`TailComplete … → Accepts nba w`): the tuple `i`
  whose tracked sets realize the rank `r` forever contains an accepting NBA
  run (Layer 3, König extraction).

Thesis references: `opt` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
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

/-- **Rank `0` green forces `mK = 0`** (there is no smaller rank). -/
lemma mK_eq_zero_of_zero_mem_mGreen (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : 0 ∈ mGreen nba s x dec) : mK nba s x dec = 0 := by
  have hmem : 0 ∈ mEvents nba s x dec := Or.inl h
  unfold mK
  rw [dite_eq_left ⟨0, hmem⟩]
  exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)

/-- **Global green/red disjointness:** no rank is both a global green and a
    global red signal (`mGreen ∩ mRed = ∅`).  Same-tuple collisions are killed
    by `mPruneOf_not_mem_green_of_mem_red`, cross-tuple ones by
    `mPruneOf_not_green_of_red_of_ne` (the relocated tuples' rank sets are
    disjoint). -/
lemma mGreen_disjoint_mRed (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    Disjoint (mGreen nba s x dec) (mRed nba s x dec) := by
  refine Set.disjoint_left.mpr ?_
  intro r hg hr
  rw [mGreen, Set.mem_iUnion] at hg
  rw [mRed, Set.mem_iUnion] at hr
  obtain ⟨i, hgi⟩ := hg
  obtain ⟨j, hrj⟩ := hr
  by_cases hij : i = j
  · subst hij
    exact mPruneOf_not_mem_green_of_mem_red nba s x dec i hrj hgi
  · exact mPruneOf_not_green_of_red_of_ne nba s x dec (Ne.symm hij) hrj hgi

/-- **A green rank is never red** (corollary of `mGreen_disjoint_mRed`). -/
lemma not_mem_mRed_of_mem_mGreen (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ mGreen nba s x dec) : r ∉ mRed nba s x dec :=
  (Set.disjoint_left.mp (mGreen_disjoint_mRed nba s x dec)) h

/-- **Modular rank-`0` red elimination (prefix form):** if the relocated
    component of tuple `i` splits as `front ++ e₀ :: back` with `e₀.r = 0` and
    a non-empty entry somewhere in `front`, then rank `0` is not red in tuple
    `i`'s prune.  This is the modular wrapper around
    `prune_zero_not_red_of_prefix`; the settled-tuple regime supplies the
    prefix hypothesis (a non-empty left child precedes the rank-`0` right
    child). -/
lemma mPruneOf_zero_not_red_of_prefix (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (front back : PreSlice Q) (e0 : PreEntry Q)
    (hps : ((mReloc nba s x).comps i).toPreSlice = front ++ e0 :: back)
    (he0 : e0.r = 0) (hfront : ∃ y ∈ front, y.s.Nonempty) :
    0 ∉ (mPruneOf nba s x dec i).red := by
  rw [mPruneOf, MComponent.mPrune, hps]
  exact prune_zero_not_red_of_prefix front back e0 he0 hfront

/-- **Modular rank-`0` red elimination (two-head form):** if the relocated
    component of tuple `i` begins `e₀ :: e₁ :: rest`, with `e₀.r ≠ 0` (the
    rank-`0` entry is a right child, so not the head) and one of the first two
    entries non-empty, then rank `0` is not red.  The two-head shape is what the
    modular `step` produces (position `0`/`1` are the left/right children of the
    leftmost parent), so this is the form the settled-regime argument targets. -/
lemma mPruneOf_zero_not_red_of_two_head (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (e0 e1 : PreEntry Q) (rest : PreSlice Q)
    (hps : ((mReloc nba s x).comps i).toPreSlice = e0 :: e1 :: rest)
    (he0 : e0.r ≠ 0) (h : e0.s.Nonempty ∨ e1.s.Nonempty) :
    0 ∉ (mPruneOf nba s x dec i).red := by
  rw [mPruneOf, MComponent.mPrune, hps]
  exact prune_zero_not_red_of_two_head e0 e1 rest he0 h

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

/-- Along the modular run (from step 1 on), the rank pool is at most `|Q|`. -/
lemma mRun_poolSize_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {n : ℕ} (hn : 1 ≤ n) :
    (mRun nba σs dec (mInit nba σ) w n).poolSize ≤ Fintype.card Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [MacroState.mRun_succ]
  exact mTransition_poolSize_le_card nba _ (w k) dec σs

/-- Along the modular run (from step 1 on), the total arity is at most `m|Q|`. -/
lemma mRun_totalArity_le (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {n : ℕ} (hn : 1 ≤ n) :
    (mRun nba σs dec (mInit nba σ) w n).totalArity ≤ σ.m * Fintype.card Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [MacroState.mRun_succ]
  exact mTransition_totalArity_le nba _ (w k) dec σs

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

/-- **Converse of `ranksAtEmpty_mem_of_empty`**: every rank recorded in
    `ranksAtEmpty` is the rank of an empty entry of the pre-slice. -/
lemma ranksAtEmpty_exists_empty (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    ∃ e ∈ ps, e.r = r ∧ ¬ e.s.Nonempty := by
  have key : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ ac.ranksAtEmpty ∨ r ∈ tr ∨ ∃ e ∈ l, e.r = r ∧ ¬ e.s.Nonempty := by
    intro l held tr ac
    induction l generalizing held tr ac with
    | nil =>
      intro h
      cases held with
      | none => exact Or.inl (by simpa only [pruneWalk] using h)
      | some e => exact Or.inl (by simpa only [pruneWalk] using h)
    | cons hd tl ih =>
      simp only [pruneWalk]
      by_cases hhd : hd.s.Nonempty
      · rw [ite_eq_left hhd]
        cases held with
        | none =>
          intro h
          rcases ih (some hd) [] _ h with a | b | c
          · exact Or.inl a
          · exact absurd b (by simp)
          · obtain ⟨e, he, her, hne⟩ := c
            exact Or.inr (Or.inr ⟨e, List.mem_cons_of_mem hd he, her, hne⟩)
        | some hh =>
          intro h
          rcases ih (some hd) [] _ h with a | b | c
          · exact Or.inl a
          · exact absurd b (by simp)
          · obtain ⟨e, he, her, hne⟩ := c
            exact Or.inr (Or.inr ⟨e, List.mem_cons_of_mem hd he, her, hne⟩)
      · rw [ite_eq_right hhd]
        intro h
        rcases ih held (hd.r :: tr) _ h with a | b | c
        · rcases List.mem_cons.mp a with rfl | a'
          · exact Or.inr (Or.inr ⟨hd, List.mem_cons_self, rfl, hhd⟩)
          · exact Or.inl a'
        · rcases List.mem_cons.mp b with rfl | b'
          · exact Or.inr (Or.inr ⟨hd, List.mem_cons_self, rfl, hhd⟩)
          · exact Or.inr (Or.inl b')
        · obtain ⟨e, he, her, hne⟩ := c
          exact Or.inr (Or.inr ⟨e, List.mem_cons_of_mem hd he, her, hne⟩)
  rcases key ps none [] _ hr with a | b | c
  · exact absurd a (by simp)
  · exact absurd b (by simp)
  · exact c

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


/-- Global eventual event activity implies event activity at the `k`-hits. -/
lemma mRun_hev_hits_of_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {k : ℕ}
    (h : ∀ᶠ n in atTop,
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty) :
    ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty :=
  h.mono fun _ hn _ => hn

/-- Global event activity at hits, from an arbitrary start macro-state. -/
lemma mRun_hev_hits_of_global_from (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (s0 : MacroState Q σ) {k : ℕ}
    (h : ∀ᶠ n in atTop,
      (mEvents nba (mRun nba σs dec s0 w n) (w n) dec).Nonempty) :
    ∀ᶠ n in atTop, mK nba (mRun nba σs dec s0 w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec s0 w n) (w n) dec).Nonempty :=
  h.mono fun _ hn _ => hn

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

/-- A dominating rank `k` below the sentinel is an event (green or red) when
    `mK = k`: the event set is nonempty, so `mK` is its infimum. -/
lemma mem_events_of_mK_eq (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (hk : k < s.stepPool + σ.m + 1) (h : mK nba s x dec = k) :
    k ∈ mEvents nba s x dec := by
  by_contra hne
  unfold mK at h
  by_cases hev : (mEvents nba s x dec).Nonempty
  · rw [dite_eq_left hev] at h
    exact hne (h ▸ Nat.sInf_mem hev)
  · rw [dite_eq_right hev] at h
    omega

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

/-- A green rank at time `n` yields a nonempty successor component at time
    `n + 1`: the nonempty pruned entry's states survive prune/merge into the
    successor tuple. -/
lemma exists_nonempty_succComp_of_green (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) [Fintype Q] (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) {n : ℕ}
    {i : Fin σ.m} {r : ℕ}
    (h : r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) :
    ((mRun nba σs dec (mInit nba σ) w (n + 1)).comps i).Qt.Nonempty := by
  obtain ⟨e, he, _, hne⟩ := exists_slice_entry_of_green nba _ (w n) dec i h
  obtain ⟨q, hq⟩ := hne
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  have hj' : j < (prune (((mReloc nba (mRun nba σs dec (mInit nba σ) w n)
      (w n)).comps i).toPreSlice) (dec := dec)).slice.length := by
    simpa only [MacroState.mPruneOf, MComponent.mPrune] using hj
  have hq_in : q ∈ ((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Qt := by
    have hsub := prune_slice_entry_s_subset
      (((mReloc nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).toPreSlice)
      (dec := dec) ⟨j, hj'⟩
    rw [← hje] at hq
    have := hsub hq
    rwa [toPreSlice_Qt] at this
  have hq_final := mReloc_Qt_subset_finalComp nba
    (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i hq_in
  refine ⟨q, ?_⟩
  rw [MacroState.mRun_succ]
  exact hq_final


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
      (fun s => Classical.propDecidable s.Nonempty) hposM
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

/-- **Single-setup dominating-rank bridge (genuine-event regime)**: when the
    base transition on the σ-general sequence has a genuine event
    (`domRank < 2|Q|+1`), the modular single run's global `mK` equals that
    base `domRank`.  Transports `single_mK` across `mRun_single_corr` via
    `step_eq_of_compData`. -/
lemma single_mK_base (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (n : ℕ)
    (hnd : (prune (step nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
        n).comp) (w n))
        (dec := (fun s => Classical.propDecidable s.Nonempty))).domRank
        < 2 * Fintype.card Q + 1) :
    mK nba (mRun nba (identityMergeStrategy Q) (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty)
      = (prune (step nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp) (w n)) (dec := (fun s => Classical.propDecidable s.Nonempty))).domRank := by
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
  subst hpool
  have hstep : LeanNbadet.Determinize.step nba c (w n)
      = LeanNbadet.Determinize.step nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp) (w n) := step_eq_of_compData har hsets hrank (w n)
  have hnd' : (prune (LeanNbadet.Determinize.step nba c (w n))
      (dec := (fun s => Classical.propDecidable s.Nonempty))).domRank
      < 2 * Fintype.card Q + 1 := by rw [hstep]; exact hnd
  rw [hrun, single_mK nba c (w n) (dec := (fun s => Classical.propDecidable s.Nonempty)) hnd']
  rw [hstep]

/-- **Single-setup red-signal bridge**: the modular single run's global `mRed`
    is the base red signal plus the fresh rank `poolSize + arity` left in red
    by `relocate`'s appended empty set.  Transports `single_mRed` across
    `mRun_single_corr`. -/
lemma single_mRed_base (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (n : ℕ) :
    mRed nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty)
      = (prune (step nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp) (w n)) (dec := (fun s => Classical.propDecidable s.Nonempty))).red
        ∪ {(Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
            n).poolSize
          + ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
            n).comp).arity} := by
  obtain ⟨p, c, hrun, hpool, har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
  subst hpool
  have hstep : LeanNbadet.Determinize.step nba c (w n)
      = LeanNbadet.Determinize.step nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp) (w n) := step_eq_of_compData har hsets hrank (w n)
  rw [hrun, single_mRed nba c (w n)
      (dec := (fun s => Classical.propDecidable s.Nonempty)), hstep, har]

/-- **The rank `0` is never red in the single setup**: the base red signal
    never contains `0` (`zero_not_red`), and the fresh rank `poolSize + arity`
    is positive. -/
lemma single_zero_not_mem_mRed (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    0 ∉ mRed nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty) := by
  classical
  rw [single_mRed_base nba w hne htotal n, Set.mem_union]
  rintro (hbase | hfresh)
  · exact Completeness.zero_not_red nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
      n).comp) (w n) htotal hbase
  · rw [Set.mem_singleton_iff] at hfresh
    have har : 1 ≤ ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
        n).comp).arity :=
      ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
        n).comp).arity_pos
    omega

/-- Compact-form rank-0-never-red for the single run. -/
lemma single_zero_not_mem_mRed' (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    (0 : ℕ) ∉ mRed nba (singleRun nba w n) (w n) (singleDec Q) := by
  change (0 : ℕ) ∉ mRed nba (mRun nba (identityMergeStrategy Q)
    (fun s => Classical.propDecidable s.Nonempty)
    (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
    (fun s => Classical.propDecidable s.Nonempty)
  exact single_zero_not_mem_mRed nba w hne htotal n

/-- **Single-setup dominating-rank bound**: the modular global `mK` of the
    single run is at most `2|Q|` (below the sentinel).  Both regimes: genuine
    gives `mK = domRank ≤ poolSize + arity`, the `A = ∅` regime gives the fresh
    rank `poolSize + arity`; both bounded by `|Q| + |Q|`. -/
lemma single_mK_le_card (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (n : ℕ) :
    mK nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty) ≤ 2 * Fintype.card Q := by
  classical
  have hcard : 1 ≤ Fintype.card Q := by
    obtain ⟨q, -⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨q⟩
  have hpcAll : ∀ m, (singleBase nba w hne htotal m).poolSize ≤ Fintype.card Q := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hpool0 : (singleBase nba w hne htotal 0).poolSize = 1 := by
        change (Packaging.initialMacroState nba hne).poolSize = 1
        rw [Packaging.initialMacroState_poolSize]
        rfl
      omega
    · exact Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) m hm
  by_cases hA : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) = []
  · obtain ⟨p, c, hrun, hpool', har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
    have hpoolB : p = (singleBase nba w hne htotal n).poolSize := hpool'
    subst hpoolB
    have hc : c = (singleBase nba w hne htotal n).comp := component_eq_of_data har hsets hrank
    have hAc : pruneA (step nba c (w n)) = [] := by rw [hc]; exact hA
    rw [hrun, single_mK_of_A_empty nba c (w n)
      (dec := fun s => Classical.propDecidable s.Nonempty) hAc]
    have har' : c.arity ≤ Fintype.card Q := Component.arity_le_card c
    have hpc := hpcAll n
    omega
  · have hpa : (singleBase nba w hne htotal n).poolSize
        + ((singleBase nba w hne htotal n).comp).arity ≤ 2 * Fintype.card Q := by
      have hpc := hpcAll n
      have har' : ((singleBase nba w hne htotal n).comp).arity ≤ Fintype.card Q :=
        Component.arity_le_card _
      omega
    have hnd := domRank_lt_sentinel_of_pruneA_ne_nil nba
      ((singleBase nba w hne htotal n).comp) (w n) hA hpa
    rw [single_mK_base nba w hne htotal n hnd]
    have hpaE : (Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).poolSize
        + ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp).arity ≤ 2 * Fintype.card Q := hpa
    have hndE : (prune (step nba ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp) (w n))).domRank < 2 * Fintype.card Q + 1 := hnd
    rcases domRank_le_poolSize_plus_arity nba
      ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
        n).comp) (w n) with h | h
    · omega
    · omega

/-- **The single-setup event set is always nonempty**: the modular red signal
    always contains the fresh rank `poolSize + arity` left by `relocate`. -/
lemma single_mEvents_nonempty (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (n : ℕ) :
    (mEvents nba (singleRun nba w n) (w n) (singleDec Q)).Nonempty := by
  classical
  obtain ⟨p, c, hrun, -, -, -, -⟩ := mRun_single_corr nba w hne htotal n
  have hm : mRed nba (singleRun nba w n) (w n) (singleDec Q)
      = (prune (LeanNbadet.Determinize.step nba c (w n))).red ∪ {p + c.arity} := by
    change mRed nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty)
      = (prune (LeanNbadet.Determinize.step nba c (w n))).red ∪ {p + c.arity}
    rw [hrun]
    exact single_mRed nba c (w n) (dec := fun s => Classical.propDecidable s.Nonempty)
  refine ⟨p + c.arity, ?_⟩
  rw [mEvents, hm]
  exact Or.inr (Set.mem_union_right _ (Set.mem_singleton _))

/-- **Single-setup k-conjunct of `TailSound`**: the extracted rank `k` (below the
    sentinel) dominates the modular global `mK` eventually, `mK = k`
    infinitely often, and whenever `mK = k` the rank `k` is not red.  Combines
    `Soundness.exists_k_never_redσ` with the regime case split
    (`single_mK_base` vs `single_mK_of_A_empty`) and `single_mRed_base`. -/
theorem single_k_conjunct (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ k : ℕ, k < 2 * Fintype.card Q + 1 ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty)) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty) = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty) = k →
        k ∉ mRed nba (mRun nba (identityMergeStrategy Q)
          (fun s => Classical.propDecidable s.Nonempty)
          (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
          (fun s => Classical.propDecidable s.Nonempty)) := by
  classical
  obtain ⟨k, N₁, hN₁, hdom, hhits, hnr⟩ :=
    Soundness.exists_k_never_redσ nba (identityMergeStrategy Q) w haccept
      (Packaging.initialMacroState nba hne)
      (Packaging.initialMacroState_hinit nba hne (Soundness.acceptingRun_start nba w haccept))
      (Packaging.htrans_of_total nba htotal w)
  have hdomB : ∀ i ≥ N₁, k ≤
      (prune (step nba ((singleBase nba w hne htotal i).comp) (w i))).domRank := hdom
  have hhitsB : ∀ d, ∃ i ≥ d,
      (prune (step nba ((singleBase nba w hne htotal i).comp) (w i))).domRank = k := hhits
  have hhitsF : ∃ᶠ n in atTop,
      (prune (step nba ((singleBase nba w hne htotal n).comp) (w n))).domRank = k :=
    (Filter.frequently_atTop).2 hhitsB
  have hnrB : ∀ i ≥ N₁,
      (prune (step nba ((singleBase nba w hne htotal i).comp) (w i))).domRank = k →
      k ∉ (prune (step nba ((singleBase nba w hne htotal i).comp) (w i))).red := hnr
  obtain ⟨N₂, hpool⟩ :=
    Soundness.poolSize_ge_k_eventuallyσ nba (identityMergeStrategy Q) w haccept
      (Packaging.initialMacroState nba hne)
      (Packaging.initialMacroState_hinit nba hne (Soundness.acceptingRun_start nba w haccept))
      (Packaging.htrans_of_total nba htotal w) k ⟨N₁, hdom⟩
  have hk_lt : k < 2 * Fintype.card Q + 1 := by
    obtain ⟨i, hi_ge, hredne⟩ :=
      Soundness.red_ne_empty_ioσ nba (identityMergeStrategy Q) w haccept
        (Packaging.initialMacroState nba hne)
        (Packaging.initialMacroState_hinit nba hne (Soundness.acceptingRun_start nba w haccept))
        (Packaging.htrans_of_total nba htotal w) (max N₁ 1)
    have hi1 : 1 ≤ i := by omega
    have hle : (prune (step nba ((singleBase nba w hne htotal i).comp) (w i))).domRank
        ≤ (singleBase nba w hne htotal i).poolSize
          + ((singleBase nba w hne htotal i).comp).arity :=
      domRank_le_poolSize_plus_arity_of_red_ne nba
        (singleBase nba w hne htotal i).comp (w i) hredne
    have hpc : (singleBase nba w hne htotal i).poolSize ≤ Fintype.card Q :=
      Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
        (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) i hi1
    have har : ((singleBase nba w hne htotal i).comp).arity ≤ Fintype.card Q :=
      Component.arity_le_card (singleBase nba w hne htotal i).comp
    have hdomi := hdomB i (by omega)
    omega
  refine ⟨k, hk_lt, ?_, ?_, ?_⟩
  · refine (eventually_ge_atTop (max N₁ N₂)).mono ?_
    intro n hn
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    by_cases hA : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) = []
    · obtain ⟨p, c, hrun, hpool', har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
      have hpoolB : p = (singleBase nba w hne htotal n).poolSize := hpool'
      subst hpoolB
      have hc : c = (singleBase nba w hne htotal n).comp :=
        component_eq_of_data har hsets hrank
      have hAc : pruneA (step nba c (w n)) = [] := by rw [hc]; exact hA
      rw [hrun, single_mK_of_A_empty nba c (w n)
        (dec := fun s => Classical.propDecidable s.Nonempty) hAc]
      have := hpool n hn2
      omega
    · have hne' : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) ≠ [] := hA
      have hpa : (singleBase nba w hne htotal n).poolSize
          + ((singleBase nba w hne htotal n).comp).arity ≤ 2 * Fintype.card Q := by
        have hpc : (singleBase nba w hne htotal n).poolSize ≤ Fintype.card Q :=
          Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
            n (by omega)
        have har := Component.arity_le_card (singleBase nba w hne htotal n).comp
        omega
      have hnd := domRank_lt_sentinel_of_pruneA_ne_nil nba
        ((singleBase nba w hne htotal n).comp) (w n) hne' hpa
      rw [single_mK_base nba w hne htotal n hnd]
      exact hdomB n hn1
  · refine ((hhitsF.and_eventually (eventually_ge_atTop N₁))).mono ?_
    rintro n ⟨hdom_eq, hn1⟩
    by_cases hA : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) = []
    · exfalso
      rw [prune_domRank', hA] at hdom_eq
      change 2 * Fintype.card Q + 1 = k at hdom_eq
      omega
    · have hne' : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) ≠ [] := hA
      have hpa : (singleBase nba w hne htotal n).poolSize
          + ((singleBase nba w hne htotal n).comp).arity ≤ 2 * Fintype.card Q := by
        have hpc : (singleBase nba w hne htotal n).poolSize ≤ Fintype.card Q :=
          Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
            (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
            n (by omega)
        have har := Component.arity_le_card (singleBase nba w hne htotal n).comp
        omega
      have hnd := domRank_lt_sentinel_of_pruneA_ne_nil nba
        ((singleBase nba w hne htotal n).comp) (w n) hne' hpa
      rw [single_mK_base nba w hne htotal n hnd]
      exact hdom_eq
  · refine (eventually_ge_atTop (max N₁ N₂)).mono ?_
    intro n hn hmk
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    rw [single_mRed_base nba w hne htotal n]
    rw [Set.mem_union]
    rintro (hred | hfresh)
    · by_cases hA : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) = []
      · have hmem := (mem_pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) k).mpr
          (Or.inr hred)
        rw [hA] at hmem
        exact nomatch hmem
      · have hne' : pruneA (step nba ((singleBase nba w hne htotal n).comp) (w n)) ≠ [] := hA
        have hpa : (singleBase nba w hne htotal n).poolSize
            + ((singleBase nba w hne htotal n).comp).arity ≤ 2 * Fintype.card Q := by
          have hpc : (singleBase nba w hne htotal n).poolSize ≤ Fintype.card Q :=
            Soundness.macroStateSeqσ_poolSize_le_card nba (identityMergeStrategy Q)
              (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
              n (by omega)
          have har := Component.arity_le_card (singleBase nba w hne htotal n).comp
          omega
        have hnd := domRank_lt_sentinel_of_pruneA_ne_nil nba
          ((singleBase nba w hne htotal n).comp) (w n) hne' hpa
        rw [single_mK_base nba w hne htotal n hnd] at hmk
        exact hnrB n hn1 hmk hred
    · rw [Set.mem_singleton_iff] at hfresh
      have hpk : k ≤ (Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).poolSize := hpool n hn2
      have har1 : 1 ≤ ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp).arity :=
        ((Soundness.macroStateSeqσ nba (identityMergeStrategy Q)
          (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w)
          n).comp).arity_pos
      omega

/-- **Single-setup `TailSound`** (obligation #1 for `σ = single`, identity
    strategy): an accepting word yields the soundness tail condition with the
    accepting run tracked by tuple `0` from the start, and the k-conjunct from
    `single_k_conjunct`. -/
theorem tailSound_single (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ N : ℕ, TailSound nba (ModularSetup.single (Q := Q))
      (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q) w
      (0 : Fin (ModularSetup.single (Q := Q)).m) N := by
  obtain ⟨k, hk_lt, hdom, hhits, hnr⟩ := single_k_conjunct nba w hne htotal haccept
  have hk_ltB : k < rankBound Q (ModularSetup.single (Q := Q)) := by
    have hb : rankBound Q (ModularSetup.single (Q := Q))
        = 2 * Fintype.card Q + 1 + 3 * 2 * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hgen : ∀ᶠ n in atTop,
      mK nba (singleRun nba w n) (w n) (singleDec Q) = k →
        k ∈ mGreen nba (singleRun nba w n) (w n) (singleDec Q) := by
    refine hnr.mono ?_
    intro n himp hmk
    have hmk' : mK nba (singleRun nba w n) (w n) (singleDec Q) = k := hmk
    have hn' : k ∉ mRed nba (singleRun nba w n) (w n) (singleDec Q) := himp hmk
    have hev := single_mEvents_nonempty nba w hne htotal n
    have hmem : k ∈ mEvents nba (singleRun nba w n) (w n) (singleDec Q) := by
      rw [← hmk']
      unfold mK
      rw [dite_eq_left hev]
      exact Nat.sInf_mem hev
    rw [mEvents, Set.mem_union] at hmem
    rcases hmem with hg | hr
    · exact hg
    · exact absurd hr hn'
  refine ⟨0, ?_, ?_⟩
  · exact ⟨Soundness.acceptingRun nba w haccept, Soundness.acceptingRun_start nba w haccept,
      Soundness.acceptingRun_trans nba w haccept, Soundness.acceptingRun_inf_accept nba w haccept,
      fun n _ => single_tracks nba w hne htotal haccept n⟩
  · exact ⟨k, hk_ltB, hdom, hhits, hgen⟩

/-- **Single-setup soundness** (obligation #2 for `σ = single`): every word
    accepted by the NBA is accepted by the modular DPA. -/
theorem mDPA_single_accepts (nba : NA.Buchi Q Symbol) [Fintype Q] (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (haccept : ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q))
      (fun s => Classical.propDecidable s.Nonempty) (identityMergeStrategy Q)) w := by
  obtain ⟨N, h⟩ := tailSound_single nba w hne htotal haccept
  exact accepts_of_tailSound nba (ModularSetup.single (Q := Q))
    (identityMergeStrategy Q) (fun s => Classical.propDecidable s.Nonempty) w h

/-- **Single-setup red stabilization** (the red-finitely-often part of
    obligation #3): the green i.o. rank `r` with no smaller priority i.o. is
    red only finitely often. -/
lemma single_red_fin_of_accepts (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {r : ℕ}
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (singleRun nba w n) (w n) (singleDec Q) = p) :
    ∀ᶠ n in atTop, r ∉ mRed nba (singleRun nba w n) (w n) (singleDec Q) := by
  classical
  have hno_small : ∀ s < r, ¬ ∃ᶠ n in atTop,
      s ∈ mEvents nba (singleRun nba w n) (w n) (singleDec Q) := by
    intro s hsr hf
    have hshort : ∃ᶠ n in atTop,
        mPrio nba (singleRun nba w n) (w n) (singleDec Q) < 2 * r + 2 := by
      refine hf.mono ?_
      intro n hn
      have hle := mPrio_le_two_mul_add_two_of_mem_events nba
        (singleRun nba w n) (w n) (singleDec Q) hn
      omega
    have hge := Completeness.eventually_ge_of_no_iio
      (fun n => mPrio nba (singleRun nba w n) (w n) (singleDec Q)) (2 * r + 2) hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop,
      ∀ s, s ∈ mEvents nba (singleRun nba w n) (w n) (singleDec Q) → r ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ mEvents nba (singleRun nba w n) (w n) (singleDec Q)) →
        ∀ᶠ n in atTop,
          ∀ s < m, s ∉ mEvents nba (singleRun nba w n) (w n) (singleDec Q) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop,
            m ∉ mEvents nba (singleRun nba w n) (w n) (singleDec Q) :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key r hno_small).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · rw [hr0]
    exact Filter.Eventually.of_forall (fun n => single_zero_not_mem_mRed' nba w hne htotal n)
  · by_contra h
    have hfreq : ∃ᶠ n in atTop,
        r ∈ mRed nba (singleRun nba w n) (w n) (singleDec Q) :=
      (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
    have hodd : ∃ᶠ n in atTop,
        mPrio nba (singleRun nba w n) (w n) (singleDec Q) = 2 * r + 1 := by
      refine (hfreq.and_eventually hno_active).mono ?_
      intro n hn
      obtain ⟨hred, hna⟩ := hn
      have hmkeq : mK nba (singleRun nba w n) (w n) (singleDec Q) = r := by
        unfold mK
        rw [dite_eq_left (show (mEvents nba (singleRun nba w n) (w n)
            (singleDec Q)).Nonempty from ⟨r, Or.inr hred⟩)]
        exact le_antisymm (Nat.sInf_le (Or.inr hred))
          (le_csInf ⟨r, Or.inr hred⟩ (fun b hb => hna b hb))
      have hnotg : mK nba (singleRun nba w n) (w n) (singleDec Q)
          ∉ mGreen nba (singleRun nba w n) (w n) (singleDec Q) := by
        obtain ⟨p, c, hrun, -, -, -, -⟩ := mRun_single_corr nba w hne htotal n
        have hredc : r ∈ mRed nba (MacroState.single p c) (w n) (singleDec Q) := by
          change r ∈ mRed nba (mRun nba (identityMergeStrategy Q)
            (fun s => Classical.propDecidable s.Nonempty)
            (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
            (fun s => Classical.propDecidable s.Nonempty) at hred
          rw [hrun] at hred
          exact hred
        rw [hmkeq]
        rw [show singleRun nba w n = MacroState.single p c from hrun]
        exact single_not_mem_mGreen_of_mem_mRed nba c (w n) (dec := singleDec Q) hredc
      rw [mPrio_eq_of_not_green nba (singleRun nba w n) (w n) (singleDec Q) hnotg, hmkeq]
    exact hno (2 * r + 1) (by omega) hodd

/-- **Single-setup `TailComplete` analysis** (obligation #3 for `σ = single`):
    if the modular single DPA accepts `w`, then the completeness tail condition
    holds with tuple `0`, start `0`, and the extracted rank `r`. -/
theorem tailComplete_single_of_accepts (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q))
      (singleDec Q) (identityMergeStrategy Q)) w) :
    ∃ j r : ℕ, TailComplete nba (ModularSetup.single (Q := Q))
      (singleDec Q) (identityMergeStrategy Q) w
      (0 : Fin (ModularSetup.single (Q := Q)).m) j r := by
  classical
  obtain ⟨r, hgreen_io, hno⟩ := single_green_frequently_of_accepts nba w hacc
  have hred_fin := single_red_fin_of_accepts nba w hne htotal hno
  have hr_lt : r < rankBound Q (ModularSetup.single (Q := Q)) := by
    obtain ⟨n, hn⟩ := hgreen_io.exists
    have hn1' : mK nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty) = r := hn.1
    have hle := single_mK_le_card nba w hne htotal n
    rw [hn1'] at hle
    have hb : rankBound Q (ModularSetup.single (Q := Q))
        = 2 * Fintype.card Q + 1 + 3 * 2 * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hgreen0_io : ∃ᶠ n in atTop,
      r ∈ (mPruneOf nba (singleRun nba w n) (w n) (singleDec Q) 0).green := by
    refine hgreen_io.mono ?_
    intro n hn
    have hmem := hn.2
    rw [mGreen] at hmem
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hi0 : i = 0 := by
      apply Fin.ext
      have hm : (ModularSetup.single (Q := Q)).m = 1 := rfl
      omega
    rw [hi0] at hi
    rw [hn.1] at hi
    exact hi
  have hprio_io : ∃ᶠ n in atTop,
      mPrio nba (singleRun nba w n) (w n) (singleDec Q) = 2 * r + 2 := by
    refine hgreen_io.mono ?_
    intro n hn
    rw [mPrio_eq_of_green nba (singleRun nba w n) (w n) (singleDec Q) hn.2, hn.1]
  have hQs : ∀ n, ((singleRun nba w n).Qs).Nonempty := by
    intro n
    obtain ⟨p, c, hrun, -, -, -, -⟩ := mRun_single_corr nba w hne htotal n
    rw [show singleRun nba w n = MacroState.single p c from hrun]
    obtain ⟨j⟩ : Nonempty (Fin c.arity) := Fin.pos_iff_nonempty.mp c.arity_pos
    obtain ⟨q, hq⟩ := c.nonempty j
    refine ⟨q, ?_⟩
    rw [MacroState.mem_Qs]
    exact Or.inr ⟨0, (MComponent.mem_Qt (MComponent.ofComponent c)).mpr ⟨j, hq⟩⟩
  have hred_finE : ∀ᶠ n in atTop, r ∉ mRed nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) := hred_fin
  have hgreen0_ioE : ∃ᶠ n in atTop, r ∈ (mPruneOf nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) 0).green := hgreen0_io
  have hprio_ioE : ∃ᶠ n in atTop, mPrio nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) = 2 * r + 2 := hprio_io
  have hnoE : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop, mPrio nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) = p := hno
  have hQsE : ∀ n, ((mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n).Qs).Nonempty := hQs
  have hred0 : ∀ᶠ n in atTop, r ∉ (mPruneOf nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) 0).red := by
    refine hred_finE.mono ?_
    intro n hn hmem
    exact hn (Set.mem_iUnion.mpr ⟨0, hmem⟩)
  exact ⟨0, r, hr_lt, fun n _ => hQsE n, hred0, hgreen0_ioE, hprio_ioE, hnoE⟩

/-- **Single-setup completeness transfer** (obligation #4 for `σ = single`):
    `TailComplete` for the modular single run yields an accepting run of the
    NBA, by reconstructing the base `Regimeσ` for the identity strategy and
    applying the σ-general accepting-run construction
    (`Completeness.exists_accepting_runσ`). -/
theorem tailComplete_transfer_single (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    {j r : ℕ} (hT : TailComplete nba (ModularSetup.single (Q := Q)) (singleDec Q)
      (identityMergeStrategy Q) w (0 : Fin (ModularSetup.single (Q := Q)).m) j r) :
    ωAcceptor.Accepts nba w := by
  classical
  have hredT := hT.2.2.1
  have hgreenT := hT.2.2.2.1
  have hnoT := hT.2.2.2.2.2
  have hgreenBase : ∃ᶠ n in atTop,
      r ∈ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green := by
    refine hgreenT.mono ?_
    intro n hn
    obtain ⟨p, c, hrun, hpool', har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
    have hpoolB : p = (singleBase nba w hne htotal n).poolSize := hpool'
    subst hpoolB
    have hc : c = (singleBase nba w hne htotal n).comp := component_eq_of_data har hsets hrank
    change r ∈ (mPruneOf nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) 0).green at hn
    rw [hrun] at hn
    have hg := (single_mPruneOf_slice_green nba c (w n)
      (dec := fun s => Classical.propDecidable s.Nonempty)).2
    rw [hg] at hn
    change r ∈ (prune (step nba (singleBase nba w hne htotal n).comp (w n))).green
    rw [← hc]
    exact hn
  have hredBase : ∀ᶠ n in atTop,
      r ∉ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).red := by
    refine hredT.mono ?_
    intro n hn hmem
    obtain ⟨p, c, hrun, hpool', har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
    have hpoolB : p = (singleBase nba w hne htotal n).poolSize := hpool'
    subst hpoolB
    have hc : c = (singleBase nba w hne htotal n).comp := component_eq_of_data har hsets hrank
    change r ∉ (mPruneOf nba (mRun nba (identityMergeStrategy Q)
      (fun s => Classical.propDecidable s.Nonempty)
      (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
      (fun s => Classical.propDecidable s.Nonempty) 0).red at hn
    rw [hrun] at hn
    have hr' := (single_mPruneOf_red nba c (w n)
      (dec := fun s => Classical.propDecidable s.Nonempty))
    rw [hr'] at hn
    change r ∈ (prune (step nba (singleBase nba w hne htotal n).comp (w n))).red at hmem
    rw [← hc] at hmem
    exact hn (by rw [Set.mem_union]; exact Or.inl hmem)
  have hno_small_io : ∀ s < r, ¬ ∃ᶠ n in atTop,
      s ∈ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green
        ∪ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).red := by
    intro s hsr hf
    have hfM : ∃ᶠ n in atTop, s ∈ mEvents nba (mRun nba (identityMergeStrategy Q)
        (singleDec Q) (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q) := by
      refine hf.mono ?_
      intro n hn
      obtain ⟨p, c, hrun, hpool', har, hsets, hrank⟩ := mRun_single_corr nba w hne htotal n
      have hpoolB : p = (singleBase nba w hne htotal n).poolSize := hpool'
      subst hpoolB
      have hc : c = (singleBase nba w hne htotal n).comp := component_eq_of_data har hsets hrank
      change s ∈ (prune (step nba (singleBase nba w hne htotal n).comp (w n))).green
        ∪ (prune (step nba (singleBase nba w hne htotal n).comp (w n))).red at hn
      rw [← hc] at hn
      change s ∈ mEvents nba (mRun nba (identityMergeStrategy Q)
        (fun s => Classical.propDecidable s.Nonempty)
        (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (fun s => Classical.propDecidable s.Nonempty)
      rw [hrun, mEvents,
        single_mGreen nba c (w n) (dec := fun s => Classical.propDecidable s.Nonempty),
        single_mRed nba c (w n) (dec := fun s => Classical.propDecidable s.Nonempty)]
      rw [Set.mem_union] at hn ⊢
      rcases hn with hg | hr
      · exact Or.inl hg
      · exact Or.inr (Or.inl hr)
    have hshort : ∃ᶠ n in atTop, mPrio nba (mRun nba (identityMergeStrategy Q)
        (singleDec Q) (mInit nba (ModularSetup.single (Q := Q))) w n) (w n)
        (singleDec Q) < 2 * r + 2 := by
      refine hfM.mono ?_
      intro n hn
      have hle := mPrio_le_two_mul_add_two_of_mem_events nba
        (mRun nba (identityMergeStrategy Q) (singleDec Q)
          (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q) hn
      omega
    have hge := Completeness.eventually_ge_of_no_iio (fun n => mPrio nba
        (mRun nba (identityMergeStrategy Q) (singleDec Q)
          (mInit nba (ModularSetup.single (Q := Q))) w n) (w n) (singleDec Q)) (2 * r + 2) hnoT
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop, ∀ s,
      s ∈ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green
        ∪ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).red → r ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green
            ∪ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).red) →
        ∀ᶠ n in atTop, ∀ s < m,
          s ∉ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green
            ∪ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).red := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop, m ∉
            (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green
              ∪ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).red :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key r hno_small_io).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hno_active
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp hredBase
  have hfreq : ∃ᶠ n in atTop,
      r ∈ (Completeness.pipePruneσ nba (identityMergeStrategy Q) hne htotal w n).green
        ∧ max (max N₂ N₄) 1 ≤ n :=
    hgreenBase.and_eventually
      (Filter.eventually_atTop.mpr ⟨max (max N₂ N₄) 1, fun n hn => hn⟩)
  obtain ⟨i₀, hgreen0, hi₀_ge⟩ := hfreq.exists
  have hi₀ : 1 ≤ i₀ := le_trans (Nat.le_max_right (max N₂ N₄) 1) hi₀_ge
  have hi₀N₂ : N₂ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_left N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hi₀N₄ : N₄ ≤ i₀ :=
    le_trans (le_trans (Nat.le_max_right N₂ N₄) (Nat.le_max_left _ _)) hi₀_ge
  have hk_pool : r < (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w
      i₀).poolSize :=
    Completeness.green_lt_poolSize nba
      (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w i₀).comp (w i₀) hgreen0
  have hpar : (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w i₀).comp.arity
      = (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w i₀).poolSize :=
    Soundness.macroStateSeqσ_poolSize_eq_arity nba (identityMergeStrategy Q)
      (Packaging.initialMacroState nba hne) w (Packaging.htrans_of_total nba htotal w) i₀ hi₀
  have hk_card : r < Fintype.card Q := by
    have hle := Component.arity_le_card
      (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w i₀).comp
    omega
  have hlt0 : r < (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w
      i₀).comp.arity := by
    omega
  have hlt : ∀ i ≥ i₀, r < (Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w
      i).comp.arity := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = i₀ + d := ⟨i - i₀, by omega⟩
    induction d with
    | zero => simpa using hlt0
    | succ d ih =>
      have hno : ∀ s, s < r →
          s ∉ (prune (step nba
            ((Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w (i₀ + d)).comp)
            (w (i₀ + d)))).green
            ∪ (prune (step nba
            ((Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w (i₀ + d)).comp)
            (w (i₀ + d)))).red := by
        intro s hs hmem
        have := hN₂ (i₀ + d) (by omega) s (by simpa only [Completeness.pipePruneσ] using hmem)
        omega
      have hk_nred : r ∉ (prune (step nba
          ((Completeness.pipeSeqσ nba (identityMergeStrategy Q) hne htotal w (i₀ + d)).comp)
          (w (i₀ + d)))).red :=
        hN₄ (i₀ + d) (by omega)
      have hstep := Completeness.arity_succ_gt_ofσ nba (identityMergeStrategy Q) hne htotal w
        (k := r) (i := i₀ + d) (by omega)
        (by simpa only [Completeness.pipePruneσ] using hno)
        (by simpa only [Completeness.pipePruneσ] using hk_nred) (ih (by omega))
      simpa only [Nat.add_succ] using hstep
  exact Completeness.exists_accepting_runσ nba (identityMergeStrategy Q) hne htotal w
    { hi₀ := hi₀
    , hlt := hlt
    , hk_card := hk_card
    , hno_small := fun i hi s hs hmem => by
        have := hN₂ i (by omega) s (by simpa only [Completeness.pipePruneσ] using hmem)
        omega
    , hk_nred := fun i hi => hN₄ i (by omega)
    , hgreen := by
        simpa only [Completeness.pipePruneσ] using hgreenBase }

/-- **General red stabilization (`0 < r`)** for obligation #3: for a fixed tuple
    `i`, if no priority below `2r` occurs infinitely often (`r > 0`), then the
    rank `r` is red only finitely often in tuple `i`. -/
lemma red_fin_of_no_smaller (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) {i : Fin σ.m} {r : ℕ} (_hrpos : 0 < r)
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∀ᶠ n in atTop,
      r ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red := by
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
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * r + 1 := by
    refine (hfreq.and_eventually hno_active).mono ?_
    intro n hn
    obtain ⟨hred, hna⟩ := hn
    have hmem : r ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [mEvents, Set.mem_union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩)
    have hmkeq : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r := by
      unfold mK
      rw [dite_eq_left (show (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n)
          dec).Nonempty from ⟨r, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨r, hmem⟩ (fun b hb => hna b hb))
    have hnotg : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [hmkeq]
      intro hg
      rw [mGreen, Set.mem_iUnion] at hg
      obtain ⟨j, hj⟩ := hg
      by_cases hji : j = i
      · rw [hji] at hj
        exact mPruneOf_not_mem_green_of_mem_red nba
          (mRun nba σs dec (mInit nba σ) w n) (w n) dec i hred hj
      · exact mPruneOf_not_green_of_red_of_ne nba
          (mRun nba σs dec (mInit nba σ) w n) (w n) dec (Ne.symm hji) hred hj
    rw [mPrio_eq_of_not_green nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec hnotg, hmkeq]
  exact hno (2 * r + 1) (by omega) hodd

/-- **General obligation #3, green-witness case `0 < r`**: if the even min-i.o.
    rank `r` is green infinitely often and no smaller priority occurs i.o.,
    then `TailComplete` holds for a tuple `i` (chosen by finite pigeonhole) and
    `r`.  The `r = 0` case is handled separately (rank-0 non-increasingness). -/
theorem tailComplete_of_green_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {r : ℕ} (hrpos : 0 < r)
    (hgreen_io : ∃ᶠ n in atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
      r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hno : ∀ p < 2 * r + 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ i : Fin σ.m, ∃ j : ℕ, TailComplete nba σ dec σs w i j r := by
  classical
  have hfreq : ∃ᶠ n in atTop, ∃ i : Fin σ.m,
      r ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
    refine hgreen_io.mono ?_
    rintro n ⟨-, hg⟩
    rw [mGreen, Set.mem_iUnion] at hg
    exact hg
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreq
  have hr_lt : r < rankBound Q σ := by
    obtain ⟨n, hn⟩ := hgreen_io.exists
    have hle := mK_run_le nba σ σs dec w n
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
    in tuple `i` infinitely often (with `mK = 0`) and rank `0` is red in tuple
    `i` only finitely often, then `TailComplete` holds for `i`, `r = 0`.  The
    red-finite hypothesis is the part not derivable from DPA acceptance alone
    (see the PLAN note); it is supplied by the settled-tuple argument. -/
theorem tailComplete_of_green_zero_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (i : Fin σ.m)
    (hgreen_i : ∃ᶠ n in atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
      0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green)
    (hred : ∀ᶠ n in atTop,
      0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red)
    (hno0 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ j : ℕ, TailComplete nba σ dec σs w i j 0 := by
  classical
  have hr_lt : 0 < rankBound Q σ := by
    obtain ⟨n, hn⟩ := hgreen_i.exists
    have hle := mK_run_le nba σ σs dec w n
    rw [hn.1] at hle
    have hb : rankBound Q σ
        = 2 * Fintype.card Q + 1 + 3 * (σ.m + 1) * (Fintype.card Q + 1) + 1 := rfl
    omega
  have hQs := mRun_Qs_nonempty nba σ σs dec w hne htotal
  have hgreen' : ∃ᶠ n in atTop,
      0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green :=
    hgreen_i.mono (fun _ hn => hn.2)
  have hprio : ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 2 * 0 + 2 := by
    refine hgreen_i.mono ?_
    rintro n ⟨hmk, hg⟩
    have hmg : mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
      rw [hmk]; exact Set.mem_iUnion.mpr ⟨i, hg⟩
    rw [mPrio_eq_of_green nba _ (w n) dec hmg, hmk]
  exact ⟨0, hr_lt, fun n _ => hQs n, hred, hgreen', hprio, hno0⟩

/-- **Obligation #3, `r = 0` case for a closed tuple:** given green-`0`
    infinitely often in a successor-closed tuple, `TailComplete` holds there
    with `r = 0`. -/
theorem tailComplete_of_closed_zero (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (i : Fin σ.m)
    (hclosed : ∀ q ∈ σ.prt i, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (hgreen_i : ∃ᶠ n in atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
      0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green)
    (har : ∀ n, 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne' : ∀ n, (((mRun nba σs dec (mInit nba σ) w n).comps i).sets
      ⟨0, har n⟩).Nonempty)
    (hpool : ∀ n, (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0)
    (hno0 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ j : ℕ, TailComplete nba σ dec σs w i j 0 :=
  tailComplete_of_green_zero_of_settled nba σ σs dec w hne htotal i hgreen_i
    (hzero_red_of_closed nba σ σs dec w i hclosed htotal har hne' hpool) hno0

/-- **Obligation #3, `r = 0` case for a `Qt`-closed tuple:** given green-`0`
    infinitely often in a tuple whose tracked set is eventually successor-closed,
    `TailComplete` holds there with `r = 0`. -/
theorem tailComplete_of_QtClosed_zero (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') (i : Fin σ.m)
    (hclosed : ∀ᶠ n in atTop, QtClosedAt nba σ σs dec w i n)
    (hgreen_i : ∃ᶠ n in atTop,
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
      0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green)
    (har : ∀ n, 0 < ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne' : ∀ n, (((mRun nba σs dec (mInit nba σ) w n).comps i).sets
      ⟨0, har n⟩).Nonempty)
    (hpool : ∀ n, (mRun nba σs dec (mInit nba σ) w n).poolSize
      + (mRun nba σs dec (mInit nba σ) w n).offset i ≠ 0)
    (hno0 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      mPrio nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = p) :
    ∃ j : ℕ, TailComplete nba σ dec σs w i j 0 :=
  tailComplete_of_green_zero_of_settled nba σ σs dec w hne htotal i hgreen_i
    (hzero_red_of_QtClosed nba σ σs dec w i hclosed htotal har hne' hpool) hno0

/-- **Obligation #3 (completeness analysis), fully packaged:** if the modular
    DPA accepts `w`, then `TailComplete` holds for some tuple, rank and time —
    *given* the `r = 0` red-finiteness hypothesis `hzero_red` (for any tuple in
    which rank `0` is green i.o., rank `0` is red only finitely often; supplied
    by the settled-tuple argument).  For `r > 0` the red-finiteness is proven
    (`tailComplete_of_green_pos`), so only the `r = 0` fact is assumed. -/
theorem tailComplete_of_accepts_of_settled (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hzero_red : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) →
      ∀ᶠ n in atTop,
        0 ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).red) :
    ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r := by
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
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = 0 ∧
        0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green := by
      refine hgi.mono ?_
      intro n hg
      refine ⟨?_, hg⟩
      have hmem : 0 ∈ mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec := by
        rw [mEvents, Set.mem_union]
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
      unfold mK
      rw [dite_eq_left (show (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n)
        dec).Nonempty from ⟨0, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (Nat.zero_le _)
    obtain ⟨j, hT⟩ :=
      tailComplete_of_green_zero_of_settled nba σ σs dec w hne htotal i hgi' hri
        (by simpa using hno)
    exact ⟨i, j, 0, hT⟩
  · have hgreen_io' : ∃ᶠ n in atTop,
        mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = r ∧
        r ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec :=
      hgreen_io.mono (fun _ hn => ⟨hn.1, hn.1 ▸ hn.2⟩)
    obtain ⟨i, j, hT⟩ :=
      tailComplete_of_green_pos nba σ σs dec w hne htotal hrpos hgreen_io' hno
    exact ⟨i, j, r, hT⟩

/-- **Obligation #3 from eventual settledness:** if every tuple carrying green
    rank `0` infinitely often is eventually settled, then DPA acceptance yields
    `TailComplete`.  This is `tailComplete_of_accepts_of_settled` with
    `hzero_red` discharged by `hzero_red_of_eventually_settled`. -/
theorem tailComplete_of_accepts_of_eventually_settled (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) [Fintype Q] (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol)
    (hne : nba.start.Nonempty) (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hsettled : ∀ i : Fin σ.m,
      (∃ᶠ n in atTop,
        0 ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).green) →
      ∀ᶠ n in atTop, SettledAt nba σ σs dec w i n) :
    ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r :=
  tailComplete_of_accepts_of_settled nba σ σs dec w hne htotal hacc
    (fun i hgi => hzero_red_of_eventually_settled nba σ σs dec w i (hsettled i hgi))

/-- **The capstone** (M5, thesis theorem p.273): the modular DPA accepts
    exactly the NBA's words, *given* the four Layer-3 obligations
    (`hSoundAnalysis`, `hSoundTransfer`, `hCompleteAnalysis`,
    `hCompleteTransfer`). -/
theorem modular_complete (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w → ∃ i : Fin σ.m, ∃ N : ℕ,
      TailSound nba σ dec σs w i N)
    (hSoundTransfer : ∀ (i : Fin σ.m) (N : ℕ), TailSound nba σ dec σs w i N →
      ωAcceptor.Accepts (mDPA nba σ dec σs) w)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · intro hacc
    obtain ⟨i, j, r, hT⟩ := hCompleteAnalysis hacc
    exact hCompleteTransfer i j r hT
  · intro hacc
    obtain ⟨i, N, hS⟩ := hSoundAnalysis hacc
    exact hSoundTransfer i N hS

/-- **The m = 1 language theorem** (thesis regression gate): the modular DPA
    for the single setup and the identity strategy accepts exactly the NBA's
    language.  Instance of the capstone with the four single-setup
    obligations. -/
theorem mDPA_single_language (nba : NA.Buchi Q Symbol) [Fintype Q]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts nba w := by
  refine modular_complete nba (ModularSetup.single (Q := Q)) (singleDec Q)
    (identityMergeStrategy Q) w ?_ ?_ ?_ ?_
  · intro hacc
    obtain ⟨N, hT⟩ := tailSound_single nba w hne htotal hacc
    exact ⟨0, N, hT⟩
  · intro i N hT
    exact accepts_of_tailSound nba (ModularSetup.single (Q := Q))
      (identityMergeStrategy Q) (singleDec Q) w hT
  · intro hacc
    obtain ⟨j, r, hT⟩ := tailComplete_single_of_accepts nba w hne htotal hacc
    exact ⟨0, j, r, hT⟩
  · intro i j r hT
    have hi : i = 0 := by
      apply Fin.ext
      have hm : (ModularSetup.single (Q := Q)).m = 1 := rfl
      omega
    rw [hi] at hT
    exact tailComplete_transfer_single nba w hne htotal hT



/-- **The single-tuple modular regression gate against the base construction:**
    the one-tuple modular DPA with identity merge and the executable base
    `determinizeG` (identity merge) accept exactly the same words. -/
theorem mDPA_single_accepts_iff_determinizeG [Fintype Q] [DecidableEq Q]
    (nba : NA.Buchi Q Symbol)
    [decTr : ∀ (q : Q) (x : Symbol) (q' : Q), Decidable (nba.Tr q x q')]
    [decAcc : ∀ q : Q, Decidable (q ∈ nba.accept)]
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts (mDPA nba (ModularSetup.single (Q := Q)) (singleDec Q)
        (identityMergeStrategy Q)) w
      ↔ ωAcceptor.Accepts
          (determinizeG nba (identityEMergeStrategy (Q := Q))
            (startSlice nba) (startSlice_rank_lt nba)) w := by
  rw [← ωAcceptor.mem_language, ← ωAcceptor.mem_language,
    determinizeG_language nba (identityEMergeStrategy (Q := Q))
      (identityMergeStrategy Q) strategyCorr_identity hne htotal]
  exact mDPA_single_language nba w hne htotal

/-- **The m-general language theorem, modulo the event lemma.**  All of the
    framework is wired: given `SCCPreserving`, the `mK`/`mGreen` event conjunct,
    and the two completeness obligations, the modular DPA is language-equivalent
    to the NBA.  `hSoundAnalysis` is discharged by `tailSound_of_event`; the
    soundness transfer is `accepts_of_tailSound`. -/
theorem modular_language_of_event (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ)
    (hEvent : ∃ k : ℕ, k < rankBound Q σ ∧
      (∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec) ∧
      (∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k) ∧
      (∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
        k ∈ mGreen nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec))
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w :=
  modular_complete nba σ dec σs w
    (fun hacc => tailSound_of_event nba σ σs dec w hSCC hacc hEvent)
    (fun _ _ hT => accepts_of_tailSound nba σ σs dec w hT)
    hCompleteAnalysis hCompleteTransfer
/-- **The m-general language theorem, modulo the red-killing.**  Given
    `SCCPreserving`, that `mK` is eventually not red, that the event set is
    nonempty at `k`-hits, and the completeness obligations, the modular DPA is
    language-equivalent to the NBA.  `hSoundAnalysis` is
    `tailSound_of_event` fed by `hEvent_of_eventually_not_mRed`. -/
theorem modular_language_of_not_mRed (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (hSCC : SCCPreserving nba σ) (k : ℕ)
    (hklt : k < rankBound Q σ)
    (hdom : ∀ᶠ n in atTop, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hhits : ∃ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k)
    (hnred : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec
        ∉ mRed nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (hev : ∀ᶠ n in atTop, mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec = k →
      (mEvents nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec).Nonempty)
    (hCompleteAnalysis : ωAcceptor.Accepts (mDPA nba σ dec σs) w →
      ∃ i : Fin σ.m, ∃ j r : ℕ, TailComplete nba σ dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailComplete nba σ dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (mDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w :=
  modular_language_of_event nba σ σs dec w hSCC
    (hEvent_of_eventually_not_mRed nba σ σs dec w k hklt hdom hhits hnred hev)
    hCompleteAnalysis hCompleteTransfer

end LeanNbadet.Determinize
