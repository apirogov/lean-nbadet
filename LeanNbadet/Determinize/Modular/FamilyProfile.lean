/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.FamilyRegime
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound
public import LeanNbadet.Determinize.Correctness.Profile.Boundaries

/-!
# Family-level terminal-regime interface

This file lifts the modular terminal-regime predicates (`TailSound`,
`TailComplete`) from the base macro-state construction to arbitrary
`PluginFamily` instances.  The generic completion theorem takes the per-tuple
soundness/completeness analysis and transfer obligations as hypotheses; the
tuple-type case split (standard / breakpoint / deterministic / ranked buffer)
is then discharged by the corresponding component theorem.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- Family-level soundness regime for tuple `i` from time `N`: an accepting
    run is tracked from `N`, and eventually the minimal event rank is green. -/
def TailSoundFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ) : Prop :=
  (∃ u : ℕ → Q,
    (u 0 ∈ nba.start) ∧
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
    (∃ᶠ n in Filter.atTop, u n ∈ nba.accept) ∧
    (∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt))
  ∧ ∃ k : ℕ,
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k) ∧
      (∀ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k →
          k ∈ (RawState.runFam p nba dec σs
            (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec)

/-- Family-level completeness regime for tuple `i`: the globally tracked set is
    nonempty from `j`, rank `r` is eventually green and not red there, and the
    faithful priority `2*(r+1)` is minimal infinitely often. -/
def TailCompleteFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (j r : ℕ) : Prop :=
  (∀ n ≥ j, (RawState.runFam p nba dec σs
    (RawState.initFam p.store nba σ) w n).Tracked.Nonempty) ∧
  (∀ᶠ n in Filter.atTop,
    r ∉ (((p.component.ruleOf i).signals nba
      ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).pruneCompFam p nba (w n) dec i)).2)) ∧
  (∃ᶠ n in Filter.atTop,
    r ∈ (((p.component.ruleOf i).signals nba
      ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).pruneCompFam p nba (w n) dec i)).1)) ∧
  (∃ᶠ n in Filter.atTop,
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).prioFamFaithful p nba (w n) dec = 2 * (r + 1)) ∧
  (∀ q < 2 * (r + 1), ¬ ∃ᶠ n in Filter.atTop,
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).prioFamFaithful p nba (w n) dec = q)

/-- **Generic family completion theorem.**  All construction-specific work is
    isolated in the per-tuple analysis/transfer hypotheses. -/
theorem pluginDPAFam_complete [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hSoundAnalysis : ωAcceptor.Accepts nba w →
      ∃ i : Fin σ.m, ∃ N : ℕ, TailSoundFam p nba dec σs w i N)
    (hSoundTransfer : ∀ (i : Fin σ.m) (N : ℕ),
      TailSoundFam p nba dec σs w i N →
        ωAcceptor.Accepts (pluginDPAFamFaithful p nba dec σs) w)
    (hCompleteAnalysis : ωAcceptor.Accepts
        (pluginDPAFamFaithful p nba dec σs) w →
      ∃ (i : Fin σ.m) (j r : ℕ), TailCompleteFam p nba dec σs w i j r)
    (hCompleteTransfer : ∀ (i : Fin σ.m) (j r : ℕ),
      TailCompleteFam p nba dec σs w i j r → ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts (pluginDPAFamFaithful p nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  constructor
  · intro hacc
    obtain ⟨i, j, r, hT⟩ := hCompleteAnalysis hacc
    exact hCompleteTransfer i j r hT
  · intro hacc
    obtain ⟨i, N, hS⟩ := hSoundAnalysis hacc
    exact hSoundTransfer i N hS

lemma pluginDPAFam_accepts_of_tailSoundFam [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) (N : ℕ)
    (h : TailSoundFam p nba dec σs w i N) :
    ωAcceptor.Accepts (pluginDPAFamFaithful p nba dec σs) w := by
  obtain ⟨_hRun, k, hdom, hhits, hgreen⟩ := h
  have hfreq : ∃ᶠ n in atTop,
      (pluginDPAFamFaithful p nba dec σs).prioSeq w n = 2 * k + 2 := by
    refine (hhits.and_eventually hgreen).mono ?_
    intro n hn
    rw [pluginDPAFamFaithful_prioSeq]
    obtain ⟨hmk, hg⟩ := hn
    have hg' := hg hmk
    simp [RawState.prioFamFaithful, hmk, hg']
  refine ⟨2 * k + 2, ⟨k + 1, by omega⟩, hfreq, ?_⟩
  intro q hq hfreqq
  -- q < 2*(k+1) occurs infinitely often; contradict hdom/hgreen
  rw [Filter.frequently_atTop] at hfreqq
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.mp hdom
  obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp hgreen
  obtain ⟨n, hn, hqn⟩ := hfreqq (max N (max Nd Ng))
  have hNn : N ≤ n := by omega
  have hNdn : Nd ≤ n := by omega
  have hNgn : Ng ≤ n := by omega
  have hdomn := hNd n hNdn
  have hgreenn := hNg n hNgn
  rw [pluginDPAFamFaithful_prioSeq] at hqn
  by_cases hg : (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec
        ∈ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec
  · simp [RawState.prioFamFaithful, hg] at hqn
    omega
  · simp [RawState.prioFamFaithful, hg] at hqn
    by_cases hmk : (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k
    · have hkg := hgreenn hmk
      rw [← hmk] at hkg
      exact hg hkg
    · omega

/-- A pairwise-disjoint list of nonempty sets has length at most `|Q|`. -/
lemma length_le_card_of_pairwise_disjoint_nonempty [Fintype Q]
    (l : List (Set Q)) (hne : ∀ e ∈ l, e.Nonempty)
    (hdisj : l.Pairwise (fun a b => Disjoint a b)) :
    l.length ≤ Fintype.card Q := by
  classical
  let f : Fin l.length → Q := fun i => Classical.choose (hne (l.get i) (List.get_mem l i))
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hneij
    have hvalne : (i : ℕ) ≠ (j : ℕ) := fun h => hneij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hvalne with hlt | hlt
    · have hd := (List.pairwise_iff_getElem.mp hdisj) i.val j.val i.isLt j.isLt hlt
      have hi : f i ∈ l[i.val]'i.isLt := by
        dsimp only [f]; exact Classical.choose_spec (hne _ (List.get_mem l i))
      have hj : f j ∈ l[j.val]'j.isLt := by
        dsimp only [f]; exact Classical.choose_spec (hne _ (List.get_mem l j))
      exact (Disjoint.ne_of_mem hd hi hj) hij
    · have hd := (List.pairwise_iff_getElem.mp hdisj) j.val i.val j.isLt i.isLt hlt
      have hi : f i ∈ l[i.val]'i.isLt := by
        dsimp only [f]; exact Classical.choose_spec (hne _ (List.get_mem l i))
      have hj : f j ∈ l[j.val]'j.isLt := by
        dsimp only [f]; exact Classical.choose_spec (hne _ (List.get_mem l j))
      exact (Disjoint.ne_of_mem hd hj hi) hij.symm
  have := Fintype.card_le_of_injective f hf
  simpa using this

/-- A family tuple's pruned slice has length at most `|Q|`. -/
lemma pruneCompFam_slice_length_le_card [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) :
    (s.pruneCompFam p nba x dec i).slice.length ≤ Fintype.card Q := by
  have hne : ∀ e ∈ (s.pruneCompFam p nba x dec i).slice.map (·.s), e.Nonempty := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact prune_keeps_nonempty _ e0 he0
  have hdisjPre := prune_slice_pairwise_disjoint
    ((s.relocCompFam p nba x i).toPreSlice)
    (toPreSlice_pairwise_disjoint (s.relocCompFam p nba x i))
  have hdisj : ((s.pruneCompFam p nba x dec i).slice.map (·.s)).Pairwise
      (fun a b => Disjoint a b) := by
    simpa [RawState.pruneCompFam, List.pairwise_map] using hdisjPre
  have h := length_le_card_of_pairwise_disjoint_nonempty _ hne hdisj
  simpa using h

/-- A family final tuple's arity is at most `|Q|`. -/
lemma finalCompCFam_arity_le_card [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (s.finalCompCFam p nba x dec σs i).arity ≤ Fintype.card Q :=
  le_trans (finalCompCFam_arity_le_prune p nba s x dec σs i)
    (pruneCompFam_slice_length_le_card p nba s x dec i)

/-- Raw offset sum is bounded by `n * N` when every component arity is at
    most `N`. -/
lemma rawOffsetNatOf_le_mul {σ : ModularSetup Q} {poolSize : ℕ}
    {comps : Fin σ.m → MComponent Q poolSize}
    {N : ℕ} (h : ∀ i, (comps i).arity ≤ N) :
    ∀ (n : ℕ) (hn : n ≤ σ.m), rawOffsetNatOf comps n hn ≤ n * N := by
  intro n
  induction n with
  | zero => intro _; simp [rawOffsetNatOf]
  | succ n ih =>
    intro hn
    rw [rawOffsetNatOf]
    have h1 := ih (Nat.le_of_succ_le hn)
    have h2 := h ⟨n, Nat.lt_of_succ_le hn⟩
    refine (Nat.add_le_add h1 h2).trans ?_
    rw [Nat.succ_mul]

/-- The family rank list length is at most `σ.m * |Q|`. -/
lemma allRanksFam_length_le_card [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    (s.allRanksFam p nba x dec σs).length ≤ σ.m * Fintype.card Q := by
  have hlen : (s.allRanksFam p nba x dec σs).length
      = ∑ i : Fin σ.m, (s.mergedFam p nba x dec σs i).length := by
    rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq, List.length_flatten, List.map_ofFn,
      List.sum_ofFn]
    simp
  rw [hlen]
  calc
    (∑ i : Fin σ.m, (s.mergedFam p nba x dec σs i).length)
        ≤ ∑ _i : Fin σ.m, Fintype.card Q := by
          apply Finset.sum_le_sum
          intro i _
          simpa [RawState.finalCompCFam, RawState.finalCompCOf] using
            finalCompCFam_arity_le_card p nba s x dec σs i
    _ = σ.m * Fintype.card Q := by simp

/-- A family transition's next pool is at most `σ.m * |Q|`. -/
lemma finalStepFam_poolSize_le_card [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    (s.finalStepFam p nba x dec σs).poolSize ≤ σ.m * Fintype.card Q :=
  allRanksFam_length_le_card p nba s x dec σs

/-- A family transition's next step pool is at most `2 * σ.m * |Q|`. -/
lemma finalStepFam_stepPool_le [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    (s.finalStepFam p nba x dec σs).stepPool ≤ 2 * (σ.m * Fintype.card Q) := by
  have hpool := finalStepFam_poolSize_le_card p nba s x dec σs
  have hoff := rawOffsetNatOf_le_mul
    (comps := fun i => s.finalCompCFam p nba x dec σs i)
    (N := Fintype.card Q) (fun i => finalCompCFam_arity_le_card p nba s x dec σs i)
    σ.m le_rfl
  have hpool' : (s.allRanksFam p nba x dec σs).length ≤ σ.m * Fintype.card Q := by
    simpa [RawState.finalStepFam, RawState.finalStepOf] using hpool
  change (s.allRanksFam p nba x dec σs).length
      + rawOffsetNatOf (fun i => s.finalCompCFam p nba x dec σs i) σ.m le_rfl
    ≤ 2 * (σ.m * Fintype.card Q)
  omega

/-- A bounded family `mKFam` sequence has a smallest infinitely-often value. -/
lemma exists_mKFam_event [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (B : ℕ)
    (hB : ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec < B) :
    ∃ k : ℕ, k < B ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k) := by
  obtain ⟨k, hdom, hhits⟩ :=
    LeanNbadet.Determinize.Soundness.exists_smallest_io_of_bounded
      (fun n => (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) B hB
  refine ⟨k, ?_, (Filter.eventually_atTop).2 hdom, (Filter.frequently_atTop).2 hhits⟩
  obtain ⟨N, hN⟩ := hdom
  exact lt_of_le_of_lt (hN N le_rfl) (hB N)

/-- The run-level step pool is bounded by `2 * σ.m * max 1 |Q|`. -/
lemma runFam_stepPool_le [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).stepPool
        ≤ 2 * σ.m * max 1 (Fintype.card Q) := by
  intro n
  induction n with
  | zero =>
    simp [RawState.initFam]
    nlinarith [le_max_left 1 (Fintype.card Q)]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact (finalStepFam_stepPool_le p nba _ (w n) dec σs).trans (by
      nlinarith [le_max_right 1 (Fintype.card Q)])

/-- All observable signal ranks of a family stay below the next rank pool. -/
def SignalsBounded [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) : Prop :=
  ∀ (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) (r : ℕ),
    r ∈ ((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1 ∨
      r ∈ ((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).2 →
    r < s.stepPool + σ.m

/-- The dominating rank is bounded by the next pool plus the tuple count. -/
lemma mKFam_le_of_signalsBounded [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : SignalsBounded p nba) :
    s.mKFam p nba x dec ≤ s.stepPool + σ.m + 1 := by
  classical
  unfold RawState.mKFam
  split
  · rename_i hne
    have hmem := Nat.sInf_mem hne
    rw [RawState.eventsFam_eq, RawState.greenFam_eq, RawState.redFam_eq] at hmem
    simp only [Set.mem_union, Set.mem_iUnion] at hmem
    rcases hmem with (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact le_trans
        (Nat.sInf_le (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hi⟩)))
        (Nat.le_succ_of_le (le_of_lt (h s x dec i _ (Or.inl hi))))
    · exact le_trans
        (Nat.sInf_le (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hi⟩)))
        (Nat.le_succ_of_le (le_of_lt (h s x dec i _ (Or.inr hi))))
  · omega

/-- The run-level dominating rank is bounded when the family signals are
    bounded. -/
lemma runFam_mKFam_le [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (h : SignalsBounded p nba) (n : ℕ) :
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec
        ≤ 2 * σ.m * max 1 (Fintype.card Q) + σ.m + 1 := by
  exact (mKFam_le_of_signalsBounded p nba _ (w n) dec h).trans (by
    have hstep := runFam_stepPool_le p nba dec σs w n
    omega)

/-- Existence of the minimal infinitely-often family event under a bounded
    signal family. -/
lemma runFam_exists_mKFam_event [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (h : SignalsBounded p nba) :
    ∃ k : ℕ, k < 2 * σ.m * max 1 (Fintype.card Q) + σ.m + 2 ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k) :=
  exists_mKFam_event p nba dec σs w _
    (fun n => by
      have hle := runFam_mKFam_le p nba dec σs w h n
      omega)

/-- Every green rank of a prune result comes from an input pre-slice rank. -/
lemma prune_green_mem_input_ranks (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] {r : ℕ}
    (h : r ∈ (prune ps).green) : r ∈ ps.map (·.r) := by
  have hslice := (green_iff_in_slice_and_ranksAtEmpty ps r).mp h |>.1
  exact prune_slice_ranks_subset ps (dec := dec) r hslice

/-- Every red rank of a prune result comes from an input pre-slice rank. -/
lemma prune_red_mem_input_ranks (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] {r : ℕ}
    (h : r ∈ (prune ps).red) : r ∈ ps.map (·.r) := by
  have hhat := (red_iff ps r).mp h |>.1
  rcases pruneWalk_imgAlphaHat_subset ps none [] ⟨[], [], []⟩ r hhat with hleft | hright
  · simp at hleft
  · exact hright

/-- The weak two-tuple family has bounded observable signal ranks. -/
lemma weakSignalsBounded [Fintype Q] (nba : NA.Buchi Q Symbol) :
    SignalsBounded (weakBreakpointFamily nba) nba := by
  intro s x dec i r hr
  have hinput : r ∈ (s.relocCompFam (weakBreakpointFamily nba) nba x i).toPreSlice.map
      (·.r) → r < s.stepPool + (weakBreakpointSetup nba).m :=
    fun hr' => weak_reloc_preSlice_rank_lt nba s x i hr'
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
    have := i.isLt
    change (i : ℕ) < 2 at this
    omega
  rcases hi with h0 | h1
  · have hieq : i = 0 := Fin.ext (by simpa using h0)
    subst i
    rcases hr with hg | hred
    · simp only [weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule,
        deterministicComponentRule, Set.mem_ofPred_eq] at hg
      obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · simp only [weakBreakpointFamily_rule_zero, acceptingBreakpointComponentRule,
        deterministicComponentRule] at hred
      exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam (weakBreakpointFamily nba) nba x 0).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · have hieq : i = 1 := Fin.ext (by simpa using h1)
    subst i
    rcases hr with hg | hred
    · exact hinput (prune_green_mem_input_ranks (ps :=
        (s.relocCompFam (weakBreakpointFamily nba) nba x 1).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hg))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam (weakBreakpointFamily nba) nba x 1).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))

/-- The weak-family run has a smallest infinitely-often event with an
    explicit finite bound. -/
lemma weak_exists_mKFam_event [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∃ k : ℕ, k < 2 * (weakBreakpointSetup nba).m * max 1 (Fintype.card Q)
        + (weakBreakpointSetup nba).m + 2 ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
          (RawState.initFam (weakBreakpointFamily nba).store nba
            (weakBreakpointSetup nba)) w n).mKFam
            (weakBreakpointFamily nba) nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam (weakBreakpointFamily nba) nba dec σs
          (RawState.initFam (weakBreakpointFamily nba).store nba
            (weakBreakpointSetup nba)) w n).mKFam
            (weakBreakpointFamily nba) nba (w n) dec = k) :=
  runFam_exists_mKFam_event (weakBreakpointFamily nba) nba dec σs w
    (weakSignalsBounded nba)

/-- A run that stays in the accepting states throughout witnesses the weak
    family's terminal soundness regime with event rank `0`. -/
lemma weak_tailSoundFam_of_hA [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    TailSoundFam (weakBreakpointFamily nba) nba dec σs w 0 0 := by
  have htrack := weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun
  have hk0 : ∀ n, (RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).mKFam
        (weakBreakpointFamily nba) nba (w n) dec = 0 := by
    intro n
    have hg := weak_green_zero_of_hA nba dec σs w n hA hstart hrun
    have hgEv : 0 ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).eventsFam
          (weakBreakpointFamily nba) nba (w n) dec := by
      rw [RawState.eventsFam_eq]
      exact Set.mem_union_left _ hg
    have hne : (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).eventsFam
          (weakBreakpointFamily nba) nba (w n) dec |>.Nonempty := ⟨0, hgEv⟩
    unfold RawState.mKFam
    rw [dite_eq_left hne, Nat.sInf_eq_zero]
    exact Or.inl hgEv
  refine ⟨⟨u, hstart, hrun, Filter.Frequently.of_forall (fun n =>
    acceptingStates_subset_accept nba (hA n)), fun n _ => htrack n⟩, 0, ?_, ?_, ?_⟩
  · filter_upwards with n
    exact Nat.zero_le _
  · exact Filter.Frequently.of_forall hk0
  · filter_upwards with n _hn
    exact weak_green_zero_of_hA nba dec σs w n hA hstart hrun

/-- On a rank tuple of arity one, `walkUp` at the unique position is the
    singleton rank list. -/
lemma RankTuple.walkUp_arity_one (c : RankTuple Q poolSize) (h1 : c.arity = 1)
    (i : Fin c.arity) (hi : (i : ℕ) = 0) :
    c.walkUp c.arity i = [((c.rank i : Fin poolSize) : ℕ)] := by
  have har : c.arity = (c.arity - 1) + 1 := by omega
  rw [har, RankTuple.walkUp_succ]
  have hnone : c.parent i = none := by
    unfold RankTuple.parent
    rw [dite_eq_right]
    rintro ⟨j, hij, _hr, _hmin⟩
    have hj := j.isLt
    omega
  rw [hnone]

/-- On an arity-one component, the rank profile of a tracked state is the
    singleton list containing its position's rank. -/
lemma MComponent.rankProfileOf_arity_one (c : MComponent Q poolSize) (h1 : c.arity = 1)
    {q : Q} (hq : q ∈ c.Qt) :
    c.toRankTuple.rankProfileOf q hq = [((c.rank ⟨0, by omega⟩ : Fin poolSize) : ℕ)] := by
  have hq0 : q ∈ c.sets ⟨0, by omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one c h1 hq
    simpa using this
  rw [RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) q hq ⟨0, by omega⟩ hq0]
  rw [RankTuple.rankProfile]
  exact congrArg List.reverse (RankTuple.walkUp_arity_one c.toRankTuple h1
    ⟨0, by omega⟩ rfl)

/-- The rank profile of the tracked accepting run in tuple `0` of the weak
    family. -/
noncomputable def weakProfileAt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).Qt) (n : ℕ) : List ℕ :=
  ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
    (RawState.initFam (weakBreakpointFamily nba).store nba
      (weakBreakpointSetup nba)) w n).comps 0).toRankTuple.rankProfileOf (u n) (hu n)

/-- On the arity-one track set, the weak profile is the singleton rank list. -/
lemma weakProfileAt_eq_singleton [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).Qt)
    (h1 : ∀ n, ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity = 1) (n : ℕ) :
    weakProfileAt nba dec σs w hu n =
      [((((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0).rank ⟨0, by
            have := h1 n; omega⟩ : Fin _) : ℕ)] :=
  MComponent.rankProfileOf_arity_one _ (h1 n) (hu n)


/-- Along an accepting run that stays in the accepting states, tuple `0`'s
    arity is exactly one at every step. -/
lemma weakRunZeroArityOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (n : ℕ) :
    ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity = 1 := by
  have hmem := weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun n
  have hle := weak_run_zero_arity_le_one nba dec σs w n
  have hpos : 0 < ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n).comps 0).arity :=
    MComponent.arity_pos_of_Qt_nonempty
      (c := ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).comps 0)) ⟨u n, hmem⟩
  exact le_antisymm hle hpos

/-- The singleton breakpoint profile is non-increasing in the `profileLEk`
    order: the pruned survivor keeps the current rank and the global rerank
    `rankShift` never increases a rank on a duplicate-free rank list. -/
lemma weakProfileLEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k n : ℕ) :
    Soundness.profileLEk k
      (weakProfileAt nba dec σs w
        (weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun) (n + 1))
      (weakProfileAt nba dec σs w
        (weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun) n) := by
  let S : ℕ → RawState Q (weakBreakpointSetup nba) := fun n =>
    RawState.runFam (weakBreakpointFamily nba) nba dec σs
      (RawState.initFam (weakBreakpointFamily nba).store nba
        (weakBreakpointSetup nba)) w n
  have hu := weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun
  have h1 : ∀ n, ((S n).comps 0).arity = 1 := by
    intro n
    exact weakRunZeroArityOne nba dec σs w hA hstart hrun n
  rw [weakProfileAt_eq_singleton nba dec σs w hu h1 (n + 1),
      weakProfileAt_eq_singleton nba dec σs w hu h1 n]
  apply Soundness.profileLEk_of_pointwise_le (hlen := by simp)
  intro i
  have hmem := hu n
  have hq := weak_mem_sets_zero_of_arity_one _ (h1 n) hmem
  obtain ⟨har', hval⟩ :=
    weakFinalStepZeroHeadRank nba (S n) (w n) dec σs (h1 n) hq (hrun n) (hA (n + 1))
  have hnod : ((S n).allRanksFam (weakBreakpointFamily nba) nba (w n) dec σs).Nodup :=
    RawState.allRanksFam_nodup (weakBreakpointFamily nba) nba (S n) (w n) dec σs
  have hle : rankShift ((S n).allRanksFam (weakBreakpointFamily nba) nba (w n) dec σs)
      (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val
      ≤ (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val :=
    rankShift_le_self_of_nodup hnod _
  have hval' : ((((S n).finalStepFam (weakBreakpointFamily nba) nba (w n) dec σs).comps 0).rank
      ⟨0, by have := h1 (n + 1); omega⟩).val
      = rankShift ((S n).allRanksFam (weakBreakpointFamily nba) nba (w n) dec σs)
          (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val := by
    simpa using hval
  simp only [List.get_eq_getElem, List.getElem_singleton]
  change ((((S n).finalStepFam (weakBreakpointFamily nba) nba (w n) dec σs).comps 0).rank
      ⟨0, _⟩).val ≤ ((((S n).comps 0).rank ⟨0, _⟩).val)
  rw [hval']
  exact hle


/-- The rank profile of a tracked accepting run from an arbitrary raw start. -/
noncomputable def weakProfileFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      s0 w n).comps 0).Qt) (n : ℕ) : List ℕ :=
  ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).toRankTuple.rankProfileOf
    (u n) (hu n)

/-- On the arity-one track set, the arbitrary-start profile is the singleton
    rank list. -/
lemma weakProfileFromEqSingleton [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      s0 w n).comps 0).Qt)
    (h1 : ∀ n, ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
      s0 w n).comps 0).arity = 1) (n : ℕ) :
    weakProfileFrom nba dec σs s0 w hu n =
      [((((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        s0 w n).comps 0).rank ⟨0, by have := h1 n; omega⟩ :
          Fin ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
            s0 w n).poolSize)) : ℕ)] :=
  MComponent.rankProfileOf_arity_one _ (h1 n) (hu n)

/-- The arbitrary-start singleton breakpoint profile is non-increasing in the
    `profileLEk` order. -/
lemma weakProfileFromLEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k n : ℕ) :
    Soundness.profileLEk k
      (weakProfileFrom nba dec σs s0 w
        (weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun) (n + 1))
      (weakProfileFrom nba dec σs s0 w
        (weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun) n) := by
  let S : ℕ → RawState Q (weakBreakpointSetup nba) := fun n =>
    RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n
  have hu := weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun
  have h1 : ∀ n, ((S n).comps 0).arity = 1 := by
    intro n
    exact weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n
  rw [weakProfileFromEqSingleton nba dec σs s0 w hu h1 (n + 1),
      weakProfileFromEqSingleton nba dec σs s0 w hu h1 n]
  apply Soundness.profileLEk_of_pointwise_le (hlen := by simp)
  intro i
  have hmem := hu n
  have hq := weak_mem_sets_zero_of_arity_one _ (h1 n) hmem
  obtain ⟨har', hval⟩ :=
    weakFinalStepZeroHeadRank nba (S n) (w n) dec σs (h1 n) hq (hrun n) (hA (n + 1))
  have hnod : ((S n).allRanksFam (weakBreakpointFamily nba) nba (w n) dec σs).Nodup :=
    RawState.allRanksFam_nodup (weakBreakpointFamily nba) nba (S n) (w n) dec σs
  have hle : rankShift ((S n).allRanksFam (weakBreakpointFamily nba) nba (w n) dec σs)
      (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val
      ≤ (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val :=
    rankShift_le_self_of_nodup hnod _
  have hval' : ((((S n).finalStepFam (weakBreakpointFamily nba) nba (w n) dec σs).comps 0).rank
      ⟨0, by have := h1 (n + 1); omega⟩).val
      = rankShift ((S n).allRanksFam (weakBreakpointFamily nba) nba (w n) dec σs)
          (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val := by
    simpa using hval
  simp only [List.get_eq_getElem, List.getElem_singleton]
  change ((((S n).finalStepFam (weakBreakpointFamily nba) nba (w n) dec σs).comps 0).rank
      ⟨0, _⟩).val ≤ ((((S n).comps 0).rank ⟨0, _⟩).val)
  rw [hval']
  exact hle


/-- The breakpoint tuple's current rank is green at every step of a tracked
    accepting run (the consolidated survivor contains the accepting successor
    and keeps the current rank). -/
lemma weakGreenRankFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (n : ℕ) :
    (((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).rank
      ⟨0, by
        rw [weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n]
        exact Nat.zero_lt_one⟩).val
      ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).greenFam
          (weakBreakpointFamily nba) nba (w n) dec := by
  have hmem := weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun n
  have h1 := weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n
  have hq := weak_mem_sets_zero_of_arity_one _ h1 hmem
  obtain ⟨e, hsl, hne, hr⟩ :=
    weakStepZeroPruneSlice nba _ (w n) dec h1 hq (hrun n) (hA (n + 1))
  obtain ⟨q, hqmem⟩ := hne
  have hqreloc := RawState.pruneCompFam_entry_mem_reloc (weakBreakpointFamily nba) nba
    _ (w n) dec 0 (hsl ▸ List.mem_singleton_self e) hqmem
  have hqA : q ∈ acceptingStates nba := weak_reloc_zero_Qt_subset nba _ (w n) hqreloc
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  change (((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).rank
      ⟨0, by
        rw [weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n]
        exact Nat.zero_lt_one⟩).val
    ∈ ((acceptingBreakpointComponentRule (acceptingStates nba)).signals nba
      ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).pruneCompFam
        (weakBreakpointFamily nba) nba (w n) dec 0)).1
  simp only [acceptingBreakpointComponentRule, deterministicComponentRule, Set.mem_ofPred_eq]
  have hsl' : (prune
      ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).relocCompFam
        (weakBreakpointFamily nba) nba (w n) 0).toPreSlice (dec := dec)).slice = [e] := by
    simpa [RawState.pruneCompFam, RawState.pruneCompOf_eq] using hsl
  exact ⟨e, by rw [hsl']; simp, hr, q, hqmem, acceptingStates_subset_accept nba hqA⟩

/-- **Fresh-restart profile stabilization.**  Starting from any raw state that
    already tracks the accepting run in tuple `0`, the singleton breakpoint
    profile stabilizes in every `k`-cut: the rank of the breakpoint tuple is
    eventually constant. -/
lemma weakProfileFromStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k : ℕ) :
    ∃ i₀, ∀ n ≥ i₀,
      Soundness.profileEqk k
        (weakProfileFrom nba dec σs s0 w
          (weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun) n)
        (weakProfileFrom nba dec σs s0 w
          (weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun) (n + 1)) := by
  let S : ℕ → RawState Q (weakBreakpointSetup nba) := fun n =>
    RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n
  have hu := weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun
  have h1 : ∀ n, ((S n).comps 0).arity = 1 := by
    intro n
    exact weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n
  let rAt : ℕ → ℕ := fun n =>
    (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val
  have hprof : ∀ n, weakProfileFrom nba dec σs s0 w hu n = [rAt n] := by
    intro n
    exact weakProfileFromEqSingleton nba dec σs s0 w hu h1 n
  have hstepLE : ∀ n, Soundness.profileLEk k [rAt (n + 1)] [rAt n] := by
    intro n
    have h := weakProfileFromLEk nba dec σs s0 w h0 h0le hA hrun k n
    rwa [hprof (n + 1), hprof n] at h
  have hrankLE : ∀ n, rAt (n + 1) ≤ rAt n := by
    intro n
    have h := hstepLE n
    unfold Soundness.profileLEk at h
    rw [Soundness.kcut_singleton, Soundness.kcut_singleton] at h
    rcases h with hlt | heq
    · exact le_of_lt (Soundness.profileLT_singleton.mp hlt)
    · exact le_of_eq (by simpa using heq)
  have hrle0 : ∀ n, rAt n ≤ rAt 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hrankLE n).trans ih
  have hbounded : ∀ i,
      (Soundness.kcut k [rAt i]).length ≤ max 1 (rAt 0) ∧
      ∀ r ∈ Soundness.kcut k [rAt i], r ≤ max 1 (rAt 0) + k := by
    intro i
    rw [Soundness.kcut_singleton]
    refine ⟨by simp, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    have := hrle0 i
    omega
  obtain ⟨i₀, hstab⟩ := Soundness.profile_stabilizes
    (fun n => [rAt n]) k (max 1 (rAt 0)) hstepLE hbounded
  refine ⟨i₀, ?_⟩
  intro n hn
  rw [hprof n, hprof (n + 1)]
  exact hstab n hn


/-- **Eventual constant breakpoint rank.**  For a tracked accepting run
    staying in `A`, the arity-one breakpoint rank is eventually constant. -/
lemma weakProfileFromEventuallyConstant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).rank
        ⟨0, by
          rw [weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n]
          exact Nat.zero_lt_one⟩).val = r := by
  let S : ℕ → RawState Q (weakBreakpointSetup nba) := fun n =>
    RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n
  have hu := weakRunZeroMemFrom nba dec σs w s0 h0 hA hrun
  have h1 : ∀ n, ((S n).comps 0).arity = 1 := by
    intro n
    exact weakRunZeroArityOneFrom nba dec σs w s0 h0 h0le hA hrun n
  let rAt : ℕ → ℕ := fun n =>
    (((S n).comps 0).rank ⟨0, by have := h1 n; omega⟩).val
  have hprof : ∀ n, weakProfileFrom nba dec σs s0 w hu n = [rAt n] := by
    intro n
    exact weakProfileFromEqSingleton nba dec σs s0 w hu h1 n
  obtain ⟨i₀, hstab⟩ := weakProfileFromStabilizes nba dec σs s0 w h0 h0le hA hrun 0
  have hstepEq : ∀ n ≥ i₀, rAt (n + 1) = rAt n := by
    intro n hn
    have h := hstab n hn
    unfold Soundness.profileEqk at h
    rw [hprof n, hprof (n + 1), Soundness.kcut_singleton, Soundness.kcut_singleton] at h
    simpa using h.symm
  have hrEq : ∀ n ≥ i₀, rAt n = rAt i₀ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hstepEq m hm).trans ih
  refine ⟨rAt i₀, i₀, fun n hn => ?_⟩
  simpa only [S, rAt] using hrEq n hn

/-- **Eventual green breakpoint rank.**  For a tracked accepting run staying in
    `A`, some fixed rank is green at every sufficiently late step.  This is the
    terminal-regime witness supplied by the breakpoint tuple: its stable rank
    survives at an empty slot at every step. -/
lemma weakEventuallyGreenRankFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      r ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).greenFam
          (weakBreakpointFamily nba) nba (w n) dec := by
  obtain ⟨r, N, hr⟩ := weakProfileFromEventuallyConstant nba dec σs s0 w h0 h0le hA hrun
  refine ⟨r, N, fun n hn => ?_⟩
  have hgreen := weakGreenRankFrom nba dec σs s0 w h0 h0le hA hrun n
  rwa [hr n hn] at hgreen


/-- The minimal event rank is eventually bounded by the stable breakpoint
    rank. -/
lemma weakEventuallyMKFamLeFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (weakBreakpointSetup nba)) (w : ωSequence Symbol)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps 0).Qt) (h0le : (s0.comps 0).arity ≤ 1)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).mKFam
        (weakBreakpointFamily nba) nba (w n) dec ≤ r := by
  obtain ⟨r, N, hgreen⟩ := weakEventuallyGreenRankFrom nba dec σs s0 w h0 h0le hA hrun
  exact ⟨r, N, fun n hn =>
    RawState.mKFam_le_of_mem_events _ _ _ _ _ (Set.mem_union_left _ (hgreen n hn))⟩


/-- **Soundness reduction for the weak family.**  Given the accepting-run
    tracking and the event regime, the terminal green condition is the only
    remaining input for `TailSoundFam`. -/
lemma weakTailSoundFam_of_eventGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k : ℕ)
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).mKFam (weakBreakpointFamily nba) nba (w n) dec)
    (hhits : ∃ᶠ n in Filter.atTop,
      (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).mKFam (weakBreakpointFamily nba) nba (w n) dec = k)
    (hgreen : ∀ᶠ n in Filter.atTop,
      (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).mKFam (weakBreakpointFamily nba) nba (w n) dec = k →
      k ∈ (RawState.runFam (weakBreakpointFamily nba) nba dec σs
        (RawState.initFam (weakBreakpointFamily nba).store nba
          (weakBreakpointSetup nba)) w n).greenFam (weakBreakpointFamily nba) nba (w n) dec) :
    TailSoundFam (weakBreakpointFamily nba) nba dec σs w 0 0 :=
  ⟨⟨u, hstart, hrun,
    Filter.Frequently.of_forall (fun n => acceptingStates_subset_accept nba (hA n)),
    fun n _ => weak_run_zero_mem_of_hA nba dec σs w hA hstart hrun n⟩,
   k, hdom, hhits, hgreen⟩

end LeanNbadet.Determinize
