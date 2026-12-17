/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.FamilySettling
public import LeanNbadet.Determinize.Correctness.Soundness.BoundedMinimum
public import LeanNbadet.Determinize.Correctness.Profile.Boundaries
public import LeanNbadet.Determinize.Modular.AnalysisDefs

/-!
# Family profile bounds

Arity, pool, rank, and signal bounds for arbitrary plugin families.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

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

/-- The final tuple arity is at most the pruned slice length. -/
lemma finalCompCFam_arity_le_prune [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    (s.finalCompCFam p nba x dec σs i).arity
      ≤ (s.pruneCompFam p nba x dec i).slice.length := by
  change (s.mergedFam p nba x dec σs i).length
    ≤ (s.pruneCompFam p nba x dec i).slice.length
  by_cases h : 0 < (s.pruneCompFam p nba x dec i).slice.length
  · have hmerged := RawState.mergedPosFam s p nba x dec σs i h
    rw [hmerged, mergeSlice_length]
    exact MergeSpec.grpMax_succ_le_length _
  · have hmerged := RawState.mergedNegFam s p nba x dec σs i h
    rw [hmerged]
    simp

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

/-- A bounded family `dominantRankFam` sequence has a smallest infinitely-often value. -/
lemma exists_dominantRankFam_event [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (B : ℕ)
    (hB : ∀ n, (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec < B) :
    ∃ k : ℕ, k < B ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k) := by
  obtain ⟨k, hdom, hhits⟩ :=
    LeanNbadet.Determinize.Soundness.exists_smallest_io_of_bounded
      (fun n => (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec) B hB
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
lemma dominantRankFam_le_of_signalsBounded [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h : SignalsBounded p nba) :
    s.dominantRankFam p nba x dec ≤ s.stepPool + σ.m + 1 := by
  classical
  unfold RawState.dominantRankFam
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
lemma runFam_dominantRankFam_le [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (h : SignalsBounded p nba) (n : ℕ) :
    (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec
        ≤ 2 * σ.m * max 1 (Fintype.card Q) + σ.m + 1 := by
  exact (dominantRankFam_le_of_signalsBounded p nba _ (w n) dec h).trans (by
    have hstep := runFam_stepPool_le p nba dec σs w n
    omega)

/-- Existence of the minimal infinitely-often family event under a bounded
    signal family. -/
lemma runFam_exists_dominantRankFam_event [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (h : SignalsBounded p nba) :
    ∃ k : ℕ, k < 2 * σ.m * max 1 (Fintype.card Q) + σ.m + 2 ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).dominantRankFam p nba (w n) dec = k) :=
  exists_dominantRankFam_event p nba dec σs w _
    (fun n => by
      have hle := runFam_dominantRankFam_le p nba dec σs w h n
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


end LeanNbadet.Determinize
