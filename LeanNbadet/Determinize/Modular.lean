import LeanNbadet.Determinize.Pipeline
import LeanNbadet.Determinize.MergeTheory
import LeanNbadet.Determinize.Normalize
import LeanNbadet.Determinize.PruneFacts
import LeanNbadet.Determinize.MacroState

/-!
# Modular transition layer (thesis `optimizations.tex` §1)

The parts of the modular construction that operate on the list representation
(`PreSlice`): per-tuple `prune` (det:402–429, opt:236–238), the per-tuple
`merge` (opt:246–249) and the global `normalize` (opt:250–251).  The state
types and `step`/`relocate` live in `MacroState.lean`.

Thesis references: `opt:NNN` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
-/

namespace LeanNbadet.Determinize

open Set Cslib Automata

namespace MComponent

/-- The component as a pre-slice — the list representation that `prune`,
    `mergeSlice` and their lemmas consume.  Entry `i` is `(Sᵢ, αᵢ)`. -/
def toPreSlice (c : MComponent Q poolSize) : PreSlice Q :=
  List.ofFn (fun i : Fin c.arity => (⟨c.sets i, (c.rank i).val⟩ : PreEntry Q))

@[simp] lemma toPreSlice_length (c : MComponent Q poolSize) :
    c.toPreSlice.length = c.arity := by
  simp [toPreSlice]

/-- Per-tuple `prune` (det:402–429; opt:236–238): consolidate the component's
    tuple and collect its green/red signal ranks and its (tuple-local)
    priority.  The global signals are the unions of these over the tuples
    (opt:238–244). -/
noncomputable def mPrune (c : MComponent Q poolSize) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] : PruneResult Q :=
  prune c.toPreSlice (dec := dec)

end MComponent

/-! ## Global rank shift (opt:250–251)

`normalize` in the modular construction renumbers *all* sets of the whole
macrostate order-preservingly (opt:250–251).  After per-tuple `prune` and
`merge` the rank values are still globally distinct, so the renumbering is
the map `rankShift ranks r = #{r' ∈ ranks | r' < r}` where `ranks` collects
all current rank values; applying it per tuple is the same as running
`normalize` on the concatenation, with no tie-breaking. -/

/-- Number of entries of `ranks` strictly below `r`. -/
def rankShift (ranks : List ℕ) (r : ℕ) : ℕ :=
  (ranks.filter fun x => decide (x < r)).length

/-- Filtering is monotone in the predicate. -/
lemma filter_length_mono {p q : ℕ → Bool} (h : ∀ x, p x = true → q x = true)
    (l : List ℕ) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h a hp),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hq]
        exact ih

/-- A present element satisfying the predicate contributes at least one. -/
lemma filter_length_pos_of_mem {p : ℕ → Bool} {l : List ℕ} {x : ℕ}
    (hx : x ∈ l) (hp : p x = true) : 1 ≤ (l.filter p).length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [List.filter_cons_of_pos hp, List.length_cons]; omega
    · by_cases ha : p a = true
      · rw [List.filter_cons_of_pos ha, List.length_cons]
        have := ih hx
        omega
      · rw [List.filter_cons_of_neg ha]
        exact ih hx

/-- Filter lengths split along a disjoint union of predicates. -/
lemma filter_or_length {p q : ℕ → Bool} {l : List ℕ}
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length
      = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := hdisj a
    by_cases hp : p a = true
    · have hq : q a = false := by
        by_contra hq
        exact h ⟨hp, by simpa using hq⟩
      rw [List.filter_cons_of_pos (by simp [hp, hq]), List.filter_cons_of_pos hp,
        List.filter_cons_of_neg (by simp [hq])]
      simp only [List.length_cons]
      rw [ih]
      omega
    · by_cases hq : q a = true
      · rw [List.filter_cons_of_pos (by simp [hp, hq]),
          List.filter_cons_of_neg hp, List.filter_cons_of_pos hq]
        simp only [List.length_cons]
        rw [ih]
        omega
      · rw [List.filter_cons_of_neg (by simp [hp, hq]),
          List.filter_cons_of_neg hp, List.filter_cons_of_neg hq]
        exact ih

/-- **The shift is strictly increasing on present ranks.** -/
lemma rankShift_lt_of_lt_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (h : r < r') : rankShift ranks r < rankShift ranks r' := by
  have hpoint : ∀ x : ℕ,
      (decide (x < r) || decide (r ≤ x ∧ x < r')) = decide (x < r') := by
    intro x
    by_cases h1 : x < r
    · have h2 : x < r' := Nat.lt_trans h1 h
      simp [h1, h2]
    · by_cases hc : r ≤ x ∧ x < r'
      · simp [h1, hc.1, hc.2]
      · have h2 : ¬ x < r' := by
          intro hx
          exact hc ⟨Nat.le_of_not_lt h1, hx⟩
        simp [h1, h2]
  have hdisj : ∀ x : ℕ,
      ¬ (decide (x < r) = true ∧ decide (r ≤ x ∧ x < r') = true) := by
    intro x hx
    have h1 : x < r := of_decide_eq_true hx.1
    have h2 : r ≤ x := (of_decide_eq_true hx.2).1
    omega
  have hq : (fun x : ℕ => decide (r ≤ x ∧ x < r')) r = true := by
    simp [h]
  calc rankShift ranks r
      = (ranks.filter (fun x => decide (x < r))).length := rfl
    _ < (ranks.filter (fun x => decide (x < r))).length + 1 := Nat.lt_succ_self _
    _ ≤ (ranks.filter (fun x => decide (x < r) || decide (r ≤ x ∧ x < r'))).length := by
        rw [filter_or_length hdisj]
        have := filter_length_pos_of_mem (p := fun x : ℕ => decide (r ≤ x ∧ x < r')) hr hq
        omega
    _ = (ranks.filter (fun x => decide (x < r'))).length :=
        congrArg List.length (List.filter_congr (fun x _ => hpoint x))

/-- **The shift is injective on present ranks** (trichotomy + strict increase). -/
lemma rankShift_inj_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (hr' : r' ∈ ranks) (h : rankShift ranks r = rankShift ranks r') :
    r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (rankShift_lt_of_lt_of_mem hr hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (rankShift_lt_of_lt_of_mem hr' hgt))

/-- **The shifted rank fits the new pool.** -/
lemma rankShift_lt_length {ranks : List ℕ} {r : ℕ} (hr : r ∈ ranks) :
    rankShift ranks r < ranks.length := by
  induction ranks with
  | nil => simp at hr
  | cons a t ih =>
    rw [List.mem_cons] at hr
    rcases hr with rfl | hr
    · rw [rankShift, List.filter_cons_of_neg (by simp)]
      have := List.length_filter_le (fun x => decide (x < r)) t
      simp only [List.length_cons]
      omega
    · by_cases ha : a < r
      · rw [rankShift, List.filter_cons_of_pos (by simp [ha])]
        have := ih hr
        rw [rankShift] at this
        simp only [List.length_cons]
        omega
      · rw [rankShift, List.filter_cons_of_neg (by simp [ha])]
        have := ih hr
        rw [rankShift] at this
        simp only [List.length_cons]
        omega

/-! ### Rank/set provenance through `prune` and `merge`

These let us transfer the joint invariants of the modular macrostate (ranks
globally distinct, sets inside their tuple's responsibility) through the
per-tuple pipeline. -/

/-- Every rank emitted by `pruneWalk` comes from the accumulator, the held
    entry, the trailing ranks, or the input slice. -/
lemma pruneWalk_ranks_subset (ps : PreSlice Q)
    (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (pruneWalk ps held trailing acc).sliceRev.map (·.r) ⊆
      acc.sliceRev.map (·.r) ++ (held.toList.map (·.r) ++ (trailing ++ ps.map (·.r))) := by
  have hminD : ∀ (x : ℕ) (xs : List ℕ), (x :: xs).minD x ∈ x :: xs :=
    fun x xs => minD_mem_of_ne_nil (by simp)
  induction ps generalizing held trailing acc with
  | nil =>
    cases held with
    | none =>
      intro r hr
      simp only [pruneWalk, Option.toList_none, List.map_nil] at hr ⊢
      grind
    | some e =>
      intro r hr
      simp only [pruneWalk, Option.toList_some, List.map_cons, List.map_nil] at hr ⊢
      have hm := hminD e.r trailing
      grind
  | cons e rest ih =>
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        intro r hr
        simp only [pruneWalk, if_pos hne] at hr
        have hrec := ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat } hr
        grind
      | some h =>
        intro r hr
        simp only [pruneWalk, if_pos hne] at hr
        have hrec := ih (some e) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } hr
        have hm := hminD h.r trailing
        grind
    · intro r hr
      simp only [pruneWalk, if_neg hne] at hr
      have hrec := ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat } hr
      grind

/-- **Ranks of a pruned slice come from its input.** -/
lemma prune_slice_ranks_subset (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ r ∈ (prune ps).slice.map (·.r), r ∈ ps.map (·.r) := by
  intro r hr
  have hr' : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.map (·.r) := by
    simpa [prune] using hr
  have h : r ∈ ([] : List ℕ) ++ ((none : Option (PreEntry Q)).toList.map (·.r)
      ++ (([] : List ℕ) ++ ps.map (·.r))) :=
    pruneWalk_ranks_subset ps none [] ⟨[], [], []⟩ hr'
  simpa using h

/-- **Ranks of a merged slice come from its input** (each group rank is a
    member rank). -/
lemma mergeSlice_ranks_subset {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k) :
    ∀ r ∈ (mergeSlice ps σ).map (·.r), r ∈ ps.map (·.r) := by
  intro r hr
  rw [mergeSlice_eq, List.map_ofFn] at hr
  rw [List.mem_ofFn] at hr
  obtain ⟨j, hj⟩ := hr
  change (mergedEntry ps σ j).r = r at hj
  obtain ⟨i, _, hri⟩ := mergedEntry_rank_mem σ j
  rw [← hj, hri]
  exact List.mem_map.mpr ⟨ps.get i, List.get_mem ps i, rfl⟩

/-- **Sets of a pruned slice come from its input.** -/
lemma prune_slice_entry_s_subset (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (j : Fin (prune ps).slice.length) :
    ((prune ps).slice.get j).s ⊆ ⋃ i : Fin ps.length, (ps.get i).s := by
  have hmem : ((prune ps).slice.get j).s ∈ (prune ps).slice.map (·.s) :=
    List.mem_map.mpr ⟨(prune ps).slice.get j, List.get_mem _ _, rfl⟩
  rw [prune_slice_map_s_eq_filter_nonempty ps (dec := dec)] at hmem
  obtain ⟨e', he', hse⟩ := List.mem_map.mp hmem
  rw [List.mem_filter] at he'
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he'.1
  intro q hq
  exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, by simpa [List.get_eq_getElem, hget, hse] using hq⟩

/-- **Sets of a merged slice come from its input** (each group is a union). -/
lemma mergeSlice_entry_s_subset {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (j : Fin (mergeSlice ps σ).length) :
    ((mergeSlice ps σ).get j).s ⊆ ⋃ i : Fin ps.length, (ps.get i).s := by
  have hj : j.1 < σ.grpMax + 1 := Nat.lt_of_lt_of_eq j.2 (mergeSlice_length σ)
  have hget : (mergeSlice ps σ).get j = mergedEntry ps σ ⟨j.1, hj⟩ := by
    rw [List.get_eq_getElem]
    exact mergeSlice_getElem σ ⟨j.1, hj⟩ j.2
  rw [hget]
  intro q hq
  simp only [mergedEntry, Set.mem_iUnion] at hq
  obtain ⟨i, hi⟩ := hq
  by_cases hg : σ.grp i = (j.1 : ℕ)
  · exact Set.mem_iUnion.mpr ⟨i, by simpa [hg] using hi⟩
  · exact absurd hi (by simp [hg])

/-! ## Per-tuple rank/set lemmas for the modular pipeline -/

/-- Access lemma for `MComponent.toPreSlice` (entry at a flat position). -/
lemma toPreSlice_getElem (c : MComponent Q poolSize) (i : ℕ)
    (hi : i < c.toPreSlice.length) :
    c.toPreSlice[i]'hi =
      (⟨c.sets ⟨i, by simpa [MComponent.toPreSlice] using hi⟩,
        (c.rank ⟨i, by simpa [MComponent.toPreSlice] using hi⟩).val⟩ : PreEntry Q) := by
  simp only [MComponent.toPreSlice]
  rw [List.getElem_ofFn]

/-- Ranks of a component's pre-slice are distinct (from rank injectivity). -/
lemma toPreSlice_ranks_nodup (c : MComponent Q poolSize) :
    (c.toPreSlice.map (·.r)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.pairwise_iff_getElem.mpr ?_
  intro i j hi hj hij hf
  simp only [toPreSlice_getElem] at hf
  have hrank : (c.rank ⟨i, by simpa [MComponent.toPreSlice] using hi⟩).val
      = (c.rank ⟨j, by simpa [MComponent.toPreSlice] using hj⟩).val := hf
  have hidx := c.rank_injective (Fin.ext hrank)
  exact (Nat.ne_of_lt hij) (by simpa using congrArg Fin.val hidx)

/-- Pointwise distinctness from `Nodup` (getElem form). -/
lemma pointwise_ne_of_nodup {l : List ℕ} (h : l.Nodup) (a b : ℕ)
    (ha : a < l.length) (hb : b < l.length) (hab : a ≠ b) : l[a] ≠ l[b] := by
  intro heq
  have hpw : l.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp h
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp hpw a b ha hb hlt) heq
  · exact (List.pairwise_iff_getElem.mp hpw b a hb ha hgt) heq.symm

/-- The pre-slice entries are pairwise disjoint when the component's sets are. -/
lemma toPreSlice_pairwise_disjoint (c : MComponent Q poolSize) :
    c.toPreSlice.Pairwise (fun a b => Disjoint a.s b.s) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [toPreSlice_getElem]
  exact c.disjoint ⟨i, by simpa [MComponent.toPreSlice] using hi⟩
    ⟨j, by simpa [MComponent.toPreSlice] using hj⟩
    (fun heq => (Nat.ne_of_lt hij) (by simpa using congrArg Fin.val heq))

end LeanNbadet.Determinize
