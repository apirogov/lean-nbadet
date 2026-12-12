/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.RankShift
public import LeanNbadet.Determinize.ComponentOf
public import Mathlib.Algebra.BigOperators.Fin
public import LeanNbadet.Determinize.Modular.RankEmbedding
public import LeanNbadet.Determinize.Modular.State

/-!
# Modular transition layer (thesis `optimizations.tex` §1)

The parts of the modular construction that operate on the list representation
(`PreSlice`): per-tuple `prune` (det:402–429, opt:236–238), the per-tuple
`merge` (opt:246–249) and the global `normalize` (opt:250–251).  The state
types and `step`/`relocate` live in `Modular/State.lean`.

Thesis references: `opt` = `optimizations.tex`, `det:NNN` =
`determinization.tex`.
-/

@[expose] public section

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

/-- **`rankShift` is invariant under an order embedding of the ranks:** for `φ`
    strictly increasing and reflecting on `l`, `rankShift` of `φ r` in `l.map φ`
    equals `rankShift` of `r` in `l`. -/
lemma rankShift_map_of_monoOn {l : List ℕ} {φ : ℕ → ℕ} {r : ℕ} (hr : r ∈ l)
    (hmono : ∀ a ∈ l, ∀ b ∈ l, a < b → φ a < φ b)
    (hreflect : ∀ a ∈ l, ∀ b ∈ l, φ a < φ b → a < b) :
    rankShift (l.map φ) (φ r) = rankShift l r := by
  rw [rankShift, rankShift, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro y hy
  change decide (φ y < φ r) = decide (y < r)
  by_cases h : y < r
  · rw [decide_eq_true (hmono y hy r hr h), decide_eq_true h]
  · rw [decide_eq_false (fun hlt => h (hreflect y hy r hr hlt)), decide_eq_false h]

namespace MComponent

/-- An `MComponent`'s arity is at most its pool size (ranks are injective into
    `Fin poolSize`). -/
lemma arity_le_poolSize (c : MComponent Q poolSize) : c.arity ≤ poolSize := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c.rank c.rank_injective

/-- A component's rank value is a rank in its pre-slice. -/
lemma mem_ranks_toPreSlice (c : MComponent Q poolSize) (i : Fin c.arity) :
    (c.rank i).val ∈ c.toPreSlice.map (·.r) := by
  refine List.mem_map.mpr ⟨⟨c.sets i, (c.rank i).val⟩, ?_, rfl⟩
  rw [toPreSlice, List.mem_ofFn]
  exact ⟨i, rfl⟩

/-- **Local-dense `RankTuple` view of an `MComponent`:** the same sets as `c`,
    with ranks re-densified to `0 .. arity-1` (via `rankShift`, equal to
    `normalize`'s dense rank by `normalize_dense_rank_eq_count`).  Unlike
    `toComponentLocal`, this needs no positivity/non-emptiness hypotheses — it is
    the scale in which the modular `profileAt` is tracked for the terminal-regime
    reduction. -/
noncomputable def toRankTupleLocal (c : MComponent Q poolSize) : RankTuple Q poolSize where
  arity := c.arity
  sets := c.sets
  rank := fun i =>
    ⟨rankShift (c.toPreSlice.map (·.r)) ((c.rank i).val), by
      have h1 : rankShift (c.toPreSlice.map (·.r)) ((c.rank i).val) < c.arity := by
        simpa only [List.length_map, toPreSlice_length] using
          rankShift_lt_length (mem_ranks_toPreSlice c i)
      exact lt_of_lt_of_le h1 (arity_le_poolSize c)⟩
  rank_injective := by
    intro i j hij
    have hval : (c.rank i).val = (c.rank j).val :=
      rankShift_inj_of_mem (mem_ranks_toPreSlice c i) (mem_ranks_toPreSlice c j)
        (by simpa using congrArg Fin.val hij)
    exact c.rank_injective (Fin.ext hval)
  disjoint := c.disjoint

@[simp] lemma toRankTupleLocal_arity (c : MComponent Q poolSize) :
    c.toRankTupleLocal.arity = c.arity := rfl

@[simp] lemma toRankTupleLocal_sets (c : MComponent Q poolSize) :
    c.toRankTupleLocal.sets = c.sets := rfl

@[simp] lemma toRankTupleLocal_rank_val (c : MComponent Q poolSize) (i : Fin c.arity) :
    ((c.toRankTupleLocal).rank i).val
      = rankShift (c.toPreSlice.map (·.r)) ((c.rank i).val) := rfl

@[simp] lemma toRankTupleLocal_Qt (c : MComponent Q poolSize) :
    c.toRankTupleLocal.Qt = c.Qt := rfl

/-- **Local-dense view of an `MComponent`:** the same sets as `c`, with ranks
    re-densified to `0 .. arity-1` — the scale in which the base pipeline
    (`step`/`prune`/`merge`/`normalize`) is scale-coherent, unlike the
    global-dense `c.rank` of the modular construction.  Its `RankTuple` is
    definitionally `c.toRankTupleLocal`. -/
noncomputable def toComponentLocal (c : MComponent Q poolSize) (hpos : 0 < c.arity)
    (hne : ∀ i, (c.sets i).Nonempty) : Component Q poolSize where
  arity := c.arity
  arity_pos := hpos
  sets := c.sets
  rank := c.toRankTupleLocal.rank
  rank_injective := c.toRankTupleLocal.rank_injective
  disjoint := c.disjoint
  nonempty := hne

@[simp] lemma toComponentLocal_arity (c : MComponent Q poolSize) (hpos : 0 < c.arity)
    (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponentLocal hpos hne).arity = c.arity := rfl

@[simp] lemma toComponentLocal_sets (c : MComponent Q poolSize) (hpos : 0 < c.arity)
    (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponentLocal hpos hne).sets = c.sets := rfl

/-- The `RankTuple` of `toComponentLocal` is `toRankTupleLocal`. -/
@[simp] lemma toComponentLocal_toRankTuple (c : MComponent Q poolSize) (hpos : 0 < c.arity)
    (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponentLocal hpos hne).toRankTuple = c.toRankTupleLocal := rfl

end MComponent

/-- **`rankShift` fixes `r` under rank density:** if every value `< r` occurs in
    `ranks` (and ranks are distinct), then the rank-`r` entry keeps rank `r`. -/
lemma rankShift_eq_of_density {ranks : List ℕ} {r : ℕ}
    (hdense : ∀ v < r, v ∈ ranks) (hnod : ranks.Nodup) :
    rankShift ranks r = r := by
  unfold rankShift
  have hnodf : (ranks.filter (fun x => decide (x < r))).Nodup :=
    hnod.sublist (List.filter_sublist)
  have hsub : (ranks.filter (fun x => decide (x < r))).toFinset ⊆ Finset.range r := by
    intro x hx
    rw [Finset.mem_range]
    exact decide_eq_true_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hsup : Finset.range r ⊆ (ranks.filter (fun x => decide (x < r))).toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hdense x (Finset.mem_range.mp hx),
      by rw [decide_eq_true_iff]; exact Finset.mem_range.mp hx⟩
  have heq := Finset.Subset.antisymm hsub hsup
  rw [← List.toFinset_card_of_nodup hnodf, heq, Finset.card_range]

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
        simp only [pruneWalk, ite_eq_left hne] at hr
        have hrec := ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat } hr
        grind
      | some h =>
        intro r hr
        simp only [pruneWalk, ite_eq_left hne] at hr
        have hrec := ih (some e) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } hr
        have hm := hminD h.r trailing
        grind
    · intro r hr
      simp only [pruneWalk, ite_eq_right hne] at hr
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

/-- **`minD` commutes with the global rank shift on the ranks present.**  This
    is brick 1 of the relabel-invariance library applied to the modular
    construction's `rankShift` (`RankEmbedding.lean`). -/
lemma List.minD_map_rankShift {ranks l : List ℕ} {d : ℕ}
    (hl : ∀ x ∈ l, x ∈ ranks) :
    (l.map (rankShift ranks)).minD (rankShift ranks d)
      = rankShift ranks (l.minD d) :=
  List.minD_map_of_monoOn (fun a ha _ _ hab =>
    rankShift_lt_of_lt_of_mem (hl a ha) hab)

/-- Filter of a map: `(ps.map (·.r)).filter p = (ps.filter (p ·.r)).map (·.r)`. -/
lemma map_filter_map (p : ℕ → Bool) (ps : PreSlice Q) :
    (ps.map (·.r)).filter p = (ps.filter (fun e => p e.r)).map (·.r) := by
  induction ps with
  | nil => simp
  | cons e rest ih =>
    by_cases h : p e.r = true
    · rw [List.map_cons,
        List.filter_cons_of_pos (p := p) (a := e.r) (l := rest.map (·.r)) h,
        List.filter_cons_of_pos (p := fun e' => p e'.r) (a := e) (l := rest) h,
        List.map_cons, ih]
    · have h' : p e.r = false := by simpa using h
      rw [List.map_cons,
        List.filter_cons_of_neg (p := p) (a := e.r) (l := rest.map (·.r)) (by simp [h']),
        List.filter_cons_of_neg (p := fun e' => p e'.r) (a := e) (l := rest) (by simp [h']),
        ih]

/-- **`rankShift` is `normalize`'s rank on distinct ranks.** -/
lemma rankShift_map_eq_normalize (ps : PreSlice Q) (hnodup : (ps.map (·.r)).Nodup)
    (i : ℕ) (hi : i < ps.length) :
    rankShift (ps.map (·.r)) (ps[i]'hi).r
      = ((normalize ps)[i]'(by rw [normalize_length]; exact hi)).r := by
  have hzero : ((ps.take i).filter (fun e' => e'.r = (ps[i]'hi).r)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e' he' hcon
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he'
    have hlen : (ps.take i).length ≤ i := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have hjlt : j < i := by omega
    rw [List.getElem_take] at hje
    have hne := pointwise_ne_of_nodup hnodup j i
      (by rw [List.length_map]; omega) (by rw [List.length_map]; exact hi) (by omega)
    apply hne
    rw [List.getElem_map, List.getElem_map, hje]
    exact of_decide_eq_true hcon
  rw [rankShift]
  have hmap : ((normalize ps)[i]'(by rw [normalize_length]; exact hi)).r
      = (List.filter (fun e' => decide (e'.r < (ps[i]'hi).r)) ps).length
        + (List.filter (fun e' => decide (e'.r = (ps[i]'hi).r)) (List.take i ps)).length := by
    unfold normalize
    exact congrArg PreEntry.r (List.getElem_mapIdx)
  rw [hmap,
    show ((ps.map (·.r)).filter (fun x => decide (x < (ps[i]'hi).r))).length
      = ((ps.filter (fun e => decide (e.r < (ps[i]'hi).r))).map (·.r)).length
      from congrArg List.length (map_filter_map _ ps),
    List.length_map, hzero, Nat.add_zero]

/-- The pre-slice entries are pairwise disjoint when the component's sets are. -/
lemma toPreSlice_pairwise_disjoint (c : MComponent Q poolSize) :
    c.toPreSlice.Pairwise (fun a b => Disjoint a.s b.s) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [toPreSlice_getElem]
  exact c.disjoint ⟨i, by simpa [MComponent.toPreSlice] using hi⟩
    ⟨j, by simpa [MComponent.toPreSlice] using hj⟩
    (fun heq => (Nat.ne_of_lt hij) (by simpa using congrArg Fin.val heq))

/-! ## The modular transition (opt:216–251) -/

namespace MacroState

variable [Fintype Q]
variable {Symbol : Type*}

/-- The relocated macro-state after `step` (opt:216–234). -/
def mReloc (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol) :
    MacroState Q σ :=
  relocate (mStep nba s x)

/-- Per-tuple prune result (opt:236–238). -/
noncomputable def mPruneOf (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) : PruneResult Q :=
  MComponent.mPrune ((mReloc nba s x).comps i) (dec := dec)

/-- Global green ranks `G = ⋃ᵢ Gᵢ` (opt:238–241). -/
noncomputable def mGreen (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  ⋃ i, (mPruneOf nba s x dec i).green

/-- A green rank of a tuple's prune is the rank of a nonempty entry of the
    pruned slice (the rank survives and marked an emptied position). -/
lemma exists_slice_entry_of_green (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {r : ℕ}
    (h : r ∈ (mPruneOf nba s x dec i).green) :
    ∃ e ∈ (mPruneOf nba s x dec i).slice, e.r = r ∧ e.s.Nonempty := by
  have hgi : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).green := h
  have hslice := (green_iff_in_slice_and_ranksAtEmpty
    ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hgi |>.1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  exact ⟨e, he, her, prune_keeps_nonempty _ (dec := dec) e he⟩

/-- Global red ranks `R = ⋃ᵢ Rᵢ` (opt:238–241). -/
noncomputable def mRed (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  ⋃ i, (mPruneOf nba s x dec i).red

/-- All signal ranks `G ∪ R`. -/
noncomputable def mEvents (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  mGreen nba s x dec ∪ mRed nba s x dec

/-- The global dominating rank `k = min (G ∪ R)`; `2|Q|+1` when there is no
    event (the thesis's `|Q|+1` sentinel in the 0-based model, cf.
    `Pipeline.prune`). -/
noncomputable def mK (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact if h : (mEvents nba s x dec).Nonempty then sInf (mEvents nba s x dec)
    else s.stepPool + σ.m + 1

/-- **`mK` is at least `k`** when no rank `< k` is an event. -/
lemma le_mK_of_no_smaller (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (hno : ∀ v < k, v ∉ mEvents nba s x dec) (hkbound : k < s.stepPool + σ.m + 1) :
    k ≤ mK nba s x dec := by
  unfold mK
  by_cases hev : (mEvents nba s x dec).Nonempty
  · rw [dite_eq_left hev]
    by_contra hcon
    push Not at hcon
    exact hno (sInf (mEvents nba s x dec)) hcon (Nat.sInf_mem hev)
  · rw [dite_eq_right hev]
    exact le_of_lt hkbound

/-- Per-tuple merged slices at the global dominating rank (opt:246–249); an
    empty tuple stays empty (opt:167–168). -/
noncomputable def mergedSlices (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    Fin σ.m → PreSlice Q :=
  fun i =>
    if h : 0 < (mPruneOf nba s x dec i).slice.length then
      mergeSlice (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) h)
    else []

lemma mergedSlices_pos (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length) :
    mergedSlices nba s x dec σs i =
      mergeSlice (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm) := by
  unfold mergedSlices
  exact dite_eq_left hm

lemma mergedSlices_neg (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : ¬ 0 < (mPruneOf nba s x dec i).slice.length) :
    mergedSlices nba s x dec σs i = [] := by
  unfold mergedSlices
  exact dite_eq_right hm

/-- Merged ranks come from the pruned slice's ranks. -/
lemma mergedSlices_ranks_subset (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ∀ r ∈ (mergedSlices nba s x dec σs i).map (·.r),
      r ∈ (mPruneOf nba s x dec i).slice.map (·.r) := by
  intro r hr
  by_cases hm : 0 < (mPruneOf nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm] at hr
    exact mergeSlice_ranks_subset _ _ hr
  · rw [mergedSlices_neg nba s x dec σs i hm] at hr
    exact absurd hr (by simp)

/-- Merged ranks within a tuple are distinct. -/
lemma mergedSlices_ranks_nodup (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ((mergedSlices nba s x dec σs i).map (·.r)).Nodup := by
  by_cases hm : 0 < (mPruneOf nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm]
    exact mergeSlice_ranks_nodup _
      (ranks_injective_of_map_nodup
        (prune_ranks_nodup _ (toPreSlice_ranks_nodup _)))
  · rw [mergedSlices_neg nba s x dec σs i hm]
    simp

/-- Merged sets within a tuple are pairwise disjoint. -/
lemma mergedSlices_pairwise_disjoint (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (mergedSlices nba s x dec σs i).Pairwise (fun a b => Disjoint a.s b.s) := by
  by_cases hm : 0 < (mPruneOf nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm]
    exact mergeSlice_pairwise_disjoint _
      (prune_slice_pairwise_disjoint _ (toPreSlice_pairwise_disjoint _))
  · rw [mergedSlices_neg nba s x dec σs i hm]
    simp

/-- Every merged set is nonempty (prune keeps only nonempty entries, merging
    unions nonempty sets). -/
lemma mergedSlices_entries_nonempty (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ∀ e ∈ mergedSlices nba s x dec σs i, e.s.Nonempty := by
  intro e he
  by_cases hm : 0 < (mPruneOf nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm] at he
    exact mergeSlice_keeps_nonempty _
      (fun e' he' => prune_keeps_nonempty _ (dec := dec) e' he') e he
  · rw [mergedSlices_neg nba s x dec σs i hm] at he
    exact absurd he (by simp)

/-- Merged sets are subsets of the pruned tuple's union (membership form). -/
lemma mergedSlices_mem_s_subset (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {e : PreEntry Q} (he : e ∈ mergedSlices nba s x dec σs i) :
    e.s ⊆ ⋃ l' : Fin (mPruneOf nba s x dec i).slice.length,
        ((mPruneOf nba s x dec i).slice.get l').s := by
  by_cases hm : 0 < (mPruneOf nba s x dec i).slice.length
  · rw [mergedSlices_pos nba s x dec σs i hm] at he
    obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp he
    rw [← hej]
    exact mergeSlice_entry_s_subset _ ⟨j, hj⟩
  · rw [mergedSlices_neg nba s x dec σs i hm] at he
    exact absurd he (by simp)

/-- All merged ranks, concatenated: the pool of the global rerank
    (opt:250–251). -/
noncomputable def allRanks (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (mergedSlices nba s x dec σs i).map (·.r)).flatten

/-- The rank pool of the successor macro-state. -/
noncomputable def mPool (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : ℕ :=
  (allRanks nba s x dec σs).length

lemma mem_allRanks_get (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (mergedSlices nba s x dec σs i).length) :
    ((mergedSlices nba s x dec σs i).get j).r ∈ allRanks nba s x dec σs := by
  rw [allRanks]
  refine List.mem_flatten.mpr ⟨(mergedSlices nba s x dec σs i).map (·.r), ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

/-- Every merged rank comes from its tuple's relocated rank set. -/
lemma merged_rank_mem_reloc (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (mergedSlices nba s x dec σs i).length) :
    ∃ p : Fin ((mReloc nba s x).comps i).arity,
      (((mReloc nba s x).comps i).rank p).val
        = ((mergedSlices nba s x dec σs i).get j).r := by
  have hm1 : ((mergedSlices nba s x dec σs i).get j).r
      ∈ ((mPruneOf nba s x dec i).slice.map (·.r)) :=
    mergedSlices_ranks_subset nba s x dec σs i _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have hm2 : ((mergedSlices nba s x dec σs i).get j).r
      ∈ (((mReloc nba s x).comps i).toPreSlice.map (·.r)) :=
    prune_slice_ranks_subset _ _ hm1
  rw [List.mem_map] at hm2
  obtain ⟨e, he, her⟩ := hm2
  rw [MComponent.toPreSlice, List.mem_ofFn] at he
  obtain ⟨p, rfl⟩ := he
  exact ⟨p, her⟩

/-- The successor component of tuple `i` (opt:250–251): sets from the merged
    slice, ranks globally reranked by `rankShift`. -/
noncomputable def finalComp (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : MComponent Q (mPool nba s x dec σs) where
  arity := (mergedSlices nba s x dec σs i).length
  sets := fun j => ((mergedSlices nba s x dec σs i).get j).s
  rank := fun j => ⟨rankShift (allRanks nba s x dec σs)
      ((mergedSlices nba s x dec σs i).get j).r, by
    exact rankShift_lt_length (mem_allRanks_get nba s x dec σs i j)⟩
  rank_injective := by
    intro j k h
    have hmemj := mem_allRanks_get nba s x dec σs i j
    have hmemk := mem_allRanks_get nba s x dec σs i k
    have hraw : ((mergedSlices nba s x dec σs i).get j).r
        = ((mergedSlices nba s x dec σs i).get k).r :=
      rankShift_inj_of_mem hmemj hmemk (congrArg Fin.val h)
    have hnod := mergedSlices_ranks_nodup nba s x dec σs i
    by_contra hjk
    have hraw' : (List.map (·.r) (mergedSlices nba s x dec σs i))[j.1]'(by simp)
        = (List.map (·.r) (mergedSlices nba s x dec σs i))[k.1]'(by simp) := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hraw
    exact (pointwise_ne_of_nodup hnod j.1 k.1 (by simp) (by simp)
      (fun hh => hjk (Fin.ext hh))) hraw'
  disjoint := by
    intro j k hjk
    have hpair := mergedSlices_pairwise_disjoint nba s x dec σs i
    rcases Nat.lt_or_gt_of_ne (fun hh => hjk (Fin.ext hh)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair j.1 k.1 j.2 k.2 hlt
    · exact Disjoint.symm (List.pairwise_iff_getElem.mp hpair k.1 j.1 k.2 j.2 hgt)

/-- The successor component's sets are nonempty (they come from nonempty
    merged sets). -/
lemma finalComp_sets_nonempty (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).sets j).Nonempty :=
  mergedSlices_entries_nonempty nba s x dec σs i _ (List.get_mem _ _)

/-- `finalComp`'s rank value is `rankShift` of the merged slice's rank. -/
@[simp] lemma finalComp_rank_val (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).rank j).val
      = rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i).get j).r := rfl

/-- `finalComp`'s rank list is `rankShift` applied to the merged slice's ranks. -/
lemma finalComp_toPreSlice_ranks (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).toPreSlice.map (·.r)
      = (mergedSlices nba s x dec σs i).map (fun e => rankShift (allRanks nba s x dec σs) e.r) := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, MComponent.toPreSlice_length]; rfl
  · intro n h1 h2
    rw [List.getElem_map, List.getElem_map]
    simp only [MComponent.toPreSlice, List.getElem_ofFn, finalComp_rank_val]
    rfl

omit [Fintype Q] in
/-- The union of a component's pre-slice sets is its tracked set `Qt`. -/
lemma toPreSlice_Qt {poolSize : ℕ} (c : MComponent Q poolSize) :
    (⋃ i : Fin c.toPreSlice.length, (c.toPreSlice.get i).s) = c.Qt := by
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    rw [MComponent.Qt]
    refine Set.mem_iUnion.mpr
      ⟨⟨i.1, by simpa [MComponent.toPreSlice] using i.2⟩, ?_⟩
    rw [List.get_eq_getElem] at hi
    simp only [toPreSlice_getElem] at hi ⊢
    exact hi
  · intro hq
    rw [MComponent.Qt] at hq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr
      ⟨⟨i.1, Nat.lt_of_lt_of_eq i.2 (MComponent.toPreSlice_length c).symm⟩, ?_⟩
    rw [List.get_eq_getElem]
    simp only [toPreSlice_getElem] at hi ⊢
    exact hi

/-- The successor tuple's tracked states stay inside the relocated tuple's
    tracked states (sets only shrink/unite along prune/merge). -/
lemma finalComp_Qt_subset (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    (finalComp nba s x dec σs i).Qt ⊆ ((mReloc nba s x).comps i).Qt := by
  rw [MComponent.Qt]
  refine Set.iUnion_subset (fun l => ?_)
  exact Set.Subset.trans
    (mergedSlices_mem_s_subset nba s x dec σs i (List.get_mem _ _))
    (Set.Subset.trans (Set.iUnion_subset (fun l' => prune_slice_entry_s_subset _ l'))
      (le_of_eq (toPreSlice_Qt ((mReloc nba s x).comps i))))

/-- **Every tracked state of the relocated tuple survives `prune`/`merge`**: the
    successor tuple still contains the states of the relocated tuple (empty
    entries contribute nothing; merging unions sets).  This is the converse
    membership direction needed by the run-tracking invariant. -/
lemma mReloc_Qt_subset_finalComp (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    ((mReloc nba s x).comps i).Qt ⊆ (finalComp nba s x dec σs i).Qt := by
  intro q hq
  have hq' : q ∈ ⋃ e ∈ ((mReloc nba s x).comps i).toPreSlice, (e : PreEntry Q).s := by
    have hq0 : q ∈ ⋃ j : Fin ((mReloc nba s x).comps i).toPreSlice.length,
        (((mReloc nba s x).comps i).toPreSlice.get j).s := by
      rw [toPreSlice_Qt]
      exact hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq0
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨List.get_mem _ _, hj⟩⟩
  have h2 : q ∈ ⋃ e ∈ (mPruneOf nba s x dec i).slice, (e : PreEntry Q).s :=
    prune_preserves_union _ (dec := dec) hq'
  have h4 : q ∈ ⋃ e ∈ mergedSlices nba s x dec σs i, (e : PreEntry Q).s := by
    by_cases hm : 0 < (mPruneOf nba s x dec i).slice.length
    · rw [mergedSlices_pos nba s x dec σs i hm]
      exact mergeSlice_union _ q h2
    · rw [mergedSlices_neg nba s x dec σs i hm]
      exfalso
      have hnil : (mPruneOf nba s x dec i).slice = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
      rw [hnil] at h2
      simp at h2
  rw [MComponent.Qt]
  change q ∈ ⋃ j : Fin (mergedSlices nba s x dec σs i).length,
    ((mergedSlices nba s x dec σs i).get j).s
  simp only [Set.mem_iUnion] at h4 ⊢
  obtain ⟨e, he, hqe⟩ := h4
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨⟨j, hj⟩, hqe⟩

/-- **The modular transition** (opt:216–251): `step` on every tuple plus the
    buffer image, `relocate`, per-tuple `prune`, per-tuple `merge` at the
    global dominating rank, and the global order-preserving `normalize` (as
    the rank shift `rankShift`). -/
noncomputable def mTransition (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    MacroState Q σ where
  poolSize := mPool nba s x dec σs
  comps := finalComp nba s x dec σs
  buffer := (mReloc nba s x).buffer
  rank_disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro r hri hrj
    simp only [MComponent.rankSet, Set.mem_range] at hri hrj
    obtain ⟨a, ha⟩ := hri
    obtain ⟨b, hb⟩ := hrj
    have hmem_a := mem_allRanks_get nba s x dec σs i a
    have hmem_b := mem_allRanks_get nba s x dec σs j b
    have h1 : rankShift (allRanks nba s x dec σs)
        ((mergedSlices nba s x dec σs i).get a).r = r := congrArg Fin.val ha
    have h2 : rankShift (allRanks nba s x dec σs)
        ((mergedSlices nba s x dec σs j).get b).r = r := congrArg Fin.val hb
    have hraw := rankShift_inj_of_mem hmem_a hmem_b (h1.trans h2.symm)
    obtain ⟨p, hp⟩ := merged_rank_mem_reloc nba s x dec σs i a
    obtain ⟨q, hq⟩ := merged_rank_mem_reloc nba s x dec σs j b
    have hpq : ((mReloc nba s x).comps i).rank p
        = ((mReloc nba s x).comps j).rank q := Fin.ext (hp.trans (hraw.trans hq.symm))
    exact (Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij)
      ⟨p, rfl⟩) (by rw [hpq]; exact ⟨q, rfl⟩)
  sets_disjoint := by
    intro i j hij
    exact Disjoint.mono (finalComp_Qt_subset nba s x dec σs i)
      (finalComp_Qt_subset nba s x dec σs j)
      ((mReloc nba s x).sets_disjoint i j hij)
  tracked_subset := by
    intro i
    exact (finalComp_Qt_subset nba s x dec σs i).trans
      ((mReloc nba s x).tracked_subset i)
  buffer_disjoint := by
    intro i
    exact Disjoint.mono le_rfl (finalComp_Qt_subset nba s x dec σs i)
      ((mReloc nba s x).buffer_disjoint i)

/-- **The modular transition tracks every reached state**: a successor of a
    tracked state is tracked by the responsible tuple's successor component,
    and lands in the new buffer if it belongs to no responsibility. -/
lemma mTransition_tracks (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {q q' : Q}
    (hq : q ∈ s.Qs) (htr : nba.Tr q x q') :
    (∀ j : Fin σ.m, q' ∈ σ.prt j →
      q' ∈ ((mTransition nba s x dec σs).comps j).Qt) ∧
    (q' ∉ Relocate.U σ → q' ∈ (mTransition nba s x dec σs).buffer) := by
  have h1 := StepState.relocate_tracks (mStep nba s x) (mStep_tracks nba s x hq htr)
  constructor
  · intro j hj
    exact mReloc_Qt_subset_finalComp nba s x dec σs j (h1.1 j hj)
  · intro hnotU
    exact h1.2 hnotU

/-- **The modular transition's rank pool is bounded by `|Q|`**: every merged
    set is nonempty and the tuples' tracked sets are pairwise disjoint, so
    representatives of the merged sets inject into `Q`. -/
lemma mTransition_poolSize_le_card (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba s x dec σs).poolSize ≤ Fintype.card Q := by
  classical
  let rep : (Σ i : Fin σ.m, Fin ((finalComp nba s x dec σs i).arity)) → Q :=
    fun p => Classical.choose (finalComp_sets_nonempty nba s x dec σs p.1 p.2)
  have hrep : ∀ p, rep p ∈ (finalComp nba s x dec σs p.1).sets p.2 := fun p =>
    Classical.choose_spec (finalComp_sets_nonempty nba s x dec σs p.1 p.2)
  have hinj : Function.Injective rep := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hpq
    by_cases hc : i = i'
    · subst hc
      have h1 : rep ⟨i, j⟩ ∈ (finalComp nba s x dec σs i).sets j := hrep ⟨i, j⟩
      have h2 : rep ⟨i, j⟩ ∈ (finalComp nba s x dec σs i).sets j' := by
        have hq := hrep ⟨i, j'⟩
        rw [← hpq] at hq
        exact hq
      have hjj : j = j' := by
        by_contra hj
        exact Set.disjoint_left.mp ((finalComp nba s x dec σs i).disjoint j j' hj) h1 h2
      subst hjj
      rfl
    · have h1 : rep ⟨i, j⟩ ∈ ((finalComp nba s x dec σs i)).Qt :=
        Set.mem_iUnion.mpr ⟨j, hrep ⟨i, j⟩⟩
      have h2 : rep ⟨i, j⟩ ∈ ((finalComp nba s x dec σs i')).Qt := by
        have hq := hrep ⟨i', j'⟩
        rw [← hpq] at hq
        exact Set.mem_iUnion.mpr ⟨j', hq⟩
      have hdisj := (mTransition nba s x dec σs).sets_disjoint i i' hc
      exact absurd (Set.disjoint_left.mp hdisj h1 h2) not_false
  calc (mTransition nba s x dec σs).poolSize
      = (allRanks nba s x dec σs).length := rfl
    _ = ∑ i : Fin σ.m, (mergedSlices nba s x dec σs i).length := by
        rw [allRanks, List.length_flatten, List.map_ofFn]
        simp only [List.sum_ofFn, Function.comp_apply, List.length_map]
    _ = Fintype.card (Σ i : Fin σ.m, Fin ((finalComp nba s x dec σs i).arity)) := by
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Fintype.card_fin]
        rfl
    _ ≤ Fintype.card Q := Fintype.card_le_of_injective rep hinj

omit [Fintype Q] in
/-- A stepped component's rank values stay below the step pool. -/
lemma mComponent_step_rank_lt_stepPool (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (i : Fin σ.m)
    (h : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool)
    (j : Fin ((MComponent.step nba (s.comps i) x (s.offset i) s.stepPool h).arity)) :
    (((MComponent.step nba (s.comps i) x (s.offset i) s.stepPool h).rank j)).val
      < s.stepPool := by
  change ((s.comps i).stepRank (s.offset i) s.stepPool h j).val < s.stepPool
  by_cases hj : ((s.comps i).stepSplit j).2.val = 0
  · rw [MComponent.stepRank_left (s.comps i) (s.offset i) s.stepPool h hj]
    have h1 := ((s.comps i).stepSplit j).1.isLt
    have h2 := s.offset_add_arity_le_total i
    have h3 : s.stepPool = s.poolSize + s.totalArity := rfl
    omega
  · rw [MComponent.stepRank_right (s.comps i) (s.offset i) s.stepPool h hj]
    have h1 := ((s.comps i).rank ((s.comps i).stepSplit j).1).isLt
    have h2 : s.poolSize ≤ s.stepPool := by
      have h3 : s.stepPool = s.poolSize + s.totalArity := rfl
      omega
    omega

omit [Fintype Q] in
/-- The stepped tuple's ranks are below the step pool. -/
lemma mStep_rank_lt_stepPool (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (j : Fin ((mStep nba s x).comps i).arity) :
    (((mStep nba s x).comps i).rank j).val < s.stepPool :=
  mComponent_step_rank_lt_stepPool nba s x i _ j

omit [Fintype Q] in
/-- A relocated component's rank values stay below `stepPool + m`. -/
lemma StepState.relocatedRank_lt (t : StepState Q σ) (i : Fin σ.m)
    (j : Fin (t.relocatedComp i).arity) :
    ((t.relocatedComp i).rank j).val < t.poolSize + σ.m := by
  change (StepState.relocatedRank t i j).val < t.poolSize + σ.m
  cases j using Fin.lastCases with
  | last =>
    rw [StepState.relocatedRank_last]
    have := i.isLt
    omega
  | cast j' =>
    rw [StepState.relocatedRank_castSucc]
    have := ((t.comps i).rank j').isLt
    omega

omit [Fintype Q] in
/-- The relocated tuple's ranks are below `stepPool + m`. -/
lemma mReloc_rank_lt (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) :
    ∀ r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r), r < s.stepPool + σ.m := by
  intro r hr
  rw [MComponent.toPreSlice, List.mem_map] at hr
  obtain ⟨e, he, her⟩ := hr
  rw [List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  rw [← her]
  exact StepState.relocatedRank_lt (mStep nba s x) i j

/-- Every event rank (green or red) is below `stepPool + m`: green ranks are
    surviving slice ranks, red ranks are input ranks, and both are relocated
    ranks. -/
lemma mEvents_lt (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (hr : r ∈ mEvents nba s x dec) : r < s.stepPool + σ.m := by
  rw [mEvents, Set.mem_union] at hr
  rcases hr with hg | hred
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hgi : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).green := hi
    have hslice := (green_iff_in_slice_and_ranksAtEmpty
      ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hgi |>.1
    exact mReloc_rank_lt nba s x i r
      (prune_slice_ranks_subset _ (dec := dec) r hslice)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hred
    have hri : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).red := hi
    have hhat := (red_iff ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hri |>.1
    obtain ⟨e, he, her⟩ :=
      imgAlphaHat_rank_of_entry ((mReloc nba s x).comps i).toPreSlice (dec := dec) r hhat
    exact mReloc_rank_lt nba s x i r (List.mem_map.mpr ⟨e, he, her⟩)

/-- The global dominating rank is bounded by the step pool plus `m` (or by the
    `s.stepPool + σ.m + 1` sentinel when there is no event). -/
lemma mK_le (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    mK nba s x dec ≤ s.stepPool + σ.m + 1 := by
  unfold mK
  by_cases h : (mEvents nba s x dec).Nonempty
  · rw [dite_eq_left h]
    have hmem := Nat.sInf_mem h
    have hlt := mEvents_lt nba s x dec hmem
    exact le_trans (Nat.sInf_le hmem) (by omega)
  · rw [dite_eq_right h]

omit [Fintype Q] in
/-- If every tuple's arity is at most `N`, the offset sum over `n` tuples is
    at most `n * N`. -/
lemma offsetNat_le_mul (s : MacroState Q σ) {N : ℕ}
    (h : ∀ i, (s.comps i).arity ≤ N) :
    ∀ (n : ℕ) (hn : n ≤ σ.m), s.offsetNat n hn ≤ n * N := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [MacroState.offsetNat_succ]
    have h1 := ih (Nat.le_of_succ_le hn)
    have h2 := h ⟨n, Nat.lt_of_succ_le hn⟩
    refine (Nat.add_le_add h1 h2).trans ?_
    rw [Nat.succ_mul]

/-- A successor tuple's arity is at most `|Q|`: its merged sets are nonempty
    and pairwise disjoint inside the tuple, so they inject into `Q`. -/
lemma finalComp_arity_le_card (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (finalComp nba s x dec σs i).arity ≤ Fintype.card Q := by
  classical
  have hne : ∀ j : Fin (mergedSlices nba s x dec σs i).length,
      ((mergedSlices nba s x dec σs i).get j).s.Nonempty :=
    fun j => mergedSlices_entries_nonempty nba s x dec σs i _ (List.get_mem _ _)
  have hpair := mergedSlices_pairwise_disjoint nba s x dec σs i
  let rep : Fin (mergedSlices nba s x dec σs i).length → Q :=
    fun j => Classical.choose (hne j)
  have hrep : ∀ j, rep j ∈ ((mergedSlices nba s x dec σs i).get j).s := fun j =>
    Classical.choose_spec (hne j)
  have hinj : Function.Injective rep := by
    intro a b hab
    by_contra hne_ab
    rcases Nat.lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hgt
    · have hd := (List.pairwise_iff_getElem.mp hpair) a.val b.val a.isLt b.isLt hlt
      exact (Set.disjoint_left.mp hd (hrep a)) (by rw [hab]; exact hrep b)
    · have hd := (List.pairwise_iff_getElem.mp hpair) b.val a.val b.isLt a.isLt hgt
      exact (Set.disjoint_left.mp hd (hrep b)) (by rw [← hab]; exact hrep a)
  have := Fintype.card_le_of_injective rep hinj
  rw [Fintype.card_fin] at this
  exact this

/-- The modular transition's total arity is at most `m * |Q|`. -/
lemma mTransition_totalArity_le (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba s x dec σs).totalArity ≤ σ.m * Fintype.card Q :=
  offsetNat_le_mul _ (fun i => finalComp_arity_le_card nba s x dec σs i) σ.m le_rfl

/-- **Backward coverage of the modular transition**: every tracked state of
    the successor is the `x`-successor of a tracked state of the current
    macro-state (the reverse of `mTransition_tracks`, used by the König
    extraction). -/
lemma mTransition_Qs_subset_image (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (mTransition nba s x dec σs).Qs ⊆ nba.setImage s.Qs x := by
  have hbuf : nba.setImage s.buffer x ⊆ nba.setImage s.Qs x := by
    intro q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨q, hq, htr⟩ := hq'
    exact ⟨q, Set.mem_union_left _ hq, htr⟩
  have hcomp : ∀ i : Fin σ.m, nba.setImage ((s.comps i).Qt) x ⊆ nba.setImage s.Qs x := by
    intro i q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨q, hq, htr⟩ := hq'
    exact ⟨q, Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hq⟩), htr⟩
  have hstep : ∀ i : Fin σ.m, ((mStep nba s x).comps i).Qt ⊆ nba.setImage s.Qs x := by
    intro i
    unfold mStep
    rw [MComponent.step_Qt]
    exact hcomp i
  intro q' hq'
  rw [MacroState.mem_Qs] at hq'
  rcases hq' with hb | hcomp'
  · have hb' : q' ∈ Relocate.Bcircle σ (mStep nba s x).comps (mStep nba s x).buffer := hb
    rw [Relocate.Bcircle, Set.mem_union] at hb'
    rcases hb' with hbt | hwu
    · exact hbuf hbt.1
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hwu.1
      exact hstep i hi.1
  · obtain ⟨i, hi⟩ := hcomp'
    have h1 := finalComp_Qt_subset nba s x dec σs i hi
    have h2 : q' ∈ ((mStep nba s x).comps i).Qt
        ∪ Relocate.Wall σ (mStep nba s x).comps (mStep nba s x).buffer := by
      have h := h1
      change q' ∈ ((mStep nba s x).relocatedComp i).Qt at h
      rw [StepState.relocatedComp_Qt] at h
      exact h.1
    rw [Set.mem_union] at h2
    rcases h2 with hs | hw
    · exact hstep i hs
    · rw [Relocate.Wall, Set.mem_union] at hw
      rcases hw with hw0 | hwi
      · exact hbuf hw0.1
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwi
        exact hstep j hj.1

/-- **The modular transition's priority** (opt:241–244): `2k+2` if the global
    dominating rank `k` is green, `2k+1` otherwise (the faithful 0-based
    translation of the thesis `2k`/`2k-1` formula). -/
noncomputable def mPrio (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact let k := mK nba s x dec
    if k ∈ mGreen nba s x dec then 2 * k + 2 else 2 * k + 1

/-- Every modular priority is positive. -/
lemma mPrio_pos (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : 0 < mPrio nba s x dec := by
  unfold mPrio
  dsimp only
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg]; omega
  · rw [ite_eq_right hg]; omega

/-- **`mK` is at least `k` from the emitted priority:** if `2k+2 ≤ mPrio`
    then `k ≤ mK`.  The `+2` is the faithful green offset at the dominating
    rank; the red branch is `2·mK + 1`, which is even stronger. -/
lemma le_mK_of_mPrio_ge (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : 2 * k + 2 ≤ mPrio nba s x dec) : k ≤ mK nba s x dec := by
  unfold mPrio at h
  dsimp only at h
  by_cases hg : mK nba s x dec ∈ mGreen nba s x dec
  · rw [ite_eq_left hg] at h; omega
  · rw [ite_eq_right hg] at h; omega

end MacroState

/-! ## Pruning a trailing empty set (single-bridge, M3c(3))

`relocate` appends one empty set with a rank above all others (brick 2).  This
section computes `prune` on such a list: the sliced sets and the green signal
are unchanged (the extra empty only adds its rank to `red`), and the dominating
rank is unchanged whenever the input had a genuine event (`A ≠ ∅`).  In the
`A = ∅` regime the extra empty turns the `2|Q|+1` sentinel into `e.r`, an odd
priority above every genuine rank — the same role (D: sentinel deviation). -/

/-- Inserting a larger element directly after the head does not change
    `List.minD` (the head stays the minimum). -/
lemma List.minD_cons_cons_eq (d r h : ℕ) (ts : List ℕ) (hlt : h < r) :
    List.minD d (h :: r :: ts) = List.minD d (h :: ts) := by
  rw [show List.minD d (h :: r :: ts) =
      ts.foldl (fun a b => if a ≤ b then a else b) (if h ≤ r then h else r) from rfl,
    ite_eq_left (Nat.le_of_lt hlt)]
  rfl

/-- **Walking `ps ++ [e]` with an empty `e`**: the slice is unchanged, and the
    two accumulator lists gain exactly `e.r` (membership), provided `e.r` is
    larger than every relevant rank. -/
lemma pruneWalk_append_empty (ps : PreSlice Q) (e : PreEntry Q) (he : ¬ e.s.Nonempty)
    (held : Option (PreEntry Q)) (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hheld : ∀ h, held = some h → h.r < e.r)
    (hps : ∀ e' ∈ ps, e'.r < e.r)
    (htrail : ∀ t ∈ trailing, t < e.r) :
    (pruneWalk (ps ++ [e]) held trailing acc).sliceRev
        = (pruneWalk ps held trailing acc).sliceRev ∧
    (∀ x, x ∈ (pruneWalk (ps ++ [e]) held trailing acc).ranksAtEmpty ↔
        x ∈ (pruneWalk ps held trailing acc).ranksAtEmpty ∨ x = e.r) ∧
    (∀ x, x ∈ (pruneWalk (ps ++ [e]) held trailing acc).imgAlphaHat ↔
        x ∈ (pruneWalk ps held trailing acc).imgAlphaHat ∨ x = e.r) := by
  revert hheld hps htrail held trailing acc
  induction ps with
  | nil =>
    intro held trailing acc hheld hps htrail
    cases held with
    | none =>
      simp only [List.nil_append, pruneWalk, ite_eq_right he]
      refine ⟨trivial, ?_, ?_⟩ <;>
        · intro x
          simp only [List.mem_cons]
          tauto
    | some h =>
      have hlt : h.r < e.r := hheld h rfl
      simp only [List.nil_append, pruneWalk, ite_eq_right he]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.minD_cons_cons_eq h.r e.r h.r trailing hlt]
      · intro x
        simp only [List.mem_cons]
        tauto
      · intro x
        simp only [List.mem_cons]
        tauto
  | cons p rest ih =>
    intro held trailing acc hheld hps htrail
    have hp_lt : p.r < e.r := hps p List.mem_cons_self
    have hps_rest : ∀ e' ∈ rest, e'.r < e.r :=
      fun e' he' => hps e' (List.mem_cons_of_mem p he')
    by_cases hpne : p.s.Nonempty
    · cases held with
      | none =>
        simp only [List.cons_append, pruneWalk, ite_eq_left hpne]
        exact ih (some p) [] { acc with imgAlphaHat := p.r :: acc.imgAlphaHat }
          (fun h hh => by cases hh; exact hp_lt) hps_rest (by intro t ht; simp at ht)
      | some h =>
        simp only [List.cons_append, pruneWalk, ite_eq_left hpne]
        exact ih (some p) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := p.r :: acc.imgAlphaHat }
          (fun h' hh => by cases hh; exact hp_lt) hps_rest (by intro t ht; simp at ht)
    · simp only [List.cons_append, pruneWalk, ite_eq_right hpne]
      exact ih held (p.r :: trailing)
        { acc with ranksAtEmpty := p.r :: acc.ranksAtEmpty,
                   imgAlphaHat := p.r :: acc.imgAlphaHat }
        hheld hps_rest (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hp_lt
          · exact htrail t ht')

/-- Ranks of a pruned slice stay below any bound valid for the input. -/
lemma prune_slice_ranks_lt (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) :
    ∀ x ∈ (prune ps).slice.map (·.r), x < r := by
  intro x hx
  have hx' := prune_slice_ranks_subset ps x hx
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hx'
  rw [← hxe]
  exact hbig e he

/-- **`prune` of `ps ++ [e]` for a trailing empty `e`**: sliced sets and the
    green signal are unchanged. -/
lemma prune_snoc_empty_slice_green (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) :
    (prune (ps ++ [⟨∅, r⟩])).slice = (prune ps).slice ∧
    (prune (ps ++ [⟨∅, r⟩])).green = (prune ps).green := by
  obtain ⟨hsl, hRA, _⟩ := pruneWalk_append_empty ps (⟨∅, r⟩ : PreEntry Q) (by simp)
    none [] ⟨[], [], []⟩
    (by intro h hh; cases hh)
    hbig
    (by intro t ht; simp at ht)
  have hslmap : ((prune (ps ++ [⟨∅, r⟩])).slice.map (·.r)) =
      ((prune ps).slice.map (·.r)) := by
    rw [prune_slice, prune_slice, hsl]
  refine ⟨?_, ?_⟩
  · rw [prune_slice, prune_slice, hsl]
  · ext n
    rw [prune_green, prune_green, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hslmap,
      List.mem_filter, List.mem_filter]
    constructor
    · rintro ⟨hmem, hpred⟩
      refine ⟨hmem, ?_⟩
      have hn : n ∈ (pruneWalk (ps ++ [⟨∅, r⟩]) none [] ⟨[], [], []⟩).ranksAtEmpty :=
        of_decide_eq_true hpred
      rw [hRA n] at hn
      rcases hn with hn | heq
      · exact decide_eq_true hn
      · exfalso
        change n = r at heq
        have hlt := prune_slice_ranks_lt ps r hbig n hmem
        omega
    · rintro ⟨hmem, hpred⟩
      refine ⟨hmem, ?_⟩
      have hn : n ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
        of_decide_eq_true hpred
      exact decide_eq_true ((hRA n).mpr (Or.inl hn))

/-- Every rank in `imgAlphaHat` was either already there or occurs in the
    input (`pruneWalk` only records input ranks). -/
lemma pruneWalk_imgAlphaHat_subset (ps : PreSlice Q) (held : Option (PreEntry Q))
    (trailing : List ℕ) (acc : PruneWalkResult Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    ∀ x ∈ (pruneWalk ps held trailing acc).imgAlphaHat,
      x ∈ acc.imgAlphaHat ∨ x ∈ ps.map (·.r) := by
  induction ps generalizing held trailing acc with
  | nil =>
    intro x hx
    cases held with
    | none => exact Or.inl (by simpa [pruneWalk] using hx)
    | some e => exact Or.inl (by simpa [pruneWalk] using hx)
  | cons e rest ih =>
    have key : ∀ {x : ℕ}, x ∈ e.r :: acc.imgAlphaHat ∨ x ∈ rest.map (·.r) →
        x ∈ acc.imgAlphaHat ∨ x ∈ (e :: rest).map (·.r) := by
      intro x h
      rcases h with h | h
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (List.mem_map.mpr ⟨e, List.mem_cons_self, rfl⟩)
        · exact Or.inl h
      · obtain ⟨e', he', hxe⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨e', List.mem_cons_of_mem e he', hxe⟩)
    intro x hx
    by_cases hne : e.s.Nonempty
    · cases held with
      | none =>
        simp only [pruneWalk, ite_eq_left hne] at hx
        exact key (ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)
      | some h =>
        simp only [pruneWalk, ite_eq_left hne] at hx
        exact key (ih (some e) []
          { acc with sliceRev := ⟨h.s, (h.r :: trailing).minD h.r⟩ :: acc.sliceRev,
                     imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)
    · simp only [pruneWalk, ite_eq_right hne] at hx
      exact key (ih held (e.r :: trailing)
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat } x hx)

/-- Membership in the red signal of `prune (ps ++ [⟨∅, r⟩])`: the old red
    ranks plus `r` itself. -/
lemma mem_pruneR_snoc_empty (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) (x : ℕ) :
    x ∈ (prune (ps ++ [⟨∅, r⟩])).red ↔ x ∈ (prune ps).red ∨ x = r := by
  obtain ⟨hsl, _, hIA⟩ := pruneWalk_append_empty ps (⟨∅, r⟩ : PreEntry Q) (by simp)
    none [] ⟨[], [], []⟩
    (by intro h hh; cases hh)
    hbig
    (by intro t ht; simp at ht)
  have hslmap : ((prune (ps ++ [⟨∅, r⟩])).slice.map (·.r)) =
      ((prune ps).slice.map (·.r)) := by
    rw [prune_slice, prune_slice, hsl]
  have hlt : ∀ y ∈ (prune ps).slice.map (·.r), y < r := prune_slice_ranks_lt ps r hbig
  rw [prune_red, prune_red, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hslmap,
    List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨hIAx, hnot⟩
    have hnot' : x ∉ (prune ps).slice.map (·.r) := of_decide_eq_true hnot
    rcases (hIA x).mp hIAx with hx | rfl
    · exact Or.inl ⟨hx, decide_eq_true hnot'⟩
    · exact Or.inr rfl
  · rintro (⟨hx, hnot⟩ | heq)
    · exact ⟨(hIA x).mpr (Or.inl hx), hnot⟩
    · refine ⟨(hIA x).mpr (Or.inr heq), decide_eq_true ?_⟩
      intro hc
      have hxr := hlt x hc
      omega

/-- Membership in `pruneA (ps ++ [⟨∅, r⟩])`: the old signal ranks plus `r`. -/
lemma mem_pruneA_snoc_empty (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r) (x : ℕ) :
    x ∈ pruneA (ps ++ [⟨∅, r⟩]) ↔ x ∈ pruneA ps ∨ x = r := by
  have hgreen := (prune_snoc_empty_slice_green ps r hbig).2
  have hred := mem_pruneR_snoc_empty ps r hbig x
  rw [mem_pruneA, mem_pruneA, hgreen]
  constructor
  · rintro (hg | hr)
    · exact Or.inl (Or.inl hg)
    · rcases hred.mp hr with hr | rfl
      · exact Or.inl (Or.inr hr)
      · exact Or.inr rfl
  · rintro ((hg | hr) | rfl)
    · exact Or.inl hg
    · exact Or.inr (hred.mpr (Or.inl hr))
    · exact Or.inr (hred.mpr (Or.inr rfl))

/-- **Dominating rank of `prune (ps ++ [⟨∅, r⟩])`**: unchanged when the input
    already had a genuine event (`domRank` below the `2|Q|+1` sentinel). -/
lemma prune_snoc_empty_domRank (ps : PreSlice Q) (r : ℕ) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hbig : ∀ e ∈ ps, e.r < r)
    (hnd : (prune ps).domRank < 2 * Fintype.card Q + 1) :
    (prune (ps ++ [⟨∅, r⟩])).domRank = (prune ps).domRank := by
  set d : ℕ := 2 * Fintype.card Q + 1 with hd
  rw [show (prune (ps ++ [⟨∅, r⟩])).domRank =
      (pruneA (ps ++ [⟨∅, r⟩])).minD d from prune_domRank' _,
    show (prune ps).domRank = (pruneA ps).minD d from prune_domRank' _]
  have hmem := mem_pruneA_snoc_empty ps r hbig
  have hnd' : (pruneA ps).minD d < d := by
    rw [← prune_domRank' ps]; exact hnd
  have hAne : pruneA ps ≠ [] := by
    intro hnil
    rw [hnil] at hnd'
    simp [List.minD] at hnd'
  have hltA : ∀ x ∈ pruneA ps, x < r := by
    intro x hx
    have hx' : x ∈ (prune ps).green ∪ (prune ps).red := (mem_pruneA ps x).mp hx
    rcases hx' with hg | hr
    · rw [prune_green, Set.mem_ofPred_eq] at hg
      rw [List.mem_filter] at hg
      exact prune_slice_ranks_lt ps r hbig x hg.1
    · rw [prune_red, Set.mem_ofPred_eq] at hr
      rw [List.mem_filter] at hr
      have hx2 := pruneWalk_imgAlphaHat_subset ps none [] ⟨[], [], []⟩ x hr.1
      rcases hx2 with hx2 | hx2
      · simp at hx2
      · obtain ⟨e', he', hxe⟩ := List.mem_map.mp hx2
        rw [← hxe]
        exact hbig e' he'
  have hmod_ne : pruneA (ps ++ [⟨∅, r⟩]) ≠ [] := by
    intro hnil
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hAne
    have : a ∈ pruneA (ps ++ [⟨∅, r⟩]) := (hmem a).mpr (Or.inl ha)
    rw [hnil] at this
    exact absurd this (by simp)
  apply le_antisymm
  · have hm := minD_mem_of_ne_nil (d := d) hAne
    exact List.minD_le_of_mem d _ _ ((hmem _).mpr (Or.inl hm))
  · have hm' := minD_mem_of_ne_nil (d := d) hmod_ne
    rcases (hmem _).mp hm' with hbase | hr
    · exact List.minD_le_of_mem d _ _ hbase
    · rw [hr]
      obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hAne
      exact le_of_lt (lt_of_le_of_lt (List.minD_le_of_mem d _ _ ha0) (hltA a0 ha0))

/-! ## The `MacroState.single` bridge (M3c(3))

For the one-tuple setup (`MacroState.single`, `prt 0 = univ`, empty buffer) the
modular transition reproduces the basic pipeline
`step → prune → merge → normalize` (`macroTransition`).  This section proves
the correspondence brick by brick: first `MComponent.step` against the base
`step` (opt:216, det:389–400), then `relocate` (no-op here), then the
per-tuple pipeline against `prune`/`mergeSlice`/`normalize`. -/

variable {Symbol : Type*}

namespace MComponent

/-- `stepSplit` of the flat index `b.val + 2*m` is the pair `(m, b)`
    (`finProdFinEquiv` orders `Fin (n*2)` as pairs with the second component
    fastest). -/
lemma stepSplit_eq_prod (c : MComponent Q poolSize) (m : ℕ) (hm : m < c.arity)
    (b : Fin 2) :
    c.stepSplit ⟨b.val + 2 * m, by have hb := b.isLt; omega⟩ = (⟨m, hm⟩, b) := by
  have hfin : (⟨b.val + 2 * m, by have hb := b.isLt; omega⟩ : Fin (c.arity * 2)) =
      finProdFinEquiv (m := c.arity) (n := 2) (⟨m, hm⟩, b) := by
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hfin]
  simp only [stepSplit]
  exact Equiv.symm_apply_apply _ _

/-- **Step bridge**: the list representation of `MComponent.step` applied to a
    `Component` is the base pipeline's `step` — same interleaved order, same
    children, same rank values (fresh `poolSize + i` for left children,
    inherited for right children). -/
lemma stepSplit_eq_of_val (c : MComponent Q poolSize) (j : Fin (c.arity * 2))
    (m : ℕ) (hm : m < c.arity) (b : Fin 2) (hv : j.val = b.val + 2 * m) :
    c.stepSplit j = (⟨m, hm⟩, b) := by
  have hj : j = ⟨b.val + 2 * m, by rw [← hv]; exact j.isLt⟩ := Fin.ext hv
  rw [hj, stepSplit_eq_prod]

/-- **Step bridge**: the list representation of `MComponent.step` applied to a
    `Component` is the base pipeline's `step` — same interleaved order, same
    children, same rank values (fresh `poolSize + i` for left children,
    inherited for right children). -/
lemma ofComponent_step_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) (poolSize' : ℕ) (h : poolSize + 0 + c.arity ≤ poolSize') :
    (MComponent.step nba (MComponent.ofComponent c) x 0 poolSize' h).toPreSlice
      = LeanNbadet.Determinize.step nba c x := by
  apply List.ext_getElem
  · rw [MComponent.toPreSlice_length, step_length]
    change (MComponent.ofComponent c).arity * 2 = 2 * c.arity
    rw [MComponent.ofComponent_arity, Nat.mul_comm]
  · intro n h1 h2
    have hn : n < c.arity * 2 := by
      have h' := h1
      rw [MComponent.toPreSlice_length] at h'
      simp only [MComponent.step, MComponent.ofComponent] at h'
      exact h'
    have hlhs : ((MComponent.step nba (MComponent.ofComponent c) x 0
        poolSize' h).toPreSlice)[n]'h1 =
        (⟨(MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩,
          ((MComponent.ofComponent c).stepRank 0 poolSize' h
            ⟨n, hn⟩).val⟩ : PreEntry Q) :=
      toPreSlice_getElem _ _ _
    rw [hlhs]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hn_eq : n = 2 * (n / 2) := by omega
      have hmm : n / 2 < c.arity := by omega
      have hget : (LeanNbadet.Determinize.step nba c x)[n]'h2 =
          (⟨LeanNbadet.Determinize.leftChild nba c ⟨n / 2, hmm⟩ x,
            poolSize + n / 2⟩ : PreEntry Q) := by
        have hbase := step_getElem?_leftChild nba c x ⟨n / 2, hmm⟩
        rw [show 2 * (⟨n / 2, hmm⟩ : Fin c.arity).val = n from hn_eq.symm] at hbase
        obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hbase
        exact hg
      rw [hget]
      have hsplit : (MComponent.ofComponent c).stepSplit ⟨n, hn⟩ =
          (⟨n / 2, hmm⟩, (0 : Fin 2)) := by
        apply MComponent.stepSplit_eq_of_val (m := n / 2) (hm := hmm) (b := (0 : Fin 2))
        change n = 0 + 2 * (n / 2)
        omega
      have hpar : ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).2.val = 0 := by
        rw [hsplit]
        change ((0 : Fin 2).val = 0)
        decide
      have hs : (MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩ =
          LeanNbadet.Determinize.leftChild nba c ⟨n / 2, hmm⟩ x := by
        rw [MComponent.stepSet_left _ _ _ hpar, hsplit]
        rfl
      have hr : ((MComponent.ofComponent c).stepRank 0 poolSize' h
          ⟨n, hn⟩).val = poolSize + n / 2 := by
        have hrank := congrArg Fin.val (MComponent.stepRank_left
          (c := MComponent.ofComponent c) (off := 0) (poolSize' := poolSize')
          (h := h) (hj := hpar))
        rw [hrank]
        change poolSize + 0 + ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).1.val
          = poolSize + n / 2
        rw [hsplit]
        rfl
      rw [hs, hr]
    · have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hmm : n / 2 < c.arity := by omega
      have hget : (LeanNbadet.Determinize.step nba c x)[n]'h2 =
          (⟨LeanNbadet.Determinize.rightChild nba c ⟨n / 2, hmm⟩ x,
            (c.rank ⟨n / 2, hmm⟩ : ℕ)⟩ : PreEntry Q) := by
        have hbase := step_getElem?_rightChild nba c x ⟨n / 2, hmm⟩
        rw [show 2 * (⟨n / 2, hmm⟩ : Fin c.arity).val + 1 = n from hn_eq.symm] at hbase
        obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hbase
        exact hg
      rw [hget]
      have hsplit : (MComponent.ofComponent c).stepSplit ⟨n, hn⟩ =
          (⟨n / 2, hmm⟩, (1 : Fin 2)) := by
        apply MComponent.stepSplit_eq_of_val (m := n / 2) (hm := hmm) (b := (1 : Fin 2))
        change n = 1 + 2 * (n / 2)
        omega
      have hpar : ¬ ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).2.val = 0 := by
        rw [hsplit]
        change ¬ ((1 : Fin 2).val = 0)
        decide
      have hs : (MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩ =
          LeanNbadet.Determinize.rightChild nba c ⟨n / 2, hmm⟩ x := by
        rw [MComponent.stepSet_right _ _ _ hpar, hsplit]
        rfl
      have hr : ((MComponent.ofComponent c).stepRank 0 poolSize' h
          ⟨n, hn⟩).val = (c.rank ⟨n / 2, hmm⟩ : ℕ) := by
        have hrank := congrArg Fin.val (MComponent.stepRank_right
          (c := MComponent.ofComponent c) (off := 0) (poolSize' := poolSize')
          (h := h) (hj := hpar))
        rw [hrank]
        change ((MComponent.ofComponent c).rank
          ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).1).val
          = (c.rank ⟨n / 2, hmm⟩ : ℕ)
        rw [hsplit]
        rfl
      rw [hs, hr]

/-- **General `toComponent` step bridge:** for an arbitrary `MComponent` `c`
    viewed as a base `Component`, the modular `step` at offset `0` produces the
    base `step` list.  Generalises `ofComponent_step_toPreSlice` (which covers
    only `ofComponent c`). -/
lemma toComponent_step (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty)
    (poolSize' : ℕ) (h : poolSize + 0 + c.arity ≤ poolSize') :
    (MComponent.step nba c x 0 poolSize' h).toPreSlice
      = LeanNbadet.Determinize.step nba (c.toComponent hpos hne) x := by
  have h' : poolSize + 0 + (MComponent.ofComponent (c.toComponent hpos hne)).arity
      ≤ poolSize' := by
    simpa using h
  have heq : MComponent.step nba c x 0 poolSize' h
      = MComponent.step nba (MComponent.ofComponent (c.toComponent hpos hne)) x 0
          poolSize' h' := rfl
  rw [heq]
  exact ofComponent_step_toPreSlice nba (c.toComponent hpos hne) x poolSize' h'

/-- **Offset bridge:** the `MComponent.step` list of `ofComponent c` at offset
    `off` equals the base `step` list with the fresh left-child ranks shifted by
    `off` (right-child ranks are unchanged). -/
lemma ofComponent_step_toPreSlice_off (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (MComponent.step nba (MComponent.ofComponent c) x off poolSize' h).toPreSlice
      = List.ofFn (fun j : Fin (c.arity * 2) =>
          if j.val % 2 = 0
          then (⟨LeanNbadet.Determinize.leftChild nba c
              ⟨j.val / 2, by have := j.isLt; omega⟩ x,
            poolSize + off + j.val / 2⟩ : PreEntry Q)
          else (⟨LeanNbadet.Determinize.rightChild nba c
              ⟨j.val / 2, by have := j.isLt; omega⟩ x,
            (c.rank ⟨j.val / 2, by have := j.isLt; omega⟩ : ℕ)⟩ : PreEntry Q)) := by
  apply List.ext_getElem
  · rw [MComponent.toPreSlice_length, List.length_ofFn]
    change (MComponent.ofComponent c).arity * 2 = c.arity * 2
    rw [MComponent.ofComponent_arity]
  · intro n h1 h2
    have hn : n < c.arity * 2 := by
      have h' := h1
      rw [MComponent.toPreSlice_length] at h'
      simp only [MComponent.step, MComponent.ofComponent] at h'
      exact h'
    have hlhs : ((MComponent.step nba (MComponent.ofComponent c) x off
        poolSize' h).toPreSlice)[n]'h1 =
        (⟨(MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩,
          ((MComponent.ofComponent c).stepRank off poolSize' h
            ⟨n, hn⟩).val⟩ : PreEntry Q) :=
      toPreSlice_getElem _ _ _
    rw [hlhs]
    have h2' : n < c.arity * 2 := by rwa [List.length_ofFn] at h2
    rw [List.getElem_ofFn]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hn_eq : n = 2 * (n / 2) := by omega
      have hmm : n / 2 < c.arity := by omega
      have hsplit : (MComponent.ofComponent c).stepSplit ⟨n, hn⟩ =
          (⟨n / 2, hmm⟩, (0 : Fin 2)) := by
        apply MComponent.stepSplit_eq_of_val (m := n / 2) (hm := hmm) (b := (0 : Fin 2))
        change n = 0 + 2 * (n / 2)
        omega
      have hpar : ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).2.val = 0 := by
        rw [hsplit]
        change ((0 : Fin 2).val = 0)
        decide
      have hs : (MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩ =
          LeanNbadet.Determinize.leftChild nba c ⟨n / 2, hmm⟩ x := by
        rw [MComponent.stepSet_left _ _ _ hpar, hsplit]
        rfl
      have hr : ((MComponent.ofComponent c).stepRank off poolSize' h
          ⟨n, hn⟩).val = poolSize + off + n / 2 := by
        have hrank := congrArg Fin.val (MComponent.stepRank_left
          (c := MComponent.ofComponent c) (off := off) (poolSize' := poolSize')
          (h := h) (hj := hpar))
        rw [hrank]
        change poolSize + off + ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).1.val
          = poolSize + off + n / 2
        rw [hsplit]
      rw [ite_eq_left (show n % 2 = 0 from hmod), hs, hr]
    · have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hmm : n / 2 < c.arity := by omega
      have hsplit : (MComponent.ofComponent c).stepSplit ⟨n, hn⟩ =
          (⟨n / 2, hmm⟩, (1 : Fin 2)) := by
        apply MComponent.stepSplit_eq_of_val (m := n / 2) (hm := hmm) (b := (1 : Fin 2))
        change n = 1 + 2 * (n / 2)
        omega
      have hpar : ¬ ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).2.val = 0 := by
        rw [hsplit]
        change ¬ ((1 : Fin 2).val = 0)
        decide
      have hs : (MComponent.ofComponent c).stepSet nba x ⟨n, hn⟩ =
          LeanNbadet.Determinize.rightChild nba c ⟨n / 2, hmm⟩ x := by
        rw [MComponent.stepSet_right _ _ _ hpar, hsplit]
        rfl
      have hr : ((MComponent.ofComponent c).stepRank off poolSize' h
          ⟨n, hn⟩).val = (c.rank ⟨n / 2, hmm⟩ : ℕ) := by
        have hrank := congrArg Fin.val (MComponent.stepRank_right
          (c := MComponent.ofComponent c) (off := off) (poolSize' := poolSize')
          (h := h) (hj := hpar))
        rw [hrank]
        change ((MComponent.ofComponent c).rank
          ((MComponent.ofComponent c).stepSplit ⟨n, hn⟩).1).val
          = (c.rank ⟨n / 2, hmm⟩ : ℕ)
        rw [hsplit]
        rfl
      rw [ite_eq_right (by rw [hmod]; decide), hs, hr]

/-- The offset relabel `φ r = if poolSize ≤ r then r + off else r` is strictly
    increasing on the ranks appearing in the base `step nba c x` list: fresh
    left-child ranks (`poolSize + p`) are shifted by `off`, inherited
    right-child ranks (`c.rank p`, all `< poolSize`) are fixed. -/
lemma step_rank_relabel_lt (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) (off : ℕ) {a b : ℕ}
    (ha : a ∈ (LeanNbadet.Determinize.step nba c x).map (·.r))
    (hb : b ∈ (LeanNbadet.Determinize.step nba c x).map (·.r)) (hab : a < b) :
    (if poolSize ≤ a then a + off else a) < (if poolSize ≤ b then b + off else b) := by
  have key : ∀ {r : ℕ}, r ∈ (LeanNbadet.Determinize.step nba c x).map (·.r) →
      (∃ p : Fin c.arity, r = poolSize + (p : ℕ))
        ∨ (∃ p : Fin c.arity, r = (c.rank p : ℕ)) := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rcases step_entry_shape nba c x e he with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨p, rfl⟩
  obtain ⟨p, hap⟩ | ⟨p, hap⟩ := key ha <;> obtain ⟨q, hbq⟩ | ⟨q, hbq⟩ := key hb
  · rw [hap, hbq]
    split <;> split <;> omega
  · rw [hap, hbq]
    exact absurd hab (by have := (c.rank q).isLt; omega)
  · rw [hap, hbq]
    have := (c.rank p).isLt
    split <;> split <;> omega
  · rw [hap, hbq]
    split <;> split <;> omega

/-- **General `toComponent` offset bridge:** as `toComponent_step`, at arbitrary
    offset `off` (fresh left-child ranks shifted by `off`).  Generalises
    `ofComponent_step_toPreSlice_off`. -/
lemma toComponent_step_off (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (MComponent.step nba c x off poolSize' h).toPreSlice
      = List.ofFn (fun j : Fin (c.arity * 2) =>
          if j.val % 2 = 0
          then (⟨LeanNbadet.Determinize.leftChild nba (c.toComponent hpos hne)
              (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin c.arity) x,
            poolSize + off + j.val / 2⟩ : PreEntry Q)
          else (⟨LeanNbadet.Determinize.rightChild nba (c.toComponent hpos hne)
              (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin c.arity) x,
            ((c.toComponent hpos hne).rank
              (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin c.arity) : ℕ)⟩
              : PreEntry Q)) := by
  have h' : poolSize + off + (MComponent.ofComponent (c.toComponent hpos hne)).arity
      ≤ poolSize' := by
    simpa using h
  have heq : MComponent.step nba c x off poolSize' h
      = MComponent.step nba (MComponent.ofComponent (c.toComponent hpos hne)) x off
          poolSize' h' := rfl
  rw [heq]
  exact ofComponent_step_toPreSlice_off nba (c.toComponent hpos hne) x off poolSize' h'

end MComponent

namespace MacroState

/-- The single setup has one tuple, so `Fin σ.m` is inhabited. -/
instance single_neZero : NeZero (ModularSetup.single (Q := Q)).m :=
  ⟨by simp [ModularSetup.single]⟩

section SingleBridge

variable {Symbol : Type*} {poolSize : ℕ}

/-- The total arity of the single macro-state is its component's arity. -/
@[simp] lemma single_totalArity (c : Component Q poolSize) :
    (MacroState.single poolSize c).totalArity = c.arity := by
  simp [MacroState.totalArity, MacroState.single, ModularSetup.single]

/-- The step pool of the single macro-state is `poolSize + arity`. -/
@[simp] lemma single_stepPool (c : Component Q poolSize) :
    (MacroState.single poolSize c).stepPool = poolSize + c.arity := by
  rw [MacroState.stepPool, single_totalArity]
  rfl

/-- Tuple `0` of the single macro-state starts its fresh-rank block at `0`. -/
@[simp] lemma single_offset_zero (c : Component Q poolSize) :
    (MacroState.single poolSize c).offset 0 = 0 := by
  simp [MacroState.offset, MacroState.single]

/-- With `prt 0 = univ` there are no wrongly placed states. -/
@[simp] lemma single_Wi (t : StepState Q (ModularSetup.single (Q := Q)))
    (i : Fin (ModularSetup.single (Q := Q)).m) :
    Relocate.Wi (ModularSetup.single (Q := Q)) t.comps i = ∅ := by
  ext q
  simp [Relocate.Wi, ModularSetup.single]

/-- The single setup's buffer image is empty, so `Wall = ∅`. -/
lemma single_Wall (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    Relocate.Wall (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer = ∅ := by
  ext q
  simp [Relocate.Wall, Relocate.W0, Relocate.U, Relocate.Wi, ModularSetup.single,
    MacroState.single, MacroState.mStep, LTS.setImage_empty]

/-- The fresh rightmost set of the single setup is empty. -/
lemma single_Snew (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol) :
    Relocate.Snew (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer 0 = ∅ := by
  rw [Relocate.Snew, single_Wall, Set.empty_inter, Set.empty_sdiff]

/-- **Relocate bridge (general):** the relocated tuple's list is the stepped
    tuple's list with each set intersected away from `Wᵢ`, plus one trailing
    set `S_new` with fresh rank `t.poolSize + i`. -/
lemma relocatedComp_toPreSlice (t : StepState Q σ) (i : Fin σ.m) :
    (t.relocatedComp i).toPreSlice
      = (t.comps i).toPreSlice.map
          (fun e => (⟨e.s \ Relocate.Wi σ t.comps i, e.r⟩ : PreEntry Q))
        ++ [⟨Relocate.Snew σ t.comps t.buffer i, t.poolSize + i⟩] := by
  change List.ofFn (fun j : Fin ((t.comps i).arity + 1) =>
      (⟨(t.relocatedComp i).sets j, ((t.relocatedComp i).rank j).val⟩ : PreEntry Q)) = _
  rw [List.ofFn_succ', List.concat_eq_append, MComponent.toPreSlice, List.map_ofFn]
  congr 1
  · apply List.ofFn_inj.mpr
    funext j
    change (⟨t.relocatedSets i j.castSucc, (t.relocatedRank i j.castSucc).val⟩ : PreEntry Q)
      = (⟨(t.comps i).sets j \ Relocate.Wi σ t.comps i,
          ((t.comps i).rank j).val⟩ : PreEntry Q)
    rw [StepState.relocatedSets_castSucc, StepState.relocatedRank_castSucc]
    rfl
  · rw [List.singleton_inj]
    change (⟨t.relocatedSets i (Fin.last (t.comps i).arity),
        (t.relocatedRank i (Fin.last (t.comps i).arity)).val⟩ : PreEntry Q)
      = ⟨Relocate.Snew σ t.comps t.buffer i, t.poolSize + i⟩
    rw [StepState.relocatedSets_last, StepState.relocatedRank_last]

/-- **Relocate bridge for `mReloc`:** tuple `i`'s relocated list is the step
    output with `S_j ∩ prt i` sets plus the trailing `S_new`. -/
lemma mReloc_toPreSlice (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) :
    ((mReloc nba s x).comps i).toPreSlice
      = ((mStep nba s x).comps i).toPreSlice.map
          (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
        ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩] := by
  unfold mReloc
  exact relocatedComp_toPreSlice (mStep nba s x) i

/-- **An empty fresh set produces a global event:** if `Snew` is empty, its fresh
    rank survives `prune` as an event, hence the global event set is nonempty. -/
lemma mEvents_nonempty_of_Snew_eq_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅) :
    (mEvents nba s x dec).Nonempty := by
  let ps := ((mStep nba s x).comps i).toPreSlice.map
    (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
  have hbig : ∀ e ∈ ps, e.r < s.stepPool + (i : ℕ) := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    rw [MComponent.toPreSlice, List.mem_ofFn] at he0
    obtain ⟨j, rfl⟩ := he0
    exact lt_of_lt_of_le (mStep_rank_lt_stepPool nba s x i j) (by omega)
  have hps : ((mReloc nba s x).comps i).toPreSlice
      = ps ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
          (mStep nba s x).poolSize + i⟩] := by
    simpa only [ps] using mReloc_toPreSlice nba s x i
  have hmemA : s.stepPool + (i : ℕ) ∈
      pruneA (((mReloc nba s x).comps i).toPreSlice) (dec := dec) := by
    rw [hps, hSnew]
    change (mStep nba s x).poolSize + (i : ℕ) ∈
      pruneA (ps ++ [⟨∅, (mStep nba s x).poolSize + (i : ℕ)⟩])
    exact (mem_pruneA_snoc_empty ps ((mStep nba s x).poolSize + (i : ℕ)) hbig _
      (dec := dec)).mpr (Or.inr rfl)
  have hgr : s.stepPool + (i : ℕ) ∈
      (prune (((mReloc nba s x).comps i).toPreSlice) (dec := dec)).green ∪
      (prune (((mReloc nba s x).comps i).toPreSlice) (dec := dec)).red :=
    (mem_pruneA _ _).mp hmemA
  refine ⟨s.stepPool + (i : ℕ), ?_⟩
  rw [mEvents, Set.mem_union, mGreen, mRed]
  rcases hgr with hg | hr
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hr⟩)

/-- **`mPruneOf` slice unfold:** tuple `i`'s pruned slice is the `prune` of the
    relocated list (step output with `\ Wᵢ` sets plus the trailing `S_new`). -/
lemma mPruneOf_slice_eq (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) :
    (mPruneOf nba s x dec i).slice
      = (prune (((mStep nba s x).comps i).toPreSlice.map
            (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
          ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
              (mStep nba s x).poolSize + i⟩]) (dec := dec)).slice := by
  unfold mPruneOf MComponent.mPrune
  rw [mReloc_toPreSlice]

/-- **Run-state survivor under relocation:** a state `q ∈ prt i` lying in a step
    pre-slice entry `e` of tuple `i` survives the `Wᵢ`-removal; the pruned entry
    still contains `q` and has rank `≤ e.r`.  This is the state-level
    non-worsening the general (relocate-aware) step analysis needs. -/
lemma mPruneOf_survivor_of_step_mem (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice)
    (q : Q) (hq : q ∈ e.s) (hq_prt : q ∈ σ.prt i) :
    ∃ e' ∈ (mPruneOf nba s x dec i).slice, q ∈ e'.s ∧ e'.r ≤ e.r := by
  have hq_notW : q ∉ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [Relocate.Wi_eq]
    intro h
    exact h.2 hq_prt
  set eW : PreEntry Q :=
    ⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ with heW
  have hq_eW : q ∈ eW.s := by
    rw [heW]; exact ⟨hq, hq_notW⟩
  have heW_ne : eW.s.Nonempty := ⟨q, hq_eW⟩
  have heW_mem : eW ∈ (((mStep nba s x).comps i).toPreSlice.map
      (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))) :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  have hmem_reloc : eW ∈ (((mStep nba s x).comps i).toPreSlice.map
      (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
      ++ [(⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩ : PreEntry Q)]) :=
    List.mem_append_left _ heW_mem
  obtain ⟨e', he'_mem, he'_s, he'_r⟩ :=
    nonempty_entry_survives_prune_rank_le _ eW hmem_reloc heW_ne
  refine ⟨e', ?_, ?_, ?_⟩
  · rw [mPruneOf_slice_eq]; exact he'_mem
  · rw [he'_s]; exact hq_eW
  · simpa only [heW] using he'_r

/-- **Run successor survives relocation with a child-rank bound.**  If `q` is a
    reduced successor of position `p` in tuple `i`'s component and `q ∈ prt i`,
    then its pruned entry in tuple `i` contains `q` and has rank `≤` the step
    rank of the corresponding child: the fresh `poolSize + offset i + p` for an
    accepting (left) successor, or the inherited `(s.comps i).rank p` for a
    non-accepting (right) successor. -/
lemma reducedSucc_survivor (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity) (q : Q)
    (hmem : q ∈ MComponent.reducedSucc nba (s.comps i) p x)
    (hq_prt : q ∈ σ.prt i) :
    (q ∈ nba.accept →
        ∃ e' ∈ (mPruneOf nba s x dec i).slice, q ∈ e'.s ∧
          e'.r ≤ s.poolSize + s.offset i + (p : ℕ))
      ∧ (q ∉ nba.accept →
        ∃ e' ∈ (mPruneOf nba s x dec i).slice, q ∈ e'.s ∧
          e'.r ≤ ((s.comps i).rank p : ℕ)) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  constructor
  · intro hacc
    set jL : Fin ((s.comps i).arity * 2) :=
      ⟨0 + 2 * (p : ℕ), by have := p.isLt; omega⟩ with hjL
    have hsplit : (s.comps i).stepSplit jL = (p, ⟨0, by omega⟩) :=
      MComponent.stepSplit_eq_prod (s.comps i) p p.isLt ⟨0, by omega⟩
    have hvalL : ((s.comps i).stepSplit jL).2.val = 0 := by rw [hsplit]
    set eL : PreEntry Q :=
      ⟨(s.comps i).stepSet nba x jL,
        ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val⟩ with heL
    have hsetL : eL.s = MComponent.leftChild nba (s.comps i) p x := by
      rw [heL]
      dsimp only
      rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x) (j := jL) hvalL,
        hsplit]
    have hqL : q ∈ eL.s := by rw [hsetL]; exact ⟨hmem, hacc⟩
    have hrL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val
        = s.poolSize + s.offset i + (p : ℕ) := by
      have hp1 : ((s.comps i).stepSplit jL).1.val = (p : ℕ) := by rw [hsplit]
      unfold MComponent.stepRank
      rw [ite_eq_left hvalL]
      dsimp only
      rw [hp1]
    have heL_mem : eL ∈ ((mStep nba s x).comps i).toPreSlice := by
      change eL ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
      rw [MComponent.toPreSlice]
      exact List.mem_ofFn.mpr ⟨jL, rfl⟩
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      mPruneOf_survivor_of_step_mem nba s x dec i eL heL_mem q hqL hq_prt
    refine ⟨e', he'mem, ?_, ?_⟩
    · exact he's
    · simpa [heL, hrL] using he'r
  · intro hnacc
    set jR : Fin ((s.comps i).arity * 2) :=
      ⟨1 + 2 * (p : ℕ), by have := p.isLt; omega⟩ with hjR
    have hsplit : (s.comps i).stepSplit jR = (p, ⟨1, by omega⟩) :=
      MComponent.stepSplit_eq_prod (s.comps i) p p.isLt ⟨1, by omega⟩
    have hvalR : ¬ ((s.comps i).stepSplit jR).2.val = 0 := by rw [hsplit]; simp
    set eR : PreEntry Q :=
      ⟨(s.comps i).stepSet nba x jR,
        ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jR).val⟩ with heR
    have hsetR : eR.s = MComponent.rightChild nba (s.comps i) p x := by
      rw [heR]
      dsimp only
      rw [MComponent.stepSet_right (nba := nba) (c := s.comps i) (x := x) (j := jR) hvalR,
        hsplit]
    have hqR : q ∈ eR.s := by rw [hsetR]; exact ⟨hmem, hnacc⟩
    have hrR : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jR).val
        = ((s.comps i).rank p : ℕ) := by
      have hp1 : ((s.comps i).stepSplit jR).1 = p := by rw [hsplit]
      unfold MComponent.stepRank
      rw [ite_eq_right hvalR]
      dsimp only
      rw [hp1]
    have heR_mem : eR ∈ ((mStep nba s x).comps i).toPreSlice := by
      change eR ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
      rw [MComponent.toPreSlice]
      exact List.mem_ofFn.mpr ⟨jR, rfl⟩
    obtain ⟨e', he'mem, he's, he'r⟩ :=
      mPruneOf_survivor_of_step_mem nba s x dec i eR heR_mem q hqR hq_prt
    refine ⟨e', he'mem, ?_, ?_⟩
    · exact he's
    · simpa [heR, hrR] using he'r

/-- Dropping `W` from the sets of a pre-slice is a no-op when every set avoids
    `W` (the settled regime: entries already lie in `prt i`). -/
lemma map_sdiff_eq_self {ps : PreSlice Q} {W : Set Q} (h : ∀ e ∈ ps, e.s ⊆ Wᶜ) :
    ps.map (fun e => (⟨e.s \ W, e.r⟩ : PreEntry Q)) = ps := by
  induction ps with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))⟩
    rw [PreEntry.mk.injEq]
    refine ⟨?_, rfl⟩
    exact Set.Subset.antisymm Set.sdiff_subset
      (fun q hq => ⟨hq, h e List.mem_cons_self hq⟩)

/-- **Settled prune bridge (step form):** in the settled regime (`Wᵢ` avoided by
    every stepped entry, `S_new = ∅`), tuple `i`'s pruned slice is the `prune`
    of the stepped list with a trailing empty entry. -/
lemma mPruneOf_slice_settled_step (nba : NA.Buchi Q Symbol) [Fintype Q]
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅) :
    (mPruneOf nba s x dec i).slice
      = (prune (((mStep nba s x).comps i).toPreSlice
          ++ [⟨∅, (mStep nba s x).poolSize + i⟩]) (dec := dec)).slice := by
  rw [mPruneOf_slice_eq, map_sdiff_eq_self hsub, hSnew]

/-- **Relocate is a no-op in the single setup** (except for the extra empty
    rightmost set with fresh rank `t.poolSize`): the list representation of the
    relocated component is the stepped list with one empty entry appended. -/
lemma relocatedComp_toPreSlice_single (t : StepState Q (ModularSetup.single (Q := Q)))
    (hnew : Relocate.Snew (ModularSetup.single (Q := Q)) t.comps t.buffer 0 = ∅) :
    (t.relocatedComp 0).toPreSlice = (t.comps 0).toPreSlice ++ [⟨∅, t.poolSize⟩] := by
  change List.ofFn (fun i : Fin ((t.comps 0).arity + 1) =>
      (⟨(t.relocatedComp 0).sets i, ((t.relocatedComp 0).rank i).val⟩ : PreEntry Q))
    = (t.comps 0).toPreSlice ++ [⟨∅, t.poolSize⟩]
  rw [List.ofFn_succ', List.concat_eq_append, MComponent.toPreSlice]
  congr 1
  · apply List.ofFn_inj.mpr
    funext i
    change (⟨t.relocatedSets 0 i.castSucc, (t.relocatedRank 0 i.castSucc).val⟩ : PreEntry Q)
      = ⟨(t.comps 0).sets i, ((t.comps 0).rank i).val⟩
    rw [StepState.relocatedSets_castSucc, StepState.relocatedRank_castSucc,
      Relocate.Scircle, single_Wi, Set.sdiff_empty]
    rfl
  · rw [List.cons.injEq]
    refine ⟨?_, rfl⟩
    change (⟨t.relocatedSets 0 (Fin.last (t.comps 0).arity),
        (t.relocatedRank 0 (Fin.last (t.comps 0).arity)).val⟩ : PreEntry Q)
      = ⟨∅, t.poolSize⟩
    rw [StepState.relocatedSets_last, StepState.relocatedRank_last, hnew]
    rfl

/-- The stepped component of the single setup is the base pipeline's `step`. -/
lemma single_mStep_comp_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) :
    ((mStep nba (MacroState.single poolSize c) x).comps 0).toPreSlice
      = LeanNbadet.Determinize.step nba c x := by
  have h := MComponent.ofComponent_step_toPreSlice nba c x
    ((MacroState.single poolSize c).stepPool)
    (by
      simp only [single_stepPool]
      omega)
  simpa [MacroState.mStep, MacroState.single, MacroState.offset, MacroState.offsetNat]
    using h

/-- **`mStep` tuple bridge:** the stepped tuple `i` of `mStep` is the base
    `step` of the tuple's `toComponent` view, with fresh left-child ranks
    shifted by `offset i`. -/
lemma mStep_comps_toPreSlice (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    ((mStep nba s x).comps i).toPreSlice
      = List.ofFn (fun j : Fin ((s.comps i).arity * 2) =>
          if j.val % 2 = 0
          then (⟨LeanNbadet.Determinize.leftChild nba ((s.comps i).toComponent hpos hne)
              (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin (s.comps i).arity) x,
            s.poolSize + s.offset i + j.val / 2⟩ : PreEntry Q)
          else (⟨LeanNbadet.Determinize.rightChild nba ((s.comps i).toComponent hpos hne)
              (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin (s.comps i).arity) x,
            (((s.comps i).toComponent hpos hne).rank
              (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin (s.comps i).arity) : ℕ)⟩
              : PreEntry Q)) := by
  have hfit : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    simp only [stepPool]
    omega
  have h := MComponent.toComponent_step_off nba (s.comps i) x hpos hne
    (s.offset i) s.stepPool hfit
  simpa only [mStep] using h

/-- **`mStep` tuple relabel form:** the stepped tuple `i` of `mStep` is the base
    `step` of the tuple's `toComponent` view with the fresh left-child ranks
    shifted by `offset i` (the relabel `φ`). -/
lemma mStep_comps_eq_relabel (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (hpos : 0 < (s.comps i).arity)
    (hne : ∀ j, ((s.comps i).sets j).Nonempty) :
    ((mStep nba s x).comps i).toPreSlice
      = (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
          (PreEntry.relabel
            (fun r => if s.poolSize ≤ r then r + s.offset i else r)) := by
  rw [mStep_comps_toPreSlice nba s x i hpos hne]
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_map, step_length, MComponent.toComponent_arity]
    omega
  · intro n h1 h2
    rw [List.getElem_ofFn, List.getElem_map]
    have hn : n < (s.comps i).arity * 2 := by rwa [List.length_ofFn] at h1
    have h2' : n < (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).length :=
      by rwa [List.length_map] at h2
    have hmm : n / 2 < (s.comps i).arity := by omega
    have hmmc : n / 2 < ((s.comps i).toComponent hpos hne).arity := by
      rw [MComponent.toComponent_arity]; exact hmm
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hget : (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)[n]'h2'
          = (⟨LeanNbadet.Determinize.leftChild nba ((s.comps i).toComponent hpos hne)
              ⟨n / 2, hmmc⟩ x, s.poolSize + n / 2⟩ : PreEntry Q) := by
        have hbase := step_getElem?_leftChild nba ((s.comps i).toComponent hpos hne) x
          ⟨n / 2, hmmc⟩
        rw [show 2 * (⟨n / 2, hmmc⟩ : Fin ((s.comps i).toComponent hpos hne).arity).val = n
            from by dsimp only; omega] at hbase
        obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hbase
        exact hg
      rw [hget, ite_eq_left (show n % 2 = 0 from hmod)]
      congr 1
      dsimp only
      rw [ite_eq_left (by omega : s.poolSize ≤ s.poolSize + n / 2)]
      omega
    · have hget : (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)[n]'h2'
          = (⟨LeanNbadet.Determinize.rightChild nba ((s.comps i).toComponent hpos hne)
              ⟨n / 2, hmmc⟩ x,
              (((s.comps i).toComponent hpos hne).rank ⟨n / 2, hmmc⟩ : ℕ)⟩ : PreEntry Q) := by
        have hbase := step_getElem?_rightChild nba ((s.comps i).toComponent hpos hne) x
          ⟨n / 2, hmmc⟩
        rw [show 2 * (⟨n / 2, hmmc⟩ : Fin ((s.comps i).toComponent hpos hne).arity).val + 1 = n
            from by dsimp only; omega] at hbase
        obtain ⟨_, hg⟩ := List.getElem?_eq_some_iff.mp hbase
        exact hg
      rw [hget, ite_eq_right (by rw [hmod]; decide)]
      congr 1
      dsimp only
      rw [ite_eq_right (by
        have h := (((s.comps i).toComponent hpos hne).rank ⟨n / 2, hmmc⟩).isLt
        omega)]
      rfl

/-- `leftUnion` is invariant under a set-preserving rank relabel of a component. -/
lemma leftUnion_cast_eq {poolSize : ℕ} (c c' : Component Q poolSize)
    (har : c.arity = c'.arity)
    (hsets : ∀ i : Fin c.arity, c'.sets (Fin.cast har i) = c.sets i)
    (i : Fin c.arity) :
    leftUnion c' (Fin.cast har i) = leftUnion c i := by
  ext q
  constructor
  · intro hq
    rw [leftUnion, RankTuple.leftUnion] at hq
    rw [Set.mem_iUnion] at hq
    obtain ⟨j, hqj⟩ := hq
    rw [leftUnion, RankTuple.leftUnion]
    rw [Set.mem_iUnion]
    let j0 : Fin c.arity := ⟨j.val, lt_trans j.property i.isLt⟩
    have hj_lt : (j0 : ℕ) < i := by simpa [j0] using j.prop
    refine ⟨⟨j0, hj_lt⟩, ?_⟩
    have hcast : Fin.cast har j0 = j := Fin.ext rfl
    rw [← hsets j0, hcast]
    exact hqj
  · intro hq
    rw [leftUnion, RankTuple.leftUnion] at hq
    rw [Set.mem_iUnion] at hq
    obtain ⟨j, hqj⟩ := hq
    rw [leftUnion, RankTuple.leftUnion]
    rw [Set.mem_iUnion]
    let j' : Fin c'.arity := ⟨j.val, by rw [← har]; exact lt_trans j.property i.isLt⟩
    have hj_lt : (j' : ℕ) < (Fin.cast har i : ℕ) := by simpa [j', Fin.val_cast] using j.prop
    refine ⟨⟨j', hj_lt⟩, ?_⟩
    simpa [j'] using (hsets j).symm ▸ hqj

/-- **`step` commutes with a set-preserving rank relabel.** -/
lemma step_map_relabel (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c c' : Component Q poolSize) (x : Symbol) (ρ : ℕ → ℕ)
    (har : c.arity = c'.arity)
    (hsets : ∀ i : Fin c.arity, c'.sets (Fin.cast har i) = c.sets i)
    (hrank : ∀ i : Fin c.arity, (c'.rank (Fin.cast har i)).val = ρ (c.rank i).val)
    (hfresh : ∀ n, ρ (poolSize + n) = poolSize + n) :
    step nba c' x = (step nba c x).map (PreEntry.relabel ρ) := by
  have hLU : ∀ i : Fin c.arity, leftUnion c' (Fin.cast har i) = leftUnion c i :=
    fun i => leftUnion_cast_eq c c' har hsets i
  have hset : ∀ i : Fin c.arity, c'.sets (Fin.cast har i) = c.sets i := hsets
  unfold step
  rw [List.map_flatMap]
  rw [show List.range c'.arity = List.range c.arity from by rw [har.symm]]
  apply List.flatMap_congr
  intro n hn
  rw [List.mem_range] at hn
  have hn' : n < c'.arity := by rw [← har]; exact hn
  rw [dite_eq_left hn', dite_eq_left hn, List.map_cons, List.map_cons, List.map_nil]
  have hset_n : c'.sets (Fin.cast har ⟨n, hn⟩) = c.sets ⟨n, hn⟩ := hset ⟨n, hn⟩
  have hLU_n : RankTuple.leftUnion c'.toRankTuple (Fin.cast har ⟨n, hn⟩)
      = RankTuple.leftUnion c.toRankTuple ⟨n, hn⟩ := by
    simpa only [leftUnion] using hLU ⟨n, hn⟩
  have hLC : leftChild nba c' (Fin.cast har ⟨n, hn⟩) x = leftChild nba c ⟨n, hn⟩ x := by
    simp only [leftChild, reducedSucc, RankTuple.reducedSucc, hset_n, hLU_n]
  have hRC : rightChild nba c' (Fin.cast har ⟨n, hn⟩) x = rightChild nba c ⟨n, hn⟩ x := by
    simp only [rightChild, reducedSucc, RankTuple.reducedSucc, hset_n, hLU_n]
  rw [show (⟨n, hn'⟩ : Fin c'.arity) = Fin.cast har ⟨n, hn⟩ from Fin.ext rfl]
  simp only [PreEntry.relabel, hLC, hRC, hrank ⟨n, hn⟩, hfresh n]

/-- **Settled prune bridge:** in the settled regime, tuple `i`'s pruned slice is
    the base `step`-prune's slice with the fresh left-child ranks shifted by
    `offset i`. -/
lemma mPruneOf_slice_settled (nba : NA.Buchi Q Symbol) [Fintype Q] (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hpos : 0 < (s.comps i).arity) (hne : ∀ j, ((s.comps i).sets j).Nonempty)
    (hsub : ∀ e ∈ ((mStep nba s x).comps i).toPreSlice,
      e.s ⊆ (Relocate.Wi σ (mStep nba s x).comps i)ᶜ)
    (hSnew : Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i = ∅)
    (hbig : ∀ e ∈ (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
        (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)),
        e.r < (mStep nba s x).poolSize + i) :
    (mPruneOf nba s x dec i).slice
      = ((prune (LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x)
            (dec := dec)).slice).map
          (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)) := by
  rw [mPruneOf_slice_settled_step nba s x dec i hsub hSnew,
      mStep_comps_eq_relabel nba s x i hpos hne]
  rw [(prune_snoc_empty_slice_green
        ((LeanNbadet.Determinize.step nba ((s.comps i).toComponent hpos hne) x).map
          (PreEntry.relabel (fun r => if s.poolSize ≤ r then r + s.offset i else r)))
        ((mStep nba s x).poolSize + i) hbig).1]
  exact prune_slice_relabel _ _
    (fun a ha b hb hab =>
      MComponent.step_rank_relabel_lt nba ((s.comps i).toComponent hpos hne) x (s.offset i)
        ha hb hab)


/-- Ranks produced by the base `step` stay below `poolSize + arity`. -/
lemma step_ranks_lt (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ LeanNbadet.Determinize.step nba c x) :
    e.r < poolSize + c.arity := by
  rcases step_entry_shape nba c x e he with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact Nat.add_lt_add_left p.isLt poolSize
  · exact lt_of_lt_of_le (c.rank p).isLt (Nat.le_add_right poolSize c.arity)

/-- **Relocate bridge**: after `step` and `relocate` on the single setup, the
    tuple's list is the base `step` output plus one trailing empty set with
    fresh rank `poolSize + arity` (discarded by `prune`). -/
theorem single_mReloc_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) :
    ((mReloc nba (MacroState.single poolSize c) x).comps 0).toPreSlice
      = LeanNbadet.Determinize.step nba c x ++ [⟨∅, poolSize + c.arity⟩] := by
  have hsplit := relocatedComp_toPreSlice_single
    (mStep nba (MacroState.single poolSize c) x) (single_Snew nba c x)
  have hstep := single_mStep_comp_toPreSlice nba c x
  rw [mReloc]
  change ((mStep nba (MacroState.single poolSize c) x).relocatedComp 0).toPreSlice
      = LeanNbadet.Determinize.step nba c x ++ [⟨∅, poolSize + c.arity⟩]
  rw [hsplit, hstep]
  congr 1
  rw [List.cons.injEq]
  refine ⟨?_, rfl⟩
  rw [show (mStep nba (MacroState.single poolSize c) x).poolSize = poolSize + c.arity
      from single_stepPool c]

/-- The identity strategy's merge is the identity on the slice. -/
lemma identityMergeStrategy_mergeSlice (ps : PreSlice Q) (k : ℕ) (G : Set ℕ)
    (hne : 0 < ps.length) :
    mergeSlice ps ((identityMergeStrategy Q).choose ps k G hne) = ps := by
  rw [show (identityMergeStrategy Q).choose ps k G hne = identityMergeSpec ps k hne from rfl]
  exact mergeSlice_identity hne

/-- The single setup has exactly one tuple index. -/
lemma single_fin_eq_zero (i : Fin (ModularSetup.single (Q := Q)).m) :
    i = 0 := by
  have := i.isLt
  simpa [ModularSetup.single] using this

/-- The single setup's per-tuple prune has the base slice and green signal. -/
lemma single_mPruneOf_slice_green (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice
        = (prune (LeanNbadet.Determinize.step nba c x)).slice ∧
    (mPruneOf nba (MacroState.single poolSize c) x dec 0).green
        = (prune (LeanNbadet.Determinize.step nba c x)).green := by
  have h := prune_snoc_empty_slice_green (LeanNbadet.Determinize.step nba c x)
    (poolSize + c.arity) (step_ranks_lt nba c x)
  unfold mPruneOf MComponent.mPrune
  rw [single_mReloc_toPreSlice]
  exact h

/-- The single setup's per-tuple prune adds only the fresh rank to `red`. -/
lemma single_mPruneOf_red (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (mPruneOf nba (MacroState.single poolSize c) x dec 0).red
        = (prune (LeanNbadet.Determinize.step nba c x)).red ∪ {poolSize + c.arity} := by
  ext y
  rw [Set.mem_union, Set.mem_singleton_iff]
  unfold mPruneOf MComponent.mPrune
  rw [single_mReloc_toPreSlice]
  exact mem_pruneR_snoc_empty (LeanNbadet.Determinize.step nba c x)
    (poolSize + c.arity) (step_ranks_lt nba c x) y

/-- The single setup's global green signal is the base green signal. -/
lemma single_mGreen (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    mGreen nba (MacroState.single poolSize c) x dec
        = (prune (LeanNbadet.Determinize.step nba c x)).green := by
  rw [mGreen]
  have h0 : (fun i : Fin (ModularSetup.single (Q := Q)).m =>
        (mPruneOf nba (MacroState.single poolSize c) x dec i).green)
      = fun _ => (prune (LeanNbadet.Determinize.step nba c x)).green := by
    funext i
    rw [single_fin_eq_zero i]
    exact (single_mPruneOf_slice_green nba c x (dec := dec)).2
  rw [h0]
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi
  · intro hy
    exact ⟨0, hy⟩

/-- The single setup's global red signal is the base red signal plus the fresh
    rank. -/
lemma single_mRed (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    mRed nba (MacroState.single poolSize c) x dec
        = (prune (LeanNbadet.Determinize.step nba c x)).red ∪ {poolSize + c.arity} := by
  rw [mRed]
  have h0 : (fun i : Fin (ModularSetup.single (Q := Q)).m =>
        (mPruneOf nba (MacroState.single poolSize c) x dec i).red)
      = fun _ => (prune (LeanNbadet.Determinize.step nba c x)).red ∪ {poolSize + c.arity} := by
    funext i
    rw [single_fin_eq_zero i]
    exact single_mPruneOf_red nba c x (dec := dec)
  rw [h0]
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact hi
  · intro hy
    exact ⟨0, hy⟩

/-- **The single setup's dominating rank is the base `domRank`** (when the base
    transition has a genuine event, i.e. is not in the `A = ∅` sentinel
    regime). -/
lemma single_mK (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    mK nba (MacroState.single poolSize c) x dec
        = (prune (LeanNbadet.Determinize.step nba c x)).domRank := by
  classical
  have hgreen := single_mGreen nba c x (dec := dec)
  have hred := single_mRed nba c x (dec := dec)
  have hbase_ne : pruneA (LeanNbadet.Determinize.step nba c x) ≠ [] := by
    intro hnil
    rw [prune_domRank', hnil] at hnd
    simp [List.minD] at hnd
  have hmem : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      ∈ mEvents nba (MacroState.single poolSize c) x dec := by
    have hA : (prune (LeanNbadet.Determinize.step nba c x)).domRank
        ∈ pruneA (LeanNbadet.Determinize.step nba c x) :=
      minD_mem_of_ne_nil (d := 2 * Fintype.card Q + 1) hbase_ne
    have hA' := (mem_pruneA (LeanNbadet.Determinize.step nba c x) _).mp hA
    rw [mEvents, hgreen, hred]
    rcases hA' with hg | hr
    · exact Or.inl hg
    · exact Or.inr (Or.inl hr)
  have hne : (mEvents nba (MacroState.single poolSize c) x dec).Nonempty :=
    ⟨_, hmem⟩
  have hbound : ∀ b ∈ mEvents nba (MacroState.single poolSize c) x dec,
      (prune (LeanNbadet.Determinize.step nba c x)).domRank ≤ b := by
    intro b hb
    rw [mEvents, hgreen, hred] at hb
    have hlt : b ∈ pruneA (LeanNbadet.Determinize.step nba c x) ∨ b = poolSize + c.arity := by
      rcases hb with hb | hb
      · exact Or.inl ((mem_pruneA _ b).mpr (Or.inl hb))
      · rcases hb with hb | hb
        · exact Or.inl ((mem_pruneA _ b).mpr (Or.inr hb))
        · exact Or.inr hb
    rcases hlt with hb' | rfl
    · exact List.minD_le_of_mem _ _ _ hb'
    · have hdom : (prune (LeanNbadet.Determinize.step nba c x)).domRank
          ≤ List.minD (2 * Fintype.card Q + 1) (pruneA (LeanNbadet.Determinize.step nba c x)) := by
        rw [prune_domRank']
      obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hbase_ne
      have hlt0 : a0 < poolSize + c.arity := by
        have hA' := (mem_pruneA (LeanNbadet.Determinize.step nba c x) a0).mp ha0
        rcases hA' with hg | hr
        · rw [prune_green, Set.mem_ofPred_eq, List.mem_filter] at hg
          exact prune_slice_ranks_lt _ _ (step_ranks_lt nba c x) a0 hg.1
        · rw [prune_red, Set.mem_ofPred_eq, List.mem_filter] at hr
          have hx2 := pruneWalk_imgAlphaHat_subset (LeanNbadet.Determinize.step nba c x)
            none [] ⟨[], [], []⟩ a0 hr.1
          rcases hx2 with hx2 | hx2
          · simp at hx2
          · obtain ⟨e', he', hxe⟩ := List.mem_map.mp hx2
            rw [← hxe]
            exact step_ranks_lt nba c x e' he'
      exact le_of_lt (lt_of_le_of_lt (List.minD_le_of_mem _ _ _ ha0) hlt0)
  rw [mK]
  rw [dite_eq_left hne]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · rw [Nat.sInf_def hne, Nat.le_find_iff hne]
    intro m hm hmS
    exact absurd (hbound m hmS) (Nat.not_le_of_lt hm)

/-- Strategy specs agree when the slice, rank and green arguments agree
    (the positivity proofs are proof-irrelevant). -/
lemma choose_mergeSlice_congr (σs : MergeStrategy Q)
    {ps₁ ps₂ : PreSlice Q} {k₁ k₂ : ℕ} {g₁ g₂ : Set ℕ}
    (h : ps₁ = ps₂) (hk : k₁ = k₂) (hg : g₁ = g₂)
    (h₁ : 0 < ps₁.length) (h₂ : 0 < ps₂.length) :
    mergeSlice ps₁ (σs.choose ps₁ k₁ g₁ h₁) = mergeSlice ps₂ (σs.choose ps₂ k₂ g₂ h₂) := by
  subst h; subst hk; subst hg
  rfl

/-- **The single setup's merged slice is the base merge** (at the base's
    dominating rank and green set, hence the same strategy spec as
    `transSliceM`), provided the base transition has a genuine event. -/
theorem single_mergedSlices (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    mergedSlices nba (MacroState.single poolSize c) x dec σs 0
      = mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne) := by
  have hslice := (single_mPruneOf_slice_green nba c x (dec := dec)).1
  have hgreen := single_mGreen nba c x (dec := dec)
  have hk := single_mK nba c x (dec := dec) hnd
  have hm : 0 < (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice.length := by
    rw [hslice]; exact hne
  rw [mergedSlices_pos nba (MacroState.single poolSize c) x dec σs 0 hm]
  exact choose_mergeSlice_congr σs hslice hk hgreen hm hne

/-- The concatenated ranks of the single setup are the tuple's rank list. -/
lemma allRanks_single (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty] (σs : MergeStrategy Q) :
    allRanks nba (MacroState.single poolSize c) x dec σs
      = (mergedSlices nba (MacroState.single poolSize c) x dec σs 0).map (·.r) := by
  unfold allRanks
  change (List.ofFn fun i : Fin 1 =>
      List.map (fun x => x.r) (mergedSlices nba (MacroState.single poolSize c) x dec σs i)).flatten
    = List.map (fun x => x.r) (mergedSlices nba (MacroState.single poolSize c) x dec σs 0)
  rw [List.ofFn_succ']
  simp only [List.ofFn_zero, List.concat_eq_append, List.nil_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  congr 1

/-- **The successor component's list is the globally reranked merged slice**:
    `finalComp` is exactly `normalize` applied to the merged slice (on distinct
    ranks the order-preserving rerank `rankShift` is `normalize`'s rank). -/
theorem single_finalComp_toPreSlice (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σs : MergeStrategy Q) :
    (finalComp nba (MacroState.single poolSize c) x dec σs 0).toPreSlice
      = normalize (mergedSlices nba (MacroState.single poolSize c) x dec σs 0) := by
  apply List.ext_getElem
  · rw [MComponent.toPreSlice_length, MacroState.finalComp, normalize_length]
  · intro n h1 h2
    have hn : n < (mergedSlices nba (MacroState.single poolSize c) x dec σs 0).length := by
      simpa [MComponent.toPreSlice_length, MacroState.finalComp] using h1
    have hnodup := mergedSlices_ranks_nodup nba (MacroState.single poolSize c) x dec σs 0
    have hrank := rankShift_map_eq_normalize
      (mergedSlices nba (MacroState.single poolSize c) x dec σs 0) hnodup n hn
    have hlhs : ((finalComp nba (MacroState.single poolSize c) x dec σs 0).toPreSlice)[n]'h1 =
        (⟨((mergedSlices nba (MacroState.single poolSize c) x dec σs 0)[n]'hn).s,
          rankShift (allRanks nba (MacroState.single poolSize c) x dec σs)
            ((mergedSlices nba (MacroState.single poolSize c) x dec σs 0)[n]'hn).r⟩ :
          PreEntry Q) := by
      rw [toPreSlice_getElem]
      rfl
    rw [hlhs, allRanks_single, hrank, ← normalize_get_s _ _ hn]

/-- **One-step slice bridge for the identity strategy**: the modular single
    successor is `normalize ∘ mergeSlice ∘ prune ∘ step` at any dominating
    rank (the identity merge ignores the rank), for any `Decidable` oracle. -/
theorem single_finalComp_toPreSlice_identity (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) [Fintype Q]
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hpos : 0 < (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length) :
    (finalComp nba (MacroState.single poolSize c) x dec (identityMergeStrategy Q) 0).toPreSlice
      = normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice
          ((identityMergeStrategy Q).choose
            (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice
            (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).domRank
            (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).green
            (by simpa only [normalize_length] using hpos))) := by
  rw [single_finalComp_toPreSlice]
  by_cases hm : 0 < (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice.length
  · have h1 : mergeSlice (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice
          ((identityMergeStrategy Q).choose
            (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice
            (mK nba (MacroState.single poolSize c) x dec)
            (mGreen nba (MacroState.single poolSize c) x dec) hm)
          = (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice :=
      identityMergeStrategy_mergeSlice _ _ _ hm
    rw [mergedSlices_pos nba (MacroState.single poolSize c) x dec (identityMergeStrategy Q) 0 hm,
      h1,
      show (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice
          = (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice from
        (single_mPruneOf_slice_green nba c x (dec := dec)).1,
      identityMergeStrategy_mergeSlice]
  · have hzero : (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length = 0 := by
      rw [← (single_mPruneOf_slice_green nba c x (dec := dec)).1]
      exact Nat.eq_zero_of_not_pos hm
    exact absurd hpos (by rw [hzero]; exact Nat.not_lt_zero 0)

/-- **Component equality from data** (same pool): arity, pointwise set equality
    and pointwise rank-value equality determine the component. -/
lemma component_eq_of_data {poolSize : ℕ} {c₁ c₂ : Component Q poolSize}
    (har : c₁.arity = c₂.arity)
    (hsets : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      c₁.sets ⟨j, h₁⟩ = c₂.sets ⟨j, h₂⟩)
    (hrank : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      (c₁.rank ⟨j, h₁⟩ : ℕ) = (c₂.rank ⟨j, h₂⟩ : ℕ)) :
    c₁ = c₂ := by
  obtain ⟨rt₁, hp₁, ne₁⟩ := c₁
  obtain ⟨rt₂, hp₂, ne₂⟩ := c₂
  have hrt : rt₁ = rt₂ := by
    cases rt₁
    cases rt₂
    simp only at har hsets hrank
    cases har
    congr 1
    · funext j; exact hsets j.1 j.2 j.2
    · funext j; exact Fin.ext (hrank j.1 j.2 j.2)
  subst hrt
  rfl

/-- Two components with the same data have the same `step` slice. -/
lemma step_eq_of_compData {poolSize : ℕ} {c₁ c₂ : Component Q poolSize}
    (har : c₁.arity = c₂.arity)
    (hsets : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      c₁.sets ⟨j, h₁⟩ = c₂.sets ⟨j, h₂⟩)
    (hrank : ∀ (j : ℕ) (h₁ : j < c₁.arity) (h₂ : j < c₂.arity),
      (c₁.rank ⟨j, h₁⟩ : ℕ) = (c₂.rank ⟨j, h₂⟩ : ℕ)) (x : Symbol) :
    LeanNbadet.Determinize.step nba c₁ x = LeanNbadet.Determinize.step nba c₂ x := by
  rw [component_eq_of_data har hsets hrank]

/-- The start component of the single setup: one set `nba.start` with rank 0. -/
def startComponent (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty) : Component Q 1 where
  arity := 1
  arity_pos := Nat.one_pos
  sets := fun _ => nba.start
  rank := fun _ => 0
  rank_injective := fun i j _ => Subsingleton.elim i j
  disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  nonempty := fun _ => hne

/-- **One-step shape: the modular single transition is again a single
    macro-state** with a `Component` built from the successor tuple. -/
lemma mTransition_single_eq_single (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hpos : 0 < (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length) :
    ∃ c' : Component Q
        (mPool nba (MacroState.single poolSize c) x dec (identityMergeStrategy Q)),
      mTransition nba (MacroState.single poolSize c) x dec (identityMergeStrategy Q)
          = MacroState.single
              (mPool nba (MacroState.single poolSize c) x dec (identityMergeStrategy Q)) c'
        ∧ MComponent.ofComponent c'
          = finalComp nba (MacroState.single poolSize c) x dec (identityMergeStrategy Q) 0 := by
  have hslice : (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice
      = (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice :=
    (single_mPruneOf_slice_green nba c x (dec := dec)).1
  have har : 0 < (finalComp nba (MacroState.single poolSize c) x dec
      (identityMergeStrategy Q) 0).arity := by
    change 0 < (mergedSlices nba (MacroState.single poolSize c) x dec
      (identityMergeStrategy Q) 0).length
    by_cases hm : 0 < (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice.length
    · rw [mergedSlices_pos nba (MacroState.single poolSize c) x dec
          (identityMergeStrategy Q) 0 hm, identityMergeStrategy_mergeSlice]
      exact hm
    · have hzero : (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length = 0 := by
        rw [← hslice]
        exact Nat.eq_zero_of_not_pos hm
      exact absurd hpos (by rw [hzero]; exact Nat.not_lt_zero 0)
  let c' : Component Q (mPool nba (MacroState.single poolSize c) x dec
      (identityMergeStrategy Q)) :=
    { arity := (finalComp nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q) 0).arity
      arity_pos := har
      sets := (finalComp nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q) 0).sets
      rank := (finalComp nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q) 0).rank
      rank_injective := (finalComp nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q) 0).rank_injective
      disjoint := (finalComp nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q) 0).disjoint
      nonempty := fun j => finalComp_sets_nonempty nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q) 0 j }
  have hcomp : MComponent.ofComponent c' = finalComp nba (MacroState.single poolSize c) x dec
      (identityMergeStrategy Q) 0 := rfl
  refine ⟨c', ?_, hcomp⟩
  have hbuf : (mStep nba (MacroState.single poolSize c) x).buffer = ∅ := by
    change nba.setImage (∅ : Set Q) x = ∅
    ext q
    simp [LTS.mem_setImage]
  have hWi : ∀ i : Fin (ModularSetup.single (Q := Q)).m,
      Relocate.Wi (ModularSetup.single (Q := Q))
        (mStep nba (MacroState.single poolSize c) x).comps i = ∅ := by
    intro i
    rw [Relocate.Wi]
    ext q
    simp [ModularSetup.single]
  have hbcirc : (mReloc nba (MacroState.single poolSize c) x).buffer = ∅ := by
    rw [MacroState.mReloc]
    change Relocate.Bcircle (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer = ∅
    rw [Relocate.Bcircle, hbuf]
    simp [hWi]
  apply MacroState.ext
  · rfl
  · exact heq_of_eq (by
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have := i.isLt
        simp [ModularSetup.single] at this ⊢
        omega
      subst hi
      exact hcomp.symm)
  · rw [show (mTransition nba (MacroState.single poolSize c) x dec
        (identityMergeStrategy Q)).buffer
        = (mReloc nba (MacroState.single poolSize c) x).buffer from rfl, hbcirc]
    rfl

lemma mTransition_single_eq_single_gen (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hpos : 0 < (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length) :
    ∃ c' : Component Q
        (mPool nba (MacroState.single poolSize c) x dec σs),
      mTransition nba (MacroState.single poolSize c) x dec σs
          = MacroState.single
              (mPool nba (MacroState.single poolSize c) x dec σs) c'
        ∧ MComponent.ofComponent c'
          = finalComp nba (MacroState.single poolSize c) x dec σs 0 := by
  have hslice : (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice
      = (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice :=
    (single_mPruneOf_slice_green nba c x (dec := dec)).1
  have har : 0 < (finalComp nba (MacroState.single poolSize c) x dec
      σs 0).arity := by
    change 0 < (mergedSlices nba (MacroState.single poolSize c) x dec
      σs 0).length
    by_cases hm : 0 < (mPruneOf nba (MacroState.single poolSize c) x dec 0).slice.length
    · rw [mergedSlices_pos nba (MacroState.single poolSize c) x dec σs 0 hm,
          mergeSlice_length]
      omega
    · have hzero : (prune (LeanNbadet.Determinize.step nba c x) (dec := dec)).slice.length = 0 := by
        rw [← hslice]
        exact Nat.eq_zero_of_not_pos hm
      exact absurd hpos (by rw [hzero]; exact Nat.not_lt_zero 0)
  let c' : Component Q (mPool nba (MacroState.single poolSize c) x dec
      σs) :=
    { arity := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).arity
      arity_pos := har
      sets := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).sets
      rank := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).rank
      rank_injective := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).rank_injective
      disjoint := (finalComp nba (MacroState.single poolSize c) x dec
        σs 0).disjoint
      nonempty := fun j => finalComp_sets_nonempty nba (MacroState.single poolSize c) x dec
        σs 0 j }
  have hcomp : MComponent.ofComponent c' = finalComp nba (MacroState.single poolSize c) x dec
      σs 0 := rfl
  refine ⟨c', ?_, hcomp⟩
  have hbuf : (mStep nba (MacroState.single poolSize c) x).buffer = ∅ := by
    change nba.setImage (∅ : Set Q) x = ∅
    ext q
    simp [LTS.mem_setImage]
  have hWi : ∀ i : Fin (ModularSetup.single (Q := Q)).m,
      Relocate.Wi (ModularSetup.single (Q := Q))
        (mStep nba (MacroState.single poolSize c) x).comps i = ∅ := by
    intro i
    rw [Relocate.Wi]
    ext q
    simp [ModularSetup.single]
  have hbcirc : (mReloc nba (MacroState.single poolSize c) x).buffer = ∅ := by
    rw [MacroState.mReloc]
    change Relocate.Bcircle (ModularSetup.single (Q := Q))
      (mStep nba (MacroState.single poolSize c) x).comps
      (mStep nba (MacroState.single poolSize c) x).buffer = ∅
    rw [Relocate.Bcircle, hbuf]
    simp [hWi]
  apply MacroState.ext
  · rfl
  · exact heq_of_eq (by
      funext i
      have hi : i = 0 := by
        apply Fin.ext
        have := i.isLt
        simp [ModularSetup.single] at this ⊢
        omega
      subst hi
      exact hcomp.symm)
  · rw [show (mTransition nba (MacroState.single poolSize c) x dec
        σs).buffer
        = (mReloc nba (MacroState.single poolSize c) x).buffer from rfl, hbcirc]
    rfl

/-- The **successor-is-base** bridge. -/
theorem single_finalComp_toPreSlice_base (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (σs : MergeStrategy Q)
    (hne : 0 < (prune (LeanNbadet.Determinize.step nba c x)).slice.length)
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    (finalComp nba (MacroState.single poolSize c) x dec σs 0).toPreSlice
      = normalize (mergeSlice (prune (LeanNbadet.Determinize.step nba c x)).slice
          (σs.choose (prune (LeanNbadet.Determinize.step nba c x)).slice
            (prune (LeanNbadet.Determinize.step nba c x)).domRank
            (prune (LeanNbadet.Determinize.step nba c x)).green hne)) := by
  rw [single_finalComp_toPreSlice, single_mergedSlices nba c x σs hne hnd]

/-- **The single-setup priority has the base priority's parity** (the
    acceptance-relevant statement): both are even exactly when the base
    dominating rank is green. -/
theorem single_mPrio_even_iff (nba : NA.Buchi Q Symbol) (c : Component Q poolSize)
    (x : Symbol) [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      < 2 * Fintype.card Q + 1) :
    Even (mPrio nba (MacroState.single poolSize c) x dec)
      ↔ (prune (LeanNbadet.Determinize.step nba c x)).domRank
          ∈ (prune (LeanNbadet.Determinize.step nba c x)).green := by
  have hk := single_mK nba c x (dec := dec) hnd
  have hgreen := single_mGreen nba c x (dec := dec)
  have heven : ∀ n : ℕ, Even (2 * n + 2) := fun n => ⟨n + 1, by omega⟩
  have hodd : ∀ n : ℕ, ¬ Even (2 * n + 1) := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    omega
  unfold mPrio
  rw [hk, hgreen]
  by_cases hg : (prune (LeanNbadet.Determinize.step nba c x)).domRank
      ∈ (prune (LeanNbadet.Determinize.step nba c x)).green
  · rw [ite_eq_left hg]
    exact ⟨fun _ => hg, fun _ => heven _⟩
  · rw [ite_eq_right hg]
    exact ⟨fun he => absurd he (hodd _), fun h => absurd h hg⟩

end SingleBridge

end MacroState

/-- An arity-one component's union is its first set. -/
lemma weak_mem_sets_zero_of_arity_one {poolSize : ℕ} (c : MComponent Q poolSize)
    (h1 : c.arity = 1) {q : Q} (hq : q ∈ c.Qt) :
    q ∈ c.sets ⟨0, by omega⟩ := by
  rw [MComponent.Qt] at hq
  simp only [Set.mem_iUnion] at hq
  obtain ⟨j, hj⟩ := hq
  have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
  simpa [hj0] using hj

/-- A slice of length at most two with an empty second entry has at most one
    nonempty entry. -/
lemma filter_nonempty_length_le_one_of_second_empty (ps : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h2 : ps.length ≤ 2)
    (hempty : ∀ (h1 : 1 < ps.length), ¬ (ps[1]'h1).s.Nonempty) :
    (ps.filter (·.s.Nonempty)).length ≤ 1 := by
  cases ps with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => by_cases ha : a.s.Nonempty <;> simp [ha]
    | cons b rest =>
      have hlen : rest.length = 0 := by
        have := h2
        simp only [List.length_cons] at this
        omega
      have hrest : rest = [] := List.length_eq_zero_iff.mp hlen
      rw [hrest] at *
      have hb : ¬ b.s.Nonempty := hempty (by simp)
      rw [List.filter_cons, List.filter_cons]
      simp only [hb, decide_false, Bool.false_eq_true, ite_false, List.filter_nil]
      split <;> simp

/-- A two-entry slice whose first entry is nonempty and whose second entry is
    empty with the smaller rank prunes to the singleton carrying the first set
    and the (consolidated) second rank. -/
lemma prunePairSlice (e0 e1 : PreEntry Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0 : e0.s.Nonempty) (h1 : ¬ e1.s.Nonempty) (hr : e1.r ≤ e0.r) :
    (prune [e0, e1]).slice = [(⟨e0.s, e1.r⟩ : PreEntry Q)] := by
  simp only [prune, pruneWalk, h0, h1, ↓reduceIte]
  have hmin : List.minD e0.r [e0.r, e1.r] = e1.r := by
    simp only [List.minD, List.foldl_cons, List.foldl_nil]
    by_cases h : e0.r ≤ e1.r
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
  rw [hmin]
  simp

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

end LeanNbadet.Determinize
