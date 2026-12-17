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
public import LeanNbadet.Determinize.Modular.State

/-!
# Modular transition pre-slice and rank-shift layer

The list representation of modular components (`MComponent.toPreSlice`), the
global rank-shift facts behind `normalize`, rank/set provenance through
`prune`/`merge`, per-tuple rank lemmas, and small pre-slice/prune helpers.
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

/-- **`rankShift` is onto `0..length-1`** on a `Nodup` rank list: every value below
    the length occurs as `rankShift ranks r` for some `r ∈ ranks`. -/
lemma rankShift_surj {ranks : List ℕ} (hnodup : ranks.Nodup) :
    ∀ v < ranks.length, ∃ r ∈ ranks, rankShift ranks r = v := by
  intro v hv
  have hcard_ts : ranks.toFinset.card = ranks.length := List.toFinset_card_of_nodup hnodup
  have hinj : Set.InjOn (rankShift ranks) ↑ranks.toFinset := by
    intro a ha b hb h
    exact rankShift_inj_of_mem (by simpa using ha) (by simpa using hb) h
  have hcard_img : ((ranks.toFinset).image (rankShift ranks)).card = ranks.length := by
    rw [Finset.card_image_of_injOn hinj, hcard_ts]
  have hsub : (ranks.toFinset).image (rankShift ranks) ⊆ Finset.range ranks.length := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (rankShift_lt_length (by simpa using hr))
  have heq : (ranks.toFinset).image (rankShift ranks) = Finset.range ranks.length := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_range, hcard_img]
  have hmem : v ∈ (ranks.toFinset).image (rankShift ranks) := by
    rw [heq]; exact Finset.mem_range.mpr hv
  obtain ⟨r, hr, hrv⟩ := Finset.mem_image.mp hmem
  exact ⟨r, by simpa using hr, hrv⟩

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
    the scale in which the modular `profileAt` is tracked for the terminal-transfer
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

@[simp] lemma toRankTupleLocal_Qt (c : MComponent Q poolSize) :
    c.toRankTupleLocal.Qt = c.Qt := rfl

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
  have hj : j.val < σ.grpMax + 1 := Nat.lt_of_lt_of_eq j.isLt (mergeSlice_length σ)
  have hget : (mergeSlice ps σ).get j = mergedEntry ps σ ⟨j.val, hj⟩ := by
    rw [List.get_eq_getElem]
    exact mergeSlice_getElem σ ⟨j.val, hj⟩ j.isLt
  rw [hget]
  intro q hq
  simp only [mergedEntry, Set.mem_iUnion] at hq
  obtain ⟨i, hi⟩ := hq
  by_cases hg : σ.grp i = (j.val : ℕ)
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
  exact hab (h.getElem_inj.mp heq)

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
      from congrArg List.length
        (List.filter_map (f := fun e : PreEntry Q => e.r)
          (p := fun x : ℕ => decide (x < (ps[i]'hi).r))),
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

end LeanNbadet.Determinize
