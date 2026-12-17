/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Determinize.Modular.RunTracking

/-!
# The modular good set on the `k`-cut (good-pieces, `det:1691–1710`)

The faithful completeness transfer applies `lem:dpa_to_nba` to the tuple
`t_{i,k}` carrying the important rank `k`.  This module starts the modular
good-pieces construction: the position of the rank-`k` set, the maximal
bad-path starting position below it (`goodLeftBoundary`), and the good set — the union
of the tuple's sets from just right of `goodLeftBoundary` up to the rank-`k` position.

Everything is stated for a fixed tuple `i` of the run at time `t`, i.e. on the
same-tuple sub-DAG restricted to the `k`-cut; cross-tuple edges are only used
for tracking.  No `S_new = ∅` assumption is made.

Thesis references: `det:1691–1710` (`good(i)`), `opt:285–320`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

open MacroState

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}

/-- The position of a rank-`k` set in the run's tuple `i` at time `t` (requires
    that such a position exists). -/
noncomputable def mRankIdx [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity :=
  Classical.choose hk

lemma mRankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    (((mRun nba σs dec (mInit nba σ) w t).comps i).rank
      (mRankIdx nba σ σs dec w t i k hk)).val = k :=
  Classical.choose_spec hk

/-- `mRankIdx` does not depend on the existence-witness proof (the rank-`k`
position is unique by rank injectivity). -/
lemma mRankIdx_eq_of_heq [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    mRankIdx nba σ σs dec w t i k hk1 = mRankIdx nba σ σs dec w t i k hk2 := by
  apply ((mRun nba σs dec (mInit nba σ) w t).comps i).rank_injective
  apply Fin.ext
  exact (mRankIdx_spec nba σ σs dec w t i k hk1).trans
    (mRankIdx_spec nba σ σs dec w t i k hk2).symm

/-- Candidate bad-left neighbours: positions below the rank-`k` set that start a
    bad path (`goodLeftBoundaryCandidates`, `det:1701`). -/
noncomputable def goodLeftBoundaryCandidates [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup
    Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) : Finset ℕ :=
  (Finset.range (((mRun nba σs dec (mInit nba σ) w t).comps i).arity)).filter
    (fun j => if j < ((mRankIdx nba σ σs dec w t i k hk : Fin _) : ℕ) then
        mBadFromSameN nba σ σs dec w t i j
      else false)

/-- The maximal bad-path starting position below the rank-`k` set (`goodLeftBoundary`,
    `det:1701–1703`). -/
noncomputable def goodLeftBoundary [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) : Option ℕ :=
  if h : (goodLeftBoundaryCandidates nba σ σs dec w t i k hk).Nonempty then
    some ((goodLeftBoundaryCandidates nba σ σs dec w t i k hk).max' h)
  else none

lemma goodLeftBoundary_spec [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l : ℕ}
    (hl : goodLeftBoundary nba σ σs dec w t i k hk = some l) :
    (goodLeftBoundaryCandidates nba σ σs dec w t i k hk).Nonempty
    ∧ l ∈ goodLeftBoundaryCandidates nba σ σs dec w t i k hk
    ∧ ∀ j ∈ goodLeftBoundaryCandidates nba σ σs dec w t i k hk, j ≤ l := by
  unfold goodLeftBoundary at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma goodLeftBoundary_lt [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l : ℕ}
    (hl : goodLeftBoundary nba σ σs dec w t i k hk = some l) :
    l < (mRankIdx nba σ σs dec w t i k hk : Fin _) := by
  have hmem := (goodLeftBoundary_spec nba σ σs dec w t i k hk hl).2.1
  rw [goodLeftBoundaryCandidates, Finset.mem_filter] at hmem
  by_cases hl' : l < ((mRankIdx nba σ σs dec w t i k hk : Fin _) : ℕ)
  · exact hl'
  · simp only [hl', Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

/-- The **good set** `good(t,i)` on the `k`-cut: the union of the tuple's sets
    from just right of the bad-left neighbour up to the rank-`k` set
    (`det:1704–1705`). -/
def mGoodSet [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) : Set Q :=
  {q | ∃ j : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (∀ l, goodLeftBoundary nba σ σs dec w t i k hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (mRankIdx nba σ σs dec w t i k hk : Fin _)
      ∧ q ∈ ((mRun nba σs dec (mInit nba σ) w t).comps i).sets j}

/-- `mGoodSet` is independent of the rank-`k` existence-witness proof. -/
lemma mGoodSet_congr_hk [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    mGoodSet nba σ σs dec w t i k hk1 = mGoodSet nba σ σs dec w t i k hk2 := by
  unfold mGoodSet
  rw [mRankIdx_eq_of_heq nba σ σs dec w t i k hk1 hk2]

/-- `goodLeftBoundary` is (the position of) a bad path: this is the modular
    `goodLeftBoundary_bad`, feeding the `left_no_entry` interval argument. -/
lemma goodLeftBoundary_bad [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l : ℕ}
    (hl : goodLeftBoundary nba σ σs dec w t i k hk = some l) :
    mBadFromSameN nba σ σs dec w t i l := by
  have hmem := (goodLeftBoundary_spec nba σ σs dec w t i k hk hl).2.1
  rw [goodLeftBoundaryCandidates, Finset.mem_filter] at hmem
  by_cases hlt : l < ((mRankIdx nba σ σs dec w t i k hk : Fin _) : ℕ)
  · have := hmem.2
    simp only [hlt] at this
    exact this
  · simp only [hlt, Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

lemma goodLeftBoundary_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l j : ℕ}
    (hl : goodLeftBoundary nba σ σs dec w t i k hk = some l)
    (hj : j ∈ goodLeftBoundaryCandidates nba σ σs dec w t i k hk) : j ≤ l :=
  (goodLeftBoundary_spec nba σ σs dec w t i k hk hl).2.2 j hj

/-- **Rank injectivity of a tuple's pruned slice:** two positions whose entries
    carry the same rank are equal.  This identifies the rank-`k` slot and is the
    base `prune_step_pos_eq_of_rank_eq` prerequisite, on the modular side. -/
lemma mPrunedSlice_rank_inj [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {a b : Fin (pruneTuple nba s x dec i).slice.length}
    (h : ((pruneTuple nba s x dec i).slice.get a).r
      = ((pruneTuple nba s x dec i).slice.get b).r) : a = b := by
  classical
  have hnod : ((pruneTuple nba s x dec i).slice.map (fun e : PreEntry Q => e.r)).Nodup := by
    simpa only [pruneTuple, MComponent.mPrune] using
      prune_ranks_nodup ((mReloc nba s x).comps i).toPreSlice
        (toPreSlice_ranks_nodup ((mReloc nba s x).comps i)) (dec := dec)
  have ha : a.val < ((pruneTuple nba s x dec i).slice.map (fun e : PreEntry Q => e.r)).length := by
    rw [List.length_map]; exact a.isLt
  have hb : b.val < ((pruneTuple nba s x dec i).slice.map (fun e : PreEntry Q => e.r)).length := by
    rw [List.length_map]; exact b.isLt
  by_contra hab
  have h' : ((pruneTuple nba s x dec i).slice.map (fun e : PreEntry Q => e.r))[a.val]'ha
      = ((pruneTuple nba s x dec i).slice.map (fun e : PreEntry Q => e.r))[b.val]'hb := by
    rw [List.getElem_map, List.getElem_map]
    rw [List.get_eq_getElem, List.get_eq_getElem] at h
    exact h
  exact pointwise_ne_of_nodup hnod a.val b.val ha hb (by omega) h'

/-- **Filtered-take strict monotonicity:** if `a < b ≤ l.length` and `l[a]` is
    non-empty, then `take b` has strictly more non-empty entries than `take a`. -/
lemma filter_take_length_lt {Q : Type*} [dec : ∀ s : Set Q, Decidable s.Nonempty]
    {l : List (PreEntry Q)} {a b : ℕ} (hab : a < b) (hb : b ≤ l.length)
    (hne : (l[a]'(lt_of_lt_of_le hab hb)).s.Nonempty) :
    ((l.take a).filter (fun e : PreEntry Q => @decide (e.s.Nonempty) (dec e.s))).length
      < ((l.take b).filter (fun e : PreEntry Q => @decide (e.s.Nonempty) (dec e.s))).length := by
  rw [show b = a + (b - a) from by omega, List.take_add, List.filter_append,
    List.length_append]
  have ha' : a < l.length := lt_of_lt_of_le hab hb
  have hdrop0 : (l.drop a)[0]'(by rw [List.length_drop]; omega) = l[a]'ha' := by
    rw [List.getElem_drop]; simp
  have hpos : 0 < (((l.drop a).take (b - a)).filter
      (fun e : PreEntry Q => @decide (e.s.Nonempty) (dec e.s))).length := by
    rw [List.length_pos_iff_exists_mem]
    refine ⟨l[a]'ha', ?_⟩
    refine List.mem_filter.mpr ⟨?_, decide_eq_true_iff.mpr hne⟩
    exact List.mem_take_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega, hdrop0⟩
  omega

/-- **Slot monotonicity of a pruned slice:** two non-empty entries at positions
    `a < b` land at pruned slots `ma < mb`. -/
lemma prune_slot_lt_of_lt [Fintype Q] (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj : ps.Pairwise (fun x y => Disjoint x.s y.s)) {a b ma mb : ℕ}
    (ha : a < ps.length) (hb : b < ps.length) (hab : a < b)
    (hne_a : (ps[a]'ha).s.Nonempty) (hne_b : (ps[b]'hb).s.Nonempty)
    (hma : ma < (prune ps).slice.length) (hmb : mb < (prune ps).slice.length)
    (hsa : ((prune ps).slice[ma]'hma).s = (ps[a]'ha).s)
    (hsb : ((prune ps).slice[mb]'hmb).s = (ps[b]'hb).s) : ma < mb := by
  rw [prune_slice_slot_eq_filter_count (dec := dec) ps hdisj a ha hne_a ma hma hsa,
    prune_slice_slot_eq_filter_count (dec := dec) ps hdisj b hb hne_b mb hmb hsb]
  exact filter_take_length_lt hab (le_of_lt hb) hne_a


/-- **Prune preserves a trailing nonempty entry** as the head of `sliceRev`
(no empty entries to its right can be absorbed into it), with its rank
unchanged. -/
lemma pruneWalk_append_singleton_head
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (front : PreSlice Q) (e : PreEntry Q) (hne : e.s.Nonempty)
    (held : Option (PreEntry Q)) (tr : List ℕ) (acc : PruneWalkResult Q) :
    (pruneWalk (front ++ [e]) held tr acc).sliceRev.head? = some ⟨e.s, e.r⟩ := by
  induction front generalizing held tr acc with
  | nil =>
    simp only [List.nil_append, pruneWalk]
    rw [ite_eq_left hne]
    cases held with
    | none => simp [List.minD]
    | some h => simp [List.minD]
  | cons hd tl ih =>
    rw [List.cons_append]
    simp only [pruneWalk]
    by_cases hhd : hd.s.Nonempty
    · rw [ite_eq_left hhd]
      cases held with
      | none => exact ih (some hd) [] _
      | some h => exact ih (some hd) [] _
    · rw [ite_eq_right hhd]
      exact ih held (hd.r :: tr) _

/-- **`List.getElem` congruence in the index** (the bound proofs are
propositions, so equal indices give the same element). -/
lemma getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  have h1 : l[i]? = some (l[i]'hi) := List.getElem?_eq_getElem hi
  have h2 : l[j]? = some (l[j]'hj) := List.getElem?_eq_getElem hj
  exact Option.some.inj (by rw [← h1, ← h2, h])

/-- **Non-strict slot monotonicity:** two non-empty entries at positions
    `a ≤ b` land at pruned slots `ma ≤ mb`. -/
lemma prune_slot_le_of_le [Fintype Q] (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj : ps.Pairwise (fun x y => Disjoint x.s y.s)) {a b ma mb : ℕ}
    (ha : a < ps.length) (hb : b < ps.length) (hab : a ≤ b)
    (hne_a : (ps[a]'ha).s.Nonempty) (hne_b : (ps[b]'hb).s.Nonempty)
    (hma : ma < (prune ps).slice.length) (hmb : mb < (prune ps).slice.length)
    (hsa : ((prune ps).slice[ma]'hma).s = (ps[a]'ha).s)
    (hsb : ((prune ps).slice[mb]'hmb).s = (ps[b]'hb).s) : ma ≤ mb := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · exact le_of_lt (prune_slot_lt_of_lt ps hdisj ha hb hlt hne_a hne_b hma hmb hsa hsb)
  · subst heq
    have h1 := prune_slice_slot_eq_filter_count ps hdisj a ha hne_a ma hma hsa
    have h2 := prune_slice_slot_eq_filter_count ps hdisj a hb hne_b mb hmb hsb
    omega

/-- **Modular step right-child rank:** the `MComponent.step` pre-slice entry at
    flat position `finProdFinEquiv (j, 1)` (the right child of position `j`)
    carries the inherited rank `(s.comps i).rank j`. -/
lemma mStep_rightChild_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length),
      (((mStep nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val]'h).r
        = ((s.comps i).rank j).val := by
  let p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (1 : Fin 2))
  have hp : p.val < ((mStep nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    exact p.isLt
  refine ⟨hp, ?_⟩
  rw [toPreSlice_getElem]
  change ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val = ((s.comps i).rank j).val
  have hsplit : (s.comps i).stepSplit p = (j, (1 : Fin 2)) := by
    simp only [MComponent.stepSplit, p]
    exact Equiv.symm_apply_apply _ _
  simp only [MComponent.stepRank, hsplit]
  simp

/-- **A rank below the merge threshold survives the merge with the same rank.**
    (`MergeSpec`-level, small terms: avoids the `runMacroState`/`pruneTuple` blow-up.) -/
lemma mergedEntry_rank_of_lt_k {Q : Type*} {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k) {v : ℕ} {sl : Fin ps.length}
    (hsl : (ps[sl]'sl.isLt).r = v) (hvk : v < k) :
    (mergedEntry ps σ ⟨σ.grp sl, by have := σ.grp_le_grpMax sl; omega⟩).r = v := by
  obtain ⟨e, he_grp, he_r⟩ := mergedEntry_rank_mem σ
    ⟨σ.grp sl, by have := σ.grp_le_grpMax sl; omega⟩
  have hes : e = sl := Fin.ext (σ.lt_k_single sl (by rw [hsl]; exact hvk) e he_grp)
  rw [he_r, hes, hsl]

/-- **Modular step right-child set:** the `MComponent.step` pre-slice entry at
    flat position `finProdFinEquiv (j, 1)` is the right child of position `j`. -/
lemma mStep_rightChild_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length),
      (((mStep nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val]'h).s
        = MComponent.rightChild nba (s.comps i) j x := by
  let p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (1 : Fin 2))
  have hp : p.val < ((mStep nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    exact p.isLt
  refine ⟨hp, ?_⟩
  rw [toPreSlice_getElem]
  change (s.comps i).stepSet nba x p = MComponent.rightChild nba (s.comps i) j x
  have hsplit : (s.comps i).stepSplit p = (j, (1 : Fin 2)) := by
    simp only [MComponent.stepSplit, p]
    exact Equiv.symm_apply_apply _ _
  simp only [MComponent.stepSet, hsplit]
  simp

/-- **Pairwise-disjoint sets are injective on non-empty entries:** if a list's
    entries have pairwise disjoint sets and two non-empty entries have equal
    sets, then their ranks agree. -/
lemma pairwise_disjoint_set_rank {Q : Type*} {l : List (PreEntry Q)}
    (h : l.Pairwise (fun a b => Disjoint a.s b.s))
    {a b : PreEntry Q} (ha : a ∈ l) (hb : b ∈ l) (heq : a.s = b.s)
    (hne : a.s.Nonempty) : a.r = b.r := by
  obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
  by_cases hij : i = j
  · subst hij
    rw [show a = b from by rw [← hai, hbj]]
  · exfalso
    have hd : Disjoint (l[i]'hi).s (l[j]'hj).s := by
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp h) i j hi hj hlt
      · exact Disjoint.symm ((List.pairwise_iff_getElem.mp h) j i hj hi hgt)
    rw [hai, hbj] at hd
    obtain ⟨x, hx⟩ := hne
    exact (Set.disjoint_left.mp hd hx) (heq ▸ hx)

/-- **Modular step right-child facts at a fixed bound** (`set` + `rank`), stated
    with an arbitrary valid bound so it can be reused without proof-irrelevance
    rewrites. -/
lemma mStep_rightChild_get (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length) :
    (((mStep nba s x).comps i).toPreSlice.get ⟨_, h⟩).r = ((s.comps i).rank j).val
    ∧ (((mStep nba s x).comps i).toPreSlice.get ⟨_, h⟩).s
        = MComponent.rightChild nba (s.comps i) j x := by
  obtain ⟨h0, hr⟩ := mStep_rightChild_rank nba σ s x i j
  obtain ⟨h1, hs⟩ := mStep_rightChild_set nba σ s x i j
  exact ⟨by simpa [List.get_eq_getElem] using hr,
    by simpa [List.get_eq_getElem] using hs⟩

end LeanNbadet.Determinize
