/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Determinize.Modular.TerminalRegime
public import LeanNbadet.Determinize.Modular.GlobalProfileMono

/-!
# The modular good set on the `k`-cut (good-pieces, `det:1691–1710`)

The faithful completeness transfer applies `lem:dpa_to_nba` to the tuple
`t_{i,k}` carrying the important rank `k`.  This module starts the modular
good-pieces construction: the position of the rank-`k` set, the maximal
bad-path starting position below it (`goodLeft`), and the good set — the union
of the tuple's sets from just right of `goodLeft` up to the rank-`k` position.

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

/-- Candidate bad-left neighbours: positions below the rank-`k` set that start a
    bad path (`goodLeftCand`, `det:1701`). -/
noncomputable def mGoodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) : Finset ℕ :=
  (Finset.range (((mRun nba σs dec (mInit nba σ) w t).comps i).arity)).filter
    (fun j => if hj : j < ((mRankIdx nba σ σs dec w t i k hk : Fin _) : ℕ) then
        mBadFrom nba σ σs dec w t i
          ⟨j, by have := (mRankIdx nba σ σs dec w t i k hk).isLt; omega⟩
      else false)

/-- The maximal bad-path starting position below the rank-`k` set (`goodLeft`,
    `det:1701–1703`). -/
noncomputable def mGoodLeft [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) : Option ℕ :=
  if h : (mGoodLeftCand nba σ σs dec w t i k hk).Nonempty then
    some ((mGoodLeftCand nba σ σs dec w t i k hk).max' h)
  else none

lemma mGoodLeft_spec [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l : ℕ}
    (hl : mGoodLeft nba σ σs dec w t i k hk = some l) :
    (mGoodLeftCand nba σ σs dec w t i k hk).Nonempty
    ∧ l ∈ mGoodLeftCand nba σ σs dec w t i k hk
    ∧ ∀ j ∈ mGoodLeftCand nba σ σs dec w t i k hk, j ≤ l := by
  unfold mGoodLeft at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma mGoodLeft_lt [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l : ℕ}
    (hl : mGoodLeft nba σ σs dec w t i k hk = some l) :
    l < (mRankIdx nba σ σs dec w t i k hk : Fin _) := by
  have hmem := (mGoodLeft_spec nba σ σs dec w t i k hk hl).2.1
  rw [mGoodLeftCand, Finset.mem_filter] at hmem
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
      (∀ l, mGoodLeft nba σ σs dec w t i k hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (mRankIdx nba σ σs dec w t i k hk : Fin _)
      ∧ q ∈ ((mRun nba σs dec (mInit nba σ) w t).comps i).sets j}

/-- The good set is non-empty: it contains the rank-`k` set. -/
lemma mGoodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k)
    (hne : ∀ j, (((mRun nba σs dec (mInit nba σ) w t).comps i).sets j).Nonempty) :
    (mGoodSet nba σ σs dec w t i k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (mRankIdx nba σ σs dec w t i k hk)
  exact ⟨q, mRankIdx nba σ σs dec w t i k hk,
    fun l hl => mGoodLeft_lt nba σ σs dec w t i k hk hl, le_rfl, hq⟩

/-- **The `good_pred` split (run-lineage restriction):** a state of the
    successor component's set either has a **same-tuple** predecessor in `i₂`
    (the in-`prt` lineage case, where the rank argument applies) or it is an
    **entrant** from a different tuple (a `S_new`-style lineage restart, with
    predecessor in `i₁ ≠ i₂`). -/
lemma pred_split [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (i2 : Fin σ.m) (j' : Fin (finalComp nba s x dec σs i2).arity) {q : Q}
    (hq : q ∈ (finalComp nba s x dec σs i2).sets j') :
    (∃ p : Fin (s.comps i2).arity, q ∈ (s.comps i2).reducedSucc nba p x)
    ∨ (∃ (i1 : Fin σ.m), i1 ≠ i2 ∧
        ∃ p : Fin (s.comps i1).arity, q ∈ (s.comps i1).reducedSucc nba p x) := by
  obtain ⟨i1, p, hp⟩ :=
    mem_reducedSucc_of_mem_finalComp nba σ σs dec s x hbuffer i2 j' hq
  by_cases h : i1 = i2
  · subst h; exact Or.inl ⟨p, hp⟩
  · exact Or.inr ⟨i1, h, p, hp⟩

/-- `mGoodLeft` is (the position of) a bad path: this is the modular
    `goodLeft_bad`, feeding the `left_no_entry` interval argument. -/
lemma mGoodLeft_bad [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l : ℕ}
    (hl : mGoodLeft nba σ σs dec w t i k hk = some l) :
    mBadFrom nba σ σs dec w t i
      ⟨l, lt_trans (mGoodLeft_lt nba σ σs dec w t i k hk hl)
        (mRankIdx nba σ σs dec w t i k hk).isLt⟩ := by
  have hmem := (mGoodLeft_spec nba σ σs dec w t i k hk hl).2.1
  rw [mGoodLeftCand, Finset.mem_filter] at hmem
  by_cases hlt : l < ((mRankIdx nba σ σs dec w t i k hk : Fin _) : ℕ)
  · have := hmem.2
    simp only [hlt] at this
    exact this
  · simp only [hlt, Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

lemma mGoodLeft_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) {l j : ℕ}
    (hl : mGoodLeft nba σ σs dec w t i k hk = some l)
    (hj : j ∈ mGoodLeftCand nba σ σs dec w t i k hk) : j ≤ l :=
  (mGoodLeft_spec nba σ σs dec w t i k hk hl).2.2 j hj

/-- **Rank injectivity of a tuple's pruned slice:** two positions whose entries
    carry the same rank are equal.  This identifies the rank-`k` slot and is the
    base `prune_step_pos_eq_of_rank_eq` prerequisite, on the modular side. -/
lemma mPrunedSlice_rank_inj [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {a b : Fin (mPruneOf nba s x dec i).slice.length}
    (h : ((mPruneOf nba s x dec i).slice.get a).r
      = ((mPruneOf nba s x dec i).slice.get b).r) : a = b := by
  classical
  have hnod : ((mPruneOf nba s x dec i).slice.map (fun e : PreEntry Q => e.r)).Nodup := by
    simpa only [mPruneOf, MComponent.mPrune] using
      prune_ranks_nodup ((mReloc nba s x).comps i).toPreSlice
        (toPreSlice_ranks_nodup ((mReloc nba s x).comps i)) (dec := dec)
  have ha : a.val < ((mPruneOf nba s x dec i).slice.map (fun e : PreEntry Q => e.r)).length := by
    rw [List.length_map]; exact a.isLt
  have hb : b.val < ((mPruneOf nba s x dec i).slice.map (fun e : PreEntry Q => e.r)).length := by
    rw [List.length_map]; exact b.isLt
  by_contra hab
  have h' : ((mPruneOf nba s x dec i).slice.map (fun e : PreEntry Q => e.r))[a.val]'ha
      = ((mPruneOf nba s x dec i).slice.map (fun e : PreEntry Q => e.r))[b.val]'hb := by
    rw [List.getElem_map, List.getElem_map]
    rw [List.get_eq_getElem, List.get_eq_getElem] at h
    exact h
  exact pointwise_ne_of_nodup hnod a.val b.val ha hb (by omega) h'

/-- **`nextComp_sets_mem` (global form, existence):** a state of a merged group
    of the pruned slice is a state of the corresponding successor component set
    (`finalComp`).  This is the modular base brick for `nextComp_sets_mem`. -/
lemma mem_finalComp_of_mem_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (g : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm) g).s) :
    ∃ j' : Fin (finalComp nba s x dec σs i).arity,
      q ∈ (finalComp nba s x dec σs i).sets j' := by
  have hms := mergedSlices_pos nba s x dec σs i hm
  have har : (finalComp nba s x dec σs i).arity
      = (mergeSlice (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm)).length := by
    rw [show (finalComp nba s x dec σs i).arity
        = (mergedSlices nba s x dec σs i).length from rfl, hms]
  have hg : (g : ℕ) < (finalComp nba s x dec σs i).arity := by
    rw [har, mergeSlice_length]; exact g.isLt
  refine ⟨⟨g, hg⟩, ?_⟩
  change q ∈ ((mergedSlices nba s x dec σs i).get ⟨(g : ℕ), hg⟩).s
  rw [List.get_eq_getElem]
  rw [getElem_congr_coll (i := (g : ℕ)) hms]
  rw [mergeSlice_getElem]
  exact hq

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


/-- **The successor ranks are globally dense:** `finalComp`'s ranks, over all
    tuples, are exactly `0..poolSize-1` (since `finalComp.rank = rankShift
    allRanks` is a bijection and `rank_disjoint` keeps them distinct). -/
lemma finalComp_ranks_globally_dense [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    {v : ℕ} (hv : v < mPool nba s x dec σs) :
    ∃ (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity),
      ((finalComp nba s x dec σs i).rank j).val = v := by
  classical
  have hnod : (allRanks nba s x dec σs).Nodup := allRanks_nodup nba s x dec σs
  obtain ⟨r, hr, hrv⟩ := rankShift_surj hnod v hv
  rw [allRanks, List.mem_flatten] at hr
  obtain ⟨l, hl, hrl⟩ := hr
  rw [List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rw [List.mem_map] at hrl
  obtain ⟨e, he, her⟩ := hrl
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, ⟨j, hj⟩, ?_⟩
  change rankShift (allRanks nba s x dec σs)
    ((mergedSlices nba s x dec σs i).get ⟨j, hj⟩).r = v
  rw [List.get_eq_getElem, hje, her]
  exact hrv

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
    (`MergeSpec`-level, small terms: avoids the `mState`/`mPruneOf` blow-up.) -/
lemma mergedEntry_rank_of_lt_k {Q : Type*} {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k) {v : ℕ} {sl : Fin ps.length}
    (hsl : (ps[sl]'sl.isLt).r = v) (hvk : v < k) :
    (mergedEntry ps σ ⟨σ.grp sl, by have := σ.grp_le_grpMax sl; omega⟩).r = v := by
  obtain ⟨e, he_grp, he_r⟩ := mergedEntry_rank_mem σ
    ⟨σ.grp sl, by have := σ.grp_le_grpMax sl; omega⟩
  have hes : e = sl := Fin.ext (σ.lt_k_single sl (by rw [hsl]; exact hvk) e he_grp)
  rw [he_r, hes, hsl]

end LeanNbadet.Determinize
