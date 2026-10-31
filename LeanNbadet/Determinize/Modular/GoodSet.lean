/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RunDag
public import LeanNbadet.Determinize.Modular.Lineage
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
    bad path (`goodLeftCand`, `det:1701`). -/
noncomputable def mGoodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) : Finset ℕ :=
  (Finset.range (((mRun nba σs dec (mInit nba σ) w t).comps i).arity)).filter
    (fun j => if j < ((mRankIdx nba σ σs dec w t i k hk : Fin _) : ℕ) then
        mBadFromSameN nba σ σs dec w t i j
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

/-- `mGoodSet` is independent of the rank-`k` existence-witness proof. -/
lemma mGoodSet_congr_hk [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k) :
    mGoodSet nba σ σs dec w t i k hk1 = mGoodSet nba σ σs dec w t i k hk2 := by
  unfold mGoodSet
  rw [mRankIdx_eq_of_heq nba σ σs dec w t i k hk1 hk2]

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
    mBadFromSameN nba σ σs dec w t i l := by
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


/-- **Component ranks are dense/contiguous at every positive time:** for `n > 0`
and every `v < poolSize`, some component of the run has rank `v` (the
normalized ranks are exactly `0 … poolSize-1`).  This is the `mState`-level form
of `finalComp_ranks_globally_dense`, and underlies "ranks below the important
rank are all present". -/
lemma comps_rank_dense [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {n v : ℕ} (hn : 0 < n)
    (hv : v < (mState nba σ σs w n).poolSize) :
    ∃ (i : Fin σ.m) (j : Fin ((mState nba σ σs w n).comps i).arity),
      (((mState nba σ σs w n).comps i).rank j).val = v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv' : v < mPool nba (mState nba σ σs w m) (w m) (ambientDec Q) σs := by
    simpa only [mState, mRun_succ, mTransition] using hv
  obtain ⟨i, j, hj⟩ :=
    finalComp_ranks_globally_dense nba σ σs (ambientDec Q) (mState nba σ σs w m) (w m) hv'
  exact ⟨i, j, by simpa only [mState, mRun_succ, mTransition] using hj⟩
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

/-- **Modular step left-child rank:** the `MComponent.step` pre-slice entry at
    flat position `finProdFinEquiv (j, 0)` (the left child of position `j`)
    carries the fresh rank `poolSize + offset i + j`. -/
lemma mStep_leftChild_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length),
      (((mStep nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'h).r
        = s.poolSize + s.offset i + (j : ℕ) := by
  let p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (0 : Fin 2))
  have hp : p.val < ((mStep nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    exact p.isLt
  refine ⟨hp, ?_⟩
  rw [toPreSlice_getElem]
  change ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val
    = s.poolSize + s.offset i + (j : ℕ)
  have hsplit : (s.comps i).stepSplit p = (j, (0 : Fin 2)) := by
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

set_option maxHeartbeats 2000000 in
-- reason: temporary workaround for the large `mState`/`mPruneOf` terms; to be
-- removed by refactoring over a generic macro-state (see PLAN).
/-- **Frozen-zone density of `allRanks`** (see plan). -/
lemma allRanks_dense_below_k [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < k, v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs := by
  intro v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let s : MacroState Q σ := mState nba σ σs w (m + 1)
  let x : Symbol := w (m + 1)
  have hvp : v < s.poolSize := lt_of_lt_of_le hv hk_pool
  obtain ⟨i, j, hvj⟩ := finalComp_ranks_globally_dense nba σ σs (ambientDec Q)
    (mState nba σ σs w m) (w m) (v := v) (by
      simpa only [s, mState, mRun_succ, mTransition] using hvp)
  have hvj' : ((s.comps i).rank j).val = v := hvj
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let pp : Fin ((mStep nba s x).comps i).toPreSlice.length :=
    ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val, hstep⟩
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  have hr : v ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
    rw [mReloc_toPreSlice, List.map_append]
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get pp),
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
    show (F (((mStep nba s x).comps i).toPreSlice.get pp)).r = v
    change (((mStep nba s x).comps i).toPreSlice.get pp).r = v
    rw [List.get_eq_getElem, hrank]; exact hvj'
  have hvred : v ∉ (mPruneOf nba s x (ambientDec Q) i).red := by
    intro hred
    exact (hno v hv) (Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩))
  have hsl : v ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    not_red_mem_slice_of_rank nba σ s x (ambientDec Q) i hr hvred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  obtain ⟨sl, hsl_slice, hsl_e⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length := ⟨sl, hsl_slice⟩
  have hsl_r : ((mPruneOf nba s x (ambientDec Q) i).slice[sl]'hsl_slice).r = v := by
    rw [hsl_e]; exact her
  have hpos : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hpos
  have hvk : v < mK nba s x (ambientDec Q) := lt_of_lt_of_le hv hk_le
  have hmerged : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := slF) σg hsl_r hvk
  have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
  have hmm : v ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r) := by
    rw [hms]
    refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
    rw [mergeSlice_eq]
    exact List.mem_ofFn.mpr ⟨⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩, rfl⟩
  rw [allRanks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmm⟩

set_option maxHeartbeats 2000000 in
-- reason: temporary workaround for the large `mState` terms; refactor pending.
/-- **Fixed important rank:** under frozen-zone density, `rankShift(allRanks) k
    = k`, so the important rank `k` keeps its integer value across the step. -/
lemma rankShift_allRanks_eq_of_frozen [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ)
    (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hk_pool : k ≤ (mState nba σ σs w n).poolSize)
    (hno : ∀ v < k, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) k = k :=
  rankShift_allRanks_eq_of_density nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
    (allRanks_dense_below_k nba σ σs w n hn hk_le hk_pool hno)

/-- **The rank-`mK` merge group has rank `k`:** for `σ : MergeSpec ps k` and an
    entry `sl` of rank exactly `k`, the merged group at `grp sl` has rank `k`. -/
lemma mergedEntry_r_eq_of_grp {Q : Type*} {ps : PreSlice Q} {k : ℕ}
    (σ : MergeSpec ps k) {sl : Fin ps.length} (hsl : (ps[sl]'sl.isLt).r = k) :
    (mergedEntry ps σ ⟨σ.grp sl, Nat.lt_succ_of_le (σ.grp_le_grpMax sl)⟩).r = k := by
  have hle : (mergedEntry ps σ
      ⟨σ.grp sl, Nat.lt_succ_of_le (σ.grp_le_grpMax sl)⟩).r ≤ (ps[sl]'sl.isLt).r :=
    Nat.sInf_le ⟨sl, rfl, rfl⟩
  obtain ⟨e, he_grp, he_r⟩ := mergedEntry_rank_mem σ
    ⟨σ.grp sl, Nat.lt_succ_of_le (σ.grp_le_grpMax sl)⟩
  have he_ge : k ≤ (ps[e]'e.isLt).r := by
    by_contra hlt
    push Not at hlt
    have hsl_e : sl = e := Fin.ext (σ.lt_k_single e hlt sl he_grp.symm)
    rw [hsl_e] at hsl
    omega
  have he_le : (ps[e]'e.isLt).r ≤ k := by
    rw [hsl] at hle
    omega
  rw [he_r]
  exact le_antisymm he_le he_ge

/-- **Per-tuple dominating rank equals the global `mK`** when the important rank
    `k` is active in that tuple: `(mPruneOf … i).domRank = k`.  Needed to apply
    the base `consolidated_green_floor` chain per tuple. -/
lemma mPruneOf_domRank_eq_mK [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {k : ℕ} (hk : mK nba s x dec = k)
    (hact : k ∈ (mPruneOf nba s x dec i).green ∪ (mPruneOf nba s x dec i).red) :
    (mPruneOf nba s x dec i).domRank = k := by
  classical
  have hkA : k ∈ pruneA ((mReloc nba s x).comps i).toPreSlice (dec := dec) := by
    rw [mem_pruneA]; exact hact
  have hkEv : k ∈ mEvents nba s x dec := by
    rw [mEvents, Set.mem_union]
    rw [Set.mem_union] at hact
    rcases hact with hg | hr
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hr⟩)
  have hsi : mK nba s x dec = sInf (mEvents nba s x dec) := by
    unfold mK; rw [dite_eq_left (show (mEvents nba s x dec).Nonempty from ⟨k, hkEv⟩)]
  have hdom_le : (mPruneOf nba s x dec i).domRank ≤ k := by
    rw [show (mPruneOf nba s x dec i).domRank
        = (pruneA ((mReloc nba s x).comps i).toPreSlice (dec := dec)).minD
            (2 * Fintype.card Q + 1) from rfl]
    exact List.minD_le_of_mem _ _ _ hkA
  have hdom_ev : (mPruneOf nba s x dec i).domRank ∈ mEvents nba s x dec := by
    have hne : pruneA ((mReloc nba s x).comps i).toPreSlice (dec := dec) ≠ [] :=
      fun hnil => by rw [hnil] at hkA; simp at hkA
    have hmemA : (mPruneOf nba s x dec i).domRank
        ∈ pruneA ((mReloc nba s x).comps i).toPreSlice (dec := dec) := by
      rw [show (mPruneOf nba s x dec i).domRank
          = (pruneA ((mReloc nba s x).comps i).toPreSlice (dec := dec)).minD
              (2 * Fintype.card Q + 1) from rfl]
      exact minD_mem_of_ne_nil hne
    have hmemU := (mem_pruneA _ _).mp hmemA
    rw [mEvents, Set.mem_union]
    rw [Set.mem_union] at hmemU
    rcases hmemU with hg | hr
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, hg⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hr⟩)
  have hk_le : k ≤ (mPruneOf nba s x dec i).domRank := by
    rw [← hk, hsi]
    exact Nat.sInf_le hdom_ev
  exact le_antisymm hdom_le hk_le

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
