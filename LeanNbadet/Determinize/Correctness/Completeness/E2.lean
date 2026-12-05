/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E1
public import LeanNbadet.Determinize.Correctness.Soundness.RoomBound

/-!
# completeness E2 — `good(i)`, the interval argument and the regime
(det:1691–1913)

## Contents
- The rank-`k` set exists at every time (`preSliceToComponentNormalize_rank_surjective`,
  `rank_exists`, `rankIdx_spec`).
- `BadFrom`, `goodLeft` and `goodSet` (the maximal bad-path prefix and
  `good(i)`).
- The transition regime `Regime` and its rank-tracking machinery
  (`domRank_mem_green_or_red_of_nonempty`, `kSlot_spec`, `leftBound_spec`,
  `slice_rank_source_span`, `frozen_all_below`, ...).
- The shared run segments `RunSeg`/`RunSegAcc` and the leaf fact
  `k_not_green_of_rightChild_nonempty`, used by both the base and σ finales.
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## E2 — `good(i)` and the interval argument (det:1691–1913)

The rank-k set exists at every time `i ≥ i₀`; `good(i)` is the union of the
nodes from the maximal bad-path starting index up to the rank-k set. -/

/-- **Rank surjectivity for `preSliceToComponentNormalize` outputs:** the
    dense normalized ranks hit every value below the arity. -/
lemma preSliceToComponentNormalize_rank_surjective (ps : PreSlice Q)
    (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s)
    {k : ℕ} (hk : k < (preSliceToComponentNormalize ps hpos hne hdj).arity) :
    ∃ j : Fin (preSliceToComponentNormalize ps hpos hne hdj).arity,
      ((preSliceToComponentNormalize ps hpos hne hdj).rank j : ℕ) = k := by
  have hk' : k < (normalize ps).length := hk
  obtain ⟨j, hj, hjr⟩ := normalize_rank_surjective ps k (by rw [← normalize_length]; exact hk')
  refine ⟨⟨j, ?_⟩, ?_⟩
  · change j < (normalize ps).length
    rw [normalize_length]
    exact hj
  · have hj' : j < (normalize ps).length := by rw [normalize_length]; exact hj
    change (((normalize ps).get ⟨j, hj'⟩).r) = k
    rw [List.get_eq_getElem]
    exact hjr

/-- One pipeline step at the macro-state level. -/
lemma pipeSeq_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ) :
    pipeSeq nba hne htotal w (i + 1)
      = macroTransition nba (pipeSeq nba hne htotal w i) (w i)
          (identityMergeStrategy Q)
          (htrans_of_total nba htotal w i (pipeSeq nba hne htotal w i)) := by
  change macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne) w
      (htrans_of_total nba htotal w) (i + 1)
    = macroTransition nba (macroStateSeqσ nba (identityMergeStrategy Q)
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i)
        (w i) (identityMergeStrategy Q)
        (htrans_of_total nba htotal w i (macroStateSeqσ nba (identityMergeStrategy Q)
          (initialMacroState nba hne) w (htrans_of_total nba htotal w) i))
  rw [macroStateSeqσ_succ]

/-- The component of the `(i+1)`-th macro state is the `msComponentTransition`
    output (the identity-strategy transition). -/
lemma pipeSeq_comp_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i : ℕ) :
    (pipeSeq nba hne htotal w (i + 1)).comp
      = msComponentTransition nba ((pipeSeq nba hne htotal w i).comp) (w i)
          (identityMergeStrategy Q)
          (htrans_of_total nba htotal w i ((pipeSeq nba hne htotal w i))) := by
  cases pipeSeq_succ nba hne htotal w i
  rfl

/-- Rank surjectivity for `msComponentTransition` outputs (the macro-state
    transitions): dense ranks hit every value below the arity. -/
lemma msComponentTransition_rank_surjective [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length)
    {k : ℕ} (hk : k < (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity) :
    ∃ j : Fin (msComponentTransition nba c x (identityMergeStrategy Q) hpos).arity,
      ((msComponentTransition nba c x (identityMergeStrategy Q) hpos).rank j : ℕ) = k := by
  unfold msComponentTransition preSliceToComponentNormalize preSliceToComponent
  exact preSliceToComponentNormalize_rank_surjective _ _ _ _ hk

/-- **The rank-`k` set exists at time `i ≥ 1` whenever `k` is below the
    arity** (the macro-state ranks are dense). -/
lemma rank_exists [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {i k : ℕ} (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    ∃ j : Fin (pipeSeq nba hne htotal w i).comp.arity,
      ((pipeSeq nba hne htotal w i).comp.rank j : ℕ) = k := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [pipeSeq_comp_succ nba hne htotal w i']
  exact msComponentTransition_rank_surjective nba ((pipeSeq nba hne htotal w i').comp) (w i') _ hk

/-- The index of the rank-`k` set at time `i` (det:1697). -/
noncomputable def rankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    Fin (pipeSeq nba hne htotal w i).comp.arity :=
  Classical.choose (rank_exists nba hne htotal w hi hk)

lemma rankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    ((pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hk) : ℕ)
      = k :=
  Classical.choose_spec (rank_exists nba hne htotal w hi hk)

/-- An infinite unmarked run-DAG path starting at `(i, j)` (det:1701–1702). -/
def BadFrom [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (i j : ℕ) : Prop :=
  ∃ (p : ℕ → ℕ) (hp : ∀ t, p t < (pipeSeq nba hne htotal w (i + t)).comp.arity),
    p 0 = j
    ∧ (∀ t, dagEdge nba hne htotal w (i + t) ⟨p t, hp t⟩ ⟨p (t + 1), hp (t + 1)⟩)
    ∧ (∀ t, ¬ dagMarked nba hne htotal w (i + t) ⟨p t, hp t⟩ ⟨p (t + 1), hp (t + 1)⟩)

/-- The candidate set for the bad left neighbour: indices below `r_i` that
    start a bad path (det:1701). -/
noncomputable def goodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) : Finset ℕ :=
  (Finset.range ((rankIdx nba hne htotal w k i hi hk : Fin _) : ℕ)).filter
    (fun j => BadFrom nba hne htotal w i j)

/-- The bad left neighbour `l_i`: the maximal bad-path starting index below
    `r_i`, or `none` if no such index exists (det:1701–1703). -/
noncomputable def goodLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) : Option ℕ :=
  if h : (goodLeftCand nba hne htotal w k i hi hk).Nonempty then
    some ((goodLeftCand nba hne htotal w k i hi hk).max' h)
  else none

lemma goodLeft_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l) :
    (goodLeftCand nba hne htotal w k i hi hk).Nonempty
    ∧ l ∈ goodLeftCand nba hne htotal w k i hi hk
    ∧ ∀ j ∈ goodLeftCand nba hne htotal w k i hi hk, j ≤ l := by
  unfold goodLeft at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma goodLeft_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l j : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l)
    (hj : j ∈ goodLeftCand nba hne htotal w k i hi hk) :
    j ≤ l :=
  (goodLeft_spec nba hne htotal w k i hi hk hl).2.2 j hj

lemma goodLeft_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l) :
    l < (rankIdx nba hne htotal w k i hi hk : Fin _) := by
  have hmem := (goodLeft_spec nba hne htotal w k i hi hk hl).2.1
  rw [goodLeftCand, Finset.mem_filter, Finset.mem_range] at hmem
  exact hmem.1

lemma goodLeft_bad [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) {l : ℕ}
    (hl : goodLeft nba hne htotal w k i hi hk = some l) :
    BadFrom nba hne htotal w i l := by
  have hmem := (goodLeft_spec nba hne htotal w k i hi hk hl).2.1
  rw [goodLeftCand, Finset.mem_filter] at hmem
  exact hmem.2

lemma goodLeft_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    goodLeft nba hne htotal w k i hi hk = none
      ↔ goodLeftCand nba hne htotal w k i hi hk = ∅ := by
  unfold goodLeft
  by_cases h : (goodLeftCand nba hne htotal w k i hi hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

/-- `good(i)`: the union of the sets from just right of the bad left
    neighbour up to the rank-k set (det:1704–1705). -/
def goodSet [Fintype Q] (nba : NA.Buchi Q Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) : Set Q :=
  {q | ∃ j : Fin (pipeSeq nba hne htotal w i).comp.arity,
      (∀ l, goodLeft nba hne htotal w k i hi hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (rankIdx nba hne htotal w k i hi hk : Fin _)
      ∧ q ∈ (pipeSeq nba hne htotal w i).comp.sets j}

/-- (a) `good(i)` is nonempty — it contains the rank-k set (lem:goodpieces, det:1851). -/
lemma goodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i : ℕ) (hi : 1 ≤ i)
    (hk : k < (pipeSeq nba hne htotal w i).comp.arity) :
    (goodSet nba hne htotal w k i hi hk).Nonempty := by
  obtain ⟨q, hq⟩ := ((pipeSeq nba hne htotal w i).comp).nonempty
    (rankIdx nba hne htotal w k i hi hk)
  refine ⟨q, rankIdx nba hne htotal w k i hi hk, ?_, le_rfl, hq⟩
  intro l hl
  exact goodLeft_lt nba hne htotal w k i hi hk hl

/-! ## E2 — the transition regime (after `i₀`)

The hypotheses extracted in E0, bundled: the rank-`k` set exists from `i₀`
on, no rank `< k` is ever active again, and `k` is never red. -/

/-- The eventual regime of the dominating events along an accepting run:
    the rank-`k` set exists from `i₀` on, no rank `< k` is ever active again,
    and `k` is never red (E2). -/
structure Regime [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) (k i₀ : ℕ) : Prop where
  /-- `i₀` is positive (the macro-state structure lemma needs `i ≥ 1`). -/
  hi₀ : 1 ≤ i₀
  /-- the rank-`k` set exists at every time `i ≥ i₀`. -/
  hlt : ∀ i ≥ i₀, k < (pipeSeq nba hne htotal w i).comp.arity
  /-- a fixed bound on `k`. -/
  hk_card : k < Fintype.card Q
  /-- no rank `< k` is active at any transition `i ≥ i₀`. -/
  hno_small : ∀ i ≥ i₀, ∀ r, r < k →
    r ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green
      ∪ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red
  /-- `k` is never red at any transition `i ≥ i₀`. -/
  hk_nred : ∀ i ≥ i₀,
    k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red
  /-- `k` is infinitely often green (the acceptance witness). -/
  hgreen : ∃ᶠ i in atTop,
    k ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).green

/-- **The dominating rank is active if any rank is** (from a disjunction
    witness). -/
lemma domRank_mem_green_or_red_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : ∃ r, r ∈ (prune ps).green ∪ (prune ps).red) :
    (prune ps).domRank ∈ (prune ps).green ∪ (prune ps).red := by
  obtain ⟨r, hr⟩ := h
  rw [← mem_pruneA] at hr
  rw [← mem_pruneA, prune_domRank']
  exact minD_mem_of_ne_nil (fun hnil => by rw [hnil] at hr; simp at hr)

/-- With no active rank at all, the dominating rank is the `A = ∅` default. -/
lemma domRank_eq_default_of_no_active (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : ∀ r, r ∉ (prune ps).green ∪ (prune ps).red) :
    (prune ps).domRank = 2 * Fintype.card Q + 1 := by
  have hnil : pruneA ps = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro r hr
    exact h r ((mem_pruneA ps r).mp hr)
  rw [prune_domRank', hnil]
  rfl

/-- **The dominating rank is at least `k`** when no rank `< k` is active. -/
lemma le_domRank_of_not_active_below (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {k : ℕ} (hno : ∀ r, r < k → r ∉ (prune ps).green ∪ (prune ps).red)
    (hdef : k < 2 * Fintype.card Q + 1) :
    k ≤ (prune ps).domRank := by
  by_cases h : ∃ r, r ∈ (prune ps).green ∪ (prune ps).red
  · by_contra hlt
    exact hno _ (lt_of_not_ge hlt) (domRank_mem_green_or_red_of_nonempty ps h)
  · rw [domRank_eq_default_of_no_active ps (fun r => by
      by_contra hr
      exact h ⟨r, hr⟩)]
    omega

/-- **The rank-`k` set is never merged rightward** (det:1866–1870): at a
    transition with dominating rank `k' ≥ k` and no rank `< k` active, the
    merged group of the rank-`k` entry has no member at a larger position. -/
lemma MergeSpec.grp_lt_of_right {ps : PreSlice Q} {k' : ℕ} (σ : MergeSpec ps k')
    {k : ℕ} (hk_le : k ≤ k') {p : Fin ps.length}
    (hp : (ps[p]'p.isLt).r = k) :
    ∀ j : Fin ps.length, (p : ℕ) < (j : ℕ) → σ.grp p < σ.grp j := by
  intro j hpj
  have hne : σ.grp j ≠ σ.grp p := by
    by_cases hkk : k = k'
    · subst hkk
      exact σ.eq_k_right p hp j hpj
    · have hlt : k < k' := lt_of_le_of_ne hk_le hkk
      intro heq
      have hsingle := σ.lt_k_single p (by rw [hp]; exact hlt) j heq
      omega
  have hmono := σ.mono p j (le_of_lt hpj)
  omega

/-- **The rank-`k` right child is in the step pre-slice** (the k-set's
    lineage marker). -/
lemma rightChild_k_mem_step [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity) :
    (⟨rightChild nba ((pipeSeq nba hne htotal w i).comp)
        (rankIdx nba hne htotal w k i hi hklt) (w i), k⟩ : PreEntry Q)
      ∈ step nba ((pipeSeq nba hne htotal w i).comp) (w i) := by
  have hb : 2 * ((rankIdx nba hne htotal w k i hi hklt : Fin _) : ℕ) + 1
      < (step nba ((pipeSeq nba hne htotal w i).comp) (w i)).length := by
    rw [step_length]
    have := (rankIdx nba hne htotal w k i hi hklt).isLt
    omega
  have hentry : (⟨rightChild nba ((pipeSeq nba hne htotal w i).comp)
        (rankIdx nba hne htotal w k i hi hklt) (w i), k⟩ : PreEntry Q)
      = (step nba ((pipeSeq nba hne htotal w i).comp) (w i))[
          2 * ((rankIdx nba hne htotal w k i hi hklt : Fin _) : ℕ) + 1]'hb := by
    rw [step_entry_rightChild nba ((pipeSeq nba hne htotal w i).comp) (w i)
      (rankIdx nba hne htotal w k i hi hklt) hb]
    exact congrArg (fun r => (⟨rightChild nba ((pipeSeq nba hne htotal w i).comp)
      (rankIdx nba hne htotal w k i hi hklt) (w i), r⟩ : PreEntry Q))
      (rankIdx_spec nba hne htotal w k i hi hklt).symm
  rw [hentry]
  exact List.getElem_mem hb

/-- `k` occurs among the step's ranks. -/
lemma k_mem_imgAlphaHat [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity) :
    k ∈ (pruneWalk (step nba ((pipeSeq nba hne htotal w i).comp) (w i))
      none [] ⟨[], [], []⟩).imgAlphaHat :=
  imgAlphaHat_mem_of_mem _ _ (rightChild_k_mem_step nba hne htotal w hi hklt)

/-- `k` survives the prune whenever it is not red. -/
lemma k_mem_pruned [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    ∃ e ∈ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice, e.r = k := by
  by_contra hcon
  apply hnred
  simp only [prune] at hcon ⊢
  rw [Set.mem_ofPred_eq, List.mem_filter]
  refine ⟨k_mem_imgAlphaHat nba hne htotal w hi hklt, ?_⟩
  rw [decide_eq_true_iff]
  intro hmemT
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmemT
  exact hcon (by
    have : e ∈ (pruneWalk (step nba ((pipeSeq nba hne htotal w i).comp) (w i))
        none [] ⟨[], [], []⟩).sliceRev.reverse := he
    exact ⟨e, this, her⟩)

/-- The pruned position of the rank-`k` entry exists (whenever `k` is not
    red). -/
lemma kSlot_exists [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    ∃ p : Fin ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice).length,
      ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.get p).r = k := by
  obtain ⟨e, he, her⟩ := k_mem_pruned nba hne htotal w hi hklt hnred
  obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨p, hp⟩, ?_⟩
  rw [List.get_eq_getElem, hpe]
  exact her

/-- The pruned position of the rank-`k` set (the slot that carries the
    lineage through `prune`). -/
noncomputable def kSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    Fin ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice).length :=
  Classical.choose (kSlot_exists nba hne htotal w hi hklt hnred)

lemma kSlot_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    (hnred : k ∉ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).red) :
    ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.get
      (kSlot nba hne htotal w hi hklt hnred)).r = k :=
  Classical.choose_spec (kSlot_exists nba hne htotal w hi hklt hnred)

/-- **The left subtree boundary of the rank-`k` set has rank `< k`** (the
    thesis's `lsibling` fact, det:1880–1885): positions strictly left of the
    k-set can only share the boundary if their rank is `≤ k`, and ranks are
    distinct. -/
lemma leftBound_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    {j : Fin (pipeSeq nba hne htotal w i).comp.arity}
    (hj : (pipeSeq nba hne htotal w i).comp.leftBound
      (rankIdx nba hne htotal w k i hi hklt) = some j) :
    (j : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) ∧
    (pipeSeq nba hne htotal w i).comp.rank j ≤
      (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) ∧
    ∀ k' : Fin (pipeSeq nba hne htotal w i).comp.arity,
      (j : ℕ) < (k' : ℕ) → (k' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) →
      (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) <
        (pipeSeq nba hne htotal w i).comp.rank k' := by
  unfold RankTuple.leftBound at hj
  by_cases h : ∃ j' : Fin (pipeSeq nba hne htotal w i).comp.arity,
      (j' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) ∧
      (pipeSeq nba hne htotal w i).comp.rank j' ≤
        (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) ∧
      ∀ k' : Fin (pipeSeq nba hne htotal w i).comp.arity,
        (j' : ℕ) < (k' : ℕ) → (k' : ℕ) < (rankIdx nba hne htotal w k i hi hklt : Fin _) →
        (pipeSeq nba hne htotal w i).comp.rank (rankIdx nba hne htotal w k i hi hklt) <
          (pipeSeq nba hne htotal w i).comp.rank k'
  · rw [dite_eq_left h] at hj
    rw [Option.some.injEq] at hj
    obtain hspec := h.choose_spec
    rwa [show h.choose = j from hj] at hspec
  · rw [dite_eq_right h] at hj
    simp at hj

lemma leftBound_rank_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i : ℕ} (hi : 1 ≤ i)
    (hklt : k < (pipeSeq nba hne htotal w i).comp.arity)
    {j : Fin (pipeSeq nba hne htotal w i).comp.arity}
    (hj : (pipeSeq nba hne htotal w i).comp.leftBound
      (rankIdx nba hne htotal w k i hi hklt) = some j) :
    ((pipeSeq nba hne htotal w i).comp.rank j : ℕ) < k := by
  obtain ⟨hjlt, hjrle, -⟩ := leftBound_spec nba hne htotal w hi hklt hj
  have hle : (((pipeSeq nba hne htotal w i).comp.rank j : Fin _) : ℕ)
      ≤ ((pipeSeq nba hne htotal w i).comp.rank
          (rankIdx nba hne htotal w k i hi hklt) : ℕ) :=
    Fin.le_def.mp hjrle
  rw [rankIdx_spec nba hne htotal w k i hi hklt] at hle
  by_contra hcon
  push Not at hcon
  have hval : (((pipeSeq nba hne htotal w i).comp.rank j : Fin _) : ℕ) = k :=
    le_antisymm hle hcon
  have hjeq : j = rankIdx nba hne htotal w k i hi hklt :=
    ((pipeSeq nba hne htotal w i).comp).rank_injective
      (Fin.ext (hval.trans (rankIdx_spec nba hne htotal w k i hi hklt).symm))
  exact absurd hjeq (ne_of_lt hjlt)
/-- **Leading empties are dropped:** if every entry before `e_b` is empty,
    `e_b` itself is empty, and no later entry carries `e_b`'s rank, then
    `e_b`'s rank is not the rank of any surviving entry. -/
lemma pruneWalk_leading_rank_not_mem (front back : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e_b : PreEntry Q)
    (hfront : ∀ x ∈ front, ¬ x.s.Nonempty)
    (hne_b : ¬ e_b.s.Nonempty)
    (hback : ∀ e ∈ back, e.r ≠ e_b.r) :
    e_b.r ∉ (pruneWalk (front ++ e_b :: back) none [] ⟨[], [], []⟩).sliceRev.map (·.r) := by
  -- phase 1: fold the leading empties into the trailing
  have hfold : ∀ (front : PreSlice Q) (tr0 : List ℕ) (ac0 : PruneWalkResult Q),
      (∀ x ∈ front, ¬ x.s.Nonempty) →
      pruneWalk (front ++ e_b :: back) none tr0 ac0
        = pruneWalk (e_b :: back) none ((front.map (·.r)).reverse ++ tr0)
            { ac0 with
              ranksAtEmpty := (front.map (·.r)).reverse ++ ac0.ranksAtEmpty,
              imgAlphaHat := (front.map (·.r)).reverse ++ ac0.imgAlphaHat } := by
    intro front
    induction front with
    | nil => intro tr0 ac0 _; rfl
    | cons f rest ih =>
      intro tr0 ac0 hf
      have hf' : ∀ x ∈ rest, ¬ x.s.Nonempty :=
        fun x hx => hf x (List.mem_cons_of_mem _ hx)
      have hf0 : ¬ f.s.Nonempty := hf f List.mem_cons_self
      simp only [List.cons_append, pruneWalk, ite_eq_right hf0]
      rw [ih (f.r :: tr0) { ac0 with ranksAtEmpty := f.r :: ac0.ranksAtEmpty, imgAlphaHat := f.r ::
          ac0.imgAlphaHat } hf']
      simp only [List.map_cons, List.reverse_cons, List.cons_append, List.nil_append,
        List.append_assoc]
      rfl
  rw [hfold front [] ⟨[], [], []⟩ hfront]
  simp only [pruneWalk, ite_eq_right hne_b]
  -- phase 2: the walk over `back` never emits `e_b.r`
  have key : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ x ∈ ac.sliceRev, x.r ≠ e_b.r) →
      (∀ h, held = some h → h.r ≠ e_b.r) →
      (∀ h, held = some h → e_b.r ∉ tr) →
      (∀ e ∈ l, e.r ≠ e_b.r) →
      ∀ x ∈ (pruneWalk l held tr ac).sliceRev, x.r ≠ e_b.r := by
    intro l
    induction l with
    | nil =>
      intro held tr ac hacc hhr htr hl x hx
      cases held with
      | none =>
        simp only [pruneWalk] at hx
        exact hacc x hx
      | some h =>
        simp only [pruneWalk] at hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]
          change List.minD h.r (h.r :: tr) ≠ e_b.r
          intro heq
          have hmem : e_b.r ∈ h.r :: tr := by
            have hminor := List.minD_mem (d := h.r) (x := h.r) tr
            rwa [heq] at hminor
          rcases List.mem_cons.mp hmem with heq' | htr'
          · exact hhr h rfl heq'.symm
          · exact htr h rfl htr'
        · exact hacc x hx
    | cons e rest ih =>
      intro held tr ac hacc hhr htr hl x hx
      have hne_e : e.r ≠ e_b.r := hl e List.mem_cons_self
      have hl' : ∀ e' ∈ rest, e'.r ≠ e_b.r :=
        fun e' he' => hl e' (List.mem_cons_of_mem _ he')
      by_cases hes : e.s.Nonempty
      · cases held with
        | none =>
          simp only [pruneWalk, ite_eq_left hes] at hx
          exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat } hacc
            (fun h hh => by
              have heq : h = e := by
                injection hh with h1
                exact h1.symm
              rw [heq]; exact hne_e)
            (fun h _ => List.not_mem_nil) hl' x hx
        | some h₀ =>
          simp only [pruneWalk, ite_eq_left hes] at hx
          refine ih (some e) []
            { ac with sliceRev := ⟨h₀.s, List.minD h₀.r (h₀.r :: tr)⟩ :: ac.sliceRev,
                      imgAlphaHat := e.r :: ac.imgAlphaHat } ?_ ?_
            (fun h _ => List.not_mem_nil) hl' x hx
          · intro y hy
            rcases List.mem_cons.mp hy with hy | hy
            · rw [hy]
              change List.minD h₀.r (h₀.r :: tr) ≠ e_b.r
              intro heq
              have hmem : e_b.r ∈ h₀.r :: tr := by
                have hminor := List.minD_mem (d := h₀.r) (x := h₀.r) tr
                rwa [heq] at hminor
              rcases List.mem_cons.mp hmem with heq' | htr'
              · exact hhr h₀ rfl heq'.symm
              · exact htr h₀ rfl htr'
            · exact hacc y hy
          · intro h hh
            have heq : h = e := by
              injection hh with h1
              exact h1.symm
            rw [heq]; exact hne_e
      · cases held with
        | none =>
          simp only [pruneWalk, ite_eq_right hes] at hx
          exact ih none (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty,
                      imgAlphaHat := e.r :: ac.imgAlphaHat } hacc
            (fun h hh => nomatch hh) (fun h hh => nomatch hh) hl' x hx
        | some h₀ =>
          simp only [pruneWalk, ite_eq_right hes] at hx
          refine ih (some h₀) (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty,
                      imgAlphaHat := e.r :: ac.imgAlphaHat } hacc ?_ ?_ hl' x hx
          · intro h hh
            have heq : h = h₀ := by
              injection hh with h1
              exact h1.symm
            rw [heq]; exact hhr h₀ rfl
          · intro h hh hmem
            rcases List.mem_cons.mp hmem with heq' | ht
            · exact hne_e heq'.symm
            · exact htr h₀ rfl ht
  have hkey := key back none (e_b.r :: ((front.map (·.r)).reverse ++ []))
    { sliceRev := [], ranksAtEmpty := e_b.r :: ((front.map (·.r)).reverse ++ []),
      imgAlphaHat := e_b.r :: ((front.map (·.r)).reverse ++ []) }
    (by simp) (fun h hh => nomatch hh) (fun h hh => nomatch hh) hback
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨x, hx, hxr⟩ := hmem
  exact hkey x hx hxr


/-- **Slice set-uniqueness:** two positions in the pruned slice whose
    (nonempty) sets agree are the same position (disjointness). -/
lemma prune_slice_pos_eq_of_set_eq (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {p₁ p₂ : ℕ} (h₁ : p₁ < (prune ps).slice.length)
    (h₂ : p₂ < (prune ps).slice.length)
    (hset : ((prune ps).slice[p₁]'h₁).s = ((prune ps).slice[p₂]'h₂).s) :
    p₁ = p₂ := by
  by_contra hne
  have hpair := prune_slice_pairwise_disjoint ps hpw
  have hget1 : (List.get (prune ps).slice ⟨p₁, h₁⟩).s = ((prune ps).slice[p₁]'h₁).s := by
    rw [List.get_eq_getElem]
  have hget2 : (List.get (prune ps).slice ⟨p₂, h₂⟩).s = ((prune ps).slice[p₂]'h₂).s := by
    rw [List.get_eq_getElem]
  have hne1 : (((prune ps).slice[p₁]'h₁).s).Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem h₁)
  have hne2 : (((prune ps).slice[p₂]'h₂).s).Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem h₂)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdisj : Disjoint (((prune ps).slice[p₁]'h₁).s) (((prune ps).slice[p₂]'h₂).s) := by
      have hd := List.pairwise_iff_get.mp hpair ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ hlt
      rwa [hget1, hget2] at hd
    rw [hset] at hdisj
    obtain ⟨q, hq⟩ := hne1
    exact Set.disjoint_left.mp hdisj (hset ▸ hq) (hset ▸ hq)
  · have hdisj : Disjoint (((prune ps).slice[p₂]'h₂).s) (((prune ps).slice[p₁]'h₁).s) := by
      have hd := List.pairwise_iff_get.mp hpair ⟨p₂, h₂⟩ ⟨p₁, h₁⟩ hgt
      rwa [hget2, hget1] at hd
    rw [← hset] at hdisj
    obtain ⟨q, hq⟩ := hne2
    exact Set.disjoint_left.mp hdisj (hset.symm ▸ hq) (hset.symm ▸ hq)

/-- **Slice rank-uniqueness:** two positions in the pruned step-slice with the
    same rank are the same position (surviving ranks are distinct). -/
lemma prune_step_pos_eq_of_rank_eq [Fintype Q] {poolSize : ℕ}
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {p₁ p₂ : ℕ} (h₁ : p₁ < (prune (step nba c x)).slice.length)
    (h₂ : p₂ < (prune (step nba c x)).slice.length)
    (hrank : ((prune (step nba c x)).slice[p₁]'h₁).r
      = ((prune (step nba c x)).slice[p₂]'h₂).r) :
    p₁ = p₂ := by
  by_contra hne
  exact prune_slice_rank_ne nba c x p₁ p₂ h₁ h₂ hne hrank

/-- **The `q`-th filtered nonempty entry and its original position:** if `q`
    ranges over the nonempty entries, there is an original position `i`
    carrying exactly `q` nonempty entries before it, and `ps[i]` is that
    filtered entry. -/
lemma exists_source_of_filter_getElem (ps : PreSlice Q) :
    ∀ (q : ℕ) (hq : q < (ps.filter (·.s.Nonempty)).length),
      ∃ (i : ℕ) (hi : i < ps.length),
        ((ps.take i).filter (·.s.Nonempty)).length = q
        ∧ (ps.get ⟨i, hi⟩).s.Nonempty
        ∧ ps.get ⟨i, hi⟩ = (ps.filter (·.s.Nonempty)).get ⟨q, hq⟩ := by
  classical
  induction ps with
  | nil => intro q hq; simp at hq
  | cons e rest ih =>
    intro q hq
    by_cases he : e.s.Nonempty
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = e :: (rest.filter (·.s.Nonempty)) := by
        simp only [List.filter_cons, decide_eq_true_iff.mpr he, ite_eq_left]
      cases q with
      | zero =>
        refine ⟨0, by simp, by simp, he, ?_⟩
        exact (List.get_of_eq hfil ⟨0, hq⟩).symm
      | succ q' =>
        have hq0 : q' + 1 < ((e :: rest).filter (·.s.Nonempty)).length := hq
        rw [hfil, List.length_cons] at hq
        have hq' : q' < (rest.filter (·.s.Nonempty)).length := by omega
        obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q' hq'
        refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
        · rw [List.take_succ_cons, List.filter_cons_of_pos
            (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
            (decide_eq_true_iff.mpr he), List.length_cons]
          omega
        · change (e :: rest).get ⟨i + 1, _⟩
            = ((e :: rest).filter (·.s.Nonempty)).get ⟨q' + 1, hq0⟩
          rw [List.get_of_eq hfil ⟨q' + 1, hq0⟩]
          simp only [List.get_cons_succ]
          exact hentry
    · have hfil : (e :: rest).filter (·.s.Nonempty)
          = rest.filter (·.s.Nonempty) := by
        simp only [List.filter_cons, decide_eq_false_iff_not.mpr he,
          Bool.false_eq_true, ite_false]
      have hq0 : q < ((e :: rest).filter (·.s.Nonempty)).length := hq
      rw [hfil] at hq
      obtain ⟨i, hi, hcount, hnes, hentry⟩ := ih q hq
      refine ⟨i + 1, by simp; omega, ?_, hnes, ?_⟩
      · rw [List.take_succ_cons, List.filter_cons_of_neg
          (p := fun x => decide x.s.Nonempty) (a := e) (l := List.take i rest)
          (by
            intro hc
            rw [decide_eq_false_iff_not.mpr he] at hc
            exact Bool.false_ne_true hc)]
        omega
      · change (e :: rest).get ⟨i + 1, _⟩
          = ((e :: rest).filter (·.s.Nonempty)).get ⟨q, hq0⟩
        rw [List.get_of_eq hfil ⟨q, hq0⟩]
        simp only [List.get_cons_succ]
        exact hentry

/-- **Every pruned-slice entry has a nonempty source at position `i`, whose
    take-filter count is the entry's slice position, with the same set.** -/
lemma slice_source_count [Fintype Q] (ps : PreSlice Q)
    (q : ℕ) (hq : q < (prune ps).slice.length) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ (ps.get ⟨i, hi⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s
      ∧ ((ps.take i).filter (·.s.Nonempty)).length = q := by
  -- the slice's sets are the filtered nonempty sets
  have hsets : (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
    have h := pruneWalk_sets_spec (Q := Q) ps none [] ⟨[], [], []⟩
    simpa only [prune, List.reverse_nil, List.nil_append, Option.toList_none,
      List.map_nil] using h
  have hlen : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hsets
    simpa only [List.length_map] using this
  have hq' : q < (ps.filter (·.s.Nonempty)).length := hlen ▸ hq
  -- get-level equality of the sets
  have hget : ((prune ps).slice.get ⟨q, hq⟩).s
      = ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s := by
    have h1 : ((prune ps).slice.get ⟨q, hq⟩).s
        = ((prune ps).slice.map (·.s)).get ⟨q, by simpa only [List.length_map] using hq⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have h2 : ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s
        = ((ps.filter (·.s.Nonempty)).map (·.s)).get
            ⟨q, by simpa only [List.length_map] using hq'⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have hmid := List.get_of_eq hsets
      ⟨q, by simpa only [List.length_map] using hq⟩
    exact h1.trans (hmid.trans h2.symm)
  obtain ⟨i, hi, hcount, hnes, hentry⟩ :=
    exists_source_of_filter_getElem ps q hq'
  refine ⟨i, hi, hnes, ?_, hcount⟩
  rw [hentry]
  exact hget.symm

/-- **The emission of a held entry:** walking a block of empties followed by
    a trigger, the held entry is emitted with rank
    `minD h.r (h.r :: block-ranks)` and its set. -/
lemma pruneWalk_held_emission (block rest : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (ac : PruneWalkResult Q)
    (hblock : ∀ e ∈ block, ¬ e.s.Nonempty)
    (hrest : rest = [] ∨ ∃ (e : PreEntry Q) (rest' : PreSlice Q),
      rest = e :: rest' ∧ e.s.Nonempty) :
    ∃ (e_out : PreEntry Q),
      e_out ∈ (pruneWalk (block ++ rest) (some h) [] ac).sliceRev.reverse
      ∧ e_out.s = h.s
      ∧ e_out.r = List.minD h.r (h.r :: (block.map (·.r)).reverse) := by
  have hfold := pruneWalk_empties_fold h block rest [] ac hblock
  rw [hfold]
  rcases hrest with rfl | ⟨e, rest', rfl, hne⟩
  · -- end of list: the emission closes the walk
    refine ⟨⟨h.s, List.minD h.r (h.r :: (block.map (·.r)).reverse)⟩, ?_, rfl, rfl⟩
    simp only [pruneWalk, List.append_nil]
    exact List.mem_reverse.mpr List.mem_cons_self
  · -- the trigger emits the held, then holds the trigger
    refine ⟨⟨h.s, List.minD h.r (h.r :: (block.map (·.r)).reverse)⟩, ?_, rfl, rfl⟩
    simp only [pruneWalk, ite_eq_left hne, List.append_nil]
    exact List.mem_reverse.mpr (sliceRev_subset_pruneWalk _ _ _ _ List.mem_cons_self)

/-- **A prefix ending in a nonempty leaves that entry held with empty
    trailing** (the state before the suffix is reached). -/
lemma pruneWalk_append_cons_nonempty (front : PreSlice Q) (e : PreEntry Q)
    (rest : PreSlice Q) [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q)
    (hne : e.s.Nonempty) :
    ∃ acc', pruneWalk (front ++ e :: rest) held tr ac
      = pruneWalk rest (some e) [] acc' := by
  induction front generalizing held tr ac with
  | nil =>
    simp only [List.nil_append, pruneWalk]
    rw [ite_eq_left hne]
    cases held with
    | none => exact ⟨_, rfl⟩
    | some h => exact ⟨_, rfl⟩
  | cons f front' ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hf : f.s.Nonempty
    · rw [ite_eq_left hf]
      cases held with
      | none =>
        exact ih (some f) [] { ac with imgAlphaHat := f.r :: ac.imgAlphaHat }
      | some h =>
        exact ih (some f) []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev,
                    imgAlphaHat := f.r :: ac.imgAlphaHat }
    · rw [ite_eq_right hf]
      exact ih held (f.r :: tr)
        { ac with ranksAtEmpty := f.r :: ac.ranksAtEmpty,
                  imgAlphaHat := f.r :: ac.imgAlphaHat }

/-- Members of `takeWhile p` satisfy `p` (Bool form). -/
lemma mem_takeWhile_eq_true {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hp
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp
      · exact ih hx'
    · exact absurd hx (by simp)

/-- The `n`-th element of `takeWhile p l` is the `n`-th element of `l`. -/
lemma takeWhile_getElem_drop {α : Type*} {l : List α} {p : α → Bool} {n : ℕ}
    (hn : n < (l.takeWhile p).length) :
    (l.takeWhile p)[n]'hn
      = l[n]'(Nat.lt_of_lt_of_le hn (List.takeWhile_sublist p).length_le) := by
  have hlen : (l.takeWhile p).length = (l.take (l.findIdx (fun a => !p a))).length := by
    rw [List.takeWhile_eq_take_findIdx_not]
  calc (l.takeWhile p)[n]'hn
      = (l.take (l.findIdx (fun a => !p a)))[n]'(hlen ▸ hn) :=
        List.getElem_of_eq List.takeWhile_eq_take_findIdx_not hn
    _ = l[n]'(Nat.lt_of_lt_of_le (hlen ▸ hn) (by simp)) :=
        List.getElem_take

/-- **The rank-emission span is an all-empty block:** if the pruned entry at
    the take-count of a nonempty `ps[i]` has rank different from `ps[i].r`,
    then the rank comes from an empty entry `ps[j]` (`i < j`), and every
    position strictly between `i` and `j` is empty (the emission consolidates
    exactly the contiguous empty block after the source). -/
lemma slice_rank_source_span [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (i : ℕ) (hi : i < ps.length)
    (hne : (ps.get ⟨i, hi⟩).s.Nonempty)
    (q : ℕ) (hq : q < (prune ps).slice.length)
    (hcount : ((ps.take i).filter (·.s.Nonempty)).length = q)
    (hsets : ((prune ps).slice.get ⟨q, hq⟩).s = (ps.get ⟨i, hi⟩).s) :
    ((prune ps).slice.get ⟨q, hq⟩).r = (ps.get ⟨i, hi⟩).r
    ∨ ∃ (j : ℕ) (hj : j < ps.length),
        i < j ∧ ¬ (ps.get ⟨j, hj⟩).s.Nonempty
        ∧ (ps.get ⟨j, hj⟩).r = ((prune ps).slice.get ⟨q, hq⟩).r
        ∧ ∀ (m : ℕ) (hm : m < ps.length), i < m → m < j →
            ¬ (ps.get ⟨m, hm⟩).s.Nonempty := by
  -- the prefix ending at `i` leaves `ps[i]` held
  have hdec : ps = ps.take i ++ (ps.get ⟨i, hi⟩ :: ps.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) ps]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    simp only [List.cons_append, List.append_assoc]
    rfl
  obtain ⟨acc', hacc⟩ := pruneWalk_append_cons_nonempty (ps.take i)
    (ps.get ⟨i, hi⟩) (ps.drop (i + 1)) none [] ⟨[], [], []⟩ hne
  -- the empty block after `i` and the trigger
  set p : PreEntry Q → Bool := fun e => decide (¬ e.s.Nonempty) with hpdef
  have htak : (ps.drop (i + 1)).takeWhile p ++ (ps.drop (i + 1)).dropWhile p
      = ps.drop (i + 1) := List.takeWhile_append_dropWhile
  have hblock : ∀ e ∈ (ps.drop (i + 1)).takeWhile p, ¬ e.s.Nonempty := by
    intro e he
    have h1 : p e = true := mem_takeWhile_eq_true he
    rw [hpdef] at h1
    exact decide_eq_true_iff.mp (by simpa using h1)
  have hrest : (ps.drop (i + 1)).dropWhile p = []
      ∨ ∃ (e : PreEntry Q) (rest' : PreSlice Q),
          (ps.drop (i + 1)).dropWhile p = e :: rest' ∧ e.s.Nonempty := by
    rcases hhead : (ps.drop (i + 1)).dropWhile p with _ | ⟨e, rest'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e, rest', rfl, ?_⟩
      have h1 := List.head?_dropWhile_not p (ps.drop (i + 1))
      rw [hhead] at h1
      simp only [List.head?_cons] at h1
      rw [hpdef] at h1
      change decide (¬ e.s.Nonempty) = false at h1
      exact not_not.mp (decide_eq_false_iff_not.mp h1)
  -- the emission of `ps[i]`
  have hem := pruneWalk_held_emission ((ps.drop (i + 1)).takeWhile p)
    ((ps.drop (i + 1)).dropWhile p) (ps.get ⟨i, hi⟩) acc' hblock hrest
  obtain ⟨e_out, hmem, hset, hrank⟩ := hem
  have hmem' : e_out ∈ (prune ps).slice := by
    change e_out ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse
    rw [hdec, hacc, ← htak]
    exact hmem
  -- identify the slice entry with the emission by its set
  obtain ⟨p₀, hp₀, hpe₀⟩ := List.mem_iff_getElem.mp hmem'
  have hseteq : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s := by
    have h1 : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = e_out.s := congrArg (fun e => e.s) hpe₀
    rw [h1, hset, hsets]
  have hp₀q : p₀ = q := prune_slice_pos_eq_of_set_eq ps hpw hp₀ hq hseteq
  have hqe : (prune ps).slice.get ⟨q, hq⟩ = e_out := by
    subst hp₀q
    exact hpe₀
  have hrankq : ((prune ps).slice.get ⟨q, hq⟩).r
      = List.minD (ps.get ⟨i, hi⟩).r
          ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse) := by
    rw [hqe]
    exact hrank
  -- the minD is the held rank or a block rank
  have hmem_min : List.minD (ps.get ⟨i, hi⟩).r
      ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse)
      ∈ (ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse :=
    List.minD_mem ..
  rcases List.mem_cons.mp hmem_min with heq | hmemr
  · exact Or.inl (by rw [hrankq, heq])
  · rw [List.mem_reverse] at hmemr
    obtain ⟨eb, heb, hebr⟩ := List.mem_map.mp hmemr
    -- `eb` sits in the block; find its index
    obtain ⟨n, hn, hnget⟩ := List.mem_iff_getElem.mp heb
    have hblen : ((ps.drop (i + 1)).takeWhile p).length ≤ (ps.drop (i + 1)).length :=
      (List.takeWhile_sublist p).length_le
    have hnlen : n < (ps.drop (i + 1)).length := lt_of_lt_of_le hn hblen
    have hdropn : (ps.drop (i + 1))[n]'hnlen = eb :=
      (takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hn).symm.trans hnget
    have hjlen : i + 1 + n < ps.length := by
      rw [List.length_drop] at hnlen
      omega
    have hpsn : ps.get ⟨i + 1 + n, hjlen⟩ = eb := by
      rw [List.get_eq_getElem]
      change ps[(i + 1) + n] = eb
      rw [List.getElem_drop']
      exact hdropn
    refine Or.inr ⟨i + 1 + n, hjlen, by omega, ?_, ?_, ?_⟩
    · -- the entry is empty
      rw [hpsn]
      exact hblock eb heb
    · -- its rank is the slice rank
      rw [hpsn]
      exact hebr.trans hrankq.symm
    · -- every position in between is empty
      intro m hm hmlt hmltj
      obtain ⟨m', rfl⟩ : ∃ m', m = i + 1 + m' := ⟨m - (i + 1), by omega⟩
      have hm'lt : m' < n := by omega
      have hm'block : m' < ((ps.drop (i + 1)).takeWhile p).length := lt_trans hm'lt hn
      have hdropm' : (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen)
          = ((ps.drop (i + 1)).takeWhile p)[m']'hm'block :=
        (takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hm'block).symm
      have hpsm : ps[i + 1 + m']'hm
          = (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen) := by
        rw [List.getElem_drop']
      rw [List.get_eq_getElem]
      change ¬ (ps[(i + 1) + m']'hm).s.Nonempty
      rw [hpsm, hdropm']
      exact hblock _ (List.getElem_mem hm'block)

/-- **Rank sources:** the pruned entry at the take-count of a nonempty
    `ps[i]` has rank either `ps[i].r` itself or the rank of an EMPTY entry
    strictly after `i` (consolidated from the following empty block). -/
lemma slice_rank_source [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (i : ℕ) (hi : i < ps.length)
    (hne : (ps.get ⟨i, hi⟩).s.Nonempty)
    (q : ℕ) (hq : q < (prune ps).slice.length)
    (hcount : ((ps.take i).filter (·.s.Nonempty)).length = q)
    (hsets : ((prune ps).slice.get ⟨q, hq⟩).s = (ps.get ⟨i, hi⟩).s) :
    ((prune ps).slice.get ⟨q, hq⟩).r = (ps.get ⟨i, hi⟩).r
    ∨ ∃ (j : ℕ) (hj : j < ps.length), i < j ∧ ¬ (ps.get ⟨j, hj⟩).s.Nonempty
        ∧ (ps.get ⟨j, hj⟩).r = ((prune ps).slice.get ⟨q, hq⟩).r := by
  rcases slice_rank_source_span ps hpw i hi hne q hq hcount hsets with
    h | ⟨j, hj, hij, he, hr, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, hij, he, hr⟩

/-- **The k-slot's source sits at or before the rank-`k` pre-position**, and
    the k-slot position is that source's take-count. -/
lemma kSlot_source_le [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ i ≤ p_k
      ∧ kSlot = ((ps.take i).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count ps kSlot hq
  have hsrc := slice_rank_source ps hpw i hi hne_i kSlot hq hcount hsets.symm
  rcases hsrc with hrr | ⟨j, hj, hij, _, hrj⟩
  · have hri : (ps.get ⟨i, hi⟩).r = k := hrr.symm.trans hslot
    have hik : i = p_k := huniq i p_k hi hp_k (by rw [hri, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩
  · have hjk : j = p_k := huniq j p_k hj hp_k (by rw [hrj, hslot, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩

/-- **The prune-level no-entry (right side):** a nonempty entry strictly right
    of the rank-`k` pre-position survives the prune strictly right of the
    k-slot. -/
lemma kSlot_lt_count_of_right [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {pE : ℕ} (hpE : pE < ps.length)
    (hgt : p_k < pE) :
    kSlot < ((ps.take pE).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hile, hcount⟩ :=
    kSlot_source_le ps hpw p_k hp_k hrank_k huniq kSlot hq hslot
  have hlt := filter_nonempty_position_lt ps i pE hi hpE (by omega) hne_i
  omega

/-- **The k-slot is at least the prune-position of any nonempty entry left of
    the rank-`k` pre-position:** no nonempty entry between the k-emission's
    source and `p_k` exists, and the emission's source is nonempty. -/
lemma count_le_kSlot_of_nonempty_lt [Fintype Q] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {g : ℕ} (hg : g < ps.length) (hne_g : (ps.get ⟨g, hg⟩).s.Nonempty)
    (hgp : g < p_k) :
    ((ps.take g).filter (·.s.Nonempty)).length ≤ kSlot := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count ps kSlot hq
  have hspan := slice_rank_source_span ps hpw i hi hne_i kSlot hq hcount hsets.symm
  have hgi : g ≤ i := by
    by_contra hcon
    push Not at hcon
    rcases hspan with h | ⟨j, hj, hij, hemp, hrj, hbetween⟩
    · have hik : (ps.get ⟨i, hi⟩).r = k := by rw [← h, hslot]
      have : i = p_k := huniq i p_k hi hp_k (hik.trans hrank_k.symm)
      omega
    · have hjk : j = p_k := huniq j p_k hj hp_k (hrj.trans (hslot.trans hrank_k.symm))
      exact hbetween g hg hcon (by omega) hne_g
  rcases lt_or_eq_of_le hgi with hlt | heq
  · have hlt' := filter_nonempty_position_lt ps g i hg hi hlt hne_g
    rw [hcount] at hlt'
    exact le_of_lt hlt'
  · rw [heq, hcount]

/-- **The count of merged ranks below `k` equals `k`** when every value below
    `k` occurs in the (distinct-rank) pre-slice and the threshold is `≥ k`. -/
lemma merged_lt_k_count_eq {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {k : ℕ} (hK : k ≤ K)
    (h_dist : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r)
    (h_all : ∀ v, v < k → ∃ (l : ℕ) (hl : l < ps.length), (ps[l]'hl).r = v) :
    ((mergeSlice ps σ).filter (·.r < k)).length = k := by
  have hnod := mergeSlice_ranks_nodup σ h_dist
  have hnodf : (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < k))
        (l := mergeSlice ps σ)))
  have hmapval : ∀ x ∈ ((mergeSlice ps σ).filter (·.r < k)).map (·.r), x < k := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_filter] at he
    exact decide_eq_true_iff.mp he.2
  refine le_antisymm ?_ ?_
  · -- upper: distinct values strictly below `k`
    have hcard : (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).toFinset.card ≤ k := by
      have hsub : (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).toFinset
          ⊆ Finset.range k := by
        intro x hx
        rw [Finset.mem_range]
        exact hmapval x (List.mem_toFinset.mp hx)
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_range] at h1
    rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
    exact hcard
  · -- lower: every value below `k` occurs as a merged rank
    have hsub : Finset.range k ⊆ (((mergeSlice ps σ).filter (·.r < k)).map (·.r)).toFinset := by
      intro v hv
      rw [Finset.mem_range] at hv
      obtain ⟨l, hl, hlr⟩ := h_all v hv
      -- the group of `l` has merged rank `v`
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨mergedEntry ps σ
        ⟨σ.grp ⟨l, hl⟩, mergeSlotOf_lt_grpMax σ ⟨l, hl⟩⟩, ?_, ?_⟩)
      · rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mergeSlice_eq]
          exact List.mem_ofFn.mpr ⟨⟨σ.grp ⟨l, hl⟩, mergeSlotOf_lt_grpMax σ ⟨l, hl⟩⟩, rfl⟩
        · rw [decide_eq_true_iff, mergedEntry_rank_eq_of_member σ (by omega : v ≤ K) ⟨l, hl⟩ hlr]
          exact hv
      · exact mergedEntry_rank_eq_of_member σ (by omega : v ≤ K) ⟨l, hl⟩ hlr
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnodf, List.length_map] at h1
    exact h1

/-- **Every value below `k` occurs in the pruned step-slice** (the frozen
    zone): the count is exactly `k`, and the distinct surviving ranks below
    `k` must then be all of `{0, …, k-1}`. -/
lemma frozen_all_below [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ i : ℕ}
    (R : Regime nba hne htotal w k i₀) (hi : i₀ ≤ i) {v : ℕ} (hv : v < k) :
    ∃ (l : ℕ) (hl : l < (prune (step nba ((pipeSeq nba hne htotal w i).comp)
        (w i))).slice.length),
      ((prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice.get
        ⟨l, hl⟩).r = v := by
  have hi1 : 1 ≤ i := le_trans R.hi₀ hi
  set sl : PreSlice Q := (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).slice
    with hsl
  have hnod : (sl.map (·.r)).Nodup := by
    rw [hsl]
    exact prune_ranks_nodup _ (step_ranks_nodup_gen nba _ (w i))
  have hnodf : ((sl.filter (·.r < k)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < k)) (l := sl)))
  have hfloor : k ≤ (sl.filter (·.r < k)).length := by
    have hdom : k ≤ (prune (step nba ((pipeSeq nba hne htotal w i).comp) (w i))).domRank :=
      le_domRank_of_not_active_below _
        (R.hno_small i hi) (by have := R.hk_card; omega)
    have har : k ≤ (macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
        w (htrans_of_total nba htotal w) i).comp.arity := by
      have h := R.hlt i hi
      change k < (macroStateSeqσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
        w (htrans_of_total nba htotal w) i).comp.arity at h
      omega
    have hthis := frozen_of_arity_geσ nba (identityMergeStrategy Q) (initialMacroState nba hne)
      w (htrans_of_total nba htotal w) k i hi1 hdom har
    rw [show (prune (step nba (macroStateSeqσ nba (identityMergeStrategy Q)
        (initialMacroState nba hne) w (htrans_of_total nba htotal w) i).comp
        (w i))).slice = sl from by rw [hsl]; rfl] at hthis
    exact hthis
  have hcap : (sl.filter (·.r < k)).length ≤ k := by
    have hcard : ((sl.filter (·.r < k)).map (·.r)).toFinset.card ≤ k := by
      have hsub : ((sl.filter (·.r < k)).map (·.r)).toFinset ⊆ Finset.range k := by
        intro x hx
        rw [Finset.mem_range]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        rw [List.mem_filter] at he
        exact decide_eq_true_iff.mp he.2
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_range] at h1
    rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
    exact hcard
  have hlen : (sl.filter (·.r < k)).length = k := le_antisymm hcap hfloor
  have hrange : Finset.range k ⊆ ((sl.filter (·.r < k)).map (·.r)).toFinset := by
    intro x hx
    by_contra hcon
    have hsub : ((sl.filter (·.r < k)).map (·.r)).toFinset ⊆ (Finset.range k).erase x := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hyx
        exact hcon (hyx ▸ hy)
      · rw [Finset.mem_range]
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [List.mem_filter] at he
        exact decide_eq_true_iff.mp he.2
    have hcard2 : ((sl.filter (·.r < k)).map (·.r)).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup hnodf, List.length_map, hlen]
    have h1 := Finset.card_le_card hsub
    rw [hcard2, Finset.card_erase_of_mem hx, Finset.card_range] at h1
    omega
  have hvmem : v ∈ ((sl.filter (·.r < k)).map (·.r)).toFinset :=
    hrange (Finset.mem_range.mpr hv)
  obtain ⟨e, he, her⟩ := List.mem_map.mp (List.mem_toFinset.mp hvmem)
  rw [List.mem_filter] at he
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he.1
  refine ⟨l, ?_, ?_⟩
  · rw [hsl]
    exact hl
  · change (sl.get ⟨l, hl⟩).r = v
    rw [List.get_eq_getElem, hle]
    exact her

/-- A member's state lies in its merged group's set. -/
lemma mem_mergedEntry_of_mem {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    {l : Fin ps.length} {q : Q} (hq : q ∈ (ps[l]'l.isLt).s) :
    q ∈ (mergedEntry ps σ ⟨σ.grp l, mergeSlotOf_lt_grpMax σ l⟩).s := by
  change q ∈ ⋃ i : Fin ps.length, if σ.grp i = (σ.grp l) then (ps[i]'i.isLt).s else ∅
  rw [Set.mem_iUnion]
  exact ⟨l, by rw [ite_eq_left rfl]; exact hq⟩


/-- A finite NBA run segment from `p` to `q` over the levels
    `base, …, base + len - 1`. -/
def RunSeg (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol)
    (base len : ℕ) (p q : Q) : Prop :=
  ∃ qs : ℕ → Q, qs 0 = p ∧ qs len = q
    ∧ ∀ r < len, nba.Tr (qs r) (w (base + r)) (qs (r + 1))

/-- A finite NBA run segment that VISITS an accepting state. -/
def RunSegAcc (nba : NA.Buchi Q Symbol) (w : Cslib.ωSequence Symbol)
    (base len : ℕ) (p q : Q) : Prop :=
  ∃ qs : ℕ → Q, qs 0 = p ∧ qs len = q
    ∧ (∀ r < len, nba.Tr (qs r) (w (base + r)) (qs (r + 1)))
    ∧ ∃ r < len, qs (r + 1) ∈ nba.accept


/-- **If the rank-`k` set's right child is nonempty, `k` is not green at
    this transition**: the label `k` sits at a nonempty position. -/
lemma k_not_green_of_rightChild_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) {k : ℕ}
    (j : Fin c.arity) (hj : (c.rank j : ℕ) = k)
    {q : Q} (hq : q ∈ rightChild nba c j x) :
    k ∉ (prune (step nba c x)).green := by
  intro hgreen
  have hrae : k ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).ranksAtEmpty := by
    have := (green_iff_in_slice_and_ranksAtEmpty (step nba c x) k).mp hgreen
    exact this.2
  obtain ⟨e, he, her, hemp⟩ := exists_empty_of_mem_ranksAtEmpty (step nba c x) hrae
  have hmem_rc : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) ∈ step nba c x :=
    rightChild_rank_is_original nba c j x
  have hne_rc : (rightChild nba c j x).Nonempty := ⟨q, hq⟩
  have hrc_rank : (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q).r = e.r := by
    rw [her, hj]
  -- the rank-k entry is unique, so `e` IS the nonempty right child
  have hpair := List.pairwise_iff_getElem.mp
    (show ((step nba c x).map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he
  obtain ⟨b, hb, hrb⟩ := List.mem_iff_getElem.mp hmem_rc
  have hab : a = b := by
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have hdis := hpair a b (by rw [List.length_map]; exact ha)
        (by rw [List.length_map]; exact hb) hlt
      rw [List.getElem_map, List.getElem_map] at hdis
      exact hdis (by rw [hea, hrb, hrc_rank])
    · have hdis := hpair b a (by rw [List.length_map]; exact hb)
        (by rw [List.length_map]; exact ha) hgt
      rw [List.getElem_map, List.getElem_map] at hdis
      exact hdis (by rw [hrb, hea, hrc_rank])
  have hee : e = (⟨rightChild nba c j x, (c.rank j : ℕ)⟩ : PreEntry Q) := by
    rw [← hea, ← hrb]
    subst hab
    rfl
  exact hemp (by rw [hee]; exact hne_rc)


/-- The number of merged ranks below `d` is at most `d` (distinct values in
    `{0, …, d-1}`). -/
lemma merged_rank_below_count_le {ps : PreSlice Q} {K : ℕ} (σ : MergeSpec ps K)
    {d : ℕ}
    (h_dist : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r) :
    ((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).length ≤ d := by
  have hnod := mergeSlice_ranks_nodup σ h_dist
  have hnodf : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map (·.r)).Nodup :=
    hnod.sublist (List.Sublist.map (fun x : PreEntry Q => x.r)
      (List.filter_sublist (p := fun x : PreEntry Q => decide (x.r < d)) (l := _)))
  have hcard : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map
      (·.r)).toFinset.card ≤ d := by
    have hsub : (((mergeSlice ps σ).filter (fun e : PreEntry Q => e.r < d)).map
        (·.r)).toFinset ⊆ Finset.range d := by
      intro x hx
      rw [Finset.mem_range]
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [List.mem_filter] at he
      exact decide_eq_true_iff.mp he.2
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_range] at h1
  rw [List.toFinset_card_of_nodup hnodf, List.length_map] at hcard
  exact hcard


end LeanNbadet.Determinize.Completeness
