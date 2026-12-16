/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.PruneFacts
public import Cslib.Computability.Automata.NA.Basic

/-!
# Closing the loop: slice → component and priority facts

`preSliceToComponent` (det:445) turns a normalized pre-slice into a `Component`,
and `msComponentTransition`/`transSliceM` (det:1097–1102) assemble the
successor component from `step → prune → merge → normalize`.  The module also
collects the pipeline priority-parity and bound lemmas (det:428–429) that the
soundness proof uses.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical
attribute [local instance] Classical.propDecidable

/-! ## Tree-preserving `preSliceToComponent` (uses `.r` as the rank) -/

/-- The `RankTuple` structure of a pre-slice (no positivity / non-emptiness).
    Used to read a `Component`'s rank-tree data off its (merged-normalized)
    slice, avoiding dependent-index casts in the successor correspondence. -/
def preSliceToRankTuple (ps : PreSlice Q)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    RankTuple Q ps.length :=
  { arity := ps.length
    sets := fun i => (ps.get i).s
    rank := fun i => ⟨(ps.get i).r, h_lt i⟩
    rank_injective := by
      intro i j h
      by_contra hne
      have h_r : (ps.get i).r = (ps.get j).r := by
        have hval := congrArg Fin.val h
        simpa using hval
      exact h_inj i j hne h_r
    disjoint := hdj }

/-- **Tree-preserving `preSliceToComponent`:** build a `Component` from a
    (normalized) pre-slice, using the slice's `.r` field as the rank (NOT `id`).
    This preserves the rank tree: `parent i = nearest j > i with rank j < rank i`
    is non-trivial whenever the ranks are not in increasing order, so `rankProfile`
    is a multi-element rank-tree path (the structure the thesis's monotonicity
    needs).

    Requires `h_inj` (ranks pairwise distinct) and `h_lt` (ranks fit in `Fin ps.length`);
    `preSliceToComponentNormalize` supplies these from the `normalize` lemmas. -/
def preSliceToComponent (ps : PreSlice Q) (hpos : 0 < ps.length)
    (hne : ∀ i : Fin ps.length, (ps.get i).s.Nonempty)
    (hdj : ∀ i j : Fin ps.length, i ≠ j → Disjoint (ps.get i).s (ps.get j).s)
    (h_inj : ∀ i j : Fin ps.length, i ≠ j → (ps.get i).r ≠ (ps.get j).r)
    (h_lt : ∀ i : Fin ps.length, (ps.get i).r < ps.length) :
    Component Q ps.length :=
  { toRankTuple := preSliceToRankTuple ps hdj h_inj h_lt
    arity_pos := hpos
    nonempty := hne }

/-- Convenience: `preSliceToComponent` specialized to `normalize ps`'s output,
    supplying `h_inj`/`h_lt` from `normalize_rank_injective`/`_rank_lt_length`.
    Used by `msComponentTransition` (R3). -/
def preSliceToComponentNormalize (ps : PreSlice Q) (hpos : 0 < (normalize ps).length)
    (hne : ∀ i : Fin (normalize ps).length, ((normalize ps).get i).s.Nonempty)
    (hdj : ∀ i j : Fin (normalize ps).length, i ≠ j →
      Disjoint ((normalize ps).get i).s ((normalize ps).get j).s) :
    Component Q (normalize ps).length :=
  have hlen : (normalize ps).length = ps.length := normalize_length ps
  preSliceToComponent (normalize ps) hpos hne hdj
    (fun i j hij => by
      have hi : i.val < ps.length := hlen ▸ i.isLt
      have hj : j.val < ps.length := hlen ▸ j.isLt
      have hne_val : i.val ≠ j.val := by intro heq; exact hij (Fin.eq_of_val_eq heq)
      have h := normalize_rank_injective ps i.val j.val hi hj hne_val
      simp only [List.get_eq_getElem] at h ⊢
      exact h)
    (fun i => by
      have hi : i.val < ps.length := hlen ▸ i.isLt
      have h := normalize_rank_lt_length ps i.val hi
      simp only [List.get_eq_getElem] at h ⊢
      omega)




/-- The σ-general successor component of the base pipeline
    (`step → prune → merge → normalize`), using the normalized slice's `.r`
    values as ranks. -/
noncomputable def msComponentTransition (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    Component Q (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice
    omega
  -- Non-emptiness: prune_keeps_nonempty + mergeSlice_keeps_nonempty +
  -- normalize_keeps_nonempty.
  have h_prune : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have h_mg_ne : ∀ e ∈ mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne), e.s.Nonempty :=
    mergeSlice_keeps_nonempty _ h_prune
  have h_norm : ∀ e ∈ normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne)), e.s.Nonempty :=
    normalize_keeps_nonempty _ h_mg_ne
  have hne' : ∀ i : Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length,
      ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).get i).s.Nonempty := fun i =>
    h_norm _ (List.get_mem _ i)
  -- Disjointness: step pairwise (extracted) + prune preserves (extracted) +
  -- mergeSlice preserves pairwise disjointness; normalize keeps the order.
  have hdj : ∀ i j : Fin (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length, i ≠ j →
      Disjoint ((normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).get i).s
        ((normalize (mergeSlice (prune (step nba c x)).slice
          (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
            (prune (step nba c x)).green hne))).get j).s := by
    intro i j hij
    have hps_pair := step_pairwise_disjoint nba c x
    have hpr_pair := prune_slice_pairwise_disjoint (step nba c x) hps_pair
    have hmg_pair : (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne)).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      mergeSlice_pairwise_disjoint _ hpr_pair
    have hns_pair : (normalize (mergeSlice (prune (step nba c x)).slice
        (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
          (prune (step nba c x)).green hne))).Pairwise
        (fun e₁ e₂ => Disjoint e₁.s e₂.s) :=
      normalize_preserves_pairwise_s _ hmg_pair
    by_cases hlt : i < j
    · exact (@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair i j hlt
    · have this : j < i := by omega
      exact Disjoint.symm
        ((@List.pairwise_iff_get _ (fun a b => Disjoint a.s b.s) _).mp hns_pair j i this)
  change Component Q (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green
        (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))).length
  have hns_pos : 0 < (normalize (mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne))).length := by
    rw [normalize_length, mergeSlice_length]
    omega
  exact preSliceToComponentNormalize (mergeSlice (prune (step nba c x)).slice
    (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
      (prune (step nba c x)).green hne)) hns_pos hne' hdj

/-- The merged-then-normalized transition slice (the pipeline tail:
    `normalize ∘ merge ∘ prune ∘ step`) — the slice the successor component
    is built from.  Named once so downstream statements stay short. -/
noncomputable def transSliceM (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) : PreSlice Q :=
  normalize (mergeSlice (prune (step nba c x)).slice
    (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
      (prune (step nba c x)).green
      (by have hlen := normalize_length (prune (step nba c x)).slice; omega)))

/-! ### Pipeline invariants: priority parity (det:428–429) -/

/-- **Green ranks are never red** (`G` and `R` are disjoint by construction:
    green ranks are in `img(α~)`, red ranks are not). -/
lemma not_mem_red_of_mem_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hr : r ∈ (prune ps).green) :
    r ∉ (prune ps).red := by
  rw [prune_green, Set.mem_ofPred_eq] at hr
  rw [prune_red, Set.mem_ofPred_eq]
  intro hred
  exact of_decide_eq_true (List.mem_filter.mp hred).2 (List.mem_of_mem_filter hr)

/-- **Red ranks are never green** (mirror of `not_mem_red_of_mem_green`). -/
lemma not_mem_green_of_mem_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hred : r ∈ (prune ps).red) :
    r ∉ (prune ps).green :=
  fun hgreen => not_mem_red_of_mem_green ps hgreen hred

/-- **Every `step` rank is `< poolSize + arity`:** the fresh left-child ranks
    are `poolSize + n` with `n < arity`, and the original component ranks are
    `< poolSize`. Used to bound the dominating rank. -/
lemma mem_step_rank_lt {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    (e : PreEntry Q) (he : e ∈ step nba c x) :
    e.r < poolSize + c.arity := by
  simp only [step, List.mem_flatMap] at he
  obtain ⟨n, hn_mem, hn_in⟩ := he
  have hn_lt : n < c.arity := List.mem_range.mp hn_mem
  rw [dite_eq_left hn_lt] at hn_in
  simp only [List.mem_cons] at hn_in
  rcases hn_in with rfl | h
  · change poolSize + n < poolSize + c.arity
    omega
  · rcases h with rfl | h
    · change ((c.rank ⟨n, hn_lt⟩ : Fin poolSize) : ℕ) < poolSize + c.arity
      have := (c.rank ⟨n, hn_lt⟩).isLt
      omega
    · cases h

/-- **`ranksAtEmpty ⊆ imgAlphaHat`:** the walk records every entry's rank in
    `imgAlphaHat`, so anything recorded as marking an empty set is a step rank. -/
lemma ranksAtEmpty_mem_imgAlphaHat (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (r : ℕ) (hr : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  have h : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (ac : PruneWalkResult Q),
      (∀ x ∈ ac.ranksAtEmpty, x ∈ ac.imgAlphaHat) →
      r ∈ (pruneWalk l held tr ac).ranksAtEmpty →
      r ∈ (pruneWalk l held tr ac).imgAlphaHat := by
    intro l held tr ac hacc
    induction l generalizing held tr ac with
    | nil =>
      intro hr'
      cases held with
      | none => exact hacc r hr'
      | some e => exact hacc r hr'
    | cons e rest ih =>
      intro hr'
      simp only [pruneWalk] at hr' ⊢
      by_cases hne : e.s.Nonempty
      · rw [ite_eq_left hne] at hr' ⊢
        cases held with
        | none =>
          exact ih (some e) [] { ac with imgAlphaHat := e.r :: ac.imgAlphaHat }
            (fun x hx => List.mem_cons_of_mem _ (hacc x hx)) hr'
        | some hh =>
          exact ih (some e) []
              { ac with sliceRev := ⟨hh.s, (hh.r :: tr).minD hh.r⟩ :: ac.sliceRev, imgAlphaHat :=
              e.r :: ac.imgAlphaHat }
            (fun x hx => List.mem_cons_of_mem _ (hacc x hx)) hr'
      · rw [ite_eq_right hne] at hr' ⊢
        exact ih held (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hacc x hx')) hr'
  exact h ps none [] ⟨[], [], []⟩ (fun x hx => by simp at hx) hr

/-- **Every active rank is a step rank:** green and red ranks are
    `< poolSize + arity` (factoring).  Green ranks lie in `ranksAtEmpty`
    (hence in `img(α̂)` via `ranksAtEmpty_mem_imgAlphaHat`); red ranks lie in
    `img(α̂) \ img(α~)` directly; both are step-entry ranks, bounded by
    `mem_step_rank_lt`. -/
lemma active_rank_lt_step (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (v : ℕ) (hv : v ∈ (prune (step nba c x)).green ∨ v ∈ (prune (step nba c x)).red) :
    v < poolSize + c.arity := by
  set ps := step nba c x with hps
  rcases hv with hv | hv
  · obtain ⟨_, h_rae⟩ := (green_iff_in_slice_and_ranksAtEmpty ps v).mp hv
    have hhat := ranksAtEmpty_mem_imgAlphaHat ps v h_rae
    obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v hhat
    rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem
  · rw [prune_red, Set.mem_ofPred_eq] at hv
    obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps v (List.mem_filter.mp hv).1
    rw [← he_r]; exact mem_step_rank_lt nba c x e he_mem

/-- If no rank is active, the pruned green set is empty. -/
lemma prune_green_eq_empty_of_A_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hA : pruneA (step nba c x) = []) :
    (prune (step nba c x)).green = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨a, ha⟩
  have hmem := (mem_pruneA (step nba c x) a).mpr (Or.inl ha)
  rw [hA] at hmem
  exact nomatch hmem

/-- **Exact max step rank:** the maximal `img(α̂)` rank of a nonempty step
    pre-slice is `poolSize + arity - 1`, the fresh rank of the last left child. -/
lemma imgAlphaHat_foldl_max_step (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat.foldl max 0
      = poolSize + c.arity - 1 := by
  have hle : (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat.foldl max 0
      ≤ poolSize + c.arity - 1 := by
    apply foldl_max_le_of_forall_le _ (poolSize + c.arity - 1)
    · intro y hy
      obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry (step nba c x) y hy
      rw [← her]
      have hlt := mem_step_rank_lt nba c x e he
      omega
    · omega
  have hpos : 0 < c.arity := c.arity_pos
  let p : Fin c.arity := ⟨c.arity - 1, by omega⟩
  have hentry : ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ ∈ step nba c x :=
    leftChild_rank_is_fresh nba c p x
  have hmem : poolSize + (p : ℕ) ∈
      (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat :=
    imgAlphaHat_mem_of_mem (step nba c x) _ hentry
  have hge := foldl_max_ge_of_mem _ (poolSize + (p : ℕ)) hmem 0
  have hp : (p : ℕ) = c.arity - 1 := rfl
  omega

/-- **A-empty priority:** when no rank is active, the pipeline emits the odd
    priority `2 * (poolSize + arity) + 1`, matching the modular fresh-rank
    convention. -/
lemma prune_priority_of_A_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hA : pruneA (step nba c x) = []) :
    (prune (step nba c x)).priority = 2 * (poolSize + c.arity) + 1 := by
  rw [prune_priority, hA]
  simp only [ite_true]
  rw [imgAlphaHat_foldl_max_step nba c x]
  have hpos : 0 < c.arity := c.arity_pos
  omega

end classical

end LeanNbadet.Determinize
