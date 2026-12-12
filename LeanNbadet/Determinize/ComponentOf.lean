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
# Closing the loop: `preSliceToComponent` (det:445), `msComponentTransition`,
`transSliceM`, the initial state, and the priority-parity lemmas (det:428–429).

## Contents
- `preSliceToComponent` (det:445) and the component glue;
- `msComponentTransition` / `transSliceM` (det:1097–1102);
- the priority-parity lemmas (det:428–429).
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
      have hi : i.1 < ps.length := hlen ▸ i.2
      have hj : j.1 < ps.length := hlen ▸ j.2
      have hne_val : i.1 ≠ j.1 := by intro heq; exact hij (Fin.eq_of_val_eq heq)
      have h := normalize_rank_injective ps i.1 j.1 hi hj hne_val
      simp only [List.get_eq_getElem] at h ⊢
      exact h)
    (fun i => by
      have hi : i.1 < ps.length := hlen ▸ i.2
      have h := normalize_rank_lt_length ps i.1 hi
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
  -- mergeSlice pairwise (M1.3) + normalize preserves (order unchanged).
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

/-- Every entry of `transSliceM` is nonempty (the nonemptiness chain
    `prune_keeps_nonempty → mergeSlice_keeps_nonempty →
    normalize_keeps_nonempty`), packaged once. -/
lemma transSliceM_get_nonempty (nba : NA.Buchi Q Symbol) [Fintype Q]
    {poolSize : ℕ} (c : Component Q poolSize) (x : Symbol) (σ : MergeStrategy Q)
    (hpos : 0 < (normalize (prune (step nba c x)).slice).length) :
    ∀ i : Fin (transSliceM nba c x σ hpos).length,
      ((transSliceM nba c x σ hpos).get i).s.Nonempty := by
  have hne : 0 < (prune (step nba c x)).slice.length := by
    have hlen := normalize_length (prune (step nba c x)).slice
    omega
  have h_prune : ∀ e ∈ (prune (step nba c x)).slice, e.s.Nonempty :=
    prune_keeps_nonempty (step nba c x)
  have h_mg : ∀ e ∈ mergeSlice (prune (step nba c x)).slice
      (σ.choose (prune (step nba c x)).slice (prune (step nba c x)).domRank
        (prune (step nba c x)).green hne), e.s.Nonempty :=
    mergeSlice_keeps_nonempty _ h_prune
  intro i
  exact normalize_keeps_nonempty _ h_mg _ (List.get_mem _ i)

/-! ### Pipeline invariants: priority parity (det:428–429) -/

/-- The priority is even iff the dominating rank is in the green set
    (det:428–429).

    `prune` computes priority as
        `if k ∈ G then 2*k + 2 else 2*k + 1`
    where `G = img(α~) ∩ ranksAtEmpty` and `k = min (G ∪ R)` (or the sentinel
    `2|Q|+1` when `G ∪ R = ∅`). Both branches have the right parity for any
    natural `k`:
      - `2*k + 2` is even for any `k`.
      - `2*k + 1` is odd for any `k`.
    So `Even priority ↔ k ∈ G`. -/
lemma priority_even_iff_green (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    Even (prune ps).priority ↔ (prune ps).domRank ∈ (prune ps).green := by
  rw [prune_priority, prune_green, Set.mem_ofPred_eq]
  have h_even : ∀ n : ℕ, Even (2 * n + 2) := fun n => ⟨n + 1, by omega⟩
  have h_odd : ∀ n : ℕ, ¬ Even (2 * n + 1) := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    omega
  have h_odd_big : ¬ Even (2 *
      ((pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.foldl max 0 + 1) + 1) := by
    intro hn
    obtain ⟨m, hm⟩ := hn
    omega
  by_cases hAe : pruneA ps = []
  · have hkG : (prune ps).domRank ∉ pruneG ps := by
      intro hg
      exact (List.ne_nil_of_mem (List.mem_append.mpr (Or.inl hg))) hAe
    rw [ite_eq_left hAe]
    exact ⟨fun heven => absurd heven h_odd_big, fun h => absurd h hkG⟩
  · rw [ite_eq_right hAe]
    by_cases hg : (prune ps).domRank ∈ pruneG ps
    · rw [ite_eq_left hg]
      exact ⟨fun _ => hg, fun _ => h_even _⟩
    · rw [ite_eq_right hg]
      exact ⟨fun heven => (h_odd _ heven).elim, fun h => (hg h).elim⟩

/-- Every emitted priority is positive. -/
lemma priority_pos (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    0 < (prune ps).priority := by
  rw [prune_priority]
  by_cases hA : pruneA ps = []
  · rw [ite_eq_left hA]
    omega
  · rw [ite_eq_right hA]
    by_cases hg : (prune ps).domRank ∈ pruneG ps
    · rw [ite_eq_left hg]
      omega
    · rw [ite_eq_right hg]
      omega

/-- **Priority lower bound (off the default):** if the dominating rank is not
    the `A = ∅` default `2|Q|+1`, then `priority ≥ 2 * domRank + 1`.
    From the formula: if green, `priority = 2*domRank + 2`; if red,
    `priority = 2*domRank + 1`.  The `A = ∅` case is excluded by the
    hypothesis: there the dominating rank equals the default. -/
lemma priority_ge_two_domRank_add_one (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnd : (prune ps).domRank < 2 * Fintype.card Q + 1) :
    2 * (prune ps).domRank + 1 ≤ (prune ps).priority := by
  rw [prune_priority]
  by_cases hA : pruneA ps = []
  · exfalso
    have : (prune ps).domRank = 2 * Fintype.card Q + 1 := by
      rw [prune_domRank', hA]
      rfl
    omega
  · rw [ite_eq_right hA]
    by_cases hg : (prune ps).domRank ∈ pruneG ps
    · simp only [hg, ↓reduceIte]; omega
    · simp only [hg, ↓reduceIte]; omega

/-- **Priority upper bound (off the default):** if some rank is active
    (`green` or `red`), then `priority ≤ 2 * domRank + 2`.  From the formula:
    if green, `priority = 2*domRank + 2`; if red,
    `priority = 2*domRank + 1`.  The activity hypothesis excludes the
    `A = ∅` default branch. -/
lemma priority_le_two_domRank_add_two_of_active (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hr : r ∈ (prune ps).green ∪ (prune ps).red) :
    (prune ps).priority ≤ 2 * (prune ps).domRank + 2 := by
  rw [← mem_pruneA] at hr
  rw [prune_priority]
  by_cases hA : pruneA ps = []
  · rw [hA] at hr; simp at hr
  · rw [ite_eq_right hA]
    by_cases hg : (prune ps).domRank ∈ pruneG ps
    · simp only [hg, ↓reduceIte]; omega
    · simp only [hg, ↓reduceIte]; omega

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

/-- **The dominating rank is active when any rank is red:** if `r ∈ red`
    then `pruneA ≠ []`, so `domRank = minD A ∈ A = green ∪ red`. -/
lemma domRank_mem_green_or_red_of_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    {r : ℕ} (hred : r ∈ (prune ps).red) :
    (prune ps).domRank ∈ (prune ps).green ∪ (prune ps).red := by
  have hred' : r ∈ pruneA ps := (mem_pruneA ps r).mpr (Or.inr hred)
  rw [← mem_pruneA, prune_domRank']
  exact minD_mem_of_ne_nil (fun hnil => by rw [hnil] at hred'; simp at hred')

/-- **Priority in the red case:** if the dominating rank is red, then
    `priority = 2 * domRank + 1` (odd).  The membership excludes the
    `A = ∅` default and the green branch. -/
lemma priority_eq_of_domRank_red (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hred : (prune ps).domRank ∈ (prune ps).red) :
    (prune ps).priority = 2 * (prune ps).domRank + 1 := by
  rw [prune_red, Set.mem_ofPred_eq] at hred
  rw [prune_priority]
  have hA : pruneA ps ≠ [] :=
    List.ne_nil_of_mem (List.mem_append.mpr (Or.inr hred))
  have hkG : (prune ps).domRank ∉ pruneG ps := by
    intro hg
    exact of_decide_eq_true (List.mem_filter.mp hred).2 (List.mem_of_mem_filter hg)
  rw [ite_eq_right hA, ite_eq_right hkG]

/-- **Priority = 2*domRank + 2 when green.** -/
lemma priority_eq_two_domRank_add_two_of_green (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hgreen : (prune ps).domRank ∈ (prune ps).green) :
    (prune ps).priority = 2 * (prune ps).domRank + 2 := by
  rw [prune_green, Set.mem_ofPred_eq] at hgreen
  rw [prune_priority]
  have hA : pruneA ps ≠ [] :=
    List.ne_nil_of_mem (List.mem_append.mpr (Or.inl hgreen))
  rw [ite_eq_right hA, ite_eq_left hgreen]


/-- **`slice.length = ps.length` when `red = ∅`:** if no rank disappears,
    then every step rank survives as some pruned rank (`img α̂ ⊆ img α~` as
    sets), the toFinset cards satisfy `ps.length ≤ slice.length`, and the
    prune-walk only emits non-empty entries (`slice.length ≤ ps.length`). -/
lemma slice_length_eq_of_red_empty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hnodup : (ps.map (·.r)).Nodup)
    (hred : (prune ps).red = ∅) :
    (prune ps).slice.length = ps.length := by
  have hsub : ∀ r ∈ ps.map (·.r), r ∈ (prune ps).slice.map (·.r) := by
    intro r hr
    obtain ⟨e, he_mem, he_r⟩ := List.mem_map.mp hr
    subst he_r
    have h_in_hat : e.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat :=
      imgAlphaHat_mem_of_mem ps e he_mem
    by_contra h_not
    have h_in_red : e.r ∈ (prune ps).red := (red_iff ps e.r).mpr ⟨h_in_hat, h_not⟩
    rw [hred] at h_in_red
    exact absurd h_in_red (Set.notMem_empty _)
  -- Cardinality comparison.
  have h_card_le : (ps.map (·.r)).toFinset.card ≤
      ((prune ps).slice.map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro r hr
    rw [List.mem_toFinset] at hr ⊢
    exact hsub r hr
  rw [List.toFinset_card_of_nodup hnodup] at h_card_le
  have h_nodupsli : ((prune ps).slice.map (·.r)).Nodup := prune_ranks_nodup ps hnodup
  rw [List.toFinset_card_of_nodup h_nodupsli] at h_card_le
  simp only [List.length_map] at h_card_le
  -- slice.length ≤ ps.length via the sets-map characterization.
  have h_len_le : (prune ps).slice.length ≤ ps.length := by
    have hmap := prune_slice_map_s_eq_filter_nonempty ps
    have h1 : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
      have := congrArg List.length hmap
      rwa [List.length_map, List.length_map] at this
    rw [h1]
    exact List.length_filter_le _ _
  omega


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

/-- **At an `A = ∅` step the priority exceeds `2 · poolSize + 2`:** with no
    active rank the priority takes the `A = ∅` branch
    `2·(max img(α̂)+1)+1`, and the left-child rank `poolSize + 0` appears in
    `img(α̂)` unconditionally (`imgAlphaHat` records every pre-slice rank).
    Feeds GOAL-2's `A = ∅` case via `k ≤ poolSize`. -/
lemma priority_gt_two_poolSize_add_two_of_A_empty (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hG : (prune (step nba c x)).green = ∅)
    (hR : (prune (step nba c x)).red = ∅) :
    2 * poolSize + 2 < (prune (step nba c x)).priority := by
  set ps := step nba c x with hps
  have hG_nil : pruneG ps = [] := pruneG_eq_nil_of_green_eq_empty ps hG
  have hR_nil : pruneR ps = [] := pruneR_eq_nil_of_red_eq_empty ps hR
  -- the LC(0) rank is in img(α̂) (every pre-slice rank is recorded)
  have hlc0 : ⟨leftChild nba c ⟨0, c.arity_pos⟩ x, (poolSize + 0 : ℕ)⟩ ∈ ps :=
    leftChild_rank_is_fresh nba c ⟨0, c.arity_pos⟩ x
  have hmem : (poolSize + 0 : ℕ) ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat :=
    imgAlphaHat_mem_of_mem ps _ hlc0
  have hmax : poolSize ≤ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat.foldl max 0 := by
    have := foldl_max_ge_of_mem _ (poolSize + 0) hmem 0
    omega
  rw [prune_priority, show pruneA ps = [] by rw [pruneA, hG_nil, hR_nil]; rfl]
  simp only [ite_true]
  omega

/-- **The dominating rank is bounded by `poolSize + arity` when some rank is
    red** (a red rank is active and `< poolSize + arity`; the dominating rank
    is at most every active rank). -/
lemma domRank_le_poolSize_plus_arity_of_red_ne (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hR : (prune (step nba c x)).red ≠ ∅) :
    (prune (step nba c x)).domRank ≤ poolSize + c.arity := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hR
  have hvlt := active_rank_lt_step nba c x v (Or.inr hv)
  have hle := domRank_le_of_red (step nba c x) v hv
  omega

/-- **The dominating rank is bounded by `poolSize + arity`, unless it is the
    `A = ∅` default** (the dominating-rank sequence takes finitely many
    values). If some rank is active, `min A ∈ A` and every active rank is a
    step rank (via `imgAlphaHat`); if `A = ∅`, the dominating rank is the
    default `2|Q|+1`. -/
lemma domRank_le_poolSize_plus_arity (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune (step nba c x)).domRank ≤ poolSize + c.arity ∨
      (prune (step nba c x)).domRank = 2 * Fintype.card Q + 1 := by
  by_cases hnil : pruneA (step nba c x) = []
  · rw [prune_domRank', hnil]
    exact Or.inr rfl
  · left
    have hmem : (pruneA (step nba c x)).minD (2 * Fintype.card Q + 1) ∈
        pruneA (step nba c x) := minD_mem_of_ne_nil hnil
    have hgr := (mem_pruneA (step nba c x) _).mp hmem
    rw [prune_domRank']
    exact le_of_lt (active_rank_lt_step nba c x _ hgr)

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

/-- If no rank is active, the pruned red set is empty. -/
lemma prune_red_eq_empty_of_A_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hA : pruneA (step nba c x) = []) :
    (prune (step nba c x)).red = ∅ := by
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨a, ha⟩
  have hmem := (mem_pruneA (step nba c x) a).mpr (Or.inr ha)
  rw [hA] at hmem
  exact nomatch hmem

/-- **Exact max step rank:** the maximal `img(α̂)` rank of a nonempty step
    pre-slice is `poolSize + arity - 1`, the fresh rank of the last left child. -/
lemma imgAlphaHat_foldl_max_step [Fintype Q] (nba : NA.Buchi Q Symbol)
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

/-- **Global priority upper bound:** every priority emitted by the pipeline is
    at most `4|Q| + 3`.  Both the dominating rank (≤ `poolSize + arity` or the
    default `2|Q|+1`) and the priority formula (`2·domRank+2`, `2·domRank+1`,
    or the `A = ∅` branch `2·(max img(α̂)+1)+1`) stay within that range, using
    `poolSize ≤ |Q|` and `arity ≤ |Q|`. -/
lemma prune_priority_le (nba : NA.Buchi Q Symbol)
    [Fintype Q]
    (c : Component Q poolSize) (x : Symbol)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hpool : poolSize ≤ Fintype.card Q) :
    (prune (step nba c x)).priority ≤ 4 * Fintype.card Q + 3 := by
  rw [prune_priority]
  have har : c.arity ≤ Fintype.card Q := Component.arity_le_card c
  have hR : ∀ y ∈ (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat,
      y ≤ poolSize + c.arity := by
    intro y hy
    obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry (step nba c x) y hy
    rw [← her]
    exact le_of_lt (mem_step_rank_lt nba c x e he)
  have hfold : (pruneWalk (step nba c x) none [] ⟨[], [], []⟩).imgAlphaHat.foldl max 0
      ≤ poolSize + c.arity := foldl_max_le_of_forall_le _ _ hR 0 (by omega)
  have hd : (prune (step nba c x)).domRank ≤ 2 * Fintype.card Q + 1 := by
    rcases domRank_le_poolSize_plus_arity nba c x with h | h
    · omega
    · omega
  by_cases hA : pruneA (step nba c x) = []
  · rw [show pruneA (step nba c x) = [] from hA]
    simp only [ite_true]
    omega
  · have hdA : (prune (step nba c x)).domRank ≤ poolSize + c.arity := by
      have hmem : (prune (step nba c x)).domRank ∈ pruneA (step nba c x) := by
        rw [prune_domRank']
        exact minD_mem_of_ne_nil hA
      have hgr := (mem_pruneA (step nba c x) _).mp hmem
      exact le_of_lt (active_rank_lt_step nba c x _ hgr)
    rw [ite_eq_right hA]
    split <;> omega

end classical

end LeanNbadet.Determinize
