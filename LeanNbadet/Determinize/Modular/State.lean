/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import LeanNbadet.Determinize.Component

/-!
# Macro-state data structures (thesis det:194–211, opt:160–168)

A **ranked slice** (the basic macro-state) is an ordered tuple of pairwise-
disjoint, non-empty subsets of `Q`, equipped with an **injective ranking** into a
shared global pool. The ranking encodes a tree/forest structure on the tuple
positions (thesis det:494–516).

## Design (Option B, D4/D11)

The type is **generalized from the start**: each component has ranks injective
into a shared `poolSize`, not a local bijection. This matches the modular
construction (opt:160–168) where multiple components share a global rank pool.

For the basic construction (Muller–Schupp, Phases 3–6): `poolSize = arity`,
rank is a bijection, and the rightmost position has the minimal rank (the root).
These are properties of the *specific construction*, stated as hypotheses when
needed — NOT baked into the type.

## Convention: 0-based vs thesis's 1-based

The thesis uses 1-based `[1..n]` with `α(n) = 1`. We use 0-based `Fin n`:
position `p` → `p-1`, rank `r` → `r-1`. Smaller rank = higher in tree = older.

## Thesis correspondence (`optimizations.tex`)

| Lean item | Thesis |
|---|---|
| `Component` | a ranked slice `(α, t)` (det:194–211), generalized in opt:160–168 |
| `MComponent` | a component `(αᵢ, tᵢ)` of a modular macrostate (opt:160–168); empty sets and empty
tuples allowed (opt:167–168) |
| `ModularSetup` | the tuple count `m` and the assignment `prt : [1..m] ↪ P` (opt:146–158) |
| `MacroState σ` | a macrostate `((αᵢ,tᵢ)_{i=1}^m, B)` (opt:160–166) |
| `StepState` | the intermediate state after `step`, before `relocate` (opt:216–221) |
| `Relocate.U/W0/Wi/Wall/Bcircle/Scircle/Snew` | the placement sets `U`, `W₀`, `Wᵢ`, `B̊`, `S̃ᵢⱼ`
and the new set `S_new` (opt:222–234) |
| `StepState.relocatedComp` | the relocated tuple `t̊ᵢ` (opt:227–234) |
| `MacroState.relocate` | the `relocate` operation `s ↦ s̊` (opt:218–234) |

## Deviations from the thesis (technical, with reasons)

The standing design decisions (D0–D12) and the full deviation register live
in `DEVIATIONS.md`.  Below are the choices specific to this module.

The math is the thesis's; the following are representation choices forced by
mechanizing it, each with the reason a non-Lean reader can check:

- **0-based ranks** — the existing convention of the development (thesis
  rank `r` is stored as `r-1`); it avoids off-by-one shifts everywhere.
- **The tuples are indexed by a bounded type `Fin m` instead of a list.**
  The thesis fixes the number of tuples for a construction and explicitly
  allows empty ones (opt:167–168), so a fixed index type matches the text
  directly; with a list, every definition would carry "the list has length
  `m`" side conditions that appear nowhere in the thesis.
- **Ranks live in the bounded type `Fin poolSize` rather than being
  arbitrary natural numbers with a "below the pool size" side condition.**
  This makes "the rank is in range" automatic, and makes the fresh rank of a
  new set literally `poolSize + i` — a number outside the current pool.  The
  thesis only requires "some fresh rank higher than all currently assigned
  ranks" (opt:232–233); one fresh rank per tuple is a concrete choice that
  keeps them distinct for free.
- **`MComponent` is a separate type from `Component` because it allows
  empty sets and empty tuples.**  Before `prune` removes empty sets, the
  intermediate tuples contain them (opt:227–234), and the thesis allows
  components with `nᵢ = 0` (opt:167–168).  `Component`'s non-emptiness
  fields are exactly what the basic construction needs, so they cannot be
  dropped there; instead the modular layer uses this lighter type.
- **`StepState` is an explicit record for the post-`step`/pre-`relocate`
  stage.**  The thesis describes that intermediate inline (opt:216–221).  We
  name it because `relocate` has to be a function whose input type records
  precisely what is known then — per-tuple rank injectivity and global rank
  disjointness — but not the macrostate invariants that relocate is about to
  establish.  No mathematical content is added.
- **`ModularSetup` asks for `prt` to be pairwise disjoint instead of being
  injective into a partition `P`.**  Only disjointness is ever used (each
  state belongs to at most one tuple); carrying the ambient partition would
  be unused data.
- **`relocate` always appends the fresh rightmost set, even if it is
  empty.**  The thesis defines the new set by a subtraction that may be
  empty and lets `prune` delete it (opt:227–234); adding it unconditionally
  keeps the tuple arithmetic uniform, and it still reserves its fresh rank.
- **The buffer invariants `B ∩ Q_{tᵢ} = ∅` and `B ⊆ Uᶜ` are fields of
  `MacroState`.**  They are the state invariants induced by opt:224–225;
  carrying them lets later stages use them instead of re-deriving them.

`poolSize = Σᵢ nᵢ` (ranks dense) is deliberately **not** a field: it holds
for macrostates produced by `normalize`, but not for the intermediate stages
— a construction property stated as a hypothesis where needed (D4/D11). -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}
variable {Symbol : Type*}

/-! ## Modular macro-states (thesis opt:145–168)

The framework for the optimizing construction: a fixed number `m` of
determinization tuples (components) with an injective responsibility map
`prt`, a shared global rank pool, and a buffer set for states that are not
managed by any tuple.  The basic construction is the `m = 1`,
`prt 0 = univ`, empty-buffer instance. -/

/-- A **modular component** (opt:160–168): like `Component`, but its sets may
    be empty and the tuple may be empty (`nᵢ = 0`, explicitly allowed at
    opt:167–168).  This is the shape during `step`/`relocate`, before `prune`
    removes the empty sets (opt:216–234); ranks are injective into the shared
    pool. -/
@[ext] structure MComponent (Q : Type*) (poolSize : ℕ) where
  /-- Tuple length `n_i` (may be `0`). -/
  arity : ℕ
  /-- The ordered tuple `S₀, …, S_{n-1}` (sets may be empty). -/
  sets : Fin arity → Set Q
  /-- Ranking into the shared global pool. -/
  rank : Fin arity → Fin poolSize
  /-- Invariant: ranks are injective. -/
  rank_injective : Function.Injective rank
  /-- Sets are pairwise disjoint. -/
  disjoint : ∀ i j : Fin arity, i ≠ j → Disjoint (sets i) (sets j)

namespace MComponent

variable {poolSize : ℕ} (c : MComponent Q poolSize)

/-- Union of all sets — the states tracked by this component. -/
def Qt : Set Q := ⋃ i, c.sets i

/-- The ranks reserved by this component (a subset of the global pool). -/
def rankSet : Set (Fin poolSize) := Set.range c.rank

/-- Membership characterization of `Qt`. -/
lemma mem_Qt {q : Q} : q ∈ c.Qt ↔ ∃ i : Fin c.arity, q ∈ c.sets i := by
  simp [Qt]

/-- A component with nonempty tracked set has positive arity. -/
lemma arity_pos_of_Qt_nonempty (h : c.Qt.Nonempty) : 0 < c.arity := by
  by_contra h0
  push Not at h0
  have har : c.arity = 0 := by omega
  obtain ⟨q, hq⟩ := h
  rw [Qt, Set.mem_iUnion] at hq
  obtain ⟨j, -⟩ := hq
  exact absurd j.isLt (by omega)

/-- Forget the non-emptiness invariants of a `Component`. -/
def ofComponent (c : Component Q poolSize) : MComponent Q poolSize where
  arity := c.arity
  sets := c.sets
  rank := c.rank
  rank_injective := c.rank_injective
  disjoint := c.disjoint

@[simp] lemma ofComponent_arity (c : Component Q poolSize) :
    (ofComponent c).arity = c.arity := rfl

@[simp] lemma ofComponent_sets (c : Component Q poolSize) (i : Fin c.arity) :
    (ofComponent c).sets i = c.sets i := rfl

@[simp] lemma ofComponent_Qt (c : Component Q poolSize) :
    (ofComponent c).Qt = c.Qt := rfl

/-! ### `step` for a modular component (opt:216, det:389–400) -/

/-- Union of all sets strictly left of position `i` (det:391). -/
def leftUnion (c : MComponent Q poolSize) (i : Fin c.arity) : Set Q :=
  ⋃ j : {j : Fin c.arity // (j : ℕ) < i}, c.sets j

/-- **Reduced successors** (det:391):
    `Δ_t(Sᵢ,x) := Δ(Sᵢ,x) \ Δ(∪_{j<i} S_j, x)` — order-sensitive: each
    successor is claimed by the leftmost set that reaches it. -/
def reducedSucc (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  nba.setImage (c.sets i) x \ nba.setImage (c.leftUnion i) x

/-- Reduced successors at distinct positions are disjoint (det:391). -/
lemma reducedSucc_disjoint_of_lt (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (i j : Fin c.arity) (x : Symbol)
    (hij : (i : ℕ) < (j : ℕ)) :
    Disjoint (c.reducedSucc nba i x) (c.reducedSucc nba j x) := by
  have h_sub : c.sets i ⊆ c.leftUnion j := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hq⟩
  have h_img : nba.setImage (c.sets i) x ⊆ nba.setImage (c.leftUnion j) x := by
    intro q' hq'
    rw [LTS.mem_setImage] at hq' ⊢
    obtain ⟨s, hs, htr⟩ := hq'
    exact ⟨s, h_sub hs, htr⟩
  refine Set.disjoint_left.mpr ?_
  intro q hqi hqj
  exact hqj.2 (h_img (Set.sdiff_subset hqi))

/-- Reduced successors at distinct positions are disjoint (det:391). -/
lemma reducedSucc_disjoint (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (i j : Fin c.arity) (x : Symbol)
    (hij : i ≠ j) :
    Disjoint (c.reducedSucc nba i x) (c.reducedSucc nba j x) := by
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · exact c.reducedSucc_disjoint_of_lt nba i j x hlt
  · exact Disjoint.symm (c.reducedSucc_disjoint_of_lt nba j i x hgt)

/-- The left union of the leftmost position is empty (no positions to its left). -/
lemma leftUnion_zero (c : MComponent Q poolSize) (h : 0 < c.arity) :
    c.leftUnion ⟨0, h⟩ = ∅ := by
  rw [MComponent.leftUnion]
  ext q
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  omega

/-- The reduced successors of the leftmost position are nonempty when the
    leftmost set is nonempty and the NBA is total (`leftUnion 0 = ∅`, so
    `reducedSucc 0 = setImage(sets 0, x)`). -/
lemma reducedSucc_zero_nonempty (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (h : 0 < c.arity) (x : Symbol) (hne : (c.sets ⟨0, h⟩).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (c.reducedSucc nba ⟨0, h⟩ x).Nonempty := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨q', hq'⟩ := htotal q x
  refine ⟨q', ?_, ?_⟩
  · rw [LTS.mem_setImage]; exact ⟨q, hq, hq'⟩
  · rw [leftUnion_zero c h]
    intro hmem
    rw [LTS.mem_setImage] at hmem
    obtain ⟨r, hr, -⟩ := hmem
    exact hr

/-- The union of all reduced successors equals the full image of `Qt` (det:391):

    `∪_j Δ_t(S_j, x) = Δ(∪_k S_k, x) = setImage(Qt, x)`.

    This is the key fact that makes the run-containment invariant work:
    every successor of every state in `Qt` ends up in some child set
    after `step` (the modular analogue of `reducedSucc_union_eq_image`). -/
lemma reducedSucc_union_eq_image (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) :
    (⋃ j : Fin c.arity, c.reducedSucc nba j x) = nba.setImage c.Qt x := by
  ext q'
  constructor
  · intro hq'
    simp only [Set.mem_iUnion] at hq'
    obtain ⟨j, hj⟩ := hq'
    have h_img : q' ∈ nba.setImage (c.sets j) x := Set.sdiff_subset hj
    have h_Si_Qt : c.sets j ⊆ c.Qt := by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨j, hq⟩
    have h_mono : nba.setImage (c.sets j) x ⊆ nba.setImage c.Qt x := by
      intro q'' hq''
      rw [LTS.mem_setImage] at hq'' ⊢
      obtain ⟨s, hs, htr⟩ := hq''
      exact ⟨s, h_Si_Qt hs, htr⟩
    exact h_mono h_img
  · intro hq'
    rw [LTS.mem_setImage] at hq'
    obtain ⟨q, hq_qt, hq_tr⟩ := hq'
    simp only [MComponent.Qt, Set.mem_iUnion] at hq_qt
    obtain ⟨j, hj⟩ := hq_qt
    have hq_img_j : q' ∈ nba.setImage (c.sets j) x :=
      LTS.tr_setImage hj hq_tr
    -- the leftmost position reaching `q'` is reduced
    have hexists : ∃ k : Fin c.arity, (k : ℕ) ≤ j ∧
      q' ∈ nba.setImage (c.sets k) x ∧
      q' ∉ nba.setImage (c.leftUnion k) x := by
      classical
      have h_main : ∀ (n : ℕ), n ≤ (j : ℕ) →
        (∃ k : Fin c.arity, (k : ℕ) ≤ n ∧ q' ∈ nba.setImage (c.sets k) x) →
        ∃ k : Fin c.arity, (k : ℕ) ≤ n ∧
          q' ∈ nba.setImage (c.sets k) x ∧
          q' ∉ nba.setImage (c.leftUnion k) x := by
        intro n hn_le_j
        induction n using Nat.strongRecOn with
        | _ n' ih =>
          intro hwitness
          by_cases hn' : n' < c.arity
          · by_cases h_reaches : q' ∈ nba.setImage (c.sets ⟨n', hn'⟩) x
            · by_cases h_notin : q' ∉ nba.setImage (c.leftUnion ⟨n', hn'⟩) x
              · refine ⟨⟨n', hn'⟩, ?_, h_reaches, h_notin⟩
                exact Nat.le_refl n'
              · have h_in : q' ∈ nba.setImage (c.leftUnion ⟨n', hn'⟩) x :=
                  by simpa using h_notin
                rw [MComponent.leftUnion] at h_in
                rw [LTS.mem_setImage] at h_in
                obtain ⟨s, hs, htr⟩ := h_in
                simp only [Set.mem_iUnion] at hs
                obtain ⟨msub, hs_mem⟩ := hs
                have hm_lt : (msub : ℕ) < n' := msub.prop
                have hm_reaches : q' ∈ nba.setImage (c.sets msub) x :=
                  LTS.tr_setImage hs_mem htr
                have hm_witness : ∃ k : Fin c.arity, (k : ℕ) ≤ msub ∧
                  q' ∈ nba.setImage (c.sets k) x :=
                  ⟨msub, Nat.le_refl _, hm_reaches⟩
                obtain ⟨k, hk_le_m, hk_img, hk_notin⟩ :=
                  ih (msub : ℕ) hm_lt (by omega) hm_witness
                refine ⟨k, ?_, hk_img, hk_notin⟩
                omega
            · obtain ⟨k, hk_le_n', hk_img⟩ := hwitness
              by_cases hk_eq : (k : ℕ) = n'
              · subst hk_eq
                exact absurd hk_img h_reaches
              · have hk_lt : (k : ℕ) < n' := by omega
                have hk_witness : ∃ k' : Fin c.arity, (k' : ℕ) ≤ k ∧
                  q' ∈ nba.setImage (c.sets k') x :=
                  ⟨k, Nat.le_refl _, hk_img⟩
                obtain ⟨k2, hk2_le_k, hk2_img, hk2_notin⟩ :=
                  ih (k : ℕ) hk_lt (by omega) hk_witness
                refine ⟨k2, ?_, hk2_img, hk2_notin⟩
                omega
          · obtain ⟨k, hk_le_n', hk_img⟩ := hwitness
            have hk_lt : (k : ℕ) < n' := by omega
            have hk_witness : ∃ k' : Fin c.arity, (k' : ℕ) ≤ k ∧
              q' ∈ nba.setImage (c.sets k') x :=
              ⟨k, Nat.le_refl _, hk_img⟩
            obtain ⟨k2, hk2_le_k, hk2_img, hk2_notin⟩ :=
              ih (k : ℕ) hk_lt (by omega) hk_witness
            refine ⟨k2, ?_, hk2_img, hk2_notin⟩
            omega
      exact h_main j (Nat.le_refl _) ⟨j, Nat.le_refl _, hq_img_j⟩
    obtain ⟨k, _, hk_img, hk_notin_left⟩ := hexists
    exact Set.mem_iUnion.mpr ⟨k, ⟨hk_img, hk_notin_left⟩⟩

/-- Left child (det:395): accepting reduced successors. -/
def leftChild (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  c.reducedSucc nba i x ∩ nba.accept

/-- Right child (det:396): non-accepting reduced successors. -/
def rightChild (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (i : Fin c.arity) (x : Symbol) : Set Q :=
  c.reducedSucc nba i x \ nba.accept

/-! ### The stepped tuple -/

/-- Decode a flat position `j` of a stepped tuple: `((j/2), j%2)` via the
    product equivalence `Fin c.arity × Fin 2 ≃ Fin (c.arity * 2)`; the second
    component is `0` for the left child and `1` for the right child. -/
def stepSplit (c : MComponent Q poolSize) (j : Fin (c.arity * 2)) :
    Fin c.arity × Fin 2 :=
  (finProdFinEquiv (m := c.arity) (n := 2)).symm j

lemma stepSplit_injective (c : MComponent Q poolSize) :
    Function.Injective c.stepSplit :=
  (finProdFinEquiv (m := c.arity) (n := 2)).symm.injective

/-- The set of flat position `j` after `step`: left child if `j` is even,
    right child otherwise (det:392–396). -/
def stepSet (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize) (x : Symbol)
    (j : Fin (c.arity * 2)) : Set Q :=
  if (c.stepSplit j).2.val = 0
  then c.leftChild nba (c.stepSplit j).1 x
  else c.rightChild nba (c.stepSplit j).1 x

@[simp] lemma stepSet_left (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) {j : Fin (c.arity * 2)} (hj : (c.stepSplit j).2.val = 0) :
    c.stepSet nba x j = c.leftChild nba (c.stepSplit j).1 x := by
  simp only [stepSet, ite_eq_left hj]

@[simp] lemma stepSet_right (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) {j : Fin (c.arity * 2)} (hj : ¬ (c.stepSplit j).2.val = 0) :
    c.stepSet nba x j = c.rightChild nba (c.stepSplit j).1 x := by
  simp only [stepSet, ite_eq_right hj]

/-- The rank of flat position `j` after `step`: fresh `poolSize + off + i` for
    a left child, inherited rank for a right child (det:392–396, D6). -/
def stepRank (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (j : Fin (c.arity * 2)) :
    Fin poolSize' :=
  if (c.stepSplit j).2.val = 0
  then ⟨poolSize + off + (c.stepSplit j).1.val,
    by have h1 := (c.stepSplit j).1.isLt; omega⟩
  else ⟨(c.rank (c.stepSplit j).1).val,
    by have h1 := (c.rank (c.stepSplit j).1).isLt; omega⟩

@[simp] lemma stepRank_left (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') {j : Fin (c.arity * 2)}
    (hj : (c.stepSplit j).2.val = 0) :
    c.stepRank off poolSize' h j =
      ⟨poolSize + off + (c.stepSplit j).1.val,
        by have h1 := (c.stepSplit j).1.isLt; omega⟩ := by
  simp only [stepRank, ite_eq_left hj]

@[simp] lemma stepRank_right (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') {j : Fin (c.arity * 2)}
    (hj : ¬ (c.stepSplit j).2.val = 0) :
    c.stepRank off poolSize' h j =
      ⟨(c.rank (c.stepSplit j).1).val,
        by have h1 := (c.rank (c.stepSplit j).1).isLt; omega⟩ := by
  simp only [stepRank, ite_eq_right hj]

/-- **Modular `step` of one component** (opt:216, det:389–400): each position
    becomes a left child (accepting reduced successors, fresh rank
    `poolSize + off + i`) and a right child (non-accepting, inherited rank).
    The target pool `poolSize'` must fit the fresh ranks (`h`). -/
def step (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    MComponent Q poolSize' where
  arity := c.arity * 2
  sets := c.stepSet nba x
  rank := c.stepRank off poolSize' h
  rank_injective := by
    intro j k hjk
    have hsplit : c.stepSplit j = c.stepSplit k := by
      by_cases hj : (c.stepSplit j).2.val = 0 <;>
        by_cases hk : (c.stepSplit k).2.val = 0
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_left _ _ _ _ hj, stepRank_left _ _ _ _ hk] at hv
        exact Prod.ext (Fin.ext (by simpa using hv)) (Fin.ext (by omega))
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_left _ _ _ _ hj, stepRank_right _ _ _ _ hk] at hv
        have h1 := (c.rank (c.stepSplit k).1).isLt
        omega
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_right _ _ _ _ hj, stepRank_left _ _ _ _ hk] at hv
        have h1 := (c.rank (c.stepSplit j).1).isLt
        omega
      · have hv := congrArg Fin.val hjk
        simp only [stepRank_right _ _ _ _ hj, stepRank_right _ _ _ _ hk] at hv
        have hfst : (c.stepSplit j).1 = (c.stepSplit k).1 :=
          c.rank_injective (Fin.ext (by simpa using hv))
        have h2j := (c.stepSplit j).2.isLt
        have h2k := (c.stepSplit k).2.isLt
        exact Prod.ext hfst (Fin.ext (by omega))
    exact c.stepSplit_injective hsplit
  disjoint := by
    intro j k hjk
    by_cases hpos : (c.stepSplit j).1 = (c.stepSplit k).1
    · -- same source position: parities differ
      have hpar_ne : (c.stepSplit j).2 ≠ (c.stepSplit k).2 := by
        intro hh
        exact hjk (c.stepSplit_injective (Prod.ext hpos hh))
      by_cases hj : (c.stepSplit j).2.val = 0
      · have hk : ¬ (c.stepSplit k).2.val = 0 := by
          intro hk0
          exact hpar_ne (Fin.ext (by omega))
        simp only [stepSet_left _ _ _ hj, stepSet_right _ _ _ hk,
          leftChild, rightChild]
        refine Set.disjoint_left.mpr ?_
        intro q hqj hqk
        exact hqk.2 hqj.2
      · have hk : (c.stepSplit k).2.val = 0 := by
          have hj2 := (c.stepSplit j).2.isLt
          have hk2 := (c.stepSplit k).2.isLt
          omega
        simp only [stepSet_right _ _ _ hj, stepSet_left _ _ _ hk,
          leftChild, rightChild]
        refine Set.disjoint_left.mpr ?_
        intro q hqj hqk
        exact hqj.2 hqk.2
    · refine Disjoint.mono ?_ ?_ (c.reducedSucc_disjoint nba _ _ x hpos)
      · by_cases hj : (c.stepSplit j).2.val = 0
        · rw [stepSet_left _ _ _ hj]; exact Set.inter_subset_left
        · rw [stepSet_right _ _ _ hj]; exact Set.sdiff_subset
      · by_cases hk : (c.stepSplit k).2.val = 0
        · rw [stepSet_left _ _ _ hk]; exact Set.inter_subset_left
        · rw [stepSet_right _ _ _ hk]; exact Set.sdiff_subset

/-- **`step` covers the successor image**: the tracked set of the stepped
    component is exactly the image of the original tracked set under `x`.
    This is the step-coverage fact used by the run-tracking invariant. -/
lemma step_Qt (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (c.step nba x off poolSize' h).Qt = nba.setImage c.Qt x := by
  rw [MComponent.Qt]
  change (⋃ j : Fin (c.arity * 2), c.stepSet nba x j) = nba.setImage c.Qt x
  rw [← c.reducedSucc_union_eq_image nba x]
  apply Set.Subset.antisymm
  · intro q' hq'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq'
    by_cases hpar : (c.stepSplit j).2.val = 0
    · simp only [stepSet, ite_eq_left hpar] at hj
      exact Set.mem_iUnion.mpr ⟨(c.stepSplit j).1, Set.inter_subset_left hj⟩
    · simp only [stepSet, ite_eq_right hpar] at hj
      exact Set.mem_iUnion.mpr ⟨(c.stepSplit j).1, Set.sdiff_subset hj⟩
  · intro q' hq'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq'
    by_cases hacc : q' ∈ nba.accept
    · refine Set.mem_iUnion.mpr
        ⟨finProdFinEquiv (m := c.arity) (n := 2) (i, (0 : Fin 2)), ?_⟩
      have hsplit : c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (0 : Fin 2))) = (i, 0) := by
        simp only [stepSplit]
        exact Equiv.symm_apply_apply _ _
      have hpar : (c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (0 : Fin 2)))).2.val = 0 := by
        rw [hsplit]
        rfl
      rw [stepSet_left nba c x hpar, hsplit]
      exact ⟨hi, hacc⟩
    · refine Set.mem_iUnion.mpr
        ⟨finProdFinEquiv (m := c.arity) (n := 2) (i, (1 : Fin 2)), ?_⟩
      have hsplit : c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (1 : Fin 2))) = (i, 1) := by
        simp only [stepSplit]
        exact Equiv.symm_apply_apply _ _
      have hpar : ¬ (c.stepSplit (finProdFinEquiv (m := c.arity) (n := 2)
          (i, (1 : Fin 2)))).2.val = 0 := by
        rw [hsplit]
        change ¬ ((1 : Fin 2).val = 0)
        decide
      rw [stepSet_right nba c x hpar, hsplit]
      exact ⟨hi, hacc⟩

/-! ### The rank-tree structure of a component (det:494–516)

The modular component carries the same rank-tree structure as the basic
`Component`; these mirror `Component.parent`/`leftBound`/`idxOf` so the
rank-profile argument of the base correctness proof can be reused. -/

attribute [local instance] Classical.propDecidable

/-- The **parent** of position `i` (det:496): the nearest position `j > i` (to
    the right) with `rank j < rank i`; `none` for a root/rootless sibling. -/
noncomputable def parent (i : Fin c.arity) : Option (Fin c.arity) :=
  if h : ∃ j : Fin c.arity, (i : ℕ) < j ∧ c.rank j < c.rank i ∧
         ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < j → c.rank i ≤ c.rank k
  then some (Classical.choose h) else none

/-- The **left subtree boundary** of position `i` (det:508): the nearest position
    `j < i` (to the left) with `rank j ≤ rank i`; `none` if none exists. -/
noncomputable def leftBound (i : Fin c.arity) : Option (Fin c.arity) :=
  if h : ∃ j : Fin c.arity, (j : ℕ) < i ∧ c.rank j ≤ c.rank i ∧
         ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < i → c.rank i < c.rank k
  then some (Classical.choose h) else none

/-- Find the position of a state in the tuple (unique by disjointness)
    (det:208–209). -/
noncomputable def idxOf (q : Q) : Option (Fin c.arity) :=
  if h : ∃ i : Fin c.arity, q ∈ c.sets i
  then some (Classical.choose h) else none

/-- A state belongs to at most one set (by disjointness). -/
lemma idxOf_unique {q : Q} {i j : Fin c.arity}
    (hi : q ∈ c.sets i) (hj : q ∈ c.sets j) : i = j := by
  by_contra hne
  exact (Set.disjoint_left.mp (c.disjoint i j hne) hi) hj

/-- The index of a member is its position. -/
lemma idxOf_eq_some_of_mem {q : Q} {j : Fin c.arity} (h : q ∈ c.sets j) :
    c.idxOf q = some j := by
  change (if h' : ∃ i : Fin c.arity, q ∈ c.sets i
        then some (Classical.choose h') else none) = some j
  rw [dite_eq_left ⟨j, h⟩]
  have hs := Classical.choose_spec (show ∃ i : Fin c.arity, q ∈ c.sets i from ⟨j, h⟩)
  exact congrArg some (c.idxOf_unique hs h)

/-- Walk from position `j` up to the root via `parent`, collecting ranks. -/
noncomputable def walkUp : ℕ → Fin c.arity → List ℕ
  | 0, _ => []
  | fuel + 1, j =>
    (c.rank j).val :: match c.parent j with
                | none => []
                | some p => if (j : ℕ) < (p : ℕ) then walkUp fuel p else []

/-- The **rank-profile** of position `i`: the ranks from the root down to `i`
    (det:1348). -/
noncomputable def rankProfile (i : Fin c.arity) : List ℕ :=
  (walkUp c c.arity i).reverse

/-- The rank-profile of a state `q` (requires `q ∈ Qt`). -/
noncomputable def rankProfileOf (q : Q) (_hq : q ∈ c.Qt) : List ℕ :=
  match c.idxOf q with
  | some i => rankProfile c i
  | none => []  -- unreachable since q ∈ Qt

/-- The profile of a state equals the profile at its position. -/
lemma rankProfileOf_eq_of_mem {q : Q} (_hq : q ∈ c.Qt) (i : Fin c.arity)
    (hi : q ∈ c.sets i) :
    rankProfileOf c q _hq = rankProfile c i := by
  unfold rankProfileOf
  rw [c.idxOf_eq_some_of_mem hi]

/-- The rank-profile at any position is nonempty. -/
lemma rankProfile_nonempty (hpos : 0 < c.arity) (i : Fin c.arity) :
    (c.rankProfile i).length ≥ 1 := by
  change (c.walkUp c.arity i).reverse.length ≥ 1
  cases h : c.arity
  · omega
  · simp [MComponent.walkUp, List.length_reverse]

/-- A root's rank-profile is the singleton of its rank. -/
lemma rankProfile_root (hpos : 0 < c.arity) {i : Fin c.arity} (hpar : c.parent i = none) :
    c.rankProfile i = [(c.rank i).val] := by
  change (c.walkUp c.arity i).reverse = [(c.rank i).val]
  cases h : c.arity
  · omega
  · simp [MComponent.walkUp, hpar]

/-- A parent is strictly to the right. -/
lemma parent_right_of {i j : Fin c.arity} (h : c.parent i = some j) :
    (i : ℕ) < j := by
  rw [MComponent.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    rw [← h]
    exact hs.1
  · simp at h

/-- A parent has a smaller rank. -/
lemma parent_rank_lt {i j : Fin c.arity} (h : c.parent i = some j) :
    c.rank j < c.rank i := by
  rw [MComponent.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    rw [← h]
    exact hs.2.1
  · simp at h

/-- The parent is the nearest right-smaller rank: strictly-intermediate ranks
    are `≥ rank i`. -/
lemma parent_interval {i j : Fin c.arity} (h : c.parent i = some j)
    {k : Fin c.arity} (hki : (i : ℕ) < k) (hkj : (k : ℕ) < j) :
    c.rank i ≤ c.rank k := by
  rw [MComponent.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    subst h
    exact hs.2.2 k hki hkj
  · simp at h

/-- A root has no right-smaller rank. -/
lemma parent_none_no_smaller {i : Fin c.arity} (h : c.parent i = none)
    {j : Fin c.arity} (hij : (i : ℕ) < j) :
    c.rank i ≤ c.rank j := by
  rw [MComponent.parent] at h
  split at h
  · simp at h
  · by_contra hlt
    have aux : ∀ (d : ℕ) (w : Fin c.arity), (w : ℕ) - i = d →
        (i : ℕ) < w → c.rank w < c.rank i →
        ∃ m : Fin c.arity, (i : ℕ) < m ∧ c.rank m < c.rank i ∧
        ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < m → c.rank i ≤ c.rank k := by
      intro d
      refine Nat.strongRecOn d ?_
      intro d' hd' w _ hiw hrw
      by_cases h3 : ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < w → c.rank i ≤ c.rank k
      · exact ⟨w, hiw, hrw, h3⟩
      · push Not at h3
        obtain ⟨k, hki, hkw, hklt⟩ := h3
        exact hd' ((k : ℕ) - i) (by omega) k (by rfl) hki hklt
    have hrj : c.rank j < c.rank i := by omega
    exact absurd (aux ((j : ℕ) - i) j (by rfl) hij hrj) ‹_›

/-- A root's right ranks are strictly larger. -/
lemma parent_strict_rank {i j : Fin c.arity} (hpi : c.parent i = none)
    (hij : (i : ℕ) < (j : ℕ)) :
    (c.rank i).val < c.rank j := by
  have hle : (c.rank i).val ≤ c.rank j := parent_none_no_smaller c hpi hij
  by_contra hcontr
  push Not at hcontr
  have heq : (c.rank i).val = (c.rank j : ℕ) := Nat.le_antisymm hle hcontr
  have hfin_eq : c.rank i = c.rank j := Fin.eq_of_val_eq heq
  have hij' : i = j := c.rank_injective hfin_eq
  omega

/-- Strictly-intermediate ranks exceed the source's. -/
lemma parent_interval_strict {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    (c.rank i).val < c.rank k := by
  have hle : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
  by_contra hcontr
  push Not at hcontr
  have heq : (c.rank i).val = (c.rank k : ℕ) := Nat.le_antisymm hle hcontr
  have hfin_eq : c.rank i = c.rank k := Fin.eq_of_val_eq heq
  have : i = k := c.rank_injective hfin_eq
  omega

/-- If `i < j < parent i`, then `j`'s parent is `≤ parent i`. -/
lemma parent_in_interval {i p j : Fin c.arity} (hpar : c.parent i = some p)
    (hij : (i : ℕ) < j) (hjp : (j : ℕ) < (p : ℕ)) :
    ∃ r : Fin c.arity, c.parent j = some r ∧ (j : ℕ) < (r : ℕ) ∧ (r : ℕ) ≤ (p : ℕ) := by
  have hrank_p_lt_i : c.rank p < c.rank i := parent_rank_lt c hpar
  have hrank_i_le_j : c.rank i ≤ c.rank j := parent_interval c hpar hij hjp
  have hrank_p_lt_j : (c.rank p : ℕ) < c.rank j := by omega
  have aux : ∀ (d : ℕ) (w : Fin c.arity), (w : ℕ) - j = d →
      (j : ℕ) < w → (c.rank w : ℕ) < c.rank j →
      ∃ m : Fin c.arity, (j : ℕ) < m ∧ (c.rank m : ℕ) < c.rank j ∧
        ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < m → c.rank j ≤ c.rank k := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w _ hjw hrw
    by_cases h3 : ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < w → c.rank j ≤ c.rank k
    · exact ⟨w, hjw, hrw, h3⟩
    · push Not at h3
      obtain ⟨k, hkj, hkw, hklt⟩ := h3
      exact hd' ((k : ℕ) - j) (by omega) k (by rfl) hkj hklt
  obtain ⟨r, hrj, hrr_lt, hr_interval⟩ :=
    aux ((p : ℕ) - j) p (by rfl) (by omega) (by omega : (c.rank p : ℕ) < c.rank j)
  have h_ex : ∃ m : Fin c.arity, (j : ℕ) < m ∧ (c.rank m : ℕ) < c.rank j ∧
      ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < m → c.rank j ≤ c.rank k :=
    ⟨r, hrj, hrr_lt, hr_interval⟩
  set r' := Classical.choose h_ex
  have hr'_spec : (j : ℕ) < r' ∧ (c.rank r' : ℕ) < c.rank j ∧
      ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < r' → c.rank j ≤ c.rank k :=
    Classical.choose_spec h_ex
  have hpar_j : c.parent j = some r' := by
    rw [MComponent.parent]
    split
    · rfl
    · rename_i hneg
      exact absurd h_ex hneg
  refine ⟨r', hpar_j, hr'_spec.1, ?_⟩
  by_contra hcontr
  have hrp : (p : ℕ) < (r' : ℕ) := by omega
  have hle := hr'_spec.2.2 p (by omega) hrp
  omega

/-- The `walkUp` succ equation. -/
@[simp] theorem walkUp_succ (fuel : ℕ) (j : Fin c.arity) :
    c.walkUp (fuel + 1) j = (c.rank j).val :: match c.parent j with
                | none => ([] : List ℕ)
                | some p => if (j : ℕ) < (p : ℕ) then c.walkUp fuel p else [] := rfl

/-- Every rank on the walk-up comes from a position at or after the start. -/
lemma walkUp_mem_rank_pos :
    ∀ (fuel : ℕ) (i : Fin c.arity) (r : ℕ), r ∈ c.walkUp fuel i →
      ∃ u : Fin c.arity, (c.rank u).val = r ∧ (i : ℕ) ≤ (u : ℕ) := by
  intro fuel
  induction fuel with
  | zero => intro i r hr; cases hr
  | succ fuel ih =>
    intro i r hr
    rw [MComponent.walkUp_succ] at hr
    rcases List.mem_cons.mp hr with rfl | hm
    · exact ⟨i, rfl, Nat.le_refl _⟩
    · cases hc : c.parent i with
      | none => simp [hc] at hm
      | some p =>
        simp only [hc] at hm
        split at hm
        · obtain ⟨u, hu_rank, hu_ge⟩ := ih p r hm
          exact ⟨u, hu_rank, Nat.le_trans (Nat.le_of_lt (parent_right_of c hc)) hu_ge⟩
        · simp at hm

/-- The walk stabilizes once the fuel covers the remaining index range. -/
lemma walkUp_stable :
    ∀ (n : ℕ) (j : Fin c.arity), c.arity ≤ (j : ℕ) + n →
      c.walkUp n j = c.walkUp (n + 1) j := by
  intro n
  induction n with
  | zero => intro j h; exact absurd h (by have := j.isLt; omega)
  | succ n ih =>
    intro j h
    rw [MComponent.walkUp_succ, MComponent.walkUp_succ]
    cases hpar : c.parent j with
    | none => simp
    | some p =>
      simp only []
      by_cases hjp : (j : ℕ) < (p : ℕ)
      · rw [ite_eq_left hjp, ite_eq_left hjp]
        have : c.arity ≤ (p : ℕ) + n := by
          have := parent_right_of c hpar; omega
        exact congrArg _ (ih p this)
      · rw [ite_eq_right hjp, ite_eq_right hjp]

/-- Walking `d` steps with `d ≥ arity - j` reaches the full chain. -/
lemma walkUp_stable_ge {j : Fin c.arity} {d : ℕ} (hd : c.arity ≤ (j : ℕ) + d) (n : ℕ) :
    c.walkUp d j = c.walkUp (d + n) j := by
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    have h2 : d + (n + 1) = (d + n) + 1 := by omega
    rw [h2, ← walkUp_stable c (d + n) j (by omega)]
    exact ih

/-- Every rank on the walk-up chain is `≤ rank j`. -/
lemma walkUp_rank_le_head :
    ∀ (fuel : ℕ) (j : Fin c.arity), ∀ y ∈ c.walkUp fuel j, y ≤ (c.rank j).val := by
  intro fuel
  induction fuel with
  | zero => intro j y hy; simp [MComponent.walkUp] at hy
  | succ f ih =>
    intro j y hy
    rw [MComponent.walkUp_succ] at hy
    rcases List.mem_cons.mp hy with hy_head | hy_tail
    · rw [hy_head]
    · cases hpar : c.parent j with
      | none => simp [hpar] at hy_tail
      | some p =>
        simp only [hpar] at hy_tail
        by_cases hjp : (j : ℕ) < (p : ℕ)
        · rw [ite_eq_left hjp] at hy_tail
          have h1 := ih p y hy_tail
          have h2 := parent_rank_lt c hpar
          omega
        · rw [ite_eq_right hjp] at hy_tail
          simp at hy_tail

/-- Walk-up decomposition at a parent. -/
lemma walkUp_cons (fuel : ℕ) (j p : Fin c.arity) (hpar : c.parent j = some p) :
    c.walkUp (fuel + 1) j = (c.rank j).val :: c.walkUp fuel p := by
  have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c hpar
  rw [MComponent.walkUp_succ]
  simp only [hpar, ite_eq_left hjp]

/-- Walk-up decomposition at a root. -/
lemma walkUp_cons_none (fuel : ℕ) (j : Fin c.arity) (hpar : c.parent j = none) :
    c.walkUp (fuel + 1) j = [(c.rank j).val] := by
  rw [MComponent.walkUp_succ]
  simp [hpar]

/-- Position-aware fuel-monotonicity of `walkUp`. -/
lemma walkUp_extra_left (extra : ℕ) (k : Fin c.arity) :
    c.walkUp (c.arity + extra - (k : ℕ)) k = c.walkUp (c.arity - (k : ℕ)) k := by
  have h := walkUp_stable_ge c (j := k) (d := c.arity - (k : ℕ)) (by omega) extra
  rw [show c.arity - (k : ℕ) + extra = c.arity + extra - (k : ℕ) from by omega] at h
  exact h.symm

/-- A parent extends the rank-profile by the child's rank. -/
lemma rankProfile_cons_parent (hpos : 0 < c.arity) {j p : Fin c.arity}
    (hpar : c.parent j = some p) :
    c.rankProfile j = c.rankProfile p ++ [(c.rank j).val] := by
  have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c hpar
  change (c.walkUp c.arity j).reverse = (c.walkUp c.arity p).reverse ++ [(c.rank j).val]
  rw [show c.arity = (c.arity - 1) + 1 from by omega,
      walkUp_cons c (c.arity - 1) j p hpar, List.reverse_cons]
  congr 1
  have h_lhs : c.walkUp (c.arity - 1) p = c.walkUp (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 = c.arity + (p - 1) - (p : ℕ) from by omega]
    exact walkUp_extra_left c (p - 1) p
  have h_rhs : c.walkUp (c.arity - 1 + 1) p = c.walkUp (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 + 1 = c.arity + p - (p : ℕ) from by omega]
    exact walkUp_extra_left c p p
  rw [h_lhs, h_rhs]

/-- A rank on the profile's chain comes from a node at position `≥` the start. -/
lemma rankProfile_mem_pos (i : Fin c.arity) (r : ℕ) (hr : r ∈ c.rankProfile i) :
    ∃ u : Fin c.arity, (c.rank u).val = r ∧ (i : ℕ) ≤ (u : ℕ) := by
  rw [MComponent.rankProfile, List.mem_reverse] at hr
  exact walkUp_mem_rank_pos c c.arity i r hr

/-- The last element of the rank-profile is the position's rank. -/
lemma rankProfile_last (hpos : 0 < c.arity) (i : Fin c.arity) :
    (c.rankProfile i).getLast? = some (c.rank i) := by
  change (c.walkUp c.arity i).reverse.getLast? = some (c.rank i)
  rw [List.getLast?_reverse]
  cases h : c.arity
  · omega
  · simp [MComponent.walkUp]

/-- **Profile prefix:** a rank on `i`'s chain means `i`'s profile extends that
    node's profile. -/
lemma rankProfile_prefix_of_mem {i u : Fin c.arity}
    (h : (c.rank u).val ∈ c.rankProfile i) :
    ∃ rest, c.rankProfile i = c.rankProfile u ++ rest := by
  have key : ∀ (fuel : ℕ) (i' u' : Fin c.arity), (c.rank u').val ∈ c.walkUp fuel i' →
      ∃ pre : List ℕ, pre.length ≤ fuel ∧ ((i' : ℕ) + pre.length ≤ (u' : ℕ)) ∧
        c.walkUp fuel i' = pre ++ c.walkUp (fuel - pre.length) u' := by
    intro fuel
    induction fuel with
    | zero => intro i' u' hr; cases hr
    | succ fuel ih =>
      intro i' u' hr
      rw [MComponent.walkUp_succ] at hr
      rcases List.mem_cons.mp hr with hr_eq | hm
      · have hval : c.rank u' = c.rank i' := Fin.val_injective hr_eq
        have hue : u' = i' := c.rank_injective hval
        subst hue
        exact ⟨[], by simp, by simp, by simp⟩
      · cases hc : c.parent i' with
        | none => simp [hc] at hm
        | some p =>
          simp only [hc] at hm
          by_cases hjp : (i' : ℕ) < (p : ℕ)
          · rw [ite_eq_left hjp] at hm
            obtain ⟨pre, hplen, hidx, hpre⟩ := ih p u' hm
            have hlen' : ((c.rank i').val :: pre).length = pre.length + 1 := by simp
            refine ⟨(c.rank i').val :: pre, ?_, ?_, ?_⟩
            · simp only [hlen']; omega
            · simp only [hlen']
              have := parent_right_of c hc
              omega
            · have hfu : fuel + 1 - ((c.rank i').val :: pre).length = fuel - pre.length := by
                rw [hlen']; omega
              rw [MComponent.walkUp_succ, hfu]
              simp only [hc, ite_eq_left hjp, hpre, List.cons_append]
          · rw [ite_eq_right hjp] at hm; simp at hm
  rw [MComponent.rankProfile, List.mem_reverse] at h
  obtain ⟨pre, hplen, hidx, hsplit⟩ := key c.arity i u h
  have hconv : c.walkUp (c.arity - pre.length) u = c.walkUp c.arity u := by
    have h1 : c.arity ≤ (u : ℕ) + (c.arity - pre.length) := by omega
    have h2 := walkUp_stable_ge (c := c) (j := u) (d := c.arity - pre.length) h1 pre.length
    rw [show (c.arity - pre.length) + pre.length = c.arity from by omega] at h2
    exact h2
  refine ⟨pre.reverse, ?_⟩
  rw [MComponent.rankProfile, hsplit, hconv, List.reverse_append, MComponent.rankProfile]

/-- The rank-profile is strictly increasing. -/
lemma rankProfile_strictly_increasing (i : Fin c.arity) :
    List.Pairwise (· < ·) (c.rankProfile i) := by
  change List.Pairwise (· < ·) (c.walkUp c.arity i).reverse
  rw [List.pairwise_reverse]
  have aux : ∀ (fuel : ℕ) (j : Fin c.arity),
      List.Pairwise (fun x y => y < x) (c.walkUp fuel j) := by
    intro fuel
    induction fuel with
    | zero => intro j; simp [MComponent.walkUp]
    | succ fuel ih =>
      intro j
      cases hpar : c.parent j with
      | none =>
        simp only [MComponent.walkUp_succ, hpar]
        simp
      | some p =>
        simp only [MComponent.walkUp_succ, hpar]
        by_cases hjp : (j : ℕ) < (p : ℕ)
        · rw [ite_eq_left hjp]
          apply List.Pairwise.cons
          · intro y hy
            have hpar_lt : c.rank p < c.rank j := parent_rank_lt c hpar
            have h_bound := walkUp_rank_le_head c fuel p y hy
            omega
          · exact ih p
        · rw [ite_eq_right hjp]; simp
  exact aux c.arity i

/-- In a strictly-increasing list every element is `≤` the last. -/
private lemma pairwise_lt_le_getLast {l : List ℕ} (h : l.Pairwise (· < ·)) :
    ∀ x ∈ l, x ≤ l.getLast?.getD 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a rest ih =>
    intro x hx
    simp only [List.pairwise_cons] at h
    obtain ⟨hall, hrest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · cases rest with
      | nil => simp
      | cons b t =>
        have hmem_b : b ∈ b :: t := by simp
        have hab : x < b := hall b hmem_b
        have hle := ih hrest b hmem_b
        change x ≤ (b :: t).getLast?.getD 0
        omega
    · have hle := ih hrest x hx_rest
      obtain ⟨z, hz⟩ : ∃ z, rest.getLast? = some z := by
        cases rest with
        | nil => exact absurd hx_rest (by simp)
        | cons b t => exact ⟨t.getLast?.getD b, by simp [List.getLast?_cons]⟩
      rw [hz] at hle
      have hle' : x ≤ z := by simpa using hle
      have hEq : (a :: rest).getLast?.getD 0 = z := by
        rw [List.getLast?_cons, hz]
        simp
      omega

/-- Every element of the rank-profile is at most its last element. -/
lemma rankProfile_elems_le (i : Fin c.arity) :
    ∀ x ∈ c.rankProfile i, x ≤ (c.rank i).val := by
  have hpair := rankProfile_strictly_increasing c i
  have hlast := rankProfile_last c (hpos := by have := i.isLt; omega) i
  intro x hx
  have hxl := pairwise_lt_le_getLast hpair x hx
  rw [hlast] at hxl
  simpa using hxl

/-- The head of the rank-profile (the chain root's rank) is at most every rank
    at or after `u`. -/
lemma rankProfile_head_le (u : Fin c.arity) :
    ∃ (h : ℕ) (t : List ℕ) (j₀ : Fin c.arity),
      c.rankProfile u = h :: t ∧ (u : ℕ) ≤ (j₀ : ℕ) ∧
      h = (c.rank j₀).val ∧
      ∀ z : Fin c.arity, (u : ℕ) ≤ (z : ℕ) → h ≤ (c.rank z : ℕ) := by
  have main : ∀ (m : ℕ) (u : Fin c.arity), (c.arity : ℕ) - (u : ℕ) = m →
      ∃ (h : ℕ) (t : List ℕ) (j₀ : Fin c.arity),
        c.rankProfile u = h :: t ∧ (u : ℕ) ≤ (j₀ : ℕ) ∧
        h = (c.rank j₀).val ∧
        ∀ z : Fin c.arity, (u : ℕ) ≤ (z : ℕ) → h ≤ (c.rank z : ℕ) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' ih u hmu
    by_cases hp : c.parent u = none
    · have hrp : c.rankProfile u = [(c.rank u).val] :=
        rankProfile_root c (hpos := by have := u.isLt; omega) hp
      refine ⟨(c.rank u).val, [], u, hrp, le_refl _, rfl, ?_⟩
      intro z huz
      rcases Nat.lt_or_eq_of_le huz with hlt | heq
      · exact parent_none_no_smaller c hp hlt
      · have huz' : u = z := Fin.ext heq
        subst huz'
        exact le_refl _
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hp
      have hpar : c.parent u = some y := hy.symm
      have hlt : (u : ℕ) < (y : ℕ) := parent_right_of c hpar
      have hrp : c.rankProfile u = c.rankProfile y ++ [(c.rank u).val] :=
        rankProfile_cons_parent c (hpos := by have := u.isLt; omega) hpar
      have h_y_lt : (c.rank y : ℕ) < (c.rank u : ℕ) := parent_rank_lt c hpar
      obtain ⟨hy₀, ty₀, jy, hyt, hjy, hjy_eq, hbound⟩ := ih (c.arity - y) (by omega) y rfl
      have hpair := rankProfile_strictly_increasing c y
      have hlast := rankProfile_last c (hpos := by have := u.isLt; omega) y
      have hxl := pairwise_lt_le_getLast hpair hy₀ (by rw [hyt]; exact List.mem_cons_self)
      have h_head_y : hy₀ ≤ (c.rank y : ℕ) := by
        rw [hlast] at hxl
        exact hxl
      have hu_eq : c.rankProfile u = hy₀ :: (ty₀ ++ [(c.rank u).val]) := by
        rw [hrp, hyt, List.cons_append]
      refine ⟨hy₀, ty₀ ++ [(c.rank u).val], jy, hu_eq, by omega, hjy_eq, ?_⟩
      intro z huz
      rcases Nat.lt_trichotomy (z : ℕ) (y : ℕ) with hzy | heqzy | hzy
      · rcases Nat.lt_or_eq_of_le huz with hzz | hzz
        · have h_int : (c.rank u : ℕ) ≤ (c.rank z : ℕ) := parent_interval c hpar hzz hzy
          omega
        · have hzz' : u = z := Fin.ext hzz
          subst hzz'
          omega
      · have hzy' : y = z := Fin.ext heqzy.symm
        subst hzy'
        exact h_head_y
      · exact hbound z (by omega)
  obtain ⟨h, t, j₀, hrp, hj₀, hj₀_eq, hh⟩ := main ((c.arity : ℕ) - (u : ℕ)) u rfl
  exact ⟨h, t, j₀, hrp, hj₀, hj₀_eq, hh⟩

/-- A root's rank is a strict lower bound for ranks on any strictly-right
    profile. -/
lemma rankProfile_elements_strict_bound {i m : Fin c.arity} (hpi : c.parent i = none)
    (him : (i : ℕ) < (m : ℕ)) (x : ℕ) (hx : x ∈ c.rankProfile m) :
    (c.rank i).val < x := by
  obtain ⟨u, hu, _⟩ := rankProfile_mem_pos c m x hx
  rw [← hu]
  exact parent_strict_rank c hpi (by omega)

/-- **Profile extension:** if `k` is strictly between `i` and its parent `p`,
    then `k`'s profile extends `p`'s by a tail all `> rank i`. -/
lemma rankProfile_extends {i p : Fin c.arity} (hpar : c.parent i = some p)
    {k : Fin c.arity} (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ middle : List ℕ, c.rankProfile k = c.rankProfile p ++ middle ∧
      ∀ x ∈ middle, (c.rank i).val < x := by
  have hrank_p_lt_i : c.rank p < c.rank i := parent_rank_lt c hpar
  have aux : ∀ (d : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → (k : ℕ) < (p : ℕ) → (p : ℕ) - (k : ℕ) - 1 = d →
      ∃ middle : List ℕ, c.rankProfile k = c.rankProfile p ++ middle ∧
        ∀ x ∈ middle, (c.rank i).val < x := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' k hik hkp hdeq
    have hrank_i_le_k : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
    have hrank_p_lt_k : (c.rank p : ℕ) < (c.rank k : ℕ) := by omega
    by_cases hpar_k : c.parent k = none
    · have : (c.rank k : ℕ) ≤ (c.rank p : ℕ) := parent_none_no_smaller c hpar_k (by omega)
      omega
    · obtain ⟨t, hpar_t⟩ := Option.ne_none_iff_exists.mp hpar_k
      have hpar_t : c.parent k = some t := hpar_t.symm
      have hkt : (k : ℕ) < (t : ℕ) := parent_right_of c hpar_t
      have ht_le_p : (t : ℕ) ≤ (p : ℕ) := by
        by_contra hgt
        have hp_lt_t : (p : ℕ) < t := by omega
        have hle := parent_interval c hpar_t (by omega) hp_lt_t
        omega
      have hrp_k : c.rankProfile k = c.rankProfile t ++ [(c.rank k).val] :=
        rankProfile_cons_parent c (hpos := by omega) hpar_t
      have hrank_i_lt_k : (c.rank i).val < (c.rank k : ℕ) := by
        have hne : k ≠ i := by omega
        have hne_rank : c.rank k ≠ c.rank i := fun h => hne (c.rank_injective h)
        omega
      by_cases hteq : (t : ℕ) = (p : ℕ)
      · have : t = p := Fin.eq_of_val_eq hteq
        subst this
        refine ⟨[(c.rank k).val], ⟨?_, ?_⟩⟩
        · rw [hrp_k]
        · intro x hx
          rw [List.mem_cons] at hx
          cases hx with
          | inl h => rw [h]; exact hrank_i_lt_k
          | inr h => simp at h
      · have htp : (t : ℕ) < (p : ℕ) := by omega
        have hd'' : (p : ℕ) - (t : ℕ) - 1 < d' := by omega
        have hih := hd' ((p : ℕ) - (t : ℕ) - 1) hd'' t (by omega) htp (by rfl)
        obtain ⟨middle', hih_eq, hih_lt⟩ := hih
        refine ⟨middle' ++ [(c.rank k).val], ⟨?_, ?_⟩⟩
        · rw [hrp_k, hih_eq, List.append_assoc]
        · intro x hx
          rw [List.mem_append, List.mem_cons] at hx
          cases hx with
          | inl hx_mid => exact hih_lt x hx_mid
          | inr h => cases h with
            | inl heq => rw [heq]; exact hrank_i_lt_k
            | inr h => simp at h
  obtain ⟨middle, h_eq, h_lt⟩ := aux ((p : ℕ) - (k : ℕ) - 1) k hik hkp (by rfl)
  exact ⟨middle, h_eq, h_lt⟩


/-- View a non-empty `MComponent` as a basic `Component`, so the base
    rank-tree/profile machinery can be reused on the modular terminal tuple. -/
noncomputable def toComponent (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    Component Q poolSize where
  arity := c.arity
  arity_pos := hpos
  sets := c.sets
  rank := c.rank
  rank_injective := c.rank_injective
  disjoint := c.disjoint
  nonempty := hne

@[simp] lemma toComponent_arity (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).arity = c.arity := rfl

@[simp] lemma toComponent_sets (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).sets = c.sets := rfl

@[simp] lemma toComponent_rank (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).rank = c.rank := rfl

@[simp] lemma toComponent_Qt (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty) :
    (c.toComponent hpos hne).Qt = c.Qt := rfl

/-- `toComponent` commutes with the rank-tree parent. -/
lemma toComponent_parent (hpos : 0 < c.arity) (hne : ∀ i, (c.sets i).Nonempty)
    (i : Fin c.arity) :
    (c.toComponent hpos hne).parent i = c.parent i := rfl

end MComponent

/-- **Fixed construction parameters** (opt:146–158): `m` determinization
    tuples, tuple `i` responsible for the states `prt i`.  Responsibilities
    are pairwise disjoint.  (SCC-preservation and coverage of the
    non-rejecting SCCs are hypotheses of the correctness theorem, not
    type-level constraints.) -/
structure ModularSetup (Q : Type*) where
  /-- Number of determinization tuples. -/
  m : ℕ
  /-- Responsibility map `prt`. -/
  prt : Fin m → Set Q
  /-- Responsibilities are pairwise disjoint. -/
  prt_disjoint : ∀ i j : Fin m, i ≠ j → Disjoint (prt i) (prt j)

namespace ModularSetup

/-- The single-tuple setup: everything is assigned to tuple `0`. -/
def single : ModularSetup Q where
  m := 1
  prt := fun _ => Set.univ
  prt_disjoint := by intro i j hij; exact absurd (Subsingleton.elim i j) hij

end ModularSetup

/-- A **modular macro-state** `((α_i, t_i)_{i=1}^m, B)` (opt:160–168).

    Invariants: ranks are globally distinct (`rank_disjoint`); tracked sets
    are pairwise disjoint across components and from the buffer; each tuple
    only tracks states in its responsibility `prt i`; the buffer only holds
    states outside every responsibility.

    Construction-specific facts (`poolSize` = total arity after `normalize`,
    dense ranks, one component for the basic construction) are *not*
    type-level constraints — they are hypothesized where needed (D4/D11). -/
@[ext] structure MacroState (Q : Type*) (σ : ModularSetup Q) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The `m` components. -/
  comps : Fin σ.m → MComponent Q poolSize
  /-- States not managed by any tuple. -/
  buffer : Set Q
  /-- Global rank injectivity. -/
  rank_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).rankSet (comps j).rankSet
  /-- Tracked sets are pairwise disjoint across components. -/
  sets_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).Qt (comps j).Qt
  /-- Tuple `i` only tracks states in its responsibility. -/
  tracked_subset : ∀ i, (comps i).Qt ⊆ σ.prt i
  /-- The buffer is disjoint from every tuple. -/
  buffer_disjoint : ∀ i, Disjoint buffer (comps i).Qt
  /-- The buffer holds only unassigned states. -/
  buffer_subset : buffer ⊆ (⋃ i, σ.prt i)ᶜ

namespace MacroState

variable {σ : ModularSetup Q} (s : MacroState Q σ)

/-- All states tracked by the macro-state: buffer plus all components. -/
def Qs : Set Q := s.buffer ∪ ⋃ i, (s.comps i).Qt

/-- Membership in `Qs`. -/
lemma mem_Qs {q : Q} :
    q ∈ s.Qs ↔ q ∈ s.buffer ∨ ∃ i : Fin σ.m, q ∈ (s.comps i).Qt := by
  simp [Qs]

/-- A state is tracked by at most one component (disjointness). -/
lemma comp_unique {q : Q} {i j : Fin σ.m}
    (hi : q ∈ (s.comps i).Qt) (hj : q ∈ (s.comps j).Qt) : i = j := by
  by_contra hne
  exact (Set.disjoint_left.mp (s.sets_disjoint i j hne) hi) hj

/-- **`hΔ` for a `Qt`-closed tuple:** if every successor of a state tracked by
    tuple `i` stays in `prt i` and the leftmost set of tuple `i` is non-empty,
    then some reduced successor of the leftmost set stays in `prt i`.  This is
    the settled-tuple condition `hΔ` discharged for a tuple whose tracked set is
    successor-closed (weaker than `prt i`-closed since `Qt ⊆ prt i`). -/
lemma reducedSucc_zero_inter_prt_nonempty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (i : Fin σ.m) (x : Symbol)
    (hclosed : ∀ q ∈ (s.comps i).Qt, ∀ x q', nba.Tr q x q' → q' ∈ σ.prt i)
    (har : 0 < (s.comps i).arity)
    (hne : ((s.comps i).sets ⟨0, har⟩).Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    (((s.comps i).reducedSucc nba ⟨0, har⟩ x) ∩ σ.prt i).Nonempty := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨q', hq'⟩ := htotal q x
  refine ⟨q', ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [LTS.mem_setImage]; exact ⟨q, hq, hq'⟩
    · rw [MComponent.leftUnion_zero (s.comps i) har]
      intro hmem
      rw [LTS.mem_setImage] at hmem
      obtain ⟨r, hr, -⟩ := hmem
      exact hr
  · exact hclosed q (Set.mem_iUnion.mpr ⟨⟨0, har⟩, hq⟩) x q' hq'

/-- The basic-case macro-state: one component, empty buffer, everything
    assigned to tuple `0`. -/
def single (poolSize : ℕ) (c : Component Q poolSize) :
    MacroState Q (ModularSetup.single (Q := Q)) where
  poolSize := poolSize
  comps := fun _ => .ofComponent c
  buffer := ∅
  rank_disjoint := by
    intro i j hij
    exact absurd (Fin.ext (by have hi := i.isLt; have hj := j.isLt
                              simp only [ModularSetup.single] at hi hj; omega)) hij
  sets_disjoint := by
    intro i j hij
    exact absurd (Fin.ext (by have hi := i.isLt; have hj := j.isLt
                              simp only [ModularSetup.single] at hi hj; omega)) hij
  tracked_subset := by intro i; exact Set.subset_univ _
  buffer_disjoint := by intro i; simp
  buffer_subset := by simp

end MacroState

/-! ## `relocate` (opt:216–234)

The one genuinely new operation of the modular construction.  After `step` on
each tuple (and on the buffer image), states may sit in the wrong tuple;
`relocate` removes them and re-adds them to their responsible tuple as a fresh
rightmost set, or keeps them in the buffer when they belong to no tuple.

This section defines the placement sets and proves the two coverage
identities used by the invariant proofs. -/

namespace Relocate

variable {Q : Type*} {σ : ModularSetup Q} {poolSize : ℕ}

/-- `U := ⋃ᵢ prt(i)`: all states managed by some tuple. -/
def U (σ : ModularSetup Q) : Set Q := ⋃ i, σ.prt i

/-- `W₀ := B̃ ∩ U`: buffer-image states that belong to some tuple (opt:222). -/
def W0 (σ : ModularSetup Q) (Btilde : Set Q) : Set Q := Btilde ∩ U σ

/-- `Wᵢ := Q_{t̃ᵢ} \ prt(i)`: wrongly placed states of tuple `i` (opt:223). -/
def Wi (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (i : Fin σ.m) : Set Q := (comps i).Qt \ σ.prt i

/-- `W := W₀ ∪ ⋃ᵢ Wᵢ`: all reached states to (re)place. -/
def Wall (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) : Set Q := W0 σ Btilde ∪ ⋃ i, Wi σ comps i

/-- The new buffer `B̊` (opt:224–225): reached states outside every `prt(i)`.
    `Bcircle_eq` shows the equivalent closed form `(B̃ ∪ ⋃ᵢ Wᵢ) ∩ Uᶜ`. -/
def Bcircle (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) : Set Q :=
  (Btilde \ W0 σ Btilde) ∪ ((⋃ i, Wi σ comps i) \ U σ)

/-- `Wᵢ` as a complement intersection. -/
lemma Wi_eq (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m) :
    Wi σ comps i = (comps i).Qt ∩ (σ.prt i)ᶜ := by
  ext q; simp [Wi]

/-- Membership in `W₀`. -/
lemma mem_W0 {Btilde : Set Q} {q : Q} :
    q ∈ W0 σ Btilde ↔ q ∈ Btilde ∧ q ∈ U σ := by
  simp [W0]

/-- **Buffer identity (opt:224):** `B̊ = (B̃ ∪ ⋃ᵢ Wᵢ) ∩ Uᶜ`. -/
lemma Bcircle_eq (comps : Fin σ.m → MComponent Q poolSize) (Btilde : Set Q) :
    Bcircle σ comps Btilde = (Btilde ∪ ⋃ i, Wi σ comps i) ∩ (U σ)ᶜ := by
  ext q
  simp only [Bcircle, W0, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_iUnion, Set.mem_compl_iff]
  constructor
  · rintro (⟨hB, hnot⟩ | ⟨⟨i, hWi⟩, hnotU⟩)
    · exact ⟨Or.inl hB, fun hU => hnot ⟨hB, hU⟩⟩
    · exact ⟨Or.inr ⟨i, hWi⟩, hnotU⟩
  · rintro ⟨hB | ⟨i, hWi⟩, hnotU⟩
    · exact Or.inl ⟨hB, fun h => hnotU h.2⟩
    · exact Or.inr ⟨⟨i, hWi⟩, hnotU⟩

/-- The kept part of tuple `i`'s sets: `S̃ᵢⱼ \ Wᵢ`. -/
def Scircle (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (i : Fin σ.m) (j : Fin (comps i).arity) : Set Q :=
  (comps i).sets j \ Wi σ comps i

/-- **`S_circle` as a responsibility intersection:** the kept part of a set is
    exactly its states in `prt i` (states outside the responsibility are the
    wrongly-placed ones removed by `Wᵢ`). -/
lemma Scircle_eq_inter_prt (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m)
    (j : Fin (comps i).arity) :
    Scircle σ comps i j = (comps i).sets j ∩ σ.prt i := by
  ext q
  rw [Scircle, Wi_eq]
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨hq, hnot⟩
    refine ⟨hq, ?_⟩
    by_contra hprt
    exact hnot ⟨Set.mem_iUnion.mpr ⟨j, hq⟩, hprt⟩
  · rintro ⟨hq, hprt⟩
    exact ⟨hq, fun h => h.2 hprt⟩

/-- The kept part of a set is a subset of the original set. -/
lemma Scircle_subset (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m)
    (j : Fin (comps i).arity) :
    Scircle σ comps i j ⊆ (comps i).sets j := by
  rw [Scircle_eq_inter_prt]; exact Set.inter_subset_left

/-- The fresh rightmost set of tuple `i` (opt:229–230): reached states of
    `prt(i)` that tuple `i` does not already track. -/
def Snew (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) (i : Fin σ.m) : Set Q :=
  (Wall σ comps Btilde ∩ σ.prt i) \ (comps i).Qt

/-- **Tuple identity (opt:227–230):** after relocate, tuple `i` tracks exactly
    `(Q_{t̃ᵢ} ∪ W) ∩ prt(i)` — its own states in `prt(i)` plus the placed
    states of `W` that belong to `prt(i)`. -/
lemma Qt_after (comps : Fin σ.m → MComponent Q poolSize) (Btilde : Set Q)
    (i : Fin σ.m) :
    (⋃ j, Scircle σ comps i j) ∪ Snew σ comps Btilde i
      = ((comps i).Qt ∪ Wall σ comps Btilde) ∩ σ.prt i := by
  have h1 : (⋃ j, Scircle σ comps i j) = (comps i).Qt \ Wi σ comps i := by
    ext q
    simp only [Scircle, Set.mem_iUnion, Set.mem_sdiff, MComponent.mem_Qt]
    constructor
    · rintro ⟨j, hq, hnot⟩; exact ⟨⟨j, hq⟩, hnot⟩
    · rintro ⟨⟨j, hq⟩, hnot⟩; exact ⟨j, hq, hnot⟩
  have h2 : (comps i).Qt \ Wi σ comps i = (comps i).Qt ∩ σ.prt i := by
    ext q
    simp only [Wi, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h3 : ((comps i).Qt ∩ σ.prt i) ∪
        ((Wall σ comps Btilde ∩ σ.prt i) \ (comps i).Qt)
      = ((comps i).Qt ∪ Wall σ comps Btilde) ∩ σ.prt i := by
    ext q
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [h1, h2]
  simp only [Snew]
  exact h3

end Relocate

/-! ## Assembling `relocate` into a modular macro-state (opt:209–252) -/

/-- **Intermediate state after `step`, before `relocate`** (opt:216–221):
    per-tuple components with possibly misplaced states, the buffer image
    `B̃`, and global rank injectivity (the modular `step` allocates fresh
    ranks globally).  Cross-tuple set disjointness is *not* assumed — the
    same state can be reached from different tuples. -/
structure StepState (Q : Type*) (σ : ModularSetup Q) where
  /-- Size of the shared rank pool after `step`. -/
  poolSize : ℕ
  /-- The stepped components, before relocation. -/
  comps : Fin σ.m → MComponent Q poolSize
  /-- The step image of the buffer, `B̃`. -/
  buffer : Set Q
  rank_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).rankSet (comps j).rankSet

namespace StepState

variable {σ : ModularSetup Q} (t : StepState Q σ)

/-- The set tuple of the relocated component: kept sets minus `Wᵢ`, then the
    fresh rightmost set `S_new`. -/
def relocatedSets (i : Fin σ.m) (j : Fin ((t.comps i).arity + 1)) : Set Q :=
  Fin.lastCases (Relocate.Snew σ t.comps t.buffer i)
    (fun j' => Relocate.Scircle σ t.comps i j') j

/-- The rank function of the relocated component: kept ranks, then the fresh
    rank `poolSize + i` for the rightmost set (opt:232–233: "assigned some
    fresh rank higher than all currently assigned ranks"). -/
def relocatedRank (i : Fin σ.m) (j : Fin ((t.comps i).arity + 1)) :
    Fin (t.poolSize + σ.m) :=
  Fin.lastCases ⟨t.poolSize + i, by have := i.isLt; omega⟩
    (fun j' => Fin.castLE (Nat.le_add_right t.poolSize σ.m) ((t.comps i).rank j')) j

@[simp] lemma relocatedSets_last (i : Fin σ.m) :
    relocatedSets t i (Fin.last (t.comps i).arity) =
      Relocate.Snew σ t.comps t.buffer i := by
  simp only [relocatedSets]
  rw [Fin.lastCases_last]

@[simp] lemma relocatedSets_castSucc (i : Fin σ.m) (j' : Fin (t.comps i).arity) :
    relocatedSets t i (Fin.castSucc j') = Relocate.Scircle σ t.comps i j' := by
  simp only [relocatedSets]
  rw [Fin.lastCases_castSucc]

@[simp] lemma relocatedRank_last (i : Fin σ.m) :
    relocatedRank t i (Fin.last (t.comps i).arity) =
      ⟨t.poolSize + i, by have := i.isLt; omega⟩ := by
  simp only [relocatedRank]
  rw [Fin.lastCases_last]

@[simp] lemma relocatedRank_castSucc (i : Fin σ.m) (j' : Fin (t.comps i).arity) :
    relocatedRank t i (Fin.castSucc j') =
      Fin.castLE (Nat.le_add_right t.poolSize σ.m) ((t.comps i).rank j') := by
  simp only [relocatedRank]
  rw [Fin.lastCases_castSucc]

/-- The relocated component for tuple `i`. -/
def relocatedComp (i : Fin σ.m) : MComponent Q (t.poolSize + σ.m) where
  arity := (t.comps i).arity + 1
  sets := relocatedSets t i
  rank := relocatedRank t i
  rank_injective := by
    intro j k h
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => rfl
      | cast k' =>
        exfalso
        have hv := congrArg Fin.val h
        simp only [relocatedRank_last, relocatedRank_castSucc, Fin.val_castLE] at hv
        have := (t.comps i).rank k' |>.isLt
        omega
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        exfalso
        have hv := congrArg Fin.val h
        simp only [relocatedRank_last, relocatedRank_castSucc, Fin.val_castLE] at hv
        have := (t.comps i).rank j' |>.isLt
        omega
      | cast k' =>
        have hv := congrArg Fin.val h
        simp only [relocatedRank_castSucc, Fin.val_castLE] at hv
        have hjk : j' = k' := (t.comps i).rank_injective (Fin.ext hv)
        rw [hjk]
  disjoint := by
    intro j k hjk
    have hbase : Disjoint (t.comps i).Qt (t.comps i).Qtᶜ := by
      rw [Set.disjoint_left]
      intro q hq hq'
      exact hq' hq
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k' =>
        simp only [relocatedSets_last, relocatedSets_castSucc]
        refine Disjoint.mono ?_ ?_ hbase.symm
        · intro q hq; exact ((Set.mem_sdiff q).mp hq).2
        · exact Set.Subset.trans Set.sdiff_subset
            (Set.subset_iUnion (fun j => (t.comps i).sets j) k')
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        simp only [relocatedSets_last, relocatedSets_castSucc]
        refine Disjoint.mono ?_ ?_ hbase
        · exact Set.Subset.trans Set.sdiff_subset
            (Set.subset_iUnion (fun j => (t.comps i).sets j) j')
        · intro q hq; exact ((Set.mem_sdiff q).mp hq).2
      | cast k' =>
        simp only [relocatedSets_castSucc]
        refine Disjoint.mono Set.sdiff_subset Set.sdiff_subset ?_
        exact (t.comps i).disjoint j' k' (fun heq => hjk (by rw [heq]))

/-- Membership in a relocated component's tracked set. -/
lemma mem_relocatedComp_Qt {i : Fin σ.m} {q : Q} :
    q ∈ (t.relocatedComp i).Qt ↔
      q ∈ (⋃ j' : Fin (t.comps i).arity, Relocate.Scircle σ t.comps i j') ∨
        q ∈ Relocate.Snew σ t.comps t.buffer i := by
  rw [MComponent.mem_Qt]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact Or.inr (by simpa only [relocatedComp, relocatedSets_last] using hj)
    | cast j' =>
      exact Or.inl (Set.mem_iUnion.mpr
        ⟨j', by simpa only [relocatedComp, relocatedSets_castSucc] using hj⟩)
  · rintro (h | hnew)
    · rcases Set.mem_iUnion.mp h with ⟨j', hj⟩
      exact ⟨Fin.castSucc j', by simpa only [relocatedComp, relocatedSets_castSucc] using hj⟩
    · exact ⟨Fin.last _, by simpa only [relocatedComp, relocatedSets_last] using hnew⟩

/-- **Tuple identity:** after relocate, tuple `i` tracks exactly
    `(Q_{t̃ᵢ} ∪ W) ∩ prt(i)` (`Relocate.Qt_after`). -/
lemma relocatedComp_Qt (i : Fin σ.m) :
    (t.relocatedComp i).Qt =
      ((t.comps i).Qt ∪ Relocate.Wall σ t.comps t.buffer) ∩ σ.prt i := by
  ext q
  rw [mem_relocatedComp_Qt, ← Relocate.Qt_after, Set.mem_union]

/-- **`relocate` tracks every reached state**: a state of the stepped tuples or
    of the buffer image ends up in its responsible tuple's relocated component,
    and in the new buffer if it belongs to no responsibility. -/
lemma relocate_tracks (t : StepState Q σ) {q' : Q}
    (hq' : q' ∈ t.buffer ∪ ⋃ j, (t.comps j).Qt) :
    (∀ j : Fin σ.m, q' ∈ σ.prt j → q' ∈ (t.relocatedComp j).Qt) ∧
    (q' ∉ Relocate.U σ → q' ∈ Relocate.Bcircle σ t.comps t.buffer) := by
  rw [Set.mem_union] at hq'
  constructor
  · intro j hj
    rw [t.relocatedComp_Qt]
    refine ⟨?_, hj⟩
    rcases hq' with hb | hcomp
    · right
      exact Or.inl ⟨hb, Set.mem_iUnion.mpr ⟨j, hj⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcomp
      by_cases hij : i = j
      · left
        subst hij
        exact hi
      · right
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, hi, ?_⟩)
        intro hpi
        exact (Set.disjoint_left.mp (σ.prt_disjoint i j hij) hpi) hj
  · intro hnotU
    rcases hq' with hb | hcomp
    · left
      exact ⟨hb, fun hw0 => hnotU hw0.2⟩
    · right
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcomp
      refine ⟨Set.mem_iUnion.mpr ⟨i, hi, ?_⟩, hnotU⟩
      intro hpi
      exact hnotU (Set.mem_iUnion.mpr ⟨i, hpi⟩)

end StepState

namespace MacroState

/-- **`relocate`** (opt:222–234): move wrongly placed reached states into
    their responsible tuple as a fresh rightmost set, and keep unassigned
    reached states in the buffer. -/
def relocate (t : StepState Q σ) : MacroState Q σ where
  poolSize := t.poolSize + σ.m
  comps := fun i => t.relocatedComp i
  buffer := Relocate.Bcircle σ t.comps t.buffer
  rank_disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro r hr_i hr_j
    simp only [MComponent.rankSet, Set.mem_range] at hr_i hr_j
    obtain ⟨a, ha⟩ := hr_i
    obtain ⟨b, hb⟩ := hr_j
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last =>
        have hv := congrArg Fin.val (ha.trans hb.symm)
        simp only [StepState.relocatedComp, StepState.relocatedRank_last] at hv
        exact hij (Fin.ext (by omega))
      | cast b' =>
        have hv := congrArg Fin.val (ha.trans hb.symm)
        simp only [StepState.relocatedComp, StepState.relocatedRank_last,
          StepState.relocatedRank_castSucc, Fin.val_castLE] at hv
        have := (t.comps j).rank b' |>.isLt
        omega
    | cast a' =>
      cases b using Fin.lastCases with
      | last =>
        have hv := congrArg Fin.val (ha.trans hb.symm)
        simp only [StepState.relocatedComp, StepState.relocatedRank_last,
          StepState.relocatedRank_castSucc, Fin.val_castLE] at hv
        have := (t.comps i).rank a' |>.isLt
        omega
      | cast b' =>
        have hv := congrArg Fin.val (ha.trans hb.symm)
        simp only [StepState.relocatedComp, StepState.relocatedRank_castSucc,
          Fin.val_castLE] at hv
        have hrank : (t.comps i).rank a' = (t.comps j).rank b' := Fin.ext hv
        exact (Set.disjoint_left.mp (t.rank_disjoint i j hij)
          (show (t.comps i).rank a' ∈ (t.comps i).rankSet from ⟨a', rfl⟩))
          (by rw [hrank]; exact ⟨b', rfl⟩)
  sets_disjoint := by
    intro i j hij
    refine Disjoint.mono ?_ ?_ (σ.prt_disjoint i j hij)
    · rw [t.relocatedComp_Qt]; exact Set.inter_subset_right
    · rw [t.relocatedComp_Qt]; exact Set.inter_subset_right
  tracked_subset := by
    intro i
    rw [t.relocatedComp_Qt]; exact Set.inter_subset_right
  buffer_disjoint := by
    intro i
    have hbase : Disjoint (Relocate.U σ)ᶜ (Relocate.U σ) := by
      rw [Set.disjoint_left]
      intro q hq
      exact hq
    refine Disjoint.mono ?_ ?_ hbase
    · rw [Relocate.Bcircle_eq]; exact Set.inter_subset_right
    · rw [t.relocatedComp_Qt]
      exact Set.Subset.trans Set.inter_subset_right (Set.subset_iUnion σ.prt i)
  buffer_subset := by
    rw [Relocate.Bcircle_eq]; exact Set.inter_subset_right

end MacroState

/-! ## Modular `step` (opt:216–221)

After `step` on every tuple (and on the buffer image), the tuples may still
hold states of other responsibilities; `relocate` fixes that.  Fresh
left-child ranks must be globally distinct, so tuple `i` starts its block at
the dense offset `Σ_{j<i} arity_j` (the thesis only requires "a fresh rank
higher than all currently assigned", opt:232–233). -/

namespace MacroState

/-- Recursive fresh-rank offset: `offsetNat (n+1) = offsetNat n + arity n`,
    the dense prefix sum of the arities (recursive so that no ordered
    `Finset`-sum lemmas are needed). -/
def offsetNat (s : MacroState Q σ) : (n : ℕ) → n ≤ σ.m → ℕ
  | 0, _ => 0
  | n + 1, h =>
      s.offsetNat n (Nat.le_of_succ_le h) + (s.comps ⟨n, Nat.lt_of_succ_le h⟩).arity

@[simp] lemma offsetNat_zero (s : MacroState Q σ) (h : 0 ≤ σ.m) :
    s.offsetNat 0 h = 0 := rfl

@[simp] lemma offsetNat_succ (s : MacroState Q σ) (n : ℕ) (h : n + 1 ≤ σ.m) :
    s.offsetNat (n + 1) h = s.offsetNat n (Nat.le_of_succ_le h)
      + (s.comps ⟨n, Nat.lt_of_succ_le h⟩).arity := rfl

/-- Dense fresh-rank offset of tuple `i`: the total arity of the tuples before
    it.  Tuple `i`'s left children use the ranks
    `poolSize + offset i, …, poolSize + offset i + (arity i - 1)`. -/
def offset (s : MacroState Q σ) (i : Fin σ.m) : ℕ :=
  s.offsetNat i.val (Nat.le_of_lt i.isLt)

/-- Total arity of all tuples (the end of the fresh-rank block). -/
def totalArity (s : MacroState Q σ) : ℕ := s.offsetNat σ.m le_rfl

/-- The rank-pool size after `step`: all old ranks plus one fresh rank per
    position. -/
def stepPool (s : MacroState Q σ) : ℕ := s.poolSize + s.totalArity

/-- The offset is monotone in the tuple index. -/
lemma offsetNat_mono (s : MacroState Q σ) :
    ∀ {n k : ℕ} (hn : n ≤ σ.m) (hk : k ≤ σ.m), n ≤ k →
      s.offsetNat n hn ≤ s.offsetNat k hk := by
  intro n k hn hk hnk
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this
    simp
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · have hnk' : n ≤ k := by omega
      have hmono := ih (Nat.le_of_succ_le hk) hnk'
      simp only [offsetNat_succ]
      omega
    · have : n = k + 1 := by omega
      subst this
      rfl

lemma offset_add_arity_le_total (s : MacroState Q σ) (i : Fin σ.m) :
    s.offset i + (s.comps i).arity ≤ s.totalArity := by
  have h := s.offsetNat_mono (n := i.val + 1) (k := σ.m) (by omega) le_rfl (by omega)
  simpa [offset, totalArity] using h

lemma offset_add_arity_le_offset (s : MacroState Q σ) {i j : Fin σ.m}
    (hij : (i : ℕ) < (j : ℕ)) :
    s.offset i + (s.comps i).arity ≤ s.offset j := by
  have h := s.offsetNat_mono (n := i.val + 1) (k := j.val) (by omega)
    (Nat.le_of_lt j.isLt) (by omega)
  simpa [offset] using h

/-- **Modular `step`** (opt:216–221): run `step` on every tuple with its dense
    fresh-rank offset, and take the buffer successor image `B̃ = Δ(B,x)`. -/
def mStep (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol) :
    StepState Q σ where
  poolSize := s.stepPool
  comps := fun i =>
    MComponent.step nba (s.comps i) x (s.offset i) s.stepPool
      (by
        have h1 := s.offset_add_arity_le_total i
        change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
        omega)
  buffer := nba.setImage s.buffer x
  rank_disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro r hri hrj
    simp only [MComponent.rankSet, Set.mem_range] at hri hrj
    obtain ⟨a, ha⟩ := hri
    obtain ⟨b, hb⟩ := hrj
    simp only [MComponent.step] at ha hb
    have ha_val := congrArg Fin.val ha
    have hb_val := congrArg Fin.val hb
    simp only [MComponent.stepRank] at ha_val hb_val
    by_cases hai : ((s.comps i).stepSplit a).2.val = 0 <;>
      by_cases hbj : ((s.comps j).stepSplit b).2.val = 0
    · -- both left children: fresh ranks from disjoint dense blocks
      rw [ite_eq_left hai] at ha_val
      rw [ite_eq_left hbj] at hb_val
      dsimp only at ha_val hb_val
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · have hstep := s.offset_add_arity_le_offset hlt
        have hlt1 := ((s.comps i).stepSplit a).1.isLt
        omega
      · have hstep := s.offset_add_arity_le_offset hgt
        have hlt1 := ((s.comps j).stepSplit b).1.isLt
        omega
    · -- left vs right: fresh vs old
      rw [ite_eq_left hai] at ha_val
      rw [ite_eq_right hbj] at hb_val
      dsimp only at ha_val hb_val
      have hlt := ((s.comps j).rank ((s.comps j).stepSplit b).1).isLt
      omega
    · -- right vs left: old vs fresh
      rw [ite_eq_right hai] at ha_val
      rw [ite_eq_left hbj] at hb_val
      dsimp only at ha_val hb_val
      have hlt := ((s.comps i).rank ((s.comps i).stepSplit a).1).isLt
      omega
    · -- both right children: inherited ranks; global injectivity
      rw [ite_eq_right hai] at ha_val
      rw [ite_eq_right hbj] at hb_val
      dsimp only at ha_val hb_val
      have hrank : ((s.comps i).rank ((s.comps i).stepSplit a).1).val =
          ((s.comps j).rank ((s.comps j).stepSplit b).1).val := by
        omega
      exact (Set.disjoint_left.mp (s.rank_disjoint i j hij)
        (show (s.comps i).rank ((s.comps i).stepSplit a).1 ∈ (s.comps i).rankSet
          from ⟨_, rfl⟩))
        (by
          rw [show (s.comps i).rank ((s.comps i).stepSplit a).1
              = (s.comps j).rank ((s.comps j).stepSplit b).1 from Fin.ext hrank]
          exact ⟨_, rfl⟩)

/-- **`step` tracks every reached state**: the successor of a tracked state is
    tracked by the stepped tuples or by the buffer image. -/
lemma mStep_tracks (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    {q q' : Q} (hq : q ∈ s.Qs) (htr : nba.Tr q x q') :
    q' ∈ (mStep nba s x).buffer ∪ ⋃ j, ((mStep nba s x).comps j).Qt := by
  rw [MacroState.mem_Qs] at hq
  rcases hq with hb | hcomp
  · left
    exact LTS.tr_setImage hb htr
  · right
    obtain ⟨i, hi⟩ := hcomp
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    unfold mStep
    rw [MComponent.step_Qt]
    exact LTS.tr_setImage hi htr

end MacroState

end LeanNbadet.Determinize
