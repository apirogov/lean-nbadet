/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import LeanNbadet.Determinize.Data.Component
public import LeanNbadet.Determinize.Data.MComponent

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
| `Relocate.U/W0/Wi/Wall/Bcircle/Scircle/Snew` | the placement sets `U`, `W₀`, `Wᵢ`, `B°`, `S~ᵢⱼ`
and the new set `S_new` (opt:222–234) |
| `StepState.relocatedComp` | the relocated tuple `t°ᵢ` (opt:227–234) |
| `MacroState.relocate` | the `relocate` operation `s ↦ s°` (opt:218–234) |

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
    only tracks states in its responsibility `prt i`.  The buffer is only
    required to be disjoint from the tracked sets (`buffer_disjoint`); it is
    not a type-level invariant that the buffer is the complement of the
    responsibility union.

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

/-- `W₀ := B~ ∩ U`: buffer-image states that belong to some tuple (opt:222). -/
def W0 (σ : ModularSetup Q) (Btilde : Set Q) : Set Q := Btilde ∩ U σ

/-- `Wᵢ := Q_{t~ᵢ} \ prt(i)`: wrongly placed states of tuple `i` (opt:223). -/
def Wi (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (i : Fin σ.m) : Set Q := (comps i).Qt \ σ.prt i

/-- `W := W₀ ∪ ⋃ᵢ Wᵢ`: all reached states to (re)place. -/
def Wall (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) : Set Q := W0 σ Btilde ∪ ⋃ i, Wi σ comps i

/-- The new buffer `B°` (opt:224–225): reached states outside every `prt(i)`.
    `Bcircle_eq` shows the equivalent closed form `(B~ ∪ ⋃ᵢ Wᵢ) ∩ Uᶜ`. -/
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

/-- **Buffer identity (opt:224):** `B° = (B~ ∪ ⋃ᵢ Wᵢ) ∩ Uᶜ`. -/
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

/-- The kept part of tuple `i`'s sets: `S~ᵢⱼ \ Wᵢ`. -/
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
    `(Q_{t~ᵢ} ∪ W) ∩ prt(i)` — its own states in `prt(i)` plus the placed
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
    `B~`, and global rank injectivity (the modular `step` allocates fresh
    ranks globally).  Cross-tuple set disjointness is *not* assumed — the
    same state can be reached from different tuples. -/
structure StepState (Q : Type*) (σ : ModularSetup Q) where
  /-- Size of the shared rank pool after `step`. -/
  poolSize : ℕ
  /-- The stepped components, before relocation. -/
  comps : Fin σ.m → MComponent Q poolSize
  /-- The step image of the buffer, `B~`. -/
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

/-- The kept sets of the relocated tuple are the responsibility intersections
    `S_j ∩ prt i`. -/
lemma relocatedSets_castSucc_eq_inter (i : Fin σ.m) (j : Fin (t.comps i).arity) :
    t.relocatedSets i (Fin.castSucc j) = (t.comps i).sets j ∩ σ.prt i := by
  rw [StepState.relocatedSets_castSucc, Relocate.Scircle_eq_inter_prt]

/-- When tuple `i` has no wrongly-placed states (`Wᵢ = ∅`, the settled regime),
    the relocated kept sets are the original sets unchanged. -/
lemma relocatedSets_castSucc_of_Wi_eq_empty (i : Fin σ.m)
    (hW : Relocate.Wi σ t.comps i = ∅) (j : Fin (t.comps i).arity) :
    t.relocatedSets i (Fin.castSucc j) = (t.comps i).sets j := by
  rw [StepState.relocatedSets_castSucc, Relocate.Scircle, hW, Set.sdiff_empty]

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
    `(Q_{t~ᵢ} ∪ W) ∩ prt(i)` (`Relocate.Qt_after`). -/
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
    fresh-rank offset, and take the buffer successor image `B~ = Δ(B,x)`. -/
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
