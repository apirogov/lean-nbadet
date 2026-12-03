/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Determinize.Pipeline
public import LeanNbadet.Determinize.MergeTheory
public import LeanNbadet.Determinize.Normalize
public import LeanNbadet.Determinize.PruneFacts
public import LeanNbadet.Determinize.ComponentOf
public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Determinize.Correctness.Packaging
public import LeanNbadet.Determinize.Correctness.Completeness.Main

/-!
# Thesis example: concrete transition trace (concrete_example_det.tex)

This module traces the worked example from the thesis through the pipeline
(`step` → `prune` → `merge` → `normalize`).  The first part is a hand-trace
of `prune`/`normalize`; the middle section machine-checks, with the
executable pipeline, the three merge-strategy successors of the thesis figure
`fig:concreteex` (Muller–Schupp, Safra, maximal collapse); the final section
determinizes that NBA completely for all three strategies (`e2e_*`).

## The NBA (6 states)

States: `q₀, q₁, q₂, q₃, q₄, q₅`. Accepting: `F = {q₂, q₃, q₅}`.

The **x-transitions** (solid = kept in `Δ_t`, gray = pruned):

```
Solid (kept):           Gray (pruned by Δ_t):
  q₀ → q₀ (loop)         q₀ → q₁, q₀ → q₄, q₀ → q₅
  q₂ → q₁                q₁ → q₁ (loop)
  q₂ → q₂ (loop)         q₃ → q₁, q₃ → q₂
  q₃ → q₃ (loop)         q₄ → q₃, q₄ → q₅
  q₄ → q₄ (loop)
  q₅ → q₅ (loop)
```

## Starting macro-state

Tuple: `({q₂}³, {q₃}⁵, {q₁}², {q₅}⁶, {q₄}⁴, {q₀}¹)` (1-based ranks)

## `step` → pre-slice

For each set `Sᵢ`, compute `Δ_t(Sᵢ, x) = Δ(Sᵢ, x) \ Δ(∪_{j<i} Sⱼ, x)`:

| `i` | `Sᵢ`  | `Δ_t(Sᵢ,x)` | Left child (∩F) | Right child (\F) |
|-----|--------|-------------|-----------------|------------------|
| 0   | `{q₂}` | `{q₁,q₂}`   | `{q₂}`          | `{q₁}`           |
| 1   | `{q₃}` | `{q₃}`      | `{q₃}`          | `∅`              |
| 2   | `{q₁}` | `∅`         | `∅`             | `∅`              |
| 3   | `{q₅}` | `{q₅}`      | `{q₅}`          | `∅`              |
| 4   | `{q₄}` | `{q₄}`      | `∅`             | `{q₄}`           |
| 5   | `{q₀}` | `{q₀}`      | `∅`             | `{q₀}`           |

**Key insight**: `S₂ = {q₁}` produces **both children empty** — `q₁`'s only
successor is already claimed by `S₀ = {q₂}` (which also reaches `q₁`).
The order-sensitive `Δ_t` prevents double-assignment.

**Pre-slice** (literal ranks: left=7, right=inherited):

```
Position: 0      1      2      3     4     5     6      7     8     9      10    11
Set:      {q₂}   {q₁}   {q₃}   ∅    ∅    ∅    {q₅}   ∅    ∅    {q₄}   ∅    {q₀}
Rank:      7      3      7      5     7     2     7      6     7     4      7     1
```

## `prune` → signals + dominating rank

Drop empties, consolidate (min over intervals):

| Surviving | Interval | Ranks | min |
|-----------|----------|-------|-----|
| `{q₂}` | [0,1) | {7} | 7 |
| `{q₁}` | [1,2) | {3} | 3 |
| `{q₃}` | [2,6) | {7,5,7,2} | **2** |
| `{q₅}` | [6,9) | {7,6,7} | **6** |
| `{q₄}` | [9,11) | {4,7} | 4 |
| `{q₀}` | [11,12) | {1} | 1 |

- **Green** `G = {2, 6}` (ranks that moved left to a surviving set)
- **Red** `R = {5}` (rank dropped entirely)
- **Dominating** `k = min(2, 5, 6) = 2`
- **Priority** = `2·2 = 4` (even, green) ✓

## `normalize`

Keep the tuple order, renumber ranks to a dense bijection (det:434–443,
tree-preserving variant): the new rank of position `i` is
`#{j | r_j < r_i} + #{j < i | r_j = r_i}`. Sorted distinct ranks of the
pruned slice are `[1, 2, 3, 4, 6, 7]`, so the dense rerank maps
`7 ↦ 5, 3 ↦ 2, 2 ↦ 1, 6 ↦ 4, 4 ↦ 3, 1 ↦ 0`:

| Surviving | old rank | new (dense) rank |
|-----------|----------|------------------|
| `{q₂}` | 7 | **5** |
| `{q₁}` | 3 | **2** |
| `{q₃}` | 2 | **1** |
| `{q₅}` | 6 | **4** |
| `{q₄}` | 4 | **3** |
| `{q₀}` | 1 | **0** |

Final (order-preserving) slice: `({q₂}⁵, {q₁}², {q₃}¹, {q₅}⁴, {q₄}³, {q₀}⁰)`. ✓
-/

@[expose] public section

namespace LeanNbadet.Determinize.Examples

open Determinize Set Cslib Automata LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Packaging LeanNbadet.Determinize.Completeness

/-- `EEntry` is determined by its `(set, rank)` pair.  Converting slice
    equalities into this canonical form lets `decide` close them: the derived
    equality for computed `EEntry`s gets stuck on proof transports, while the
    pair form reduces. -/
theorem e2eEntryInj : Function.Injective (fun e : EEntry (Fin 6) => (e.s, e.r)) := by
  intro a b h
  obtain ⟨s, r⟩ := a
  obtain ⟨s', r'⟩ := b
  simp only [Prod.mk.injEq] at h
  rw [h.1, h.2]


section ThesisTrace

-- For Fin n, Set.Nonempty is decidable via Classical.propDecidable
-- (noncomputable, but native_decide can evaluate it for concrete sets)
attribute [local instance] Classical.propDecidable

/-! ## `#eval` test: prune + normalize on the thesis pre-slice -/

/-- The pre-slice from the thesis example, using `Fin 6` as states
    (0=q₀, 1=q₁, 2=q₂, 3=q₃, 4=q₄, 5=q₅).

    Constructed manually from the step trace above (bypassing `step` which
    needs the full NBA). This tests `prune` and `normalize` — the
    computationally interesting parts of the pipeline. -/
def thesisPreSlice : PreSlice (Fin 6) :=
  [ ⟨{2}, 7⟩,   ⟨{1}, 3⟩,   ⟨{3}, 7⟩,   ⟨∅,  5⟩,
    ⟨∅,  7⟩,    ⟨∅,  2⟩,    ⟨{5}, 7⟩,   ⟨∅,  6⟩,
    ⟨∅,  7⟩,    ⟨{4}, 4⟩,   ⟨∅,  7⟩,    ⟨{0}, 1⟩ ]

/-- The executable (Finset) mirror of the pre-slice, for the `prune_bridge`
    transport. -/
def thesisPreSliceE : ESlice (Fin 6) :=
  [ ⟨{2}, 7⟩, ⟨{1}, 3⟩, ⟨{3}, 7⟩, ⟨∅, 5⟩,
    ⟨∅, 7⟩, ⟨∅, 2⟩, ⟨{5}, 7⟩, ⟨∅, 6⟩,
    ⟨∅, 7⟩, ⟨{4}, 4⟩, ⟨∅, 7⟩, ⟨{0}, 1⟩ ]

/-- The abstract pre-slice is the `toPre` image of its Finset mirror. -/
theorem thesisPreSlice_eq_mirror : thesisPreSlice = thesisPreSliceE.map toPre := by
  simp only [thesisPreSlice, thesisPreSliceE, List.map_cons, List.map_nil, toPre,
    Finset.coe_singleton, Finset.coe_empty]

/-- The pruned result: drop empties, consolidate ranks.
    Uses `Classical.propDecidable` for `Set.Nonempty` checks (noncomputable). -/
noncomputable def thesisPruned : PruneResult (Fin 6) := prune thesisPreSlice

/-- The normalized result: order-preserving dense rerank (keep tuple order,
    renumber ranks densely — the tree-preserving `normalize`). -/
noncomputable def thesisNormalized : PreSlice (Fin 6) :=
  normalize (merge thesisPruned.slice)

/-- Hand-computed expected result.

    This is the SAME value that `prune thesisPreSlice` produces; the equality
    `thesisPruned = expectedPruned` is machine-checked below via
    `prune_bridge` (the abstract `prune` is noncomputable, so the executable
    mirror `pruneE_thesis` supplies the computation). -/
def expectedPruned : PruneResult (Fin 6) :=
  { slice := [ ⟨{2}, 7⟩, ⟨{1}, 3⟩, ⟨{3}, 2⟩, ⟨{5}, 6⟩, ⟨{4}, 4⟩, ⟨{0}, 1⟩ ]
    green := {2, 6, 7}
    red := {5}
    domRank := 2
    priority := 4 }

/-- Executable mirror of the expected prune result (`green` is the order the
    walk produces: `[7, 2, 6]`). -/
def expectedPrunedE : PruneResultE (Fin 6) :=
  { slice := [ ⟨{2}, 7⟩, ⟨{1}, 3⟩, ⟨{3}, 2⟩, ⟨{5}, 6⟩, ⟨{4}, 4⟩, ⟨{0}, 1⟩ ]
  , green := [7, 2, 6]
  , red := [5]
  , domRank := 2
  , priority := 4 }

/-- `toPruneResult` of the executable mirror is the abstract expected result. -/
theorem toPruneResult_expected : toPruneResult expectedPrunedE = expectedPruned := by
  simp only [toPruneResult, expectedPrunedE, Fin.isValue, List.map_cons, toPre,
    Finset.coe_singleton, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    ofPred_eq_eq_singleton, expectedPruned, PruneResult.mk.injEq, and_self, and_true,
    true_and]
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `pruneE` on the Finset mirror yields the executable expected result. -/
theorem pruneE_thesis : pruneE thesisPreSliceE = expectedPrunedE := by
  have h1 : (pruneE thesisPreSliceE).slice = expectedPrunedE.slice := by
    rw [← List.map_inj_right e2eEntryInj]
    decide
  have h2 : (pruneE thesisPreSliceE).green = expectedPrunedE.green := by decide
  have h3 : (pruneE thesisPreSliceE).red = expectedPrunedE.red := by decide
  have h4 : (pruneE thesisPreSliceE).domRank = expectedPrunedE.domRank := by decide
  have h5 : (pruneE thesisPreSliceE).priority = expectedPrunedE.priority := by decide
  cases hpe : pruneE thesisPreSliceE
  rw [hpe] at h1 h2 h3 h4 h5
  cases hpe2 : expectedPrunedE
  rw [hpe2] at h1 h2 h3 h4 h5
  simp only [PruneResultE.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The abstract prune bridge, machine-checked:** `prune` on the thesis
    pre-slice equals the hand-computed expected result — `prune_bridge`
    transports the executable `pruneE_thesis` computation to the abstract
    `Set`-based `prune`. -/
theorem thesisPruned_eq_expected : thesisPruned = expectedPruned := by
  unfold thesisPruned
  rw [thesisPreSlice_eq_mirror]
  rw [← prune_bridge (fun s => Classical.propDecidable s.Nonempty) thesisPreSliceE]
  rw [pruneE_thesis, toPruneResult_expected]

/-- Hand-computed expected normalized slice (order-preserving dense rerank:
    slots keep their position, ranks renumbered `7,3,2,6,4,1 ↦ 5,2,1,4,3,0`). -/
def expectedNormalized : PreSlice (Fin 6) :=
  [ ⟨{2}, 5⟩, ⟨{1}, 2⟩, ⟨{3}, 1⟩, ⟨{5}, 4⟩, ⟨{4}, 3⟩, ⟨{0}, 0⟩ ]

/-- **Machine-checked normalize bridge:** applying `normalize ∘ merge` to the
    expected pruned slice yields exactly `expectedNormalized`.

    Unlike the `prune` bridge (which needs the classical `Set.Nonempty` test),
    `normalize` is a pure `mapIdx` over a literal list, so the defining
    reduction goes through and `rfl` closes the equality. This machine-checks
    the dense-rerank column of the trace table above. -/
def expectedPrunedSlice : PreSlice (Fin 6) :=
  [ ⟨{2}, 7⟩, ⟨{1}, 3⟩, ⟨{3}, 2⟩, ⟨{5}, 6⟩, ⟨{4}, 4⟩, ⟨{0}, 1⟩ ]

theorem normalize_of_expected :
    normalize (merge expectedPrunedSlice) = expectedNormalized := by rfl

/-- **The normalized trace is machine-checked too:** the noncomputable
    `thesisNormalized` equals the hand-computed dense rerank. -/
theorem thesisNormalized_eq_expected : thesisNormalized = expectedNormalized := by
  unfold thesisNormalized
  rw [thesisPruned_eq_expected]
  exact normalize_of_expected

/-! ## Expected results (matching thesis concrete_example_det.tex)

The pre-slice has 12 entries: 6 non-empty, 6 empty. After prune:
- 6 entries survive (the non-empty ones).
- Ranks consolidated: {q₃} gets min(7,5,7,2)=2, {q₅} gets min(7,6,7)=6.
- Green: ranks 2 and 6 (moved left to surviving sets).
- Red: rank 5 (dropped — overwritten by min 2).
- Dominating rank k = min(2,6,5) = 2.
- Priority = 2·2 = 4 (even, green).

After normalize: slot order preserved, dense rerank `7,3,2,6,4,1 ↦ 5,2,1,4,3,0`.
-/

/-- The pruned slice has 6 entries (all non-empty survive).
    Proved against the hand-computed expected result. -/
theorem expectedPruned_length : expectedPruned.slice.length = 6 := by decide

/-- The dominating rank is 2 (min of green {2,6,7} and red {5}). -/
theorem expectedPruned_domRank : expectedPruned.domRank = 2 := by decide

/-- The priority is 4 (= 2·k, even, green event). -/
theorem expectedPruned_priority : expectedPruned.priority = 4 := by decide

/-- The normalized slice also has 6 entries. -/
theorem expectedNormalized_length : expectedNormalized.length = 6 := by decide

/-! ## `thesisPruned` vs `expectedPruned`

`prune` is `noncomputable` (the `Set.Nonempty` test needs
`Classical.propDecidable`), so `decide` cannot evaluate `thesisPruned`
directly.  The equality is nevertheless machine-checked:
`thesisPreSlice_eq_mirror` presents the pre-slice as the `toPre` image of the
Finset mirror `thesisPreSliceE`, `prune_bridge` transports the abstract
`prune` to the executable `pruneE`, and `pruneE_thesis` computes that result
by `decide` (`thesisPruned_eq_expected`; `thesisNormalized_eq_expected` does
the same for the normalized trace). -/

/-!
## The `prune` direction bug (det:402–404)

The first version of `prune` (Pipeline.lean) absorbed each empty interval's
ranks into the *next* non-empty to the right, contradicting thesis det:402–404
("relocated onto the closest non-empty set to the LEFT"). Hand-trace:

| emit pos | set  | buggy Lean rank | thesis rank (det:411–414) |
|----------|------|------------------|----------------------------|
| 2        | {q3} | 7 (no pending)   | **2** = min{7,5,7,2}       |
| 6        | {q5} | 2 (wrong pending)| **6** = min{7,6,7}         |

The bug also extended to the green/red classification: the rule
`pending.filter (· ≠ newRank)` did not match `G := img(α~) ∩ {α̂(j) | S^_j = ∅}`
(det:421–422) — it both included ranks not in `img(α~)` and excluded
`newRank` itself.

### The fix

`prune` was restructured into:
- `pruneWalk` — carries `held : Option PreEntry` + `trailing : List ℕ`.
  Empties after `held` accumulate into `trailing`. On the next non-empty,
  `held` is emitted with consolidated rank `min(held.r :: trailing)`
  (thesis det:413–414). Bookkeeping (`ranksAtEmpty`, `imgAlphaHat`) is
  collected along the way.
- `prune` — post-processes the walk: computes `img(α~)` from the consolidated
  slice, then `G = img(α~) ∩ ranksAtEmpty` and `R = img(α̂) \ img(α~)` exactly
  as the thesis does (det:421–425). The priority formula is
  `if k ∈ G then 2*k else 2*max 1 k - 1` (thesis det:428–429 with a
  `max 1 k` guard so it is well-defined for `k = 0` in the 0-based convention).

### Hand-trace of the FIXED `prune thesisPreSlice`

Pre-slice (12 entries, 1-based ranks to match thesis):

```
idx:   0     1     2     3    4    5    6     7    8    9     10    11
set:   {q2}  {q1}  {q3}  ∅    ∅    ∅    {q5}  ∅    ∅    {q4}  ∅     {q0}
rank:  7     3     7     5    7    2    7     6    7    4     7     1
```

Stepping `pruneWalk`:

| step | held→emit | consolidated rank (interval) | trailing (empties absorbed) |
|------|-----------|------------------------------|------------------------------|
| e0={q2} | hold {q2} | — | — |
| e1={q1} | emit {q2}^7  | min(7)=7  over [0,1) | [] |
| e2={q3} | emit {q1}^3  | min(3)=3  over [1,2) | [] |
| e3,e4,e5=∅ | — | — | trailing=[5,7,2] |
| e6={q5} | emit {q3}^2  | min(7,5,7,2)=2 over [2,6) | — |
| e7,e8=∅ | — | — | trailing=[7,6] |
| e9={q4} | emit {q5}^6  | min(7,6,7)=6 over [6,9) | — |
| e10=∅ | — | — | trailing=[7] |
| e11={q0} | emit {q4}^4 | min(4,7)=4 over [9,11) | — |
| end | emit {q0}^1 | min(1)=1 over [11,12) | — |

So the consolidated slice is `[{q2}^7, {q1}^3, {q3}^2, {q5}^6, {q4}^4, {q0}^1]`
— exactly matching thesis det:411–414.

- `img(α~) = {7, 3, 2, 6, 4, 1}`.
- `ranksAtEmpty = [5, 7, 2, 6, 7, 7]` (ranks at the 6 empty positions).
- `G = img(α~) ∩ ranksAtEmpty = {7, 3, 2, 6, 4, 1} ∩ {2, 5, 6, 7} = {2, 6, 7}`.
  - (The thesis caption for this example writes `G = {2, 6}`, informally
    excluding the "fresh" rank 7; the formal definition det:421–422
    includes 7 because it marks empty positions and survives. Either way
    `k = min A` is unaffected.)
- `R = img(α̂) \ img(α~) = {1,2,3,4,5,6,7} \ {1,2,3,4,6,7} = {5}`.
- `A = G ∪ R = {2, 5, 6, 7}`, `k = min A = 2`. ✓
- Priority: `k ∈ G` ⇒ `2 * k = 4` (even, green). ✓

### The example theorems

Four theorems are proved via `decide`, against the hand-computed
`expectedPruned`/`expectedNormalized` data:
- `expectedPruned_length = 6`
- `expectedPruned_domRank = 2`
- `expectedPruned_priority = 4`
- `expectedNormalized_length = 6`

The bridges themselves are machine-checked: `thesisPruned_eq_expected`
(via `prune_bridge` + `pruneE_thesis` + `toPruneResult_expected`) and
`thesisNormalized_eq_expected`.
-/

end ThesisTrace

/-! ## Machine-checked merge-strategy comparison (`fig:concreteex`)

The thesis figure `concrete_example_det.tex` illustrates the *same* NBA
transition under the three merge strategies: Muller–Schupp (identity), Safra
and maximal collapse.  The initial macrostate is
`({q₂}³,{q₃}⁵,{q₁}²,{q₅}⁶,{q₄}⁴,{q₀}¹)`; after `step`/`prune` the slice is
`({q₂}⁷,{q₁}³,{q₃}²,{q₅}⁶,{q₄}⁴,{q₀}¹)` with `G = {2,6}`, `R = {5}` and
dominating rank `k = 2` (thesis 1-based ranks).

We replay this with the executable pipeline (`stepE` → `pruneE` →
`mergeSliceGEOpt` → `normalizeE`) from the same macrostate, in the
formalization's 0-based rank convention (thesis rank minus one:
`2,4,1,5,3,0`).  The three computations reproduce the three successor slices
of the figure (thesis 1-based):

* M.-S.: `{q₂}⁶ {q₁}³ {q₃}² {q₅}⁵ {q₄}⁴ {q₀}¹` (`exMS`);
* Safra: `{q₁,q₂,q₃}² {q₅}⁴ {q₄}³ {q₀}¹` (`exSafra`);
* max collapse: `{q₁,q₂,q₃}² {q₄,q₅}³ {q₀}¹` (`exMaxCollapse`).

The five other successors at the bottom of the figure are the remaining
admissible groupings of the pruned slice: the group of the rank-`k` index 2
is `{2}`, `{1,2}` or `{0,1,2}` (with `{0},{1}` or `{0,1}` to its left in the
first case), the right part splits `{3},{4}` or `{3,4}`, and index 5 is
forced alone by the `lt_k_single` constraint (its rank 0 is `< k`), giving
`(2+1+1)*2 = 8` successors in total.

`ex_successor_identity` closes by `decide`.  For Safra and max-collapse the
group ranks go through `Finset.min'`, and the derived `DecidableEq` for
`EEntry` gets stuck on a proof transport when comparing a computed slice with
structure literals; `e2eEntryInj` exposes the canonical `(set, rank)` pair
form, so those checks close in the kernel via `List.map_inj_right` too. -/

section ConcreteExample

/-- The example NBA's `x`-transitions (solid and gray edges of the figure). -/
def exEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 0), (0, 1), (0, 4), (0, 5), (1, 1), (2, 1), (2, 2),
   (3, 1), (3, 2), (3, 3), (4, 3), (4, 4), (4, 5), (5, 5)}

/-- Accepting states `F = {q₂, q₃, q₅}`. -/
def exAccept : Finset (Fin 6) := {2, 3, 5}

/-- The NBA of `concrete_example_det.tex`, over a one-letter alphabet. -/
def exNBA : NA.Buchi (Fin 6) Unit where
  start := {0}
  accept := fun q => q ∈ exAccept
  Tr := fun q _ q' => (q, q') ∈ exEdges

local instance : (q : Fin 6) → (x : Unit) → (q' : Fin 6) → Decidable (exNBA.Tr q x q') :=
  fun q _ q' => inferInstanceAs (Decidable ((q, q') ∈ exEdges))

local instance : DecidablePred (fun q => q ∈ exNBA.accept) :=
  fun q => inferInstanceAs (Decidable (q ∈ exAccept))

/-- The initial macrostate `({q₂}³,{q₃}⁵,{q₁}²,{q₅}⁶,{q₄}⁴,{q₀}¹)` of the
    figure, in 0-based ranks (`2,4,1,5,3,0`). -/
def exMacro0 : ESlice (Fin 6) :=
  [⟨{2}, 2⟩, ⟨{3}, 4⟩, ⟨{1}, 1⟩, ⟨{5}, 5⟩, ⟨{4}, 3⟩, ⟨{0}, 0⟩]

/-- The initial macrostate as a DPA state. -/
def exMacro0v : DState (Fin 6) := ⟨exMacro0, by decide⟩

/-- Muller–Schupp successor of the figure (0-based ranks). -/
def exMS : ESlice (Fin 6) :=
  [⟨{2}, 5⟩, ⟨{1}, 2⟩, ⟨{3}, 1⟩, ⟨{5}, 4⟩, ⟨{4}, 3⟩, ⟨{0}, 0⟩]

/-- Safra successor of the figure (0-based ranks). -/
def exSafra : ESlice (Fin 6) :=
  [⟨{1, 2, 3}, 1⟩, ⟨{5}, 3⟩, ⟨{4}, 2⟩, ⟨{0}, 0⟩]

/-- Maximal-collapse successor of the figure (0-based ranks). -/
def exMaxCollapse : ESlice (Fin 6) :=
  [⟨{1, 2, 3}, 1⟩, ⟨{4, 5}, 2⟩, ⟨{0}, 0⟩]

/-- The Muller–Schupp (identity) strategy reproduces the figure's successor. -/
theorem ex_successor_identity :
    (dtrG (succImage exNBA) (acceptE exNBA) identityEMergeStrategy exMacro0v ()).1
      = exMS := by
  decide

/-- The Safra strategy reproduces the figure's successor. -/
theorem ex_successor_safra :
    (dtrG (succImage exNBA) (acceptE exNBA) (safraEMergeStrategy (Fin 6)) exMacro0v ()).1
      = exSafra := by
  rw [← List.map_inj_right e2eEntryInj]
  decide

/-- The maximal-collapse strategy reproduces the figure's successor. -/
theorem ex_successor_maxCollapse :
    (dtrG (succImage exNBA) (acceptE exNBA)
      (maxCollapseEMergeStrategy (Q := Fin 6)) exMacro0v ()).1
      = exMaxCollapse := by
  rw [← List.map_inj_right e2eEntryInj]
  decide

/-- The transition's priority is `2*k = 2` (0-based `k = 1`; thesis `4`). -/
theorem ex_priority :
    dprioG (succImage exNBA) (acceptE exNBA) identityEMergeStrategy exMacro0v () = 2 := by
  decide


/-! ## End-to-end test: complete determinization, all three strategies

The checks above validate single transitions.  Here the figure's NBA is
determinized completely for each merge strategy: `e2eReach` closes the
reachable state set of `determinizeG` under `dtrG` (the alphabet is a
singleton, so one letter covers every transition), and each theorem checks

* the exact reachable state list,
* the complete transition/priority table of the constructed DPA, and
* a prefix of the *assembled* `determinizeG` run and its priority sequence.

The strategies genuinely diverge on this NBA: the identity strategy reaches
`({q₅},{q₂,q₃},{q₁},{q₀,q₄})` (ranks `1,3,2,0`) and self-loops, while Safra
and maximal collapse merge `{q₁,q₂,q₃}` (rank `2`); Safra then 2-cycles with
the pre-merge state and maximal collapse self-loops.  All three emit priority
`2` (even, accepting) from the second step on.

Everything below closes by kernel `decide`: the closure deduplicates on the
canonical `(set, rank)` key `e2eKey` (the derived `DecidableEq` for computed
`EEntry`s is stuck on proof transports, cf. `e2eEntryInj`), and the tables
are compared in that same pair form. -/

/-- The start state `({q₀}⁰)` of the figure's NBA. -/
def e2eStart : DState (Fin 6) := ⟨[⟨{0}, 0⟩], by decide⟩

/-- The start slice in `ESlice` form (for `determinizeG`). -/
def e2eStartE : ESlice (Fin 6) := [⟨{0}, 0⟩]

/-- The constant word (the alphabet is a singleton). -/
def e2eWord : ωSequence Unit := ⟨fun _ => ()⟩

/-- Canonical key of a state: sets as `Finset`s, ranks as `ℕ`. -/
def e2eKey (c : DState (Fin 6)) : List (Finset (Fin 6) × ℕ) :=
  c.1.map (fun e => (e.s, e.r))

/-- Append `c` unless a state with the same key is already present. -/
def e2ePushNew (acc : List (DState (Fin 6))) (c : DState (Fin 6)) : List (DState (Fin 6)) :=
  if acc.any (fun d => decide (e2eKey d = e2eKey c)) then acc else acc ++ [c]

/-- Reachable states of `determinizeG` under a strategy, closed under `dtrG`
    (one step suffices: the alphabet is a singleton), deduplicated by
    `e2eKey`. -/
def e2eReach (σs : EMergeStrategy (Fin 6)) : ℕ → List (DState (Fin 6))
  | 0 => [e2eStart]
  | n + 1 =>
    let R := e2eReach σs n
    R.foldl (fun acc c =>
      e2ePushNew acc (dtrG (succImage exNBA) (acceptE exNBA) σs c ())) R

/-- The complete transition/priority table on a reachable state list, in
    canonical key form. -/
def e2eTable (σs : EMergeStrategy (Fin 6)) (L : List (DState (Fin 6))) :
    List (List (Finset (Fin 6) × ℕ) × List (List (Finset (Fin 6) × ℕ) × ℕ)) :=
  L.map (fun c => (e2eKey c,
    [((dtrG (succImage exNBA) (acceptE exNBA) σs c ()).1.map (fun e => (e.s, e.r)),
      dprioG (succImage exNBA) (acceptE exNBA) σs c ())]))

/-- Identity strategy, reachable states: 4 states, with the self-loop. -/
theorem e2e_identity_reach :
    (e2eReach identityEMergeStrategy 8).map e2eKey =
      [[({0}, 0)],
       [({5}, 1), ({0, 1, 4}, 0)],
       [({5}, 1), ({3}, 2), ({0, 1, 4}, 0)],
       [({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)]] := by
  decide

/-- Identity strategy, complete transition/priority table. -/
theorem e2e_identity_table :
    e2eTable identityEMergeStrategy (e2eReach identityEMergeStrategy 8) =
      [([({0}, 0)], [([({5}, 1), ({0, 1, 4}, 0)], 5)]),
       ([({5}, 1), ({0, 1, 4}, 0)], [([({5}, 1), ({3}, 2), ({0, 1, 4}, 0)], 2)]),
       ([({5}, 1), ({3}, 2), ({0, 1, 4}, 0)],
        [([({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)], 2)]),
       ([({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)],
        [([({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)], 2)])] := by
  decide

/-- Identity strategy, assembled DPA run on the constant word. -/
theorem e2e_identity_run :
    (((determinizeG exNBA identityEMergeStrategy e2eStartE (by decide)).run' e2eWord 4).1.map
      (fun e => (e.s, e.r))) = [({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)] := by
  decide

/-- Identity strategy, emitted priority (`2` is even — the accepting loop). -/
theorem e2e_identity_prio :
    (determinizeG exNBA identityEMergeStrategy e2eStartE (by decide)).prioSeq e2eWord 4 = 2 := by
  decide

/-- Safra strategy, reachable states: one extra state (the merged
    `{q₁,q₂,q₃}` form), which 2-cycles with the pre-merge state. -/
theorem e2e_safra_reach :
    (e2eReach (safraEMergeStrategy (Fin 6)) 8).map e2eKey =
      [[({0}, 0)],
       [({5}, 1), ({0, 1, 4}, 0)],
       [({5}, 1), ({3}, 2), ({0, 1, 4}, 0)],
       [({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)],
       [({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)]] := by
  decide

/-- Safra strategy, complete transition/priority table. -/
theorem e2e_safra_table :
    e2eTable (safraEMergeStrategy (Fin 6)) (e2eReach (safraEMergeStrategy (Fin 6)) 8) =
      [([({0}, 0)], [([({5}, 1), ({0, 1, 4}, 0)], 5)]),
       ([({5}, 1), ({0, 1, 4}, 0)], [([({5}, 1), ({3}, 2), ({0, 1, 4}, 0)], 2)]),
       ([({5}, 1), ({3}, 2), ({0, 1, 4}, 0)],
        [([({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)], 2)]),
       ([({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)],
        [([({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)], 2)]),
       ([({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)],
        [([({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)], 2)])] := by
  decide

/-- Safra strategy, assembled DPA run (period-2 cycle, step 5 back at the
    pre-merge state). -/
theorem e2e_safra_run :
    (((determinizeG exNBA (safraEMergeStrategy (Fin 6)) e2eStartE (by decide)).run'
      e2eWord 5).1.map (fun e => (e.s, e.r))) =
      [({5}, 1), ({2, 3}, 3), ({1}, 2), ({0, 4}, 0)] := by
  decide

/-- Safra strategy, emitted priority. -/
theorem e2e_safra_prio :
    (determinizeG exNBA (safraEMergeStrategy (Fin 6)) e2eStartE (by decide)).prioSeq
      e2eWord 5 = 2 := by
  decide

/-- Maximal-collapse strategy, reachable states: the merge goes straight to
    the `{q₁,q₂,q₃}` state, which self-loops. -/
theorem e2e_maxCollapse_reach :
    (e2eReach (maxCollapseEMergeStrategy (Q := Fin 6)) 8).map e2eKey =
      [[({0}, 0)],
       [({5}, 1), ({0, 1, 4}, 0)],
       [({5}, 1), ({3}, 2), ({0, 1, 4}, 0)],
       [({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)]] := by
  decide

/-- Maximal-collapse strategy, complete transition/priority table. -/
theorem e2e_maxCollapse_table :
    e2eTable (maxCollapseEMergeStrategy (Q := Fin 6))
        (e2eReach (maxCollapseEMergeStrategy (Q := Fin 6)) 8) =
      [([({0}, 0)], [([({5}, 1), ({0, 1, 4}, 0)], 5)]),
       ([({5}, 1), ({0, 1, 4}, 0)], [([({5}, 1), ({3}, 2), ({0, 1, 4}, 0)], 2)]),
       ([({5}, 1), ({3}, 2), ({0, 1, 4}, 0)],
        [([({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)], 2)]),
       ([({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)],
        [([({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)], 2)])] := by
  decide

/-- Maximal-collapse strategy, assembled DPA run (self-loop). -/
theorem e2e_maxCollapse_run :
    (((determinizeG exNBA (maxCollapseEMergeStrategy (Q := Fin 6)) e2eStartE
      (by decide)).run' e2eWord 4).1.map (fun e => (e.s, e.r))) =
      [({5}, 1), ({2, 3, 1}, 2), ({0, 4}, 0)] := by
  decide

/-- Maximal-collapse strategy, emitted priority. -/
theorem e2e_maxCollapse_prio :
    (determinizeG exNBA (maxCollapseEMergeStrategy (Q := Fin 6)) e2eStartE
      (by decide)).prioSeq e2eWord 4 = 2 := by
  decide


/-! ### `Exec.lean`'s reachability demo, kernel-checked

`Exec.lean`'s `reach` driver (over `Finset (DState)`) reaches exactly two
states from `exInitSlice` under the solid-graph worked example.  The same
fact in canonical key form closes by kernel `decide`; the old
`native_decide` theorem `ex_reach_card` is therefore replaced by
`ex_reach_two`, leaving zero `native_decide` in the project. -/

/-- Canonical closure of `Exec.lean`'s worked example under its transition
    (`dtr exδ exF`), deduplicated by `e2eKey`. -/
def exReachCanon (n : ℕ) : List (DState (Fin 6)) :=
  match n with
  | 0 => [⟨exInitSlice, by decide⟩]
  | n + 1 =>
    let R := exReachCanon n
    R.foldl (fun acc c => e2ePushNew acc (dtr exδ exF c ())) R

/-- The example's reachable states: the start and its fixed point. -/
theorem ex_reach_two :
    (exReachCanon 4).map e2eKey =
      [[({2}, 2), ({3}, 4), ({1}, 1), ({5}, 5), ({4}, 3), ({0}, 0)],
       [({2}, 5), ({1}, 2), ({3}, 1), ({5}, 4), ({4}, 3), ({0}, 0)]] := by
  decide


/-- `exNBA`'s start set is nonempty. -/
theorem e2e_start_nonempty : exNBA.start.Nonempty := ⟨0, rfl⟩

/-- `exNBA` is total: every state has a successor on the only letter. -/
theorem e2e_total : ∀ (q : Fin 6) (x : Unit), ∃ q', exNBA.Tr q x q' := by
  decide

/-! ### Kernel-certified semantic instantiation

The general language theorems are **not** `native_decide` checks: they are
symbolic proofs about the executable transition function, so instantiating
them at `exNBA` and the three strategies yields kernel-checked theorems with
only the standard axioms.  These are symbolic proofs about the executable
transition function; the table checks above now also close in the kernel (via
the canonical pair form), so nothing in this module uses `native_decide`. -/

/-- Identity strategy: the constructed DPA accepts exactly `exNBA`'s language
    (kernel-checked instantiation of `determinizeG_language`). -/
theorem e2e_language_identity :
    ωAcceptor.language
        (determinizeG exNBA identityEMergeStrategy (startSlice exNBA)
          (startSlice_rank_lt exNBA))
      = ωAcceptor.language exNBA :=
  determinizeG_language exNBA identityEMergeStrategy (identityMergeStrategy (Fin 6))
    strategyCorr_identity e2e_start_nonempty e2e_total

/-- Safra strategy: same, kernel-checked. -/
theorem e2e_language_safra :
    ωAcceptor.language
        (determinizeG exNBA (safraEMergeStrategy (Fin 6)) (startSlice exNBA)
          (startSlice_rank_lt exNBA))
      = ωAcceptor.language exNBA :=
  determinizeG_language exNBA (safraEMergeStrategy (Fin 6)) (safraStrategy (Fin 6))
    strategyCorr_safra e2e_start_nonempty e2e_total

/-- Max-collapse strategy: same, kernel-checked. -/
theorem e2e_language_maxCollapse :
    ωAcceptor.language
        (determinizeG exNBA (maxCollapseEMergeStrategy (Q := Fin 6)) (startSlice exNBA)
          (startSlice_rank_lt exNBA))
      = ωAcceptor.language exNBA :=
  determinizeG_language exNBA (maxCollapseEMergeStrategy (Q := Fin 6))
    (maxCollapseStrategy (Fin 6)) strategyCorr_maxCollapse e2e_start_nonempty e2e_total

end ConcreteExample

end LeanNbadet.Determinize.Examples

-- Decidability instances generated by instance search for the example NBA;
-- their content is fixed by construction, so they are exempt from `docBlame`.
attribute [nolint docBlame]
  LeanNbadet.Determinize.Examples.instDecidableTrFinOfNatNatUnitExNBA
  LeanNbadet.Determinize.Examples.instDecidablePredFinOfNatNatMemSetAcceptUnitExNBA
