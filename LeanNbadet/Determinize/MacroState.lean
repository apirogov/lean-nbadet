import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Automata.NA.Basic
import Mathlib.Logic.Equiv.Fin.Basic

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
| `MComponent` | a component `(αᵢ, tᵢ)` of a modular macrostate (opt:160–168); empty sets and empty tuples allowed (opt:167–168) |
| `ModularSetup` | the tuple count `m` and the assignment `prt : [1..m] ↪ P` (opt:146–158) |
| `MacroState σ` | a macrostate `((αᵢ,tᵢ)_{i=1}^m, B)` (opt:160–166) |
| `StepState` | the intermediate state after `step`, before `relocate` (opt:216–221) |
| `Relocate.U/W0/Wi/Wall/Bcircle/Scircle/Snew` | the placement sets `U`, `W₀`, `Wᵢ`, `B̊`, `S̃ᵢⱼ` and the new set `S_new` (opt:222–234) |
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

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}
variable {Symbol : Type*}

/-- A **ranked slice** (component of a macro-state): an ordered tuple of
    non-empty, pairwise-disjoint subsets of `Q`, with ranks drawn from a shared
    global pool.

    Thesis (det:194–211, generalized in opt:160–168): `(α_i, t_i)` where
    `t_i = (S_{i,1},…,S_{i,n_i})` and `α_i : [1..n_i] ↪ [1..n]` is injective
    into the global pool `[n]` (where `n = Σ n_i`).

    The proof fields (`rank_injective`, `disjoint`, `nonempty`) encode
    invariants the thesis assumes — paid at construction, carried for free. -/
structure Component (Q : Type*) (poolSize : ℕ) where
  /-- Tuple length `n_i`. -/
  arity : ℕ
  /-- Tuple is non-empty (`n_i ≥ 1`). -/
  arity_pos : 0 < arity
  /-- The ordered tuple `S₀, S₁, …, S_{n-1}` (left to right). -/
  sets : Fin arity → Set Q
  /-- The ranking: each position gets a rank in the global pool `Fin poolSize`.
      Thesis: `α_i : [1..n_i] ↪ [1..n]`. -/
  rank : Fin arity → Fin poolSize
  /-- Invariant: ranks are injective (no two positions share a rank). -/
  rank_injective : Function.Injective rank
  /-- Sets are pairwise disjoint (det:195–196). -/
  disjoint : ∀ i j : Fin arity, i ≠ j → Disjoint (sets i) (sets j)
  /-- Each set is non-empty. -/
  nonempty : ∀ i : Fin arity, (sets i).Nonempty

namespace Component

variable {poolSize : ℕ} (c : Component Q poolSize)

/-- Union of all sets — all states tracked by this component.
    Thesis: `Q_t := ⋃_{j=1}^{n_i} S_j` (det:207–208; opt:164). -/
def Q_t : Set Q := ⋃ i : Fin c.arity, c.sets i

/-! ## Derived notions (thesis det:494–516, 602–609)

These encode the **tree/forest structure** of the rank function. The parent
search is *within* the component's own positions and ranks. In the modular case,
the rightmost position might be a *rootless sibling* (D5: forest, not single
root) — its parent is `none` because no position to its right has a smaller rank.

These are noncomputable specifications (via `Classical.choose`).  No
executable version is needed: the executable mirror (`Exec.lean`) works with
the normalized dense ranks instead.
-/

attribute [local instance] Classical.propDecidable

/-- The **parent** of position `i`: the nearest position `j > i` (to the right)
    with `rank j < rank i`. Returns `none` if no such position exists
    (root or rootless sibling).

    Thesis (0-based): `↑(i) := min_{i < j < n} {j | rank j < rank i}` (det:496). -/
noncomputable def parent (i : Fin c.arity) : Option (Fin c.arity) :=
  if h : ∃ j : Fin c.arity, (i : ℕ) < j ∧ c.rank j < c.rank i ∧
         ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < j → c.rank i ≤ c.rank k
  then some (Classical.choose h) else none

/-- The **left subtree boundary** of position `i`: the nearest position `j < i`
    (to the left) with `rank j ≤ rank i`. Returns `none` if none exists.

    Thesis (0-based): `←(i) := max_{0 ≤ j < i} {j | rank j ≤ rank i}` (det:508). -/
noncomputable def leftBound (i : Fin c.arity) : Option (Fin c.arity) :=
  if h : ∃ j : Fin c.arity, (j : ℕ) < i ∧ c.rank j ≤ c.rank i ∧
         ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < i → c.rank i < c.rank k
  then some (Classical.choose h) else none

/-- The **subtree set** at position `i`: union of sets from `←(i)+1` through `i`.
    Thesis: `S_i^↓ := ⋃_{k=←(i)+1}^{i} S_k` (det:607). -/
noncomputable def subtree (i : Fin c.arity) : Set Q :=
  match c.leftBound i with
  | none => ⋃ k : Fin c.arity, if (k : ℕ) ≤ i then c.sets k else (∅ : Set Q)
  | some j => ⋃ k : Fin c.arity,
      if (j : ℕ) < k ∧ (k : ℕ) ≤ i then c.sets k else (∅ : Set Q)

/-- Find the position of state `q` in the tuple (unique by disjointness).
    Thesis: `idx : Q_t → [1..n_i]` (det:208–209). -/
noncomputable def idxOf (q : Q) : Option (Fin c.arity) :=
  if h : ∃ i : Fin c.arity, q ∈ c.sets i
  then some (Classical.choose h) else none

/-! ## Key properties -/

/-- State `q` belongs to at most one set (by disjointness). -/
lemma idxOf_unique {q : Q} {i j : Fin c.arity}
    (hi : q ∈ c.sets i) (hj : q ∈ c.sets j) : i = j := by
  by_contra hne
  exact (Set.disjoint_left.mp (c.disjoint i j hne) hi) hj

/-- The index of a member is its position (`idxOf` chooses an existing
    position; disjointness makes it unique). -/
lemma idxOf_eq_some_of_mem {q : Q} {j : Fin c.arity} (h : q ∈ c.sets j) :
    c.idxOf q = some j := by
  show (if h' : ∃ i : Fin c.arity, q ∈ c.sets i
        then some (Classical.choose h') else none) = some j
  rw [dif_pos ⟨j, h⟩]
  have hs := Classical.choose_spec (show ∃ i : Fin c.arity, q ∈ c.sets i from ⟨j, h⟩)
  exact congrArg some (c.idxOf_unique hs h)

/-- The arity of a component is at most `|Q|` (non-empty disjoint sets
    partition a subset of Q, so there are at most `|Q|` of them).

    Proof: choose one element from each set (nonempty). By disjointness,
    the chosen elements are distinct. So we have `arity` distinct elements
    of Q, giving `arity ≤ Fintype.card Q`. -/
lemma arity_le_card [Fintype Q] : c.arity ≤ Fintype.card Q := by
  have h_ex : ∀ i : Fin c.arity, ∃ q : Q, q ∈ c.sets i := c.nonempty
  let f (i : Fin c.arity) : Q := Classical.choose (h_ex i)
  have hf : ∀ i, f i ∈ c.sets i := fun i => Classical.choose_spec (h_ex i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdisj := c.disjoint i j hne
    have hfi : f i ∈ c.sets i := hf i
    have hfj : f j ∈ c.sets j := hf j
    rw [← hij] at hfj
    have h_inter : f i ∈ c.sets i ∩ c.sets j := ⟨hfi, hfj⟩
    exact absurd h_inter (by
      have : c.sets i ∩ c.sets j = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
      rw [this]; simp)
  have hle := @Fintype.card_le_of_injective (Fin c.arity) Q (Fin.fintype c.arity) inferInstance f hf_inj
  have : Fintype.card (Fin c.arity) = c.arity := Fintype.card_fin c.arity
  omega

end Component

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
structure MComponent (Q : Type*) (poolSize : ℕ) where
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
def Q_t : Set Q := ⋃ i, c.sets i

/-- The ranks reserved by this component (a subset of the global pool). -/
def rankSet : Set (Fin poolSize) := Set.range c.rank

/-- Membership characterization of `Q_t`. -/
lemma mem_Q_t {q : Q} : q ∈ c.Q_t ↔ ∃ i : Fin c.arity, q ∈ c.sets i := by
  simp [Q_t]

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

@[simp] lemma ofComponent_Q_t (c : Component Q poolSize) :
    (ofComponent c).Q_t = c.Q_t := rfl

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
  simp only [stepSet, if_pos hj]

@[simp] lemma stepSet_right (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) {j : Fin (c.arity * 2)} (hj : ¬ (c.stepSplit j).2.val = 0) :
    c.stepSet nba x j = c.rightChild nba (c.stepSplit j).1 x := by
  simp only [stepSet, if_neg hj]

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
  simp only [stepRank, if_pos hj]

@[simp] lemma stepRank_right (c : MComponent Q poolSize) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') {j : Fin (c.arity * 2)}
    (hj : ¬ (c.stepSplit j).2.val = 0) :
    c.stepRank off poolSize' h j =
      ⟨(c.rank (c.stepSplit j).1).val,
        by have h1 := (c.rank (c.stepSplit j).1).isLt; omega⟩ := by
  simp only [stepRank, if_neg hj]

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
structure MacroState (Q : Type*) (σ : ModularSetup Q) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The `m` components. -/
  comps : Fin σ.m → MComponent Q poolSize
  /-- States not managed by any tuple. -/
  buffer : Set Q
  /-- Global rank injectivity. -/
  rank_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).rankSet (comps j).rankSet
  /-- Tracked sets are pairwise disjoint across components. -/
  sets_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).Q_t (comps j).Q_t
  /-- Tuple `i` only tracks states in its responsibility. -/
  tracked_subset : ∀ i, (comps i).Q_t ⊆ σ.prt i
  /-- The buffer is disjoint from every tuple. -/
  buffer_disjoint : ∀ i, Disjoint buffer (comps i).Q_t
  /-- The buffer holds only unassigned states. -/
  buffer_subset : buffer ⊆ (⋃ i, σ.prt i)ᶜ

namespace MacroState

variable {σ : ModularSetup Q} (s : MacroState Q σ)

/-- All states tracked by the macro-state: buffer plus all components. -/
def Q_s : Set Q := s.buffer ∪ ⋃ i, (s.comps i).Q_t

/-- Membership in `Q_s`. -/
lemma mem_Q_s {q : Q} :
    q ∈ s.Q_s ↔ q ∈ s.buffer ∨ ∃ i : Fin σ.m, q ∈ (s.comps i).Q_t := by
  simp [Q_s]

/-- A state is tracked by at most one component (disjointness). -/
lemma comp_unique {q : Q} {i j : Fin σ.m}
    (hi : q ∈ (s.comps i).Q_t) (hj : q ∈ (s.comps j).Q_t) : i = j := by
  by_contra hne
  exact (Set.disjoint_left.mp (s.sets_disjoint i j hne) hi) hj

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
    (i : Fin σ.m) : Set Q := (comps i).Q_t \ σ.prt i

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
    Wi σ comps i = (comps i).Q_t ∩ (σ.prt i)ᶜ := by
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

/-- The fresh rightmost set of tuple `i` (opt:229–230): reached states of
    `prt(i)` that tuple `i` does not already track. -/
def Snew (σ : ModularSetup Q) (comps : Fin σ.m → MComponent Q poolSize)
    (Btilde : Set Q) (i : Fin σ.m) : Set Q :=
  (Wall σ comps Btilde ∩ σ.prt i) \ (comps i).Q_t

/-- **Tuple identity (opt:227–230):** after relocate, tuple `i` tracks exactly
    `(Q_{t̃ᵢ} ∪ W) ∩ prt(i)` — its own states in `prt(i)` plus the placed
    states of `W` that belong to `prt(i)`. -/
lemma Q_t_after (comps : Fin σ.m → MComponent Q poolSize) (Btilde : Set Q)
    (i : Fin σ.m) :
    (⋃ j, Scircle σ comps i j) ∪ Snew σ comps Btilde i
      = ((comps i).Q_t ∪ Wall σ comps Btilde) ∩ σ.prt i := by
  have h1 : (⋃ j, Scircle σ comps i j) = (comps i).Q_t \ Wi σ comps i := by
    ext q
    simp only [Scircle, Set.mem_iUnion, Set.mem_sdiff, MComponent.mem_Q_t]
    constructor
    · rintro ⟨j, hq, hnot⟩; exact ⟨⟨j, hq⟩, hnot⟩
    · rintro ⟨⟨j, hq⟩, hnot⟩; exact ⟨j, hq, hnot⟩
  have h2 : (comps i).Q_t \ Wi σ comps i = (comps i).Q_t ∩ σ.prt i := by
    ext q
    simp only [Wi, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have h3 : ((comps i).Q_t ∩ σ.prt i) ∪
        ((Wall σ comps Btilde ∩ σ.prt i) \ (comps i).Q_t)
      = ((comps i).Q_t ∪ Wall σ comps Btilde) ∩ σ.prt i := by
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
  poolSize : ℕ
  comps : Fin σ.m → MComponent Q poolSize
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
    have hbase : Disjoint (t.comps i).Q_t (t.comps i).Q_tᶜ := by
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
lemma mem_relocatedComp_Q_t {i : Fin σ.m} {q : Q} :
    q ∈ (t.relocatedComp i).Q_t ↔
      q ∈ (⋃ j' : Fin (t.comps i).arity, Relocate.Scircle σ t.comps i j') ∨
        q ∈ Relocate.Snew σ t.comps t.buffer i := by
  rw [MComponent.mem_Q_t]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact Or.inr (by simpa only [relocatedComp, relocatedSets_last] using hj)
    | cast j' => exact Or.inl (Set.mem_iUnion.mpr ⟨j', by simpa only [relocatedComp, relocatedSets_castSucc] using hj⟩)
  · rintro (h | hnew)
    · rcases Set.mem_iUnion.mp h with ⟨j', hj⟩
      exact ⟨Fin.castSucc j', by simpa only [relocatedComp, relocatedSets_castSucc] using hj⟩
    · exact ⟨Fin.last _, by simpa only [relocatedComp, relocatedSets_last] using hnew⟩

/-- **Tuple identity:** after relocate, tuple `i` tracks exactly
    `(Q_{t̃ᵢ} ∪ W) ∩ prt(i)` (`Relocate.Q_t_after`). -/
lemma relocatedComp_Q_t (i : Fin σ.m) :
    (t.relocatedComp i).Q_t =
      ((t.comps i).Q_t ∪ Relocate.Wall σ t.comps t.buffer) ∩ σ.prt i := by
  ext q
  rw [mem_relocatedComp_Q_t, ← Relocate.Q_t_after, Set.mem_union]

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
    · rw [t.relocatedComp_Q_t]; exact Set.inter_subset_right
    · rw [t.relocatedComp_Q_t]; exact Set.inter_subset_right
  tracked_subset := by
    intro i
    rw [t.relocatedComp_Q_t]; exact Set.inter_subset_right
  buffer_disjoint := by
    intro i
    have hbase : Disjoint (Relocate.U σ)ᶜ (Relocate.U σ) := by
      rw [Set.disjoint_left]
      intro q hq
      exact hq
    refine Disjoint.mono ?_ ?_ hbase
    · rw [Relocate.Bcircle_eq]; exact Set.inter_subset_right
    · rw [t.relocatedComp_Q_t]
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
        show s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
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
      rw [if_pos hai] at ha_val
      rw [if_pos hbj] at hb_val
      dsimp only at ha_val hb_val
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · have hstep := s.offset_add_arity_le_offset hlt
        have hlt1 := ((s.comps i).stepSplit a).1.isLt
        omega
      · have hstep := s.offset_add_arity_le_offset hgt
        have hlt1 := ((s.comps j).stepSplit b).1.isLt
        omega
    · -- left vs right: fresh vs old
      rw [if_pos hai] at ha_val
      rw [if_neg hbj] at hb_val
      dsimp only at ha_val hb_val
      have hlt := ((s.comps j).rank ((s.comps j).stepSplit b).1).isLt
      omega
    · -- right vs left: old vs fresh
      rw [if_neg hai] at ha_val
      rw [if_pos hbj] at hb_val
      dsimp only at ha_val hb_val
      have hlt := ((s.comps i).rank ((s.comps i).stepSplit a).1).isLt
      omega
    · -- both right children: inherited ranks; global injectivity
      rw [if_neg hai] at ha_val
      rw [if_neg hbj] at hb_val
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

end MacroState

end LeanNbadet.Determinize
