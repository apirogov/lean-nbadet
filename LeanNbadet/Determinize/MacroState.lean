import Cslib.Computability.Automata.DA.Basic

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
-/

namespace LeanNbadet.Determinize

open Set

variable {Q : Type*}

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
  /-- Sets are pairwise disjoint (det:165). -/
  disjoint : ∀ i j : Fin arity, i ≠ j → Disjoint (sets i) (sets j)
  /-- Each set is non-empty. -/
  nonempty : ∀ i : Fin arity, (sets i).Nonempty

namespace Component

variable {poolSize : ℕ} (c : Component Q poolSize)

/-- Union of all sets — all states tracked by this component.
    Thesis: `Q_t := ⋃_{j=1}^{n_i} S_j` (det:164). -/
def Q_t : Set Q := ⋃ i : Fin c.arity, c.sets i

/-! ## Derived notions (thesis det:494–516, 602–609)

These encode the **tree/forest structure** of the rank function. The parent
search is *within* the component's own positions and ranks. In the modular case,
the rightmost position might be a *rootless sibling* (D5: forest, not single
root) — its parent is `none` because no position to its right has a smaller rank.

These are noncomputable specifications (via `Classical.choose`); the verified
`unflatten` algorithm (det:722–742, Phase 3) will provide executable versions.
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
    Thesis: `idx : Q_t → [1..n_i]` (det:178). -/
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

/-! ## Generalized macro-state (thesis opt:160–168)

A macro-state of the modular construction: `m` components sharing a global rank
pool of size `poolSize`, plus a buffer set for unmanaged states.

**Basic case** (Muller–Schupp, Phases 3–6): one component, empty buffer,
`poolSize = arity`, rank is a bijection with the rightmost having the minimal
rank (the root). These are construction properties, not type-level constraints.

**Modular case** (Phase 7 optimizations): multiple components handle different
SCCs, ranks drawn from the shared pool (images partition a subset of
`Fin poolSize`). The buffer holds states not assigned to any component.
-/

/-- A **macro-state**: `((α_i, t_i)_{i=1}^m, B)` (opt:160).
    `poolSize` = the size of the shared rank pool `n = Σ n_i`. -/
structure MacroState (Q : Type*) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The components (ranked slices). -/
  comps : List (Component Q poolSize)
  /-- The buffer set: states not assigned to any component. -/
  buffer : Set Q

namespace MacroState

variable (s : MacroState Q)

/-- All states tracked by the macro-state (union of all component sets + buffer).
    Thesis: `Q_s := B ∪ ⋃_i Q_{t_i}` (opt:165). -/
def Q_s : Set Q := s.buffer ∪ ⋃ c ∈ s.comps, c.Q_t

/-- Number of components. -/
def numComps : ℕ := s.comps.length

/-- The basic-case macro-state: one component, empty buffer. -/
def single {poolSize : ℕ} (c : Component Q poolSize) : MacroState Q :=
  ⟨poolSize, [c], ∅⟩

end MacroState

end LeanNbadet.Determinize
