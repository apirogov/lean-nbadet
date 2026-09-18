import Cslib.Computability.Automata.NA.Basic
import LeanNbadet.Determinize.MacroState
import LeanNbadet.Determinize.Correctness.ProfileTheory
import Mathlib.Data.List.TakeWhile

/-!
# Rank-tree theory: parent structure and rank profiles of components

The **rank tree** of a `Component` (thesis det:494–516): each position's parent
is the nearest position to the right with a strictly smaller rank. This module
provides:

- The **`walkUp` / `rankProfile`** definitions (det:1348–1355): the sequence of
  ranks along the parent path from a position's root to the position itself.
- The **parent properties**: `parent_right_of` (parent to the right),
  `parent_rank_lt`, `parent_interval` (minimality), `parent_eq_some`
  (existence+sufficiency), `parent_none_no_smaller`, and interval lemmas.
- **Rank-profile laws**: nonemptiness, last element, `rankProfile_cons_parent`
  (det:1367), prefix/suffix bounds along the tree, `rankProfile_extends`,
  and `rp_idx` — the profile order matches the left-to-right position order
  (lem:rp_idx, det:1367–1372).
- The **within-component monotonicity lemma** `profile_monotone`, the
  left-child assembly (`leftChild_profileLEk`), the **normalize**
  monotonicity (`normalize_profile_le`, det:1462–1466), and the
  **cross-component profileLEk** machinery used by `hmono` (det:1479).

Depends on: `MacroState` (Component structure), `ProfileTheory` (profile
orderings + kcuts). It mentions no run-tracking or pipeline lemmas.
-/

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## Rank-profiles (det:1348–1355) -/

/-- Walk from position `i` up to the root via `parent`, collecting ranks.
    Helper for `rankProfile` (extracted to top level so lemmas can reason
    about it directly). -/
noncomputable def walkUp {poolSize : ℕ} (c : Component Q poolSize) :
    ℕ → Fin c.arity → List ℕ
  | 0, _ => []
  | fuel + 1, j =>
    c.rank j :: match c.parent j with
                | none => []
                | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else []
                -- guard: only recurse when parent is strictly to the right
                -- (always holds by `parent_right_of`); breaks potential cycles.

/-- `walkUp` on `fuel + 1` unfolds to `c.rank j :: match c.parent j with ...`.
    Equation lemma for the `succ` case (avoids simp recursion issues). -/
@[simp] theorem walkUp_succ {poolSize : ℕ} (c : Component Q poolSize) (fuel : ℕ) (j : Fin c.arity) :
    walkUp c (fuel + 1) j = (c.rank j : ℕ) :: match c.parent j with
                | none => ([] : List ℕ)
                | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else [] := by
  rfl

/-- The **rank-profile** of position `i` in a `Component`: the sequence of ranks
    along the path from the root to position `i` in the rank tree.

    Thesis (det:1348–1350): `a₁ = rank(root)`, `aₘ = rank(i)`, with each step
    being a parent-to-child edge.

    *Full implementation* walks from `i` up to the root via `parent`, collecting
    ranks, then reverses. Requires the rank-tree to be well-founded (no cycles)
    — a Phase 4 invariant. Here we use a classical specification. -/
noncomputable def rankProfile {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : List ℕ :=
  (walkUp c c.arity i).reverse

/-- The rank-profile of a state `q` (requires `q ∈ Q_t`). -/
noncomputable def rankProfileOf {poolSize : ℕ} (c : Component Q poolSize)
    (q : Q) (_hq : q ∈ c.Q_t) : List ℕ :=
  match c.idxOf q with
  | some i => rankProfile c i
  | none => []  -- unreachable since q ∈ Q_t

/-- The profile-of-state equals the profile at its (unique) position — the
    `idxOf` plumbing idiom (M4.4c G7, deduped: four identical copies lived
    inside `step_profile_mono`). -/
lemma rankProfileOf_eq_of_mem {poolSize : ℕ} (c : Component Q poolSize)
    (q : Q) (hq : q ∈ c.Q_t) (i : Fin c.arity) (hi : q ∈ c.sets i) :
    rankProfileOf c q hq = rankProfile c i := by
  have hidx : c.idxOf q = some i := by
    have h : ∃ j : Fin c.arity, q ∈ c.sets j := ⟨i, hi⟩
    show (if h : ∃ j : Fin c.arity, q ∈ c.sets j
          then some (Classical.choose h) else none) = some i
    rw [dif_pos h]
    apply congrArg
    exact c.idxOf_unique (Classical.choose_spec h) hi
  unfold rankProfileOf
  rw [hidx]

/-! ### Properties of `parent` and the rank tree (det:494–516) -/

/-- If `parent i = some j`, then `j > i` (parent is to the right). -/
lemma parent_right_of {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j) :
    (i : ℕ) < j := by
  rw [Component.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    rw [← h]
    exact hs.1
  · simp at h

/-- If `parent i = some j`, then `rank j < rank i` (parent has smaller rank). -/
lemma parent_rank_lt {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j) :
    c.rank j < c.rank i := by
  rw [Component.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    rw [← h]
    exact hs.2.1
  · simp at h

/-- If `parent i = some j`, then all positions `k` with `i < k < j` satisfy
    `rank i ≤ rank k` (the parent is the NEAREST position to the right with a
    strictly smaller rank). -/
lemma parent_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (h : c.parent i = some j)
    {k : Fin c.arity} (hki : (i : ℕ) < k) (hkj : (k : ℕ) < j) :
    c.rank i ≤ c.rank k := by
  rw [Component.parent] at h
  split at h
  · have hs := Classical.choose_spec ‹_›
    rw [Option.some_inj] at h
    subst h
    exact hs.2.2 k hki hkj
  · simp at h

/-- The parent witness is **unique and sufficient**: if `j` satisfies the parent
    conditions (`i < j`, `rank j < rank i`, and all strictly-intermediate ranks
    are `≥ rank i`), then `parent i = some j`. Two such witnesses must be equal
    (each blocks the other), so `Classical.choose` picks this one. -/
lemma parent_eq_some {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity}
    (hij : (i : ℕ) < j) (hr : c.rank j < c.rank i)
    (hmin : ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j → c.rank i ≤ c.rank k') :
    c.parent i = some j := by
  rw [Component.parent]
  have hex : ∃ m : Fin c.arity, (i : ℕ) < m ∧ c.rank m < c.rank i ∧
      ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < m → c.rank i ≤ c.rank k' :=
    ⟨j, hij, hr, hmin⟩
  rw [dif_pos hex]
  have huniq : ∀ (j1 j2 : Fin c.arity),
      ((i : ℕ) < j1 ∧ c.rank j1 < c.rank i ∧
        ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j1 → c.rank i ≤ c.rank k') →
      ((i : ℕ) < j2 ∧ c.rank j2 < c.rank i ∧
        ∀ k' : Fin c.arity, (i : ℕ) < k' → (k' : ℕ) < j2 → c.rank i ≤ c.rank k') →
      j1 = j2 := by
    intro j1 j2 ha hb
    by_contra hne
    have hlt : (j1 : ℕ) < j2 ∨ (j2 : ℕ) < j1 := by omega
    rcases hlt with hlt | hgt
    · have := hb.2.2 j1 ha.1 hlt; omega
    · have := ha.2.2 j2 hb.1 hgt; omega
  have heq := huniq _ _ (Classical.choose_spec hex) ⟨hij, hr, hmin⟩
  rw [heq]

/-- If `parent i = none`, then no position `j > i` has `rank j < rank i`.
    Equivalently, for all `j > i`, `rank i ≤ rank j`. -/
lemma parent_none_no_smaller {poolSize : ℕ} (c : Component Q poolSize)
    {i : Fin c.arity} (h : c.parent i = none)
    {j : Fin c.arity} (hij : (i : ℕ) < j) :
    c.rank i ≤ c.rank j := by
  rw [Component.parent] at h
  split at h
  · -- Impossible: parent = some, but h says = none
    simp at h
  · -- h✝ : ¬∃ j, ... (the existential fails). h : none = none (trivially true).
    -- The useful hypothesis is the negation of the existential.
    by_contra hlt
    -- hlt : rank j < rank i (negation of ≤)
    -- h✝ : ¬∃ m, i < m ∧ rank m < rank i ∧ ...
    -- We construct a witness m satisfying the existential, contradicting h✝.
    have aux : ∀ (d : ℕ) (w : Fin c.arity), (w : ℕ) - i = d →
        (i : ℕ) < w → c.rank w < c.rank i →
        ∃ m : Fin c.arity, (i : ℕ) < m ∧ c.rank m < c.rank i ∧
        ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < m → c.rank i ≤ c.rank k := by
      intro d
      refine Nat.strongRecOn d ?_
      intro d' hd' w hw_eq hiw hrw
      by_cases h3 : ∀ k : Fin c.arity, (i : ℕ) < k → (k : ℕ) < w → c.rank i ≤ c.rank k
      · exact ⟨w, hiw, hrw, h3⟩
      · push Not at h3
        obtain ⟨k, hki, hkw, hklt⟩ := h3
        exact hd' ((k : ℕ) - i) (by omega) k (by rfl) hki hklt
    -- The existential holds for j, contradicting h✝.
    -- hlt : ¬ c.rank i ≤ c.rank j means c.rank j < c.rank i.
    have hrj : c.rank j < c.rank i := by omega
    exact absurd (aux ((j : ℕ) - i) j (by rfl) hij hrj) ‹_›

/-- If `parent i = none` and `i < j`, then `rank i < rank j` (strict).
    Follows from `parent_none_no_smaller` (≤) + `rank_injective` (= implies i=j). -/
lemma parent_strict_rank {poolSize : ℕ} (c : Component Q poolSize)
    {i j : Fin c.arity} (hpi : c.parent i = none) (hij : (i : ℕ) < (j : ℕ)) :
    (c.rank i : ℕ) < c.rank j := by
  have hle : (c.rank i : ℕ) ≤ c.rank j := parent_none_no_smaller c hpi hij
  by_contra hcontr
  push Not at hcontr
  have heq : (c.rank i : ℕ) = (c.rank j : ℕ) := Nat.le_antisymm hle hcontr
  have hfin_eq : c.rank i = c.rank j := Fin.eq_of_val_eq heq
  have hij' : i = j := c.rank_injective hfin_eq
  omega

/-! ## Key properties (det:1367–1372, 1454–1532) -/

/-- If `parent i = some p` and `i < k < p`, then `rank i < rank k` (strict).
    Follows from `parent_interval` (≤) + `rank_injective`. -/
lemma parent_interval_strict {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    (c.rank i : ℕ) < c.rank k := by
  have hle : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
  by_contra hcontr
  push Not at hcontr
  have heq : (c.rank i : ℕ) = (c.rank k : ℕ) := Nat.le_antisymm hle hcontr
  have hfin_eq : c.rank i = c.rank k := Fin.eq_of_val_eq heq
  have : i = k := c.rank_injective hfin_eq
  omega

/-- Helper: `rankProfile c i` is non-empty (the walk always yields at least
    `[c.rank i]` since `c.arity ≥ 1`). -/
lemma rankProfile_nonempty {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).length ≥ 1 := by
  show (walkUp c c.arity i).reverse.length ≥ 1
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega
  · simp [walkUp,  List.length_reverse]

/-- Helper: the LAST element of `rankProfile c i` is `c.rank i`.
    Since `rankProfile = walkUp.reverse`, this is `walkUp.head? = some (c.rank i)`,
    which holds because `walkUp (fuel+1) j = c.rank j :: ...`. -/
lemma rankProfile_last {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : (rankProfile c i).getLast? = some (c.rank i) := by
  show (walkUp c c.arity i).reverse.getLast? = some (c.rank i)
  rw [List.getLast?_reverse]
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega
  · simp [walkUp]

/-- If `c.rank i ≥ k`, then `kcutLast k (rankProfile c i) ≥ k`
    (the rank is the last element of the profile, so the profile has an
    element `≥ k`). -/
lemma rankProfile_kcutLast_ge_of_rank_ge {k poolSize : ℕ} {c : Component Q poolSize}
    (i : Fin c.arity) (hri : k ≤ (c.rank i : ℕ)) :
    k ≤ kcutLast k (rankProfile c i) := by
  have hlast := rankProfile_last c i
  simp at hlast
  rw [List.getLast?_eq_some_iff] at hlast
  obtain ⟨ys, hl⟩ := hlast
  have hmem : (c.rank i : ℕ) ∈ rankProfile c i := by
    rw [hl]; simp
  exact kcutLast_ge_of_exists_ge ⟨_, hmem, hri⟩


/-- Every rank on the `walkUp` chain from `i` comes from a node at position
    `≥ i` (the chain walks strictly rightward by `parent_right_of`). -/
lemma walkUp_mem_rank_pos {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (fuel : ℕ) (i : Fin c.arity) (r : ℕ), r ∈ walkUp c fuel i →
      ∃ u : Fin c.arity, (c.rank u : ℕ) = r ∧ (i : ℕ) ≤ (u : ℕ) := by
  intro fuel
  induction fuel with
  | zero => intro i r hr; cases hr
  | succ fuel ih =>
    intro i r hr
    rw [walkUp_succ] at hr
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

/-- A rank on the profile's chain comes from a node at position `≥` the
    chain's start (k-never-red positional engine). -/
lemma rankProfile_mem_pos {poolSize : ℕ} (c : Component Q poolSize) (i : Fin c.arity)
    (r : ℕ) (hr : r ∈ rankProfile c i) :
    ∃ u : Fin c.arity, (c.rank u : ℕ) = r ∧ (i : ℕ) ≤ (u : ℕ) := by
  rw [rankProfile, List.mem_reverse] at hr
  exact walkUp_mem_rank_pos c c.arity i r hr

/-- The walk stabilizes once the fuel covers the remaining index range: with
    `arity ≤ j + n` steps available, one more step changes nothing (the chain
    from `j` moves strictly right and must have hit the root). -/
lemma walkUp_stable {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (n : ℕ) (j : Fin c.arity), c.arity ≤ (j : ℕ) + n →
      walkUp c n j = walkUp c (n + 1) j := by
  intro n
  induction n with
  | zero => intro j h; exact absurd h (by have := j.isLt; omega)
  | succ n ih =>
    intro j h
    rw [walkUp_succ, walkUp_succ]
    cases hpar : c.parent j with
    | none => simp
    | some p =>
      simp only []
      by_cases hjp : (j : ℕ) < (p : ℕ)
      · rw [if_pos hjp, if_pos hjp]
        have hpp : (j : ℕ) < (p : ℕ) := hjp
        have : c.arity ≤ (p : ℕ) + n := by
          have := parent_right_of c hpar; omega
        exact congrArg _ (ih p this)
      · rw [if_neg hjp, if_neg hjp]

/-- Walking `d` steps with `d ≥ arity - j` reaches the same (full) chain as
    any larger fuel. -/
lemma walkUp_stable_ge {poolSize : ℕ} (c : Component Q poolSize)
    {j : Fin c.arity} {d : ℕ} (hd : c.arity ≤ (j : ℕ) + d) (n : ℕ) :
    walkUp c d j = walkUp c (d + n) j := by
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    have h2 : d + (n + 1) = (d + n) + 1 := by omega
    rw [h2, ← walkUp_stable c (d + n) j (by omega)]
    exact ih

/-- **Profile prefix (chain membership):** if `u`'s rank lies on `i`'s chain
    (i.e. `rank u ∈ rankProfile c i`, which by rank-injectivity means `u` is a
    node of the `parent`-path from `i` to the root), then `rankProfile c i`
    extends `rankProfile c u` — the path from the root to `u` is the initial
    segment of the path from the root to `i`. -/
lemma rankProfile_prefix_of_mem {poolSize : ℕ} (c : Component Q poolSize)
    {i u : Fin c.arity} (h : (c.rank u : ℕ) ∈ rankProfile c i) :
    ∃ rest, rankProfile c i = rankProfile c u ++ rest := by
  -- same-fuel split: visiting u inside i's walk splits the walk there, and
  -- the split point's index has advanced by at least pre.length steps.
  have key : ∀ (fuel : ℕ) (i' u' : Fin c.arity), (c.rank u' : ℕ) ∈ walkUp c fuel i' →
      ∃ pre : List ℕ, pre.length ≤ fuel ∧ ((i' : ℕ) + pre.length ≤ (u' : ℕ)) ∧
        walkUp c fuel i' = pre ++ walkUp c (fuel - pre.length) u' := by
    intro fuel
    induction fuel with
    | zero => intro i' u' hr; cases hr
    | succ fuel ih =>
      intro i' u' hr
      rw [walkUp_succ] at hr
      rcases List.mem_cons.mp hr with hr_eq | hm
      · have hval : c.rank u' = c.rank i' := Fin.val_injective hr_eq
        have hue : u' = i' := c.rank_injective hval
        subst hue
        refine ⟨[], ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
      · cases hc : c.parent i' with
        | none => simp [hc] at hm
        | some p =>
          simp only [hc] at hm
          by_cases hjp : (i' : ℕ) < (p : ℕ)
          · rw [if_pos hjp] at hm
            obtain ⟨pre, hplen, hidx, hpre⟩ := ih p u' hm
            have hlen' : ((c.rank i' : ℕ) :: pre).length = pre.length + 1 := by simp
            have hp : (i' : ℕ) < (p : ℕ) := parent_right_of c hc
            refine ⟨(c.rank i' : ℕ) :: pre, ?_, ?_, ?_⟩
            · simp only [hlen']; omega
            · simp only [hlen']; omega
            · have hfu : fuel + 1 - ((c.rank i' : ℕ) :: pre).length = fuel - pre.length := by
                rw [hlen']; omega
              rw [walkUp_succ, hfu]
              simp only [hc, if_pos hjp, hpre, List.cons_append]
          · rw [if_neg hjp] at hm; simp at hm
  rw [rankProfile, List.mem_reverse] at h
  obtain ⟨pre, hplen, hidx, hsplit⟩ := key c.arity i u h
  -- the u-walk's fuel covers the remaining index range, so it is the full chain
  have hconv : walkUp c (c.arity - pre.length) u = walkUp c c.arity u := by
    have h1 : c.arity ≤ (u : ℕ) + (c.arity - pre.length) := by omega
    have h2 := walkUp_stable_ge (c := c) (j := u) (d := c.arity - pre.length) h1 pre.length
    rw [show (c.arity - pre.length) + pre.length = c.arity from by omega] at h2
    exact h2
  refine ⟨pre.reverse, ?_⟩
  rw [rankProfile, hsplit, hconv, List.reverse_append, rankProfile]

/-- Every rank on the `walkUp` chain from `j` is `≤ rank j` (the chain's ranks
    strictly decrease upward, starting at `rank j`). -/
lemma walkUp_rank_le_head {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (fuel : ℕ) (j : Fin c.arity), ∀ y ∈ walkUp c fuel j, y ≤ (c.rank j : ℕ) := by
  intro fuel
  induction fuel with
  | zero => intro j y hy; simp [walkUp] at hy
  | succ f ih =>
    intro j y hy
    rw [walkUp_succ] at hy
    rcases List.mem_cons.mp hy with hy_head | hy_tail
    · rw [hy_head]
    · cases hpar : c.parent j with
      | none => simp [hpar] at hy_tail
      | some p =>
        simp only [hpar] at hy_tail
        by_cases hjp : (j : ℕ) < (p : ℕ)
        · rw [if_pos hjp] at hy_tail
          have h1 := ih p y hy_tail
          have h2 := parent_rank_lt c hpar
          omega
        · rw [if_neg hjp] at hy_tail
          simp at hy_tail

/-- **Chain-position order** (persistence route, old-path order): two nodes on
    the same `walkUp` chain compare positionally as their ranks compare — the
    chain walks strictly rightward (`parent_right_of`) while its ranks strictly
    decrease (`parent_rank_lt`).  Hence the node with the smaller rank sits
    strictly further right. -/
lemma walkUp_later_right {poolSize : ℕ} (c : Component Q poolSize) :
    ∀ (fuel : ℕ) (i u v : Fin c.arity), (c.rank u : ℕ) ∈ walkUp c fuel i →
      (c.rank v : ℕ) ∈ walkUp c fuel i → c.rank v < c.rank u →
      (u : ℕ) < (v : ℕ) := by
  intro fuel
  induction fuel with
  | zero => intro i u v hu _ _; cases hu
  | succ f ih =>
    intro i u v hu hv hlt
    rw [walkUp_succ] at hu hv
    rcases List.mem_cons.mp hu with hur | hu'
    · -- rank u = rank i, so u = i (rank is injective); rewrite the goal
      have hui : u = i := c.rank_injective (Fin.ext hur)
      rw [hui]
      rcases List.mem_cons.mp hv with hvr | hv'
      · omega
      · -- v is on the chain above the parent, hence strictly right of i
        cases hpar : c.parent i with
        | none => simp [hpar] at hv'
        | some p =>
          simp only [hpar] at hv'
          split at hv'
          · obtain ⟨w, hw_rank, hw_ge⟩ := walkUp_mem_rank_pos c f p (c.rank v) hv'
            have hvw : v = w := c.rank_injective (Fin.ext hw_rank.symm)
            have hip := parent_right_of c hpar
            omega
          · simp at hv'
    · -- rank u is in the tail
      rcases List.mem_cons.mp hv with hvr | hv'
      · -- rank v = rank i, but rank u ≤ rank(parent i) < rank i = rank v
        cases hpar : c.parent i with
        | none => simp [hpar] at hu'
        | some p =>
          simp only [hpar] at hu'
          split at hu'
          · have h1 := walkUp_rank_le_head c f p (c.rank u) hu'
            have h2 := parent_rank_lt c hpar
            omega
          · simp at hu'
      · -- both on the chain above the parent: the induction hypothesis
        cases hpar : c.parent i with
        | none => simp [hpar] at hu'
        | some p =>
          simp only [hpar] at hu' hv'
          by_cases hip : (i : ℕ) < (p : ℕ)
          · rw [if_pos hip] at hu' hv'
            exact ih p u v hu' hv' hlt
          · rw [if_neg hip] at hu'
            exact absurd hu' List.not_mem_nil

/-- **Chain-landing engine** (k-never-red persistence route): if `v` lies
    strictly right of `i` with a strictly smaller rank, then the parent-chain
    from `i` reaches a node `w` at position `≤ v` with rank `≤ rank v` within
    `fuel + 1` steps, provided the fuel suffices (`v ≤ i + fuel`).

    *Proof:* the chain walks strictly rightward (`parent_right_of`); while the
    current node `u` still has `rank v < rank u`, its parent is the *nearest*
    node to the right with smaller rank, which must be `≤ v` because `v`
    itself is a right-smaller candidate (else `parent_interval` gives
    `rank i ≤ rank v`, contradicting the hypothesis). Hence the chain never
    jumps past `v`. At `fuel = arity - 1` the condition `v ≤ i + arity - 1`
    holds automatically, so the witness lands on the profile's own chain
    (`walkUp c c.arity i`, as used by `rankProfile`). -/
lemma walkUp_landing {poolSize : ℕ} (c : Component Q poolSize) (v : Fin c.arity) :
    ∀ (fuel : ℕ) (i : Fin c.arity), (i : ℕ) < (v : ℕ) → c.rank v < c.rank i →
      (v : ℕ) ≤ (i : ℕ) + fuel →
      ∃ w : Fin c.arity, (c.rank w : ℕ) ∈ walkUp c (fuel + 1) i ∧
        (w : ℕ) ≤ (v : ℕ) ∧ c.rank w ≤ c.rank v := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hi_v _hrv hv
    omega
  | succ f ih =>
    intro i hi_v hrv hv_fuel
    -- the parent of `i` exists: `v` is a node to the right with smaller rank
    rcases hp : c.parent i with _ | p
    · exact absurd (parent_none_no_smaller c hp hi_v) (by intro hle; omega)
    · have hip := parent_right_of c hp
      -- the parent does not jump past `v`: `v` is a right-smaller candidate
      have hpv : (p : ℕ) ≤ (v : ℕ) := by
        by_contra hcon
        have hvp : (v : ℕ) < (p : ℕ) := by omega
        have hint := parent_interval c hp hi_v hvp
        omega
      by_cases hrp : c.rank p ≤ c.rank v
      · -- stopping case: the parent itself is the landing witness
        refine ⟨p, ?_, hpv, hrp⟩
        rw [walkUp_succ, hp]
        simp only [hip, if_true]
        rw [walkUp_succ]
        simp
      · -- recursion case: the parent still has rank above `rank v`
        push Not at hrp
        have hpv_lt : (p : ℕ) < (v : ℕ) := by
          rcases Nat.lt_or_ge (p : ℕ) (v : ℕ) with h | h
          · exact h
          · exfalso
            have hpv_eq : (p : ℕ) = (v : ℕ) := le_antisymm hpv h
            have hfin : p = v := Fin.ext hpv_eq
            subst hfin
            omega
        obtain ⟨w, hw_mem, hw_le, hw_rank⟩ :=
          ih p hpv_lt hrp (by omega)
        refine ⟨w, ?_, hw_le, hw_rank⟩
        rw [walkUp_succ, hp]
        simp only [hip, if_true]
        exact List.mem_cons_of_mem _ hw_mem

/-- All elements of `rankProfile c i` are `< poolSize` (since each is
    `(c.rank j : ℕ)` for some `j`, and `c.rank j : Fin poolSize`).
    Used for `hbounded` in `profile_stabilizes`. -/
lemma rankProfile_elements_lt_poolSize {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : ∀ x ∈ rankProfile c i, x < poolSize := by
  intro x hx
  rw [rankProfile, List.mem_reverse] at hx
  have aux : ∀ (fuel : ℕ) (j : Fin c.arity),
      ∀ y, y ∈ walkUp c fuel j → y < poolSize := by
    intro fuel
    induction fuel with
    | zero => intro j y hy; simp [walkUp] at hy
    | succ fuel ih =>
      intro j y hy
      have h_walk : walkUp c (fuel + 1) j = (c.rank j : ℕ) ::
          (match c.parent j with
           | none => ([] : List ℕ)
           | some p => if (j : ℕ) < (p : ℕ) then walkUp c fuel p else ([] : List ℕ)) := by
        simp only [walkUp]
      rw [h_walk, List.mem_cons] at hy
      rcases hy with hy_head | hy_tail
      · subst hy_head; exact Fin.is_lt _
      · by_cases hpar : c.parent j = none
        · rw [hpar] at hy_tail; simp at hy_tail
        · obtain ⟨p, hpar⟩ := Option.ne_none_iff_exists.mp hpar
          rw [hpar.symm] at hy_tail
          have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c (hpar.symm)
          simp only [ if_pos hjp] at hy_tail
          exact ih p y hy_tail
  exact aux c.arity i x hx

lemma rankProfile_strictly_increasing {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : List.Pairwise (· < ·) (rankProfile c i) := by
  show List.Pairwise (· < ·) (walkUp c c.arity i).reverse
  rw [List.pairwise_reverse]
  have aux : ∀ (fuel : ℕ) (j : Fin c.arity),
      List.Pairwise (fun x y => y < x) (walkUp c fuel j) := by
    intro fuel
    induction fuel with
    | zero => intro j; simp [walkUp]
    | succ fuel ih =>
      intro j
      cases hpar : c.parent j with
      | none =>
        simp only [walkUp_succ, hpar]
        simp
      | some p =>
        simp only [walkUp_succ, hpar]
        by_cases hjp : (j : ℕ) < (p : ℕ)
        · rw [if_pos hjp]
          apply List.Pairwise.cons
          · intro y hy
            have hpar_lt : c.rank p < c.rank j := parent_rank_lt c hpar
            have h_bound : ∀ y ∈ walkUp c fuel p, y ≤ (c.rank p : ℕ) := by
              have hle : ∀ (f : ℕ) (k : Fin c.arity),
                  ∀ y, y ∈ walkUp c f k → y ≤ (c.rank k : ℕ) := by
                intro f
                induction f with
                | zero => intro k y hy; simp [walkUp] at hy
                | succ f ih =>
                  intro k y hy
                  cases hp : c.parent k with
                  | none =>
                    simp only [walkUp_succ, hp] at hy
                    have : y = (c.rank k : ℕ) := List.mem_singleton.mp hy
                    rw [this]
                  | some q =>
                    simp only [walkUp_succ, hp] at hy
                    by_cases hkq : (k : ℕ) < (q : ℕ)
                    · rw [if_pos hkq] at hy
                      cases hy with
                      | head => exact Nat.le_refl _
                      | tail _ hyt =>
                        have := ih q y hyt
                        have hpq : c.rank q < c.rank k := parent_rank_lt c hp
                        omega
                    · simp [hkq] at hy; rw [hy]
              exact hle fuel p
            have := h_bound y hy
            omega
          · exact ih p
        · rw [if_neg hjp]; simp
  exact aux c.arity i

/-- Every element of `rankProfile c i` is at most its last element `c.rank i`
    (M4.4c, was two inline copies inside `step_profile_mono`). -/
lemma rankProfile_elems_le {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) : ∀ x ∈ rankProfile c i, x ≤ (c.rank i : ℕ) := by
  have hpair := rankProfile_strictly_increasing c i
  have hlast := rankProfile_last c i
  intro x hx
  have hxl := pairwise_lt_le_getLast hpair x hx
  rw [hlast] at hxl
  simpa using hxl

/-- Converse of `rankProfile_kcutLast_ge_of_rank_ge` (WP-2 k-never-red death
    engine): if `c.rank i < k`, then every profile element is `≤ c.rank i < k`
    (the profile is strictly increasing with last element `c.rank i`), so the
    k-cut is the whole profile and `kcutLast = c.rank i < k`. -/
lemma rankProfile_kcutLast_lt_of_rank_lt {k poolSize : ℕ} {c : Component Q poolSize}
    (i : Fin c.arity) (hri : (c.rank i : ℕ) < k) :
    kcutLast k (rankProfile c i) < k := by
  have hinc := rankProfile_strictly_increasing c i
  have hlast := rankProfile_last c i
  have h_all_le : ∀ x ∈ rankProfile c i, x ≤ (c.rank i : ℕ) := by
    intro x hx
    have h := pairwise_lt_le_getLast hinc x hx
    rw [hlast] at h
    simpa using h
  have h_drop : (rankProfile c i).dropWhile (· < k) = [] := by
    by_contra hne
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have hsplit : (rankProfile c i).takeWhile (· < k)
        ++ (rankProfile c i).dropWhile (· < k) = rankProfile c i := by simp
    rw [hcons] at hsplit
    have hhd_mem : hd ∈ rankProfile c i := by
      rw [← hsplit]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hge : k ≤ hd := by
      have := head_dropWhile_not_lt (k := k) (p := rankProfile c i)
        (hd := hd) (tl := tl) hcons
      omega
    have hle := h_all_le hd hhd_mem
    omega
  have h_kcut : kcut k (rankProfile c i) = rankProfile c i := by
    rw [kcut, h_drop]
    have hsplit : (rankProfile c i).takeWhile (· < k)
        ++ (rankProfile c i).dropWhile (· < k) = rankProfile c i := by simp
    rw [h_drop] at hsplit
    simpa using hsplit
  rw [kcutLast, h_kcut, hlast]
  simpa using hri

/-- **k-cut prefix engine** (persistence route, ≥k sub-case): on a rank
    profile (strictly increasing), every element *below* the boundary rank
    `kcutLast k` is itself `< k` — the boundary is the FIRST `≥ k` rank on
    the path.  Hence a path element with `k ≤ r < kcutLast k` cannot exist. -/
lemma rankProfile_lt_kcutLast_lt_k {poolSize : ℕ} (c : Component Q poolSize)
    (i : Fin c.arity) (k r : ℕ)
    (hr_mem : r ∈ rankProfile c i) (hr_lt : r < kcutLast k (rankProfile c i)) :
    r < k := by
  have hinc : (rankProfile c i).Pairwise (· < ·) := rankProfile_strictly_increasing c i
  -- every element of a takeWhile (· < k) is < k
  have h_tw_lt : ∀ (l : List ℕ), ∀ x ∈ l.takeWhile (· < k), x < k := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons a t ih =>
      intro x hx
      rw [List.takeWhile_cons] at hx
      by_cases ha : a < k
      · simp [ha, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact ih x hx
      · simp [ha] at hx
  have hsplit : (rankProfile c i).takeWhile (· < k)
      ++ (rankProfile c i).dropWhile (· < k) = rankProfile c i := by simp
  cases hd : (rankProfile c i).dropWhile (· < k) with
  | nil =>
    -- the whole profile is < k
    have h_tw : (rankProfile c i).takeWhile (· < k) = rankProfile c i := by
      rw [hd] at hsplit
      simpa using hsplit
    rw [← h_tw] at hr_mem
    exact h_tw_lt _ _ hr_mem
  | cons hd_val tl =>
    have hsplit' : rankProfile c i = (rankProfile c i).takeWhile (· < k)
        ++ hd_val :: tl := by
      refine hsplit.symm.trans ?_
      rw [hd]
    -- the boundary rank is the dropWhile head (cf. the kcutLast_eq_mem pattern)
    have h_kcut_gen : ∀ (p : List ℕ), p.dropWhile (· < k) = hd_val :: tl →
        kcut k p = p.takeWhile (· < k) ++ [hd_val] := by
      intro p hdrop
      simp only [kcut]
      simp [hdrop]
    have h_kcut := h_kcut_gen (rankProfile c i) hd
    have h_last : kcutLast k (rankProfile c i) = hd_val := by
      unfold kcutLast
      rw [h_kcut, List.getLast?_concat]
      rfl
    -- r sits either in the takeWhile part (already < k) or in hd :: tl
    rw [hsplit'] at hr_mem
    rcases List.mem_append.mp hr_mem with h_tw | h_cons
    · exact h_tw_lt _ _ h_tw
    · rcases List.mem_cons.mp h_cons with rfl | h_tl
      · rw [h_last] at hr_lt; omega
      · -- r comes after hd_val in the profile, so hd_val < r (the strictly
        -- increasing profile's drop is still pairwise), contradicting
        -- r < kcutLast = hd_val
        have h_pw_drop : ∀ (n : ℕ) (L : List ℕ), L.Pairwise (· < ·) →
            (L.drop n).Pairwise (· < ·) := by
          intro n
          induction n with
          | zero => intro L h; exact h
          | succ n ih =>
            intro L h
            cases L with
            | nil => exact List.Pairwise.nil
            | cons a t =>
              show (t.drop n).Pairwise (· < ·)
              cases h with
              | cons _ htail => exact ih t htail
        have h_drop_eq : (rankProfile c i).drop
            ((rankProfile c i).takeWhile (· < k)).length = hd_val :: tl := by
          set n := ((rankProfile c i).takeWhile (· < k)).length with hn_def
          rw [hsplit', List.drop_append, hn_def]
          simp
        have h_pw_suffix : (hd_val :: tl).Pairwise (· < ·) := by
          rw [← h_drop_eq]
          exact h_pw_drop _ _ hinc
        have h_cross : hd_val < r := by
          cases h_pw_suffix with
          | cons hfor _ => exact hfor r h_tl
        rw [h_last] at hr_lt
        omega


/-- If `parent i = some p` and `i < j < p`, then `parent j = some r` with `r ≤ p`.
    
    Proof: `rank p < rank i` (parent_rank_lt) and `rank i ≤ rank j` (parent_interval),
    so `rank p < rank j`. Since `j < p` and `rank p < rank j`, there exists a
    position to the right of `j` with smaller rank, so `parent j ≠ none`.
    
    For the interval property (condition 3), we use strong induction on `p - j - 1`
    to find the nearest position satisfying all three conditions. The nearest
    such position `r ≤ p` because `p` is a candidate satisfying conditions 1-2
    (and if `r > p`, condition 3 would be violated by `p` being in `(j, r)` with
    `rank p < rank j`). -/
lemma parent_in_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i p j : Fin c.arity} (hpar : c.parent i = some p) (hij : (i : ℕ) < j)
    (hjp : (j : ℕ) < (p : ℕ)) :
    ∃ r : Fin c.arity, c.parent j = some r ∧ (j : ℕ) < (r : ℕ) ∧ (r : ℕ) ≤ (p : ℕ) := by
  -- rank p < rank i (parent_rank_lt), rank i ≤ rank j (parent_interval)
  -- so rank p < rank j.
  have hrank_p_lt_i : c.rank p < c.rank i := parent_rank_lt c hpar
  have hrank_i_le_j : c.rank i ≤ c.rank j := parent_interval c hpar hij hjp
  have hrank_p_lt_j : (c.rank p : ℕ) < c.rank j := by omega
  -- A position to the right of j with smaller rank exists (p is one).
  -- Find the leftmost such via strong induction on (w - j).
  have aux : ∀ (d : ℕ) (w : Fin c.arity), (w : ℕ) - j = d →
      (j : ℕ) < w → (c.rank w : ℕ) < c.rank j →
      ∃ m : Fin c.arity, (j : ℕ) < m ∧ (c.rank m : ℕ) < c.rank j ∧
        ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < m → c.rank j ≤ c.rank k := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hw_eq hjw hrw
    by_cases h3 : ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < w → c.rank j ≤ c.rank k
    · exact ⟨w, hjw, hrw, h3⟩
    · push Not at h3
      obtain ⟨k, hkj, hkw, hklt⟩ := h3
      exact hd' ((k : ℕ) - j) (by omega) k (by rfl) hkj hklt
  obtain ⟨r, hrj, hrr_lt, hr_interval⟩ :=
    aux ((p : ℕ) - j) p (by rfl) (by omega) (by omega : (c.rank p : ℕ) < c.rank j)
  -- The existential holds: r is a witness.
  have h_ex : ∃ m : Fin c.arity, (j : ℕ) < m ∧ (c.rank m : ℕ) < c.rank j ∧
      ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < m → c.rank j ≤ c.rank k :=
    ⟨r, hrj, hrr_lt, hr_interval⟩
  -- Set r' = Classical.choose h_ex
  set r' := Classical.choose h_ex
  have hr'_spec : (j : ℕ) < r' ∧ (c.rank r' : ℕ) < c.rank j ∧
      ∀ k : Fin c.arity, (j : ℕ) < k → (k : ℕ) < r' → c.rank j ≤ c.rank k :=
    Classical.choose_spec h_ex
  -- Prove c.parent j = some r'
  have hpar_j : c.parent j = some r' := by
    rw [Component.parent]
    -- split on the if: isTrue gives goal "some (choose h✝) = some r'"
    -- isFalse gives "none = some r'" which is impossible (h_ex contradicts ¬h✝)
    split
    · rfl
    · -- isFalse branch: hneg : ¬(∃ m, ↑j < ↑m ∧ c.rank m < c.rank j ∧ ...)
      -- h_ex proves the same existential (defeq via Fin < ≡ Nat <)
      rename_i hneg
      exact absurd h_ex hneg
  refine ⟨r', hpar_j, hr'_spec.1, ?_⟩
  by_contra hcontr
  have hrp : (p : ℕ) < (r' : ℕ) := by omega
  have hle := hr'_spec.2.2 p (by omega) hrp
  omega

lemma walkUp_cons {poolSize : ℕ} (c : Component Q poolSize)
    (fuel : ℕ) (j : Fin c.arity) (p : Fin c.arity)
    (hpar : c.parent j = some p) :
    walkUp c (fuel + 1) j = (c.rank j : ℕ) :: walkUp c fuel p := by
  have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c hpar
  simp only [walkUp, hpar, if_pos hjp]

/-- Helper: `walkUp` with `fuel + 1` fuel decomposes as `c.rank j :: []` when
    `parent j = none` (j is a root). -/
lemma walkUp_cons_none {poolSize : ℕ} (c : Component Q poolSize)
    (fuel : ℕ) (j : Fin c.arity)
    (hpar : c.parent j = none) :
    walkUp c (fuel + 1) j = [(c.rank j : ℕ)] := by
  simp [walkUp, hpar]

/-- Position-aware fuel-monotonicity:
    `walkUp c (c.arity + extra - (k:ℕ)) k = walkUp c (c.arity - (k:ℕ)) k`
    for all `extra`. The fuel `c.arity - (k:ℕ)` is sufficient because the parent
    chain from k visits strictly increasing positions (parent_right_of), so has
    at most `c.arity - (k:ℕ)` nodes.

    Proof by `Nat.strongRecOn` on `m = c.arity - (k+1)`. When recursing on
    parent k = some p, p > k gives `c.arity - (p+1) < c.arity - (k+1) = m`,
    so the IH (which covers all positions with smaller measure) applies. -/
lemma walkUp_extra_left {poolSize : ℕ} (c : Component Q poolSize)
    (extra : ℕ) (k : Fin c.arity) :
    walkUp c (c.arity + extra - (k : ℕ)) k = walkUp c (c.arity - (k : ℕ)) k := by
  -- We prove a universally-quantified version via Nat.strongRecOn.
  -- P(m) := ∀ (j : Fin c.arity) (e : ℕ), c.arity - ((j:ℕ)+1) = m →
  --          walkUp c (c.arity + e - j) j = walkUp c (c.arity - j) j
  -- Then for k with m = c.arity - (k+1), P(m) gives us the goal.
  have hk_lt : (k : ℕ) < c.arity := k.2
  have main : ∀ (m : ℕ) (j : Fin c.arity) (e : ℕ),
      c.arity - ((j : ℕ) + 1) = m →
      walkUp c (c.arity + e - (j : ℕ)) j = walkUp c (c.arity - (j : ℕ)) j := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j e hj_measure
    match h : c.parent j with
    | none =>
      have h1 : 1 ≤ c.arity - (j : ℕ) := by omega
      have h2 : 1 ≤ c.arity + e - (j : ℕ) := by omega
      rw [show (c.arity + e - (j : ℕ)) = (c.arity + e - (j : ℕ) - 1) + 1 from by omega,
          show (c.arity - (j : ℕ)) = (c.arity - (j : ℕ) - 1) + 1 from by omega,
          walkUp_cons_none c _ j h, walkUp_cons_none c _ j h]
    | some p =>
      have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c h
      have hp_lt : (p : ℕ) < c.arity := p.2
      have h_lhs_fuel : 1 ≤ c.arity + e - (j : ℕ) := by omega
      have h_rhs_fuel : 1 ≤ c.arity - (j : ℕ) := by omega
      rw [show (c.arity + e - (j : ℕ)) = (c.arity + e - (j : ℕ) - 1) + 1 from by omega,
          show (c.arity - (j : ℕ)) = (c.arity - (j : ℕ) - 1) + 1 from by omega,
          walkUp_cons c _ j p h, walkUp_cons c _ j p h]
      have hpm : c.arity - ((p : ℕ) + 1) < c.arity - ((j : ℕ) + 1) := by omega
      set extra_p := e + (p - (j : ℕ)) - 1
      have h_lhs_eq : c.arity + e - (j : ℕ) - 1 = c.arity + extra_p - (p : ℕ) := by
        simp only [extra_p]; omega
      have h_rhs_eq : c.arity - (j : ℕ) - 1 = c.arity + (p - (j : ℕ) - 1) - (p : ℕ) := by omega
      rw [h_lhs_eq, h_rhs_eq]
      have h_extra_p_nn : 0 ≤ extra_p := by simp only [extra_p]; omega
      have h_extra_rhs_nn : 0 ≤ p - (j : ℕ) - 1 := by omega
      have hpm' : c.arity - ((p : ℕ) + 1) < m' := by omega
      have h_lhs := hm' (c.arity - ((p : ℕ) + 1)) hpm' p extra_p (by rfl)
      have h_rhs := hm' (c.arity - ((p : ℕ) + 1)) hpm' p (p - (j : ℕ) - 1) (by rfl)
      rw [h_lhs, h_rhs]
  exact main (c.arity - ((k : ℕ) + 1)) k extra (by rfl)

/-- Helper: if `parent j = some p`, then `rankProfile c j = (rankProfile c p) ++ [c.rank j]`.

    This is the prefix-extension property: walking up via parent extends the
    profile on the leaf side. Used in the prefix-extension case of `rp_idx`.

    Proof: unfold `rankProfile = (walkUp c c.arity j).reverse`. By
    `walkUp_cons`: `walkUp c c.arity j = c.rank j :: walkUp c (c.arity-1) p`.
    After `List.reverse_cons`: `(walkUp c (c.arity-1) p).reverse ++ [c.rank j]`.
    By `walkUp_extra_left`: both `walkUp c (c.arity-1) p` and `walkUp c c.arity p`
    equal `walkUp c (c.arity - p) p`, so they're equal to each other. -/
lemma rankProfile_cons_parent {poolSize : ℕ} (c : Component Q poolSize)
    {j p : Fin c.arity} (hpar : c.parent j = some p) :
    rankProfile c j = (rankProfile c p) ++ [(c.rank j : ℕ)] := by
  have hjp : (j : ℕ) < (p : ℕ) := parent_right_of c hpar
  have hpos : 0 < c.arity := c.arity_pos
  show (walkUp c c.arity j).reverse = (walkUp c c.arity p).reverse ++ [(c.rank j : ℕ)]
  rw [show c.arity = (c.arity - 1) + 1 from by omega,
      walkUp_cons c (c.arity - 1) j p hpar, List.reverse_cons]
  congr 1
  have hp_pos : 1 ≤ (p : ℕ) := by omega
  -- Goal: walkUp c (c.arity - 1) p = walkUp c (c.arity - 1 + 1) p
  -- (the RHS has c.arity-1+1 because we rewrote c.arity = (c.arity-1)+1 earlier)
  -- Both equal walkUp c (c.arity - p) p by walkUp_extra_left.
  have h_lhs : walkUp c (c.arity - 1) p = walkUp c (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 = c.arity + (p - 1) - (p : ℕ) from by omega]
    exact walkUp_extra_left c (p - 1) p
  have h_rhs : walkUp c (c.arity - 1 + 1) p = walkUp c (c.arity - (p : ℕ)) p := by
    conv_lhs => arg 2; rw [show c.arity - 1 + 1 = c.arity + p - (p : ℕ) from by omega]
    exact walkUp_extra_left c p p
  rw [h_lhs, h_rhs]

/-- **Abstract chain-split (interception core).** If `z ≤ w` positionally,
    `rank w < K ≤ rank z`, and every strictly-intermediate position has rank
    `≥ K`, then the parent-chain of `z` reaches `w`: the rank profile of `z`
    decomposes as the profile of `w` followed by a tail whose elements are all
    `≥ K`.

    Engine of the RC ≥k interception argument: `z` is the surviving `≥k` slot,
    `w` the first `<k` slot at-or-right of it, and the exclusion says no slot
    strictly between them has rank `< K`. Termination: each parent-hop moves
    strictly right (`parent_right_of`) but never past `w` (the contrapositive
    of `parent_interval`), so the positional measure `w - z` strictly
    decreases along the strong induction. -/
lemma chain_split_of_bounded_candidate {poolSize : ℕ} (c : Component Q poolSize)
    (K : ℕ) (z w : Fin c.arity)
    (hz : K ≤ (c.rank z : ℕ)) (hw : (c.rank w : ℕ) < K)
    (hzw : (z : ℕ) ≤ (w : ℕ))
    (hexcl : ∀ j' : Fin c.arity, (z : ℕ) < (j' : ℕ) → (j' : ℕ) < (w : ℕ) →
      K ≤ (c.rank j' : ℕ)) :
    ∃ tail : List ℕ, rankProfile c z = rankProfile c w ++ tail ∧ ∀ x ∈ tail, K ≤ x := by
  have main : ∀ (m : ℕ) (z : Fin c.arity), (w : ℕ) - (z : ℕ) = m →
      (z : ℕ) ≤ (w : ℕ) → K ≤ (c.rank z : ℕ) →
      (∀ j' : Fin c.arity, (z : ℕ) < (j' : ℕ) → (j' : ℕ) < (w : ℕ) →
        K ≤ (c.rank j' : ℕ)) →
      ∃ tail : List ℕ, rankProfile c z = rankProfile c w ++ tail ∧ ∀ x ∈ tail, K ≤ x := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' ih z hmz hzw' hz' hexcl'
    rcases Nat.lt_or_ge (z : ℕ) (w : ℕ) with hlt | heq
    · -- z < w: w is a right-smaller candidate, so the parent exists and is ≤ w
      have hcand : (c.rank w : ℕ) < (c.rank z : ℕ) := Nat.lt_of_lt_of_le hw hz'
      have hpar_ne : c.parent z ≠ none := by
        intro hnone
        have hle := parent_none_no_smaller c hnone hlt
        omega
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hpar_ne
      have hpar_eq : c.parent z = some y := hy.symm
      have hyz : (z : ℕ) < (y : ℕ) := parent_right_of c hpar_eq
      have hyw : (y : ℕ) ≤ (w : ℕ) := by
        by_contra hgt
        have hwy : (w : ℕ) < (y : ℕ) := by omega
        have hle := parent_interval c hpar_eq hlt hwy
        omega
      have hcons : rankProfile c z = rankProfile c y ++ [(c.rank z : ℕ)] :=
        rankProfile_cons_parent c hpar_eq
      rcases Nat.lt_or_ge (y : ℕ) (w : ℕ) with hylt | hyeq
      · -- y strictly between z and w: rank y ≥ K, recurse
        have hyK : K ≤ (c.rank y : ℕ) := hexcl' y hyz hylt
        have hm'' : (w : ℕ) - (y : ℕ) < m' := by omega
        obtain ⟨tail', hrp', htail'⟩ :=
          ih ((w : ℕ) - (y : ℕ)) hm'' y rfl (by omega) hyK
            (fun j' hj1 hj2 => hexcl' j' (by omega) (by omega))
        refine ⟨tail' ++ [(c.rank z : ℕ)], ?_, ?_⟩
        · rw [hcons, hrp', List.append_assoc]
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact htail' x hx
          · rw [List.mem_singleton] at hx
            subst hx
            exact hz'
      · -- y = w: direct split
        have hyw_eq : y = w := Fin.ext (by omega)
        subst hyw_eq
        refine ⟨[(c.rank z : ℕ)], hcons, ?_⟩
        intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact hz'
    · -- z = w: empty tail
      have hzw_eq : z = w := Fin.ext (by omega)
      subst hzw_eq
      exact ⟨[], by rw [List.append_nil], by intro x hx; simp at hx⟩
  exact main ((w : ℕ) - (z : ℕ)) z rfl hzw hz hexcl


/-- If `parent i = some p` and `i < k < p`, then `rankProfile c k` has
    `rankProfile c p` as a prefix: `rp k = rp p ++ suffix` with `suffix ≠ []`.
    
    Proof: strong induction on `p - k - 1`. If `parent k = r` (exists by
    `parent_in_interval`), then `rp k = rp r ++ [rank k]`. If `r = p`, done.
    If `r < p`, by IH (since `p - r - 1 < p - k - 1`), `rp r = rp p ++ suffix_r`,
    so `rp k = rp p ++ suffix_r ++ [rank k]`. -/
lemma rankProfile_prefix_of_interval {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ suffix : List ℕ, suffix ≠ [] ∧ rankProfile c k = rankProfile c p ++ suffix := by
  -- Strong induction on (p - k - 1)
  have aux : ∀ (d : ℕ) (w : Fin c.arity),
      (i : ℕ) < (w : ℕ) → (w : ℕ) < (p : ℕ) → (p : ℕ) - (w : ℕ) - 1 = d →
      ∃ suffix : List ℕ, suffix ≠ [] ∧ rankProfile c w = rankProfile c p ++ suffix := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hiw hwp hw_eq
    -- parent w = some r with r ≤ p (by parent_in_interval)
    obtain ⟨r, hpar_r, hwr, hrp⟩ := parent_in_interval c hpar hiw hwp
    -- rankProfile c w = rankProfile c r ++ [rank w]
    have hrp_w : rankProfile c w = rankProfile c r ++ [(c.rank w : ℕ)] :=
      rankProfile_cons_parent c hpar_r
    -- Case 1: r = p
    by_cases hrp_eq : (r : ℕ) = (p : ℕ)
    · -- r = p (Fin equality)
      have hr_eq_p : r = p := Fin.eq_of_val_eq hrp_eq
      -- suffix = [rank w]
      refine ⟨[(c.rank w : ℕ)], by simp, ?_⟩
      subst hr_eq_p
      -- Now r is replaced by p, so hrp_w: rankProfile c w = rankProfile c p ++ [rank w]
      exact hrp_w
    · -- Case 2: r < p, apply IH
      have hrp_lt : (r : ℕ) < (p : ℕ) := by omega
      have hd'' : (p : ℕ) - (r : ℕ) - 1 < d' := by omega
      obtain ⟨suffix_r, hne_r, hrp_r⟩ := hd' ((p : ℕ) - (r : ℕ) - 1) hd'' r (by omega) hrp_lt (by rfl)
      -- rankProfile c w = rankProfile c r ++ [rank w] = (rankProfile c p ++ suffix_r) ++ [rank w]
      --                  = rankProfile c p ++ (suffix_r ++ [rank w])
      refine ⟨suffix_r ++ [(c.rank w : ℕ)], ?_, ?_⟩
      · simp [hne_r]
      · rw [hrp_w, hrp_r, List.append_assoc]
  exact aux ((p : ℕ) - k - 1) k hik hkp (by rfl)

/-- If `parent i = none`, then `rp i = [rank i]` (single-element profile). -/
lemma rankProfile_root {poolSize : ℕ} (c : Component Q poolSize)
    {i : Fin c.arity} (hpar : c.parent i = none) :
    rankProfile c i = [(c.rank i : ℕ)] := by
  show (walkUp c c.arity i).reverse = [(c.rank i : ℕ)]
  have hpos : 0 < c.arity := c.arity_pos
  cases h : c.arity
  · omega
  · simp [walkUp,  hpar]

/-- The head of the rank profile of `u` (the chain root's rank) is at most the
    rank of every slot at or after `u`: the chain root is the suffix minimum of
    the rank function on `[u, arity)`. Also provides the head decomposition of
    the (always nonempty) profile. -/
lemma rankProfile_head_le {poolSize : ℕ} (c : Component Q poolSize)
    (u : Fin c.arity) :
    ∃ (h : ℕ) (t : List ℕ) (j₀ : Fin c.arity),
      rankProfile c u = h :: t ∧ (u : ℕ) ≤ (j₀ : ℕ) ∧
      h = (c.rank j₀ : ℕ) ∧
      ∀ z : Fin c.arity, (u : ℕ) ≤ (z : ℕ) → h ≤ (c.rank z : ℕ) := by
  have main : ∀ (m : ℕ) (u : Fin c.arity), (c.arity : ℕ) - (u : ℕ) = m →
      ∃ (h : ℕ) (t : List ℕ) (j₀ : Fin c.arity),
        rankProfile c u = h :: t ∧ (u : ℕ) ≤ (j₀ : ℕ) ∧
        h = (c.rank j₀ : ℕ) ∧
        ∀ z : Fin c.arity, (u : ℕ) ≤ (z : ℕ) → h ≤ (c.rank z : ℕ) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' ih u hmu
    by_cases hp : c.parent u = none
    · have hrp : rankProfile c u = [(c.rank u : ℕ)] := rankProfile_root c hp
      refine ⟨(c.rank u : ℕ), [], u, hrp, le_refl _, rfl, ?_⟩
      intro z huz
      rcases Nat.lt_or_eq_of_le huz with hlt | heq
      · exact parent_none_no_smaller c hp hlt
      · have huz' : u = z := Fin.ext heq
        subst huz'
        exact le_refl _
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hp
      have hpar : c.parent u = some y := hy.symm
      have hlt : (u : ℕ) < (y : ℕ) := parent_right_of c hpar
      have hrp : rankProfile c u = rankProfile c y ++ [(c.rank u : ℕ)] :=
        rankProfile_cons_parent c hpar
      have h_y_lt : (c.rank y : ℕ) < (c.rank u : ℕ) := parent_rank_lt c hpar
      obtain ⟨hy₀, ty₀, jy, hyt, hjy, hjy_eq, hbound⟩ := ih (c.arity - y) (by omega) y rfl
      have hpair := rankProfile_strictly_increasing c y
      have hlast := rankProfile_last c y
      have hxl := pairwise_lt_le_getLast hpair hy₀ (by rw [hyt]; exact List.mem_cons_self)
      have h_head_y : hy₀ ≤ (c.rank y : ℕ) := by
        rw [hlast] at hxl
        exact hxl
      have hu_eq : rankProfile c u = hy₀ :: (ty₀ ++ [(c.rank u : ℕ)]) := by
        rw [hrp, hyt, List.cons_append]
      refine ⟨hy₀, ty₀ ++ [(c.rank u : ℕ)], jy, hu_eq, by omega, hjy_eq, ?_⟩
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

/-- **Descent to the first `<K` chain node** (the `t₀` construction). For a
    position `j` with `K ≤ rank j`, either

    * some node on `j`'s parent-chain drops below `K` — then there is a first
      such node `t₀` with `(j:ℕ) ≤ (t₀:ℕ)`, `rank t₀ < K`, every position
      strictly between `j` and `t₀` of rank `≥ K`, and a chain-child `child`
      of `t₀` (towards `j`, `parent child = some t₀`) with
      `t₀ < child ≤ j` and `rank child ≥ K`; moreover `child` lies ON `j`'s
      parent-chain: `rankProfile c j = rankProfile c child ++ rest` (so the
      chain's `≥K` boundary adjacent to `t₀` is exactly `rank child`); or
    * the whole rank profile of `j` is `≥ K` (the all-`≥K` regime: the chain
      root included, so the `K`-cut of the profile is the singleton
      `[head]`).

    Strong induction on `rank j` (`parent_rank_lt` strictly decreases it);
    the exclusion between `j` and the immediate parent comes from
    `parent_interval`. -/
lemma chain_descent_lt_split {poolSize : ℕ} (c : Component Q poolSize) (K : ℕ)
    (j : Fin c.arity) (hj : K ≤ (c.rank j : ℕ)) :
    (∃ t₀ child : Fin c.arity, (j : ℕ) ≤ (t₀ : ℕ) ∧ (c.rank t₀ : ℕ) < K ∧
        (∀ j' : Fin c.arity, (j : ℕ) < (j' : ℕ) → (j' : ℕ) < (t₀ : ℕ) →
          K ≤ (c.rank j' : ℕ)) ∧
        (j : ℕ) ≤ (child : ℕ) ∧ (child : ℕ) < (t₀ : ℕ) ∧
        c.parent child = some t₀ ∧ K ≤ (c.rank child : ℕ) ∧
        (∃ rest : List ℕ, rankProfile c j = rankProfile c child ++ rest)) ∨
    (∀ x ∈ rankProfile c j, K ≤ x) := by
  have main : ∀ (m : ℕ) (j : Fin c.arity), (c.rank j : ℕ) = m →
      K ≤ (c.rank j : ℕ) →
      (∃ t₀ child : Fin c.arity, (j : ℕ) ≤ (t₀ : ℕ) ∧ (c.rank t₀ : ℕ) < K ∧
          (∀ j' : Fin c.arity, (j : ℕ) < (j' : ℕ) → (j' : ℕ) < (t₀ : ℕ) →
            K ≤ (c.rank j' : ℕ)) ∧
          (j : ℕ) ≤ (child : ℕ) ∧ (child : ℕ) < (t₀ : ℕ) ∧
          c.parent child = some t₀ ∧ K ≤ (c.rank child : ℕ) ∧
          (∃ rest : List ℕ, rankProfile c j = rankProfile c child ++ rest)) ∨
      (∀ x ∈ rankProfile c j, K ≤ x) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' ih j hmj hj'
    by_cases hpar : c.parent j = none
    · -- j is a chain root: singleton profile, all ≥ K
      right
      have hrp : rankProfile c j = [(c.rank j : ℕ)] := rankProfile_root c hpar
      rw [hrp]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hj'
    · obtain ⟨j', hpar_eq⟩ := Option.ne_none_iff_exists.mp hpar
      have hpar_some : c.parent j = some j' := hpar_eq.symm
      have hjp : (j : ℕ) < (j' : ℕ) := parent_right_of c hpar_some
      have hrank_lt : (c.rank j' : ℕ) < (c.rank j : ℕ) := parent_rank_lt c hpar_some
      by_cases hj'k : (c.rank j' : ℕ) < K
      · -- the parent already drops below K: t₀ = j', child = j
        left
        refine ⟨j', j, hjp.le, hj'k, ?_, le_refl _, hjp, hpar_some, hj', ?_⟩
        · intro j'' hj1 hj2
          have hle := parent_interval c hpar_some hj1 hj2
          omega
        · exact ⟨[], by rw [List.append_nil]⟩
      · -- parent still ≥ K: recurse
        have hm'' : (c.rank j' : ℕ) < m' := by omega
        have hj'K : K ≤ (c.rank j' : ℕ) := by omega
        rcases ih _ hm'' j' rfl hj'K with
            ⟨t₀, child, h1, h2, hex, h4, h5, h6, h7, h8⟩ | hall
        · left
          refine ⟨t₀, child, by omega, h2, ?_, by omega, h5, h6, h7, ?_⟩
          · intro j'' hj1 hj2
            rcases Nat.lt_trichotomy (j'' : ℕ) (j' : ℕ) with hlt | heqj | hgt
            · have hle := parent_interval c hpar_some hj1 (by omega)
              omega
            · have hj''eq : j'' = j' := Fin.ext heqj
              subst hj''eq
              exact hj'K
            · exact hex j'' hgt hj2
          · obtain ⟨rest, hr'⟩ := h8
            refine ⟨rest ++ [(c.rank j : ℕ)], ?_⟩
            rw [rankProfile_cons_parent c hpar_some, hr', List.append_assoc]
        · right
          have hcons := rankProfile_cons_parent c hpar_some
          intro x hx
          rw [hcons] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hall x hx
          · rw [List.mem_singleton] at hx
            subst hx
            exact hj'
  exact main (c.rank j : ℕ) j rfl hj

/-- If `parent i = none` and `i < m`, then for every element `x` of
    `rankProfile c m`, `(c.rank i : ℕ) ≤ x` (and by injectivity, `< x`).
    
    Proof: strong induction on `arity - 1 - m`. All positions on the parent chain
    from `m` to the root are > i (since parent goes right and `m > i`), so by
    `parent_none_no_smaller`, their ranks are ≥ `rank i`. -/
lemma rankProfile_elements_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i m : Fin c.arity} (hpi : c.parent i = none) (him : (i : ℕ) < (m : ℕ))
    (x : ℕ) (hx : x ∈ rankProfile c m) : (c.rank i : ℕ) ≤ x := by
  rw [rankProfile, List.mem_reverse] at hx
  -- Helper: all elements of walkUp c fuel k (where k > i) are ≥ rank i
  have aux : ∀ (fuel : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → ∀ y, y ∈ walkUp c fuel k → (c.rank i : ℕ) ≤ y := by
    intro fuel
    induction fuel with
    | zero => intro k hk y hy; simp [walkUp] at hy
    | succ fuel ih =>
      intro k hk y hy
      -- walkUp c (fuel+1) k = c.rank k :: (match parent k with ...)
      have h_walk : walkUp c (fuel + 1) k = (c.rank k : ℕ) ::
          (match c.parent k with
           | none => ([] : List ℕ)
           | some p => if (k : ℕ) < (p : ℕ) then walkUp c fuel p else ([] : List ℕ)) := by
        simp only [walkUp]
      rw [h_walk, List.mem_cons] at hy
      cases hy with
      | inl hy_head => subst hy_head; exact parent_none_no_smaller c hpi hk
      | inr hy_tail =>
        by_cases hpar : c.parent k = none
        · rw [hpar] at hy_tail; simp at hy_tail
        · obtain ⟨p, hpar⟩ := Option.ne_none_iff_exists.mp hpar
          have hpar' : c.parent k = some p := hpar.symm
          rw [hpar'] at hy_tail
          simp at hy_tail
          have hkp : (k : ℕ) < (p : ℕ) := parent_right_of c hpar'
          first
          | (obtain ⟨_, hy_in_p⟩ := hy_tail; exact ih p (by omega) y hy_in_p)
  exact aux c.arity m him x hx

/-- Strengthened: if `parent i = none` and `i < m`, then every element `x` of
    `rankProfile c m` satisfies `(c.rank i : ℕ) < x` (strict inequality).
    This follows from `rankProfile_elements_bound` + injectivity: `x ≤ rank i`
    would mean `x = rank i`, implying some position on m's parent chain has the
    same rank as i, hence by injectivity equals i, but all positions on the chain
    are > m > i. -/
lemma rankProfile_elements_strict_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i m : Fin c.arity} (hpi : c.parent i = none) (him : (i : ℕ) < (m : ℕ))
    (x : ℕ) (hx : x ∈ rankProfile c m) : (c.rank i : ℕ) < x := by
  -- First get rank i ≤ x
  have hle := rankProfile_elements_bound c hpi him x hx
  -- Need strict. Suppose x = rank i, derive contradiction.
  -- Helper: all elements of walkUp c fuel k (k > i) come from positions j > i,
  -- so their ranks ≠ rank i (by injectivity), hence rank i < rank j.
  rw [rankProfile, List.mem_reverse] at hx
  have aux : ∀ (fuel : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → ∀ y, y ∈ walkUp c fuel k → (c.rank i : ℕ) < y := by
    intro fuel
    induction fuel with
    | zero => intro k hk y hy; simp [walkUp] at hy
    | succ fuel ih =>
      intro k hk y hy
      have h_walk : walkUp c (fuel + 1) k = (c.rank k : ℕ) ::
          (match c.parent k with
           | none => ([] : List ℕ)
           | some p => if (k : ℕ) < (p : ℕ) then walkUp c fuel p else ([] : List ℕ)) := by
        simp only [walkUp]
      rw [h_walk, List.mem_cons] at hy
      cases hy with
      | inl hy_head => subst hy_head; exact parent_strict_rank c hpi hk
      | inr hy_tail =>
        by_cases hpar : c.parent k = none
        · rw [hpar] at hy_tail; simp at hy_tail
        · obtain ⟨p, hpar⟩ := Option.ne_none_iff_exists.mp hpar
          have hpar' : c.parent k = some p := hpar.symm
          rw [hpar'] at hy_tail
          simp at hy_tail
          have hkp : (k : ℕ) < (p : ℕ) := parent_right_of c hpar'
          first
          | (obtain ⟨_, hy_in_p⟩ := hy_tail; exact ih p (by omega) y hy_in_p)
  -- Contradiction: x ≤ rank i and rank i < x is fine, but if x = rank i,
  -- we need rank i < rank i which is false.
  -- Actually, use the helper directly which gives strict inequality.
  exact aux c.arity m him x hx

/-- If `parent i = some p` and `i < k < p`, then every element of the suffix
    (the part of `rankProfile c k` after the `rankProfile c p` prefix) is
    ≥ `rank i`. All positions producing these ranks are in the interval `(i, p)`,
    so `parent_interval` gives `rank i ≤ rank(pos)`.
    
    Uses `rankProfile_prefix_of_interval` for the prefix decomposition, and
    a similar induction for the bound. -/
lemma rankProfile_suffix_bound {poolSize : ℕ} (c : Component Q poolSize)
    {i p k : Fin c.arity} (hpar : c.parent i = some p)
    (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ))
    (x : ℕ) (hx : x ∈ (rankProfile c k).drop (rankProfile c p).length) :
    (c.rank i : ℕ) ≤ x := by
  -- Helper: for w with i < w < p, all elements of the suffix in
  -- rankProfile c w = rankProfile c p ++ suffix are ≥ rank i.
  have aux : ∀ (d : ℕ) (w : Fin c.arity),
      (i : ℕ) < (w : ℕ) → (w : ℕ) < (p : ℕ) → (p : ℕ) - (w : ℕ) - 1 = d →
      ∀ y, y ∈ (rankProfile c w).drop (rankProfile c p).length → (c.rank i : ℕ) ≤ y := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' w hiw hwp hw_eq y hy
    -- parent w = some r with r ≤ p
    obtain ⟨r, hpar_r, hwr, hrp⟩ := parent_in_interval c hpar hiw hwp
    -- rankProfile c w = rankProfile c r ++ [rank w]
    have hrp_w : rankProfile c w = rankProfile c r ++ [(c.rank w : ℕ)] :=
      rankProfile_cons_parent c hpar_r
    by_cases hrp_eq : (r : ℕ) = (p : ℕ)
    · -- r = p: suffix = drop (rankProfile c p).length (rankProfile c p ++ [rank w])
      --           = drop ... [rank w] = [rank w] (if len(rp p) ≤ 1) or something
      have hr_eq_p : r = p := Fin.eq_of_val_eq hrp_eq
      subst hr_eq_p
      -- rankProfile c w = rankProfile c p ++ [rank w]
      rw [hrp_w] at hy
      rw [List.drop_append_of_le_length (Nat.le_refl _)] at hy
      -- hy : y ∈ [rank w]
      simp at hy
      subst y
      -- rank i ≤ rank w (by parent_interval, since i < w < p)
      exact parent_interval c hpar hiw hwp
    · -- r < p: rankProfile c w = rankProfile c r ++ [rank w]
      --          and rankProfile c r = rankProfile c p ++ suffix_r
      -- So drop from rankProfile c w:
      --   drop n (rankProfile c p ++ suffix_r ++ [rank w])
      --   = drop n suffix_r ++ [rank w] (if n ≤ len(suffix_r))
      --   or [rank w] or []
      -- But we also know rankProfile c r = rankProfile c p ++ suffix_r
      have hrp_lt : (r : ℕ) < (p : ℕ) := by omega
      have hd'' : (p : ℕ) - (r : ℕ) - 1 < d' := by omega
      -- Use IH on r: for y' ∈ drop (rankProfile c p).length (rankProfile c r),
      -- rank i ≤ y'
      -- We need to decompose hy (y ∈ drop (rankProfile c p).length (rankProfile c w))
      -- After rw [hrp_w]: y ∈ drop ... (rankProfile c r ++ [rank w])
      rw [hrp_w] at hy
      -- Need (rankProfile c p).length ≤ (rankProfile c r).length
      -- (since rankProfile c r = rankProfile c p ++ suffix_r)
      have hlen_p : (rankProfile c p).length ≤ (rankProfile c r).length := by
        obtain ⟨suffix_r, hne_r, hrp_r⟩ :=
          rankProfile_prefix_of_interval c hpar (by omega : (i : ℕ) < r) hrp_lt
        rw [hrp_r]
        simp [List.length_append]
      rw [List.drop_append_of_le_length hlen_p] at hy
      -- hy : y ∈ drop n (rankProfile c r) ∨ y ∈ [rank w]
      rw [List.mem_append, List.mem_singleton] at hy
      cases hy with
      | inl hy_r => exact hd' ((p : ℕ) - (r : ℕ) - 1) hd'' r (by omega) hrp_lt (by rfl) y hy_r
      | inr hy_eq => subst hy_eq; exact parent_interval c hpar hiw hwp
  exact aux ((p : ℕ) - k - 1) k hik hkp (by rfl) x hx

lemma rankProfile_extends {poolSize : ℕ} (c : Component Q poolSize)
    {i p : Fin c.arity} (hpar : c.parent i = some p)
    {k : Fin c.arity} (hik : (i : ℕ) < k) (hkp : (k : ℕ) < (p : ℕ)) :
    ∃ middle : List ℕ, rankProfile c k = rankProfile c p ++ middle ∧
      ∀ x ∈ middle, (c.rank i : ℕ) < x := by
  have hrank_p_lt_i : c.rank p < c.rank i := parent_rank_lt c hpar
  have hrank_i_le_k : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
  have hrank_p_lt_k : (c.rank p : ℕ) < (c.rank k : ℕ) := by omega
  have aux : ∀ (d : ℕ) (k : Fin c.arity),
      (i : ℕ) < (k : ℕ) → (k : ℕ) < (p : ℕ) → (p : ℕ) - (k : ℕ) - 1 = d →
      ∃ middle : List ℕ, rankProfile c k = rankProfile c p ++ middle ∧
        ∀ x ∈ middle, (c.rank i : ℕ) < x := by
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
      have hrp_k : rankProfile c k = rankProfile c t ++ [(c.rank k : ℕ)] :=
        rankProfile_cons_parent c hpar_t
      -- rank i < rank k: from parent_interval (rank i ≤ rank k) + rank_injective (k ≠ i)
      have hrank_i_lt_k : (c.rank i : ℕ) < (c.rank k : ℕ) := by
        have hne : k ≠ i := by omega
        have hne_rank : c.rank k ≠ c.rank i := fun h => hne (c.rank_injective h)
        have hle : c.rank i ≤ c.rank k := parent_interval c hpar hik hkp
        omega
      by_cases hteq : (t : ℕ) = (p : ℕ)
      · have : t = p := Fin.eq_of_val_eq hteq
        subst this
        refine ⟨[(c.rank k : ℕ)], ⟨?_, ?_⟩⟩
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
        refine ⟨middle' ++ [(c.rank k : ℕ)], ⟨?_, ?_⟩⟩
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

/-- lem:rp_idx: the "better-than" ordering on rank-profiles corresponds to the
    left-to-right position order in the tuple. -/
lemma rp_idx {poolSize : ℕ} (c : Component Q poolSize)
    {p q : Fin c.arity} :
    (p : ℕ) < q ↔ profileLT (rankProfile c p) (rankProfile c q) := by
  -- Forward direction (shared by both directions)
  have aux : ∀ (d : ℕ) (a b : Fin c.arity),
      (a : ℕ) < (b : ℕ) → (b : ℕ) - (a : ℕ) - 1 = d →
      profileLT (rankProfile c a) (rankProfile c b) := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d' hd' a b hab hdeq
    by_cases hpar : c.parent a = none
    · -- Case 1: a is root. rp a = [rank a].
      have hrp_a : rankProfile c a = [(c.rank a : ℕ)] := rankProfile_root c hpar
      -- All elements of rp b are > rank a
      have hbound : ∀ x, x ∈ rankProfile c b → (c.rank a : ℕ) < x :=
        rankProfile_elements_strict_bound c hpar hab
      -- rp b is nonempty → first element exists and > rank a
      have hne : (rankProfile c b).length ≥ 1 := rankProfile_nonempty c b
      -- Use profileLT_prefix_diverge with a = [] (empty common prefix)
      rw [hrp_a]
      -- rp b is nonempty → first element exists and > rank a
      cases hrp_b : rankProfile c b with
      | nil =>
        rw [List.eq_nil_iff_length_eq_zero] at hrp_b
        omega
      | cons first_elem rest =>
        -- hrp_b : rankProfile c b = first_elem :: rest
        -- profileLT [rank a] (first_elem :: rest) where rank a < first_elem
        have hmem : first_elem ∈ rankProfile c b := by
          rw [hrp_b]; simp [List.mem_cons]
        have hlt : (c.rank a : ℕ) < first_elem := hbound first_elem hmem
        -- Goal: profileLT [rank a] (first_elem :: rest), use prefix_diverge
        exact @profileLT_prefix_diverge [] _ _ rest hlt
    · -- Case 2: parent a = some r
      obtain ⟨r, hpar_r⟩ := Option.ne_none_iff_exists.mp hpar
      have hpar_r : c.parent a = some r := hpar_r.symm
      have har : (a : ℕ) < (r : ℕ) := parent_right_of c hpar_r
      have hrp_a : rankProfile c a = rankProfile c r ++ [(c.rank a : ℕ)] :=
        rankProfile_cons_parent c hpar_r
      by_cases hr_eq_q : (r : ℕ) = (b : ℕ)
      · -- r = q: rp a = rp q ++ [rank a], longer → profileLT
        have hr_fin_eq : r = b := Fin.eq_of_val_eq hr_eq_q
        -- Replace r with b in hrp_a
        rw [hr_fin_eq] at hrp_a
        rw [hrp_a]
        -- profileLT (rp b ++ [rank a]) (rp b): right disjunct (longer)
        have hlen_a : (rankProfile c b ++ [(c.rank a : ℕ)]).length =
            (rankProfile c b).length + 1 := by simp [List.length_append]
        have hm : min (rankProfile c b ++ [(c.rank a : ℕ)]).length (rankProfile c b).length
            = (rankProfile c b).length := by rw [hlen_a]; omega
        have htake_left : (rankProfile c b ++ [(c.rank a : ℕ)]).take (rankProfile c b).length
            = rankProfile c b := by
          rw [List.take_append_of_le_length (Nat.le_refl _),
              (List.take_eq_self_iff _).mpr (Nat.le_refl _)]
        have htake_right : (rankProfile c b).take (rankProfile c b).length = rankProfile c b :=
          (List.take_eq_self_iff _).mpr (Nat.le_refl _)
        -- Right disjunct of profileLT
        right
        show (rankProfile c b ++ [(c.rank a : ℕ)]).take
            (min (rankProfile c b ++ [(c.rank a : ℕ)]).length (rankProfile c b).length) =
            (rankProfile c b).take
            (min (rankProfile c b ++ [(c.rank a : ℕ)]).length (rankProfile c b).length)
            ∧ (rankProfile c b ++ [(c.rank a : ℕ)]).length > (rankProfile c b).length
        rw [hm, htake_left, htake_right]
        refine ⟨rfl, by omega⟩
      · -- r ≠ q. Either r < q or r > q.
        have hr_ne_b : (r : ℕ) ≠ (b : ℕ) := hr_eq_q
        by_cases hrb : (r : ℕ) < (b : ℕ)
        · -- r < q: by IH on (r, q), profileLT (rp r) (rp q)
          have hd'' : (b : ℕ) - (r : ℕ) - 1 < d' := by omega
          have hih := hd' ((b : ℕ) - (r : ℕ) - 1) hd'' r b hrb (by rfl)
          -- rp a = rp r ++ [rank a], and profileLT (rp r) (rp q)
          -- Need: profileLT (rp r ++ [rank a]) (rp q)
          rw [hrp_a]
          exact profileLT_append_left hih
        · -- r > q: p < q < r. parent_interval gives parent q = some s with s ≤ r.
          have hqr : (b : ℕ) < (r : ℕ) := by omega
          obtain ⟨s, hpar_s, hqs, hsr⟩ := parent_in_interval c hpar_r hab hqr
          -- rp q = rp s ++ [rank q], rp a (=rp p) = rp r ++ [rank p]
          have hrp_b : rankProfile c b = rankProfile c s ++ [(c.rank b : ℕ)] :=
            rankProfile_cons_parent c hpar_s
          -- Compare s and r:
          by_cases hsr_eq : (s : ℕ) = (r : ℕ)
          · -- s = r: rp p = rp r ++ [rank p], rp q = rp r ++ [rank q]
            -- rank p < rank q (by parent_interval_strict, since p < q < r)
            have hrank_lt : (c.rank a : ℕ) < (c.rank b : ℕ) :=
              parent_interval_strict c hpar_r hab hqr
            rw [hrp_a, hrp_b]
            have hs_fin : s = r := Fin.eq_of_val_eq hsr_eq
            rw [hs_fin]
            exact profileLT_append_last hrank_lt
          · -- s < r: rp s extends rp r (walk-up from s passes through r)
            have h_extends : ∃ middle : List ℕ,
                rankProfile c s = rankProfile c r ++ middle ∧
                ∀ x ∈ middle, (c.rank a : ℕ) < x := by
              exact rankProfile_extends c hpar_r (by omega : (a:ℕ) < s) (by omega : (s:ℕ) < (r:ℕ))
            obtain ⟨middle, hrp_s_extends, hmiddle_gt⟩ := h_extends
            have hrank_lt : (c.rank a : ℕ) < (c.rank b : ℕ) :=
              parent_interval_strict c hpar_r hab hqr
            rw [hrp_a, hrp_b, hrp_s_extends]
            by_cases h_middle : middle = []
            · rw [h_middle, List.append_nil]
              exact profileLT_append_last hrank_lt
            · obtain ⟨c1, rest, h_middle_decomp⟩ :
                ∃ c1 rest, middle = c1 :: rest := by
                cases middle with
                | nil => exact absurd rfl h_middle
                | cons hd tl => exact ⟨hd, tl, rfl⟩
              have hc1_gt : (c.rank a : ℕ) < c1 := by
                rw [h_middle_decomp] at hmiddle_gt
                exact hmiddle_gt c1 (by simp)
              rw [h_middle_decomp, List.append_assoc]
              exact @profileLT_prefix_diverge (rankProfile c r) _ _ (rest ++ [(c.rank b : ℕ)])
                hc1_gt
  constructor
  · -- Forward: p < q → profileLT (rp p) (rp q)
    intro hpq
    exact aux ((q : ℕ) - (p : ℕ) - 1) p q hpq (by rfl)
  · -- Backward: profileLT (rp p) (rp q) → p < q
    intro hprof
    by_contra hnpq
    push Not at hnpq
    -- hnpq : q ≤ p
    by_cases hp_eq : (p : ℕ) = (q : ℕ)
    · -- p = q: profileLT (rp p) (rp p) contradicts irreflexivity
      have : p = q := Fin.eq_of_val_eq hp_eq
      subst this
      exact profileLT_irrefl _ hprof
    · -- p ≠ q, so q < p (from hnpq)
      have hqp : (q : ℕ) < (p : ℕ) := by omega
      -- Forward direction: q < p → profileLT (rp q) (rp p)
      have hrev := aux ((p : ℕ) - (q : ℕ) - 1) q p hqp (by rfl)
      -- profileLT (rp q) (rp p) and profileLT (rp p) (rp q) → contradiction
      exact profileLT_asymm hrev hprof

/-- Step 1 (det:1454–1496): in every transition, the rank-profile of the
    tracked run-state cannot get worse w.r.t. the dominating rank's k-cut.

    This is the **within-component** version: if `q'` is at position `j ≤ i`
    and `q` is at position `i` in the SAME component, then `profileLEk`.

    The **cross-component** version (c' derived from c via the pipeline) requires
    proving that the rank tree structure is compatible — the profile comparison
    `profileLT (rp c' j) (rp c i)` follows from `j ≤ i` plus pipeline invariants.
    That is left as a hypothesis here (`hprof`); in the full soundness proof it
    comes from `rp_idx` + pipeline position tracking. -/
lemma profile_monotone {poolSize : ℕ}
    (c : Component Q poolSize) (ki : ℕ)
    {q q' : Q} (hq : q ∈ c.Q_t) (hq' : q' ∈ c.Q_t)
    (i : Fin c.arity) (hi : q ∈ c.sets i)
    (j : Fin c.arity) (hj : q' ∈ c.sets j)
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    profileLEk ki (rankProfileOf c q' hq') (rankProfileOf c q hq) := by
  -- Step 1: idxOf q = some i, idxOf q' = some j (by disjointness uniqueness)
  have hidx_q : c.idxOf q = some i := by
    have h : ∃ k : Fin c.arity, q ∈ c.sets k := ⟨i, hi⟩
    show (if h : ∃ k : Fin c.arity, q ∈ c.sets k
          then some (Classical.choose h) else none) = some i
    rw [dif_pos h]
    apply congrArg
    exact c.idxOf_unique (Classical.choose_spec h) hi
  have hidx_q' : c.idxOf q' = some j := by
    have h : ∃ k : Fin c.arity, q' ∈ c.sets k := ⟨j, hj⟩
    show (if h : ∃ k : Fin c.arity, q' ∈ c.sets k
          then some (Classical.choose h) else none) = some j
    rw [dif_pos h]
    apply congrArg
    exact c.idxOf_unique (Classical.choose_spec h) hj
  -- Step 2: Reduce rankProfileOf to rankProfile at the indexed position.
  unfold rankProfileOf
  simp only [hidx_q, hidx_q']
  -- Step 3: j ≤ i → profileLEk ki (rp j) (rp i).
  rcases Nat.lt_or_eq_of_le hji with hj_lt_i | hj_eq_i
  · -- j < i: rp_idx gives profileLT, then profileLEk_of_profileLT gives the Or.
    exact profileLEk_of_profileLT ((rp_idx (c := c)).mp hj_lt_i)
  · -- j = i: kcuts trivially equal.
    right
    rw [Fin.eq_of_val_eq hj_eq_i]

lemma normalize_profile_le {poolSize : ℕ} (c_orig c_norm : Component Q poolSize)
    (h_arity : c_orig.arity = c_norm.arity)
    (h_rank_le : ∀ i : Fin c_orig.arity,
      (c_norm.rank (i.cast h_arity) : ℕ) ≤ (c_orig.rank i : ℕ))
    (h_parent : ∀ i : Fin c_orig.arity,
      c_norm.parent (i.cast h_arity) = Option.map (Fin.cast h_arity) (c_orig.parent i))
    (k : ℕ) (i : Fin c_orig.arity) :
    profileLEk k (rankProfile c_norm (i.cast h_arity)) (rankProfile c_orig i) := by
  -- Helper: there exist list witnesses `rp_n` and `rp_o` for the two
  -- rank-profiles that share the same length and are pointwise `≤`.
  -- Proven by strong induction on `c_orig.arity - ((j : ℕ) + 1)`.
  have rp_corr :
      ∀ (m : ℕ) (j : Fin c_orig.arity),
        c_orig.arity - ((j : ℕ) + 1) = m →
        ∃ (rp_n rp_o : List ℕ) (hLen : rp_n.length = rp_o.length),
          rankProfile c_norm (j.cast h_arity) = rp_n ∧
          rankProfile c_orig j = rp_o ∧
          ∀ (k' : Fin rp_n.length), rp_n.get k' ≤ rp_o.get (k'.cast hLen) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j hj_eq
    by_cases hpar_o : c_orig.parent j = none
    · -- Case A: `parent j = none`. By `h_parent`, `parent (j.cast) = none` too.
      have hpar_n : c_norm.parent (j.cast h_arity) = none := by
        rw [h_parent, hpar_o, Option.map_none]
      have h_rn : rankProfile c_norm (j.cast h_arity) = [(c_norm.rank (j.cast h_arity) : ℕ)] :=
        rankProfile_root c_norm hpar_n
      have h_ro : rankProfile c_orig j = [(c_orig.rank j : ℕ)] :=
        rankProfile_root c_orig hpar_o
      refine ⟨[(c_norm.rank (j.cast h_arity) : ℕ)], [(c_orig.rank j : ℕ)], rfl, h_rn, h_ro, ?_⟩
      intro k'
      -- `k' : Fin [(rank j')].length = Fin 1`. The only valid index is `0`
      -- (by `Fin.eq_zero`); after substitution, both `.get` operations reduce
      -- (defeq) to the head value of the corresponding singleton, leaving
      -- `rank j' ≤ rank j`, which is exactly `h_rank_le j`.
      have h_len : 0 < [↑(c_norm.rank (Fin.cast h_arity j))].length := by simp
      have hk0 : k'.val = 0 := by
        have h1 : [↑(c_norm.rank (Fin.cast h_arity j))].length = 1 := by simp
        have hlt : k'.val < 1 := by rw [← h1]; exact k'.isLt
        omega
      have hk'_eq : k' = ⟨0, h_len⟩ := by ext; exact hk0
      subst hk'_eq
      exact h_rank_le j
    · -- Case B: `parent j = some p`. By `h_parent`, `parent (j.cast) = some (p.cast)`.
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists.mp hpar_o
      have hpar_o : c_orig.parent j = some p := hp.symm
      have _hjp : (j : ℕ) < (p : ℕ) := parent_right_of c_orig hpar_o
      have hpar_n : c_norm.parent (j.cast h_arity) = some (p.cast h_arity) := by
        rw [h_parent, hpar_o, Option.map_some]
      -- Measure decreases: `p > j` ⟹ `c.arity - (p+1) < c.arity - (j+1)`.
      have hpm : c_orig.arity - ((p : ℕ) + 1) < c_orig.arity - ((j : ℕ) + 1) := by omega
      have hpm' : c_orig.arity - ((p : ℕ) + 1) < m' := by omega
      -- Apply IH to `p` (with `p.cast` in `c_norm`).
      have h_ih := hm' (c_orig.arity - ((p : ℕ) + 1)) hpm' p (by rfl)
      obtain ⟨rp_n', rp_o', hLen', h_rn', h_ro', hpw'⟩ := h_ih
      -- Decompose via `rankProfile_cons_parent`.
      have h_rn_eq : rankProfile c_norm (j.cast h_arity) =
          rankProfile c_norm (p.cast h_arity) ++ [(c_norm.rank (j.cast h_arity) : ℕ)] :=
        rankProfile_cons_parent c_norm hpar_n
      have h_ro_eq : rankProfile c_orig j =
          rankProfile c_orig p ++ [(c_orig.rank j : ℕ)] :=
        rankProfile_cons_parent c_orig hpar_o
      rw [h_rn'] at h_rn_eq
      rw [h_ro'] at h_ro_eq
      -- Length extension equality used in this case.
      have h_len_ext : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).length =
                       (rp_o' ++ [(c_orig.rank j : ℕ)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      -- Construct the combined witness.
      refine ⟨rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)],
              rp_o' ++ [(c_orig.rank j : ℕ)],
              h_len_ext, h_rn_eq, h_ro_eq, ?_⟩
      intro k'
      -- `k' : Fin (rp_n'.length + 1)`. Split on prefix vs last index.
      have hk_cast_val : (k'.cast h_len_ext).val = k'.val := rfl
      have h_ext_len : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).length = rp_n'.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hk_end : k'.val ≤ rp_n'.length := by
        have hlt := k'.isLt; omega
      rcases Nat.lt_or_eq_of_le hk_end with hk_prefix | hk_last
      · -- Prefix case: `(rp_n' ++ [_]).get k' = rp_n'.get ⟨k'.val, hk_prefix⟩`.
        have hk_prefix_o : (k'.cast h_len_ext).val < rp_o'.length := by
          -- `(k'.cast h_len_ext).val = k'.val` (by `hk_cast_val`),
          -- `k'.val < rp_n'.length` (by `hk_prefix`),
          -- `rp_n'.length = rp_o'.length` (by `hLen'`).
          -- omega closes the chain.
          have h1 := hk_cast_val
          have h2 := hLen'
          have h3 := hk_prefix
          omega
        have h_get_n : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).get k' =
            rp_n'.get ⟨k'.val, hk_prefix⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix]
          rfl
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            rp_o'.get ⟨(k'.cast h_len_ext).val, hk_prefix_o⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix_o]
          rfl
        rw [h_get_n, h_get_o]
        -- Bridge via `hLen'`: `(⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen'`
        -- equals `⟨(k'.cast h_len_ext).val, hk_prefix_o⟩` (same `.val`, proofs
        -- are irrelevant), so we can apply `hpw'`.
        have hk_o_cast : ⟨(k'.cast h_len_ext).val, hk_prefix_o⟩ =
            (⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen' := by
          apply Fin.ext
          rw [hk_cast_val]
          rfl
        rw [hk_o_cast]
        exact hpw' ⟨k'.val, hk_prefix⟩
      · -- Last case: `k'.val = rp_n'.length`. The `.get` is the appended last cell.
        have hk_val_eq : k'.val = rp_n'.length := hk_last
        have hk_val_eq_o : (k'.cast h_len_ext).val = rp_o'.length := by
          -- `omega` chain: `(k'.cast h_len_ext).val = k'.val`, `k'.val = rp_n'.length`,
          -- `rp_n'.length = rp_o'.length`.
          have h1 := hk_cast_val
          have h2 := hLen'
          have h3 := hk_val_eq
          omega
        have h_le_n : rp_n'.length ≤ k'.val := by omega
        have h_le_o : rp_o'.length ≤ (k'.cast h_len_ext).val := by omega
        -- Both `(l ++ [a])[i]'proof` reduce (defeq) to `a` when `i = l.length`,
        -- but `rw` chokes on the dependent `proof` term; `simp only` handles it
        -- (via `@[congr]` lemmas for dependent types).
        have h_get_n : (rp_n' ++ [(c_norm.rank (j.cast h_arity) : ℕ)]).get k' =
            (c_norm.rank (j.cast h_arity) : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right h_le_n]
          have h_sub : k'.val - rp_n'.length = 0 := by omega
          simp only [h_sub]
          rfl
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            (c_orig.rank j : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right h_le_o]
          have h_sub : (k'.cast h_len_ext).val - rp_o'.length = 0 := by omega
          simp only [h_sub]
          rfl
        rw [h_get_n, h_get_o]
        exact h_rank_le j
  -- Apply `rp_corr` to `i`.
  obtain ⟨rp_n, rp_o, hLen, h_rn, h_ro, hpw⟩ :=
    rp_corr (c_orig.arity - ((i : ℕ) + 1)) i (by rfl)
  rw [h_rn, h_ro]
  exact profileLEk_of_pointwise_le rp_n rp_o k hLen hpw

/-- **Chain-restricted cross-component profileLEk.** Like `cross_component_profileLEk`
    but the rank/parent correspondence hypotheses only need to hold for positions
    satisfying a predicate `P` (the chain), with `h_parent_stays` ensuring the
    recursion stays within `P`. Used by `hmono_step` ANC <k case where `ψ` (RC
    position) is only established for `<k`-rank positions. -/
lemma cross_component_profileLEk_chain {poolSize_o poolSize_n : ℕ}
    (c_orig : Component Q poolSize_o) (c_norm : Component Q poolSize_n)
    (ψ : Fin c_orig.arity → Fin c_norm.arity)
    (P : Fin c_orig.arity → Prop)
    (h_rank_le : ∀ j : Fin c_orig.arity, P j →
      (c_norm.rank (ψ j) : ℕ) ≤ (c_orig.rank j : ℕ))
    (h_parent : ∀ j : Fin c_orig.arity, P j →
      c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j))
    (h_parent_stays : ∀ j : Fin c_orig.arity, P j →
      ∀ q : Fin c_orig.arity, c_orig.parent j = some q → P q)
    (k : ℕ) (p : Fin c_orig.arity) (hP_p : P p) :
    profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p) := by
  have rp_corr :
      ∀ (m : ℕ) (j : Fin c_orig.arity),
        c_orig.arity - ((j : ℕ) + 1) = m → P j →
        ∃ (rp_n rp_o : List ℕ) (hLen : rp_n.length = rp_o.length),
          rankProfile c_norm (ψ j) = rp_n ∧
          rankProfile c_orig j = rp_o ∧
          ∀ (k' : Fin rp_n.length), rp_n.get k' ≤ rp_o.get (k'.cast hLen) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j hj_eq hPj
    by_cases hpar_o : c_orig.parent j = none
    · have hpar_n : c_norm.parent (ψ j) = none := by
        rw [h_parent j hPj, hpar_o, Option.map_none]
      have h_rn : rankProfile c_norm (ψ j) = [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_root c_norm hpar_n
      have h_ro : rankProfile c_orig j = [(c_orig.rank j : ℕ)] :=
        rankProfile_root c_orig hpar_o
      refine ⟨[(c_norm.rank (ψ j) : ℕ)], [(c_orig.rank j : ℕ)], rfl, h_rn, h_ro, ?_⟩
      intro k'
      simp only [List.length_singleton, List.get_eq_getElem, List.getElem_singleton]
      exact h_rank_le j hPj
    · obtain ⟨p_o, hpar_o_some⟩ := Option.ne_none_iff_exists.mp hpar_o
      have hpar_o_eq : c_orig.parent j = some p_o := hpar_o_some.symm
      have hP_p_o : P p_o := h_parent_stays j hPj p_o hpar_o_eq
      have hpar_n : c_norm.parent (ψ j) = some (ψ p_o) := by
        rw [h_parent j hPj, hpar_o_eq]; simp [Option.map]
      have h_rn : rankProfile c_norm (ψ j) =
          rankProfile c_norm (ψ p_o) ++ [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_cons_parent c_norm hpar_n
      have h_ro : rankProfile c_orig j =
          rankProfile c_orig p_o ++ [(c_orig.rank j : ℕ)] :=
        rankProfile_cons_parent c_orig hpar_o_eq
      have hp_right : (j : ℕ) < (p_o : ℕ) := parent_right_of c_orig hpar_o_eq
      have hm'_par : c_orig.arity - ((p_o : ℕ) + 1) < m' := by omega
      obtain ⟨rp_n', rp_o', hLen', h_rn', h_ro', hpw'⟩ :=
        hm' _ hm'_par p_o rfl hP_p_o
      have h_rn_eq : rankProfile c_norm (ψ j) =
          rp_n' ++ [(c_norm.rank (ψ j) : ℕ)] := by rw [h_rn, h_rn']
      have h_ro_eq : rankProfile c_orig j =
          rp_o' ++ [(c_orig.rank j : ℕ)] := by rw [h_ro, h_ro']
      have h_len_ext : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length =
                       (rp_o' ++ [(c_orig.rank j : ℕ)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨rp_n' ++ [(c_norm.rank (ψ j) : ℕ)],
              rp_o' ++ [(c_orig.rank j : ℕ)],
              h_len_ext, h_rn_eq, h_ro_eq, ?_⟩
      intro k'
      have hk_end : k'.val ≤ rp_n'.length := by
        have : k'.val < (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length := k'.isLt
        simp only [List.length_append, List.length_singleton] at this; omega
      rcases Nat.lt_or_eq_of_le hk_end with hk_prefix | hk_last
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
          rp_n'.get ⟨k'.val, hk_prefix⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix]; rfl
        have hk_o_lt : (k'.cast h_len_ext).val < rp_o'.length := by
          have : (k'.cast h_len_ext).val = k'.val := rfl; rw [this]; omega
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            rp_o'.get ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_o_lt]; rfl
        rw [h_get_n, h_get_o]
        have hk_o_cast : ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ =
            (⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen' := by
          apply Fin.ext; rfl
        rw [hk_o_cast]; exact hpw' ⟨k'.val, hk_prefix⟩
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
            (c_norm.rank (ψ j) : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right (by omega)]; simp
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            (c_orig.rank j : ℕ) := by
          have h_cast_val : (k'.cast h_len_ext).val = k'.val := rfl
          have h_ge : rp_o'.length ≤ (k'.cast h_len_ext).val := by
            rw [h_cast_val, hk_last, hLen']
          rw [List.get_eq_getElem, List.getElem_append_right h_ge]; simp
        rw [h_get_n, h_get_o]; exact h_rank_le j hPj
  obtain ⟨rp_n, rp_o, hLen, h_rn, h_ro, hpw⟩ :=
    rp_corr (c_orig.arity - ((p : ℕ) + 1)) p (by rfl) hP_p
  rw [h_rn, h_ro]
  exact profileLEk_of_pointwise_le rp_n rp_o k hLen hpw

/-- **Chain-length correspondence.** If `ψ` preserves the parent structure
    (`c_norm.parent (ψ j) = (c_orig.parent j).map ψ` for every `j`), then the
    rank profiles have equal lengths: the two chains correspond node-by-node
    (each parent-hop maps to a parent-hop).  Needed so that
    `profileLT_append_diff_suffix` applies to the `<k` prefix chains of the
    RC ≥k parent case.  Strong induction on `arity - (j+1)`, mirroring
    `cross_component_profileLEk`. -/
lemma rankProfile_length_map {poolSize_o poolSize_n : ℕ}
    (c_orig : Component Q poolSize_o) (c_norm : Component Q poolSize_n)
    (ψ : Fin c_orig.arity → Fin c_norm.arity)
    (h_parent : ∀ j : Fin c_orig.arity,
      c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j))
    (j : Fin c_orig.arity) :
    (rankProfile c_norm (ψ j)).length = (rankProfile c_orig j).length := by
  have main : ∀ (m : ℕ) (j : Fin c_orig.arity),
      c_orig.arity - ((j : ℕ) + 1) = m →
      (rankProfile c_norm (ψ j)).length = (rankProfile c_orig j).length := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' ih j hj_eq
    by_cases hpar_o : c_orig.parent j = none
    · have hpar_n : c_norm.parent (ψ j) = none := by
        rw [h_parent, hpar_o, Option.map_none]
      have h_rn := rankProfile_root c_norm hpar_n
      have h_ro := rankProfile_root c_orig hpar_o
      rw [h_rn, h_ro]
      rfl
    · obtain ⟨p_o, hpar_o_some⟩ := Option.ne_none_iff_exists.mp hpar_o
      have hpar_o_eq : c_orig.parent j = some p_o := hpar_o_some.symm
      have hpar_n : c_norm.parent (ψ j) = some (ψ p_o) := by
        rw [h_parent, hpar_o_eq]; simp [Option.map]
      have h_rn := rankProfile_cons_parent c_norm hpar_n
      have h_ro := rankProfile_cons_parent c_orig hpar_o_eq
      have hjp : (j : ℕ) < (p_o : ℕ) := parent_right_of c_orig hpar_o_eq
      have hm'' : c_orig.arity - ((p_o : ℕ) + 1) < m' := by omega
      have hih := ih _ hm'' p_o rfl
      rw [h_rn, h_ro]
      simp only [List.length_append, List.length_singleton]
      rw [hih]
  exact main (c_orig.arity - ((j : ℕ) + 1)) j rfl

/-- **Strengthened chain-split with head bound.** Under the hypotheses of
    `chain_split_of_bounded_candidate` (with `z < w`), the parent-chain of
    `z` reaches `w` and the split's HEAD `b` (the `K`-cut boundary rank of
    the `z`-chain) is `≤` the rank of EVERY `≥ K` slot positionally in
    `[z, w)`.  This kills the on/off-chain case analysis in the RC ≥k
    boundary crux: any `≥ k` witness slot in the window dominates the new
    cut boundary.  Induction mirrors `chain_split_of_bounded_candidate`;
    the three position ranges `[z, w) = {z} ∪ (z, y) ∪ [y, w)` fall to
    `parent_interval` (non-qualifying slots), the IH head-bound at `y`, and
    `parent_rank_lt`. -/
lemma chain_split_head_le {poolSize : ℕ} (c : Component Q poolSize)
    (K : ℕ) (z w : Fin c.arity)
    (hz : K ≤ (c.rank z : ℕ)) (hw : (c.rank w : ℕ) < K)
    (hzw : (z : ℕ) < (w : ℕ))
    (hexcl : ∀ j' : Fin c.arity, (z : ℕ) < (j' : ℕ) → (j' : ℕ) < (w : ℕ) →
      K ≤ (c.rank j' : ℕ)) :
    ∃ b : ℕ, ∃ tail : List ℕ,
      rankProfile c z = rankProfile c w ++ (b :: tail) ∧
      K ≤ b ∧
      (∀ x ∈ (b :: tail), K ≤ x) ∧
      (∀ z' : Fin c.arity, (z : ℕ) ≤ (z' : ℕ) → (z' : ℕ) < (w : ℕ) →
        K ≤ (c.rank z' : ℕ) → b ≤ (c.rank z' : ℕ)) := by
  have main : ∀ (m : ℕ) (z : Fin c.arity), (w : ℕ) - (z : ℕ) = m →
      (z : ℕ) < (w : ℕ) → K ≤ (c.rank z : ℕ) →
      (∀ j' : Fin c.arity, (z : ℕ) < (j' : ℕ) → (j' : ℕ) < (w : ℕ) →
        K ≤ (c.rank j' : ℕ)) →
      ∃ b : ℕ, ∃ tail : List ℕ,
        rankProfile c z = rankProfile c w ++ (b :: tail) ∧
        K ≤ b ∧
        (∀ x ∈ (b :: tail), K ≤ x) ∧
        (∀ z' : Fin c.arity, (z : ℕ) ≤ (z' : ℕ) → (z' : ℕ) < (w : ℕ) →
          K ≤ (c.rank z' : ℕ) → b ≤ (c.rank z' : ℕ)) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' ih z hmz hlt hz' hexcl'
    have hcand : (c.rank w : ℕ) < (c.rank z : ℕ) := Nat.lt_of_lt_of_le hw hz'
    have hpar_ne : c.parent z ≠ none := by
      intro hnone
      have hle := parent_none_no_smaller c hnone hlt
      omega
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hpar_ne
    have hpar_eq : c.parent z = some y := hy.symm
    have hyz : (z : ℕ) < (y : ℕ) := parent_right_of c hpar_eq
    have hyw : (y : ℕ) ≤ (w : ℕ) := by
      by_contra hgt
      have hwy : (w : ℕ) < (y : ℕ) := by omega
      have hle := parent_interval c hpar_eq hlt hwy
      omega
    have hcons : rankProfile c z = rankProfile c y ++ [(c.rank z : ℕ)] :=
      rankProfile_cons_parent c hpar_eq
    rcases Nat.lt_or_ge (y : ℕ) (w : ℕ) with hylt | hyeq
    · have hyK : K ≤ (c.rank y : ℕ) := hexcl' y hyz hylt
      have hm'' : (w : ℕ) - (y : ℕ) < m' := by omega
      obtain ⟨b_y, tail_y, hrp_y, hb_y, htail_y, hhead_y⟩ :=
        ih ((w : ℕ) - (y : ℕ)) hm'' y rfl hylt hyK
          (fun j' hj1 hj2 => hexcl' j' (by omega) (by omega))
      refine ⟨b_y, tail_y ++ [(c.rank z : ℕ)], ?_, hb_y, ?_, ?_⟩
      · rw [hcons, hrp_y]
        simp only [List.append_assoc, List.cons_append]
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx
          exact hb_y
        · rcases List.mem_append.mp hx with hx | hx
          · exact htail_y x (List.mem_cons_of_mem _ hx)
          · rw [List.mem_singleton] at hx
            subst hx
            exact hz'
      · intro z' hz'1 hz'2 hz'K
        rcases Nat.lt_trichotomy (z' : ℕ) (y : ℕ) with hlt' | heq' | hgt'
        · rcases Nat.lt_or_eq_of_le hz'1 with hzz | hzz
          · have hle := parent_interval c hpar_eq hzz hlt'
            have h_y_lt : (c.rank y : ℕ) < (c.rank z : ℕ) := parent_rank_lt c hpar_eq
            have h_le_y : b_y ≤ (c.rank y : ℕ) := hhead_y y (le_refl _) hylt hyK
            exact Nat.le_trans h_le_y (Nat.le_of_lt (Nat.lt_of_lt_of_le h_y_lt hle))
          · have h_y_lt : (c.rank y : ℕ) < (c.rank z : ℕ) := parent_rank_lt c hpar_eq
            have h_le_y : b_y ≤ (c.rank y : ℕ) := hhead_y y (le_refl _) hylt hyK
            have hzz' : (c.rank z : ℕ) = (c.rank z' : ℕ) :=
              congrArg (fun x => ((c.rank x : Fin poolSize) : ℕ)) (Fin.ext hzz)
            exact Nat.le_trans h_le_y (Nat.le_of_lt (Nat.lt_of_lt_of_le h_y_lt (Nat.le_of_eq hzz')))
        · have h_le_y : b_y ≤ (c.rank y : ℕ) := hhead_y y (le_refl _) hylt hyK
          have hzy : z' = y := Fin.ext heq'
          subst hzy
          exact h_le_y
        · exact hhead_y z' (Nat.le_of_lt hgt') hz'2 hz'K
    · have hyw_eq : y = w := Fin.ext (by omega)
      subst hyw_eq
      refine ⟨(c.rank z : ℕ), [], by rw [hcons], hz', ?_, ?_⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        exact hz'
      · intro z' hz'1 hz'2 hz'K
        rcases Nat.lt_or_eq_of_le hz'1 with hlt' | heq'
        · exact parent_interval c hpar_eq hlt' hz'2
        · have hzz : z = z' := Fin.ext heq'
          subst hzz
          exact Nat.le_refl _
  exact main ((w : ℕ) - (z : ℕ)) z rfl hzw hz hexcl

/-- **Cross-component profileLEk (hmono Gap 3: step monotonicity core).**
    Generalization of `normalize_profile_le` to components with DIFFERENT arities,
    using a correspondence function `ψ : Fin c_orig.arity → Fin c_norm.arity`.

    If `ψ` maps positions in `c_orig` to positions in `c_norm` such that:
    - ranks are pointwise ≤: `c_norm.rank (ψ j) ≤ c_orig.rank j`
    - parents are preserved: `c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j)`

    then `profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p)`.

    *Proof:* Same induction as `normalize_profile_le` on `c_orig.arity - ((p : ℕ) + 1)`. -/
lemma cross_component_profileLEk {poolSize_o poolSize_n : ℕ}
    (c_orig : Component Q poolSize_o) (c_norm : Component Q poolSize_n)
    (ψ : Fin c_orig.arity → Fin c_norm.arity)
    (h_rank_le : ∀ j : Fin c_orig.arity,
      (c_norm.rank (ψ j) : ℕ) ≤ (c_orig.rank j : ℕ))
    (h_parent : ∀ j : Fin c_orig.arity,
      c_norm.parent (ψ j) = Option.map ψ (c_orig.parent j))
    (k : ℕ) (p : Fin c_orig.arity) :
    profileLEk k (rankProfile c_norm (ψ p)) (rankProfile c_orig p) := by
  have rp_corr :
      ∀ (m : ℕ) (j : Fin c_orig.arity),
        c_orig.arity - ((j : ℕ) + 1) = m →
        ∃ (rp_n rp_o : List ℕ) (hLen : rp_n.length = rp_o.length),
          rankProfile c_norm (ψ j) = rp_n ∧
          rankProfile c_orig j = rp_o ∧
          ∀ (k' : Fin rp_n.length), rp_n.get k' ≤ rp_o.get (k'.cast hLen) := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m' hm' j hj_eq
    by_cases hpar_o : c_orig.parent j = none
    · -- Root case
      have hpar_n : c_norm.parent (ψ j) = none := by
        rw [h_parent, hpar_o, Option.map_none]
      have h_rn : rankProfile c_norm (ψ j) = [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_root c_norm hpar_n
      have h_ro : rankProfile c_orig j = [(c_orig.rank j : ℕ)] :=
        rankProfile_root c_orig hpar_o
      refine ⟨[(c_norm.rank (ψ j) : ℕ)], [(c_orig.rank j : ℕ)], rfl, h_rn, h_ro, ?_⟩
      intro k'
      simp only [List.length_singleton, List.get_eq_getElem,
                 List.getElem_singleton]
      exact h_rank_le j
    · -- Non-root: parent exists
      have hpar_o_ne : c_orig.parent j ≠ none := hpar_o
      obtain ⟨p_o, hpar_o_some⟩ := Option.ne_none_iff_exists.mp hpar_o_ne
      -- hpar_o_some : some p_o = c_orig.parent j (backwards)
      have hpar_o_eq : c_orig.parent j = some p_o := hpar_o_some.symm
      have hpar_n : c_norm.parent (ψ j) = some (ψ p_o) := by
        rw [h_parent, hpar_o_eq]
        simp [Option.map]
      have h_rn : rankProfile c_norm (ψ j) =
          rankProfile c_norm (ψ p_o) ++ [(c_norm.rank (ψ j) : ℕ)] :=
        rankProfile_cons_parent c_norm hpar_n
      have h_ro : rankProfile c_orig j =
          rankProfile c_orig p_o ++ [(c_orig.rank j : ℕ)] :=
        rankProfile_cons_parent c_orig hpar_o_eq
      -- Measure decreases: (j : ℕ) < (p_o : ℕ) by parent_right_of
      have hp_right : (j : ℕ) < (p_o : ℕ) := parent_right_of c_orig hpar_o_eq
      have hm'_par : c_orig.arity - ((p_o : ℕ) + 1) < m' := by omega
      obtain ⟨rp_n', rp_o', hLen', h_rn', h_ro', hpw'⟩ :=
        hm' _ hm'_par p_o rfl
      have h_rn_eq : rankProfile c_norm (ψ j) =
          rp_n' ++ [(c_norm.rank (ψ j) : ℕ)] := by rw [h_rn, h_rn']
      have h_ro_eq : rankProfile c_orig j =
          rp_o' ++ [(c_orig.rank j : ℕ)] := by rw [h_ro, h_ro']
      have h_len_ext : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length =
                       (rp_o' ++ [(c_orig.rank j : ℕ)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨rp_n' ++ [(c_norm.rank (ψ j) : ℕ)],
              rp_o' ++ [(c_orig.rank j : ℕ)],
              h_len_ext, h_rn_eq, h_ro_eq, ?_⟩
      intro k'
      have h_n_len : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length = rp_n'.length + 1 := by
        simp [List.length_append]
      have hk_end : k'.val ≤ rp_n'.length := by
        have : k'.val < (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).length := k'.isLt
        simp only [List.length_append, List.length_singleton] at this
        omega
      rcases Nat.lt_or_eq_of_le hk_end with hk_prefix | hk_last
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
          rp_n'.get ⟨k'.val, hk_prefix⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_prefix]; rfl
        have hk_o_lt : (k'.cast h_len_ext).val < rp_o'.length := by
          have : (k'.cast h_len_ext).val = k'.val := rfl
          rw [this]; omega
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            rp_o'.get ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ := by
          rw [List.get_eq_getElem, List.getElem_append_left hk_o_lt]; rfl
        rw [h_get_n, h_get_o]
        have hk_o_cast : ⟨(k'.cast h_len_ext).val, hk_o_lt⟩ =
            (⟨k'.val, hk_prefix⟩ : Fin rp_n'.length).cast hLen' := by
          apply Fin.ext; rfl
        rw [hk_o_cast]; exact hpw' ⟨k'.val, hk_prefix⟩
      · have h_get_n : (rp_n' ++ [(c_norm.rank (ψ j) : ℕ)]).get k' =
          (c_norm.rank (ψ j) : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right (by omega)]
          simp
        have hk_o_ge : rp_o'.length ≤ (k'.cast h_len_ext).val := by
          have : (k'.cast h_len_ext).val = k'.val := rfl
          rw [this]; omega
        have h_get_o : (rp_o' ++ [(c_orig.rank j : ℕ)]).get (k'.cast h_len_ext) =
            (c_orig.rank j : ℕ) := by
          rw [List.get_eq_getElem, List.getElem_append_right hk_o_ge]
          simp
        rw [h_get_n, h_get_o]
        exact h_rank_le j
  obtain ⟨rp_n, rp_o, hLen, h_rn, h_ro, hpw⟩ :=
    rp_corr (c_orig.arity - ((p : ℕ) + 1)) p (by rfl)
  rw [h_rn, h_ro]
  exact profileLEk_of_pointwise_le rp_n rp_o k hLen hpw

end LeanNbadet.Determinize.Soundness
