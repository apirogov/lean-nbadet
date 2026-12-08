/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import LeanNbadet.Prelim.Konig

/-!
# Reduced split-tree (thesis prelim:791–905, Kahler'08)

For an NBA `𝒜` and an ω-word `w`, the **reduced split-tree** `t^{rs}_{𝒜,w}` is
the `2^Q`-labelled infinite binary tree built level by level: from each node's
set `P`, the *left* child carries the **accepting** successors `Δ_F(P, w_i)`
and the *right* child the **non-accepting** successors `Δ_{Fᶜ}(P, w_i)`; after
each letter the level is **normalized** — the leftmost occurrence of each state
is kept, and empty nodes are dropped.

This module keeps the **raw** tree and its accepting-left-path equivalence,
which is the part used by the run-tracking/König argument.  The unused
normalization-level layer (`splitStep` / `reduceLevel` and its shape
invariants) was deleted; the determinized construction's `step` / `prune` is
the operational counterpart.

This is a conceptual object, so we reason classically about it. The NBA comes
from cslib (`Cslib.Automata.NA.Buchi`).
-/

@[expose] public section

open Cslib Automata Filter

namespace LeanNbadet.ReducedSplitTree

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-! ## Raw split-tree and the hinge lemma (Kahler'08, part 2)

The reduced split-tree of the thesis is the *normalized* version of the
following **raw** binary tree. A node at address `addr` (a list of bits;
`false` = left, `true` = right) carries a set of states, built by following the
bits from the root; at depth `|addr|` the **left** child takes the *accepting*
successors `Δ_F` and the **right** child the *non-accepting* successors
`Δ_{Fᶜ}`. Normalization (the `level` machinery above) is what gives the
*reduced* tree its finite-paths property (Kahler'08 part 1). The
acceptance equivalence (part 2) already holds for the raw tree, and that is
where the run-tracking technique lives — a dry-run for **soundness** (⟹) and
**completeness + König** (←). -/

/-- `Reach nba w addr i q`: state `q` is reached at level `i` by following the
    branch decisions `addr` from the start — step `i` consumes letter `w i`,
    and `addr (i+1) = false` records that the step landed in an accepting state
    (a *left* child). Indexing reachability by *level* (not by address-lists)
    keeps both halves of the hinge lemma inversion-clean. -/
inductive Reach (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) (addr : ℕ → Bool) :
    ℕ → Q → Prop where
  | start : ∀ {q}, q ∈ nba.start → Reach nba w addr 0 q
  | step  : ∀ {i q q'}, Reach nba w addr i q → nba.Tr q (w i) q' →
              (addr (i + 1) = false ↔ q' ∈ nba.accept) →
              Reach nba w addr (i + 1) q'

/-- A **left-path**: the branch decisions take the left (accepting) child
    infinitely often, and every level is reachable. -/
def leftPath (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (addr : ℕ → Bool) : Prop :=
  (∃ᶠ i in atTop, addr i = false) ∧ (∀ i, ∃ q, Reach nba w addr i q)

/-- **Hinge lemma (raw, part 2):** `nba` accepts `w` iff its raw split-tree has
    a left-path (`lem:reduced-split-tree`, prelim:893). -/
theorem accepts_iff_leftPath [Finite Q] (nba : NA.Buchi Q Symbol)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts nba w ↔ ∃ addr, leftPath nba w addr := by
  classical
  constructor
  · -- (⟹) accepting run ⇒ left-path
    rintro ⟨ss, hrun, hacc⟩
    let addr : ℕ → Bool := fun i => if ss i ∈ nba.accept then false else true
    have hReach : ∀ i, Reach nba w addr i (ss i) := by
      intro i
      induction i with
      | zero => exact Reach.start hrun.start
      | succ i ih =>
        apply Reach.step ih (hrun.trans i)
        by_cases h : ss (i + 1) ∈ nba.accept
        · simp [addr, h]
        · simp [addr, h]
    refine ⟨addr, ?_, fun i => ⟨ss i, hReach i⟩⟩
    · simpa [addr] using hacc
  · -- (←) left-path ⇒ accepting run  [completeness — reduces to `konig_finite`]
    --
    -- **Natural-language argument (Kahler'08):**
    -- "Every level reachable" means each level `i` has *some* reachable state.
    -- But the per-level states might not *connect* — the state at level 3 might
    -- not be a successor of the state at level 2. We need a CHAIN
    -- `f 0 → f 1 → f 2 → …` with valid transitions. Extracting such a chain
    -- from "every level nonempty + finite + predecessor" is exactly König's
    -- lemma (`konig_finite`). The chain IS the accepting run.
    --
    -- Decomposition:
    --   1. `S i = {q | Reach i q}` — reachable states at each level.
    --      Nonempty (left-path condition), finite (subset of `Q`).
    --   2. `R i q q' = Tr q (w i) q' ∧ accept-condition` — transition relation.
    --      Every `S(i+1)` element has an `S(i)`-predecessor (by `Reach` inversion).
    --   3. `konig_finite S R` → infinite chain `f`.
    --   4. `f` is a valid run (transitions match), visits accept i.o.
    --      (because `addr` is false i.o. and `hfCond` connects it to acceptance).
    rintro ⟨addr, hfreq, hnonempty⟩
    -- Step 1: define the level sets and verify König's preconditions.
    -- Reachable states at each level form a finite nonempty set; each level-(i+1)
    -- state has a level-`i` predecessor (by `Reach.step`). König gives a chain.
    let S : ℕ → Set Q := fun i => {q | Reach nba w addr i q}
    have hSfin : ∀ i, (S i).Finite := fun _ => Set.toFinite _
    -- Step 2: every `S(i+1)` element has an `S(i)`-predecessor with a matching
    -- transition — by inverting `Reach.step` (a `Reach (i+1) q'` derivation was
    -- built by `step`, which stores the predecessor + transition + condition).
    have hR : ∀ i q', q' ∈ S (i + 1) → ∃ q ∈ S i,
        nba.Tr q (w i) q' ∧ (addr (i + 1) = false ↔ q' ∈ nba.accept) := by
      intro i q' hq'
      cases hq' with
      | step hReach htr hcond => exact ⟨_, hReach, htr, hcond⟩
    -- Step 3: apply König's lemma to get the infinite chain `f`.
    obtain ⟨f, hfS, hfR⟩ := konig_finite S
        (fun i q q' => nba.Tr q (w i) q' ∧ (addr (i + 1) = false ↔ q' ∈ nba.accept))
        hnonempty hSfin hR
    -- Step 4: `f` is the accepting run. Build the ω-sequence and verify:
    --   (a) start: `f 0 ∈ nba.start` (from `Reach 0 (f 0)` inversion),
    --   (b) transitions: `Tr (f k) (w k) (f (k+1))` (from `hfR`),
    --   (c) visits accept i.o.: `addr` is false i.o. (left-path) and
    --       `hfCond` connects `addr (k+1) = false ↔ f (k+1) ∈ accept`.
    have hfTr (k : ℕ) : nba.Tr (f k) (w k) (f (k + 1)) := (hfR k).1
    have hfCond (k : ℕ) : addr (k + 1) = false ↔ f (k + 1) ∈ nba.accept := (hfR k).2
    refine ⟨ωSequence.mk f, ⟨?_, ?_⟩, ?_⟩
    · -- start: (mk f) 0 ∈ start, from `Reach 0 (f 0)`
      cases hfS 0 with
      | start h => exact h
    · -- trans: ∀ k, Tr ((mk f) k) (w k) ((mk f) (k+1))
      intro k; exact hfTr k
    · -- infinitely often in `accept`, from `addr k = false` i.o. (k ≥ 1) + `hfCond`
      have hev : ∀ᶠ k in atTop, 0 < k :=
        Filter.eventually_atTop.2 ⟨1, fun _ hk => Nat.zero_lt_one.trans_le hk⟩
      have h1 : ∃ᶠ k in atTop, addr k = false ∧ 0 < k := hfreq.and_eventually hev
      exact h1.mono fun k ⟨hka, hpk⟩ => by
        have hc := hfCond (k - 1)
        rw [Nat.sub_add_cancel hpk] at hc
        exact hc.mp hka

end LeanNbadet.ReducedSplitTree
