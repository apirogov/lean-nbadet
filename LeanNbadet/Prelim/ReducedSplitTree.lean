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

end LeanNbadet.ReducedSplitTree
