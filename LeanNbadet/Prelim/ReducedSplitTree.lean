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
and the *right* child the **non-accepting** successors `Δ_{F̄}(P, w_i)`; after
each letter the level is **normalized** — the leftmost occurrence of each state
is kept, and empty nodes are dropped.

This module defines the tree's **level structure** (the ordered list of
non-empty, pairwise-disjoint state sets at each depth) and states its shape
invariants. The level machinery (`splitStep` / `reduceLevel`) reappears, in
determinized form, as the construction's `step` / `prune` in Phase 3.

This is a conceptual object, so we reason classically about it (`noncomputable`
defs); it is not `#eval`-ed. The NBA comes from cslib (`Cslib.Automata.NA.Buchi`).
-/

@[expose] public section

open Cslib Automata Filter

namespace LeanNbadet.ReducedSplitTree

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- Accepting successors of `P` under `a`:  `Δ_F(P,a) = Δ(P,a) ∩ F`,
    where `Δ(P,a) = nba.setImage P a` (cslib's set-image of the transition
    relation) and `F = nba.accept`. -/
def imageAcc (nba : NA.Buchi Q Symbol) (P : Set Q) (a : Symbol) : Set Q :=
  nba.setImage P a ∩ nba.accept

/-- Non-accepting successors of `P` under `a`:  `Δ_{F̄}(P,a) = Δ(P,a) \\ F`. -/
def imageNacc (nba : NA.Buchi Q Symbol) (P : Set Q) (a : Symbol) : Set Q :=
  nba.setImage P a \ nba.accept

/-- Leftmost-deduplicate a list of sets: position `i` keeps only elements that
    do not occur in any earlier position. -/
def dedupLeft (L : List (Set Q)) : List (Set Q) := go ∅ L
where
  /-- Remove from each set the elements already seen at earlier positions. -/
  go (seen : Set Q) : List (Set Q) → List (Set Q)
    | [] => []
    | P :: Ps => (P \ seen) :: go (seen ∪ P) Ps

/-- Drop the empty sets from a list. -/
noncomputable def dropEmpty : List (Set Q) → List (Set Q)
  | [] => []
  | P :: Ps => if P.Nonempty then P :: dropEmpty Ps else dropEmpty Ps

/-- Normalize a raw expanded level: leftmost-dedup, then drop empty sets. -/
noncomputable def reduceLevel (L : List (Set Q)) : List (Set Q) :=
  dropEmpty (dedupLeft L)

/-- One raw expansion step: each set `P` contributes `[Δ_F(P,a), Δ_{F̄}(P,a)]`
    in that left-to-right order (accepting successors first). -/
def splitStep (nba : NA.Buchi Q Symbol) (Lv : List (Set Q)) (a : Symbol) : List (Set Q) :=
  Lv.flatMap (fun P => [imageAcc nba P a, imageNacc nba P a])

/-- The reduced split-tree's level `i`: the ordered list of non-empty,
    pairwise-disjoint subsets of `Q` at depth `i` (root = initial states). -/
noncomputable def level (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol) : ℕ → List (Set Q)
  | 0 => reduceLevel [nba.start]
  | i + 1 => reduceLevel (splitStep nba (level nba w i) (w i))

/-! ## Shape invariants (thesis prelim:883–898) -/

private theorem dedupLeft_go_disjoint_seen (seen : Set Q) : ∀ (L : List (Set Q)) (S : Set Q),
    S ∈ dedupLeft.go seen L → Disjoint seen S := by
  intro L
  induction L generalizing seen with
  | nil => intro S hS; simp [dedupLeft.go] at hS
  | cons P Ps ih =>
    intro S hS
    rw [dedupLeft.go] at hS
    rcases List.mem_cons.mp hS with rfl | hS
    · grind [Set.disjoint_iff_inter_eq_empty]
    · have := ih (seen ∪ P) S hS
      grind [Set.disjoint_iff_inter_eq_empty]

private theorem dedupLeft_go_pairwise (seen : Set Q) : ∀ (L : List (Set Q)),
    (dedupLeft.go seen L).Pairwise Disjoint := by
  intro L
  induction L generalizing seen with
  | nil => simp [dedupLeft.go]
  | cons P Ps ih =>
    rw [dedupLeft.go, List.pairwise_cons]
    refine ⟨?_, ih (seen ∪ P)⟩
    intro S hS
    have := dedupLeft_go_disjoint_seen (seen ∪ P) Ps S hS
    grind [Set.disjoint_iff_inter_eq_empty]

private theorem dedupLeft_pairwise (L : List (Set Q)) : (dedupLeft L).Pairwise Disjoint :=
  dedupLeft_go_pairwise ∅ L

private theorem mem_of_mem_dropEmpty : ∀ (L : List (Set Q)) (S : Set Q),
    S ∈ dropEmpty L → S ∈ L := by
  intro L
  induction L with
  | nil => simp [dropEmpty]
  | cons P Ps ih =>
    intro S hS; rw [dropEmpty] at hS
    by_cases hP : (P : Set Q).Nonempty
    · rw [ite_eq_left hP] at hS; rcases List.mem_cons.mp hS with rfl | hS
      · simp
      · exact List.mem_cons_of_mem _ (ih S hS)
    · rw [ite_eq_right hP] at hS; exact List.mem_cons_of_mem _ (ih S hS)

private theorem dropEmpty_pairwise : ∀ (L : List (Set Q)), L.Pairwise Disjoint →
    (dropEmpty L).Pairwise Disjoint := by
  intro L h
  induction L with
  | nil => exact h
  | cons P Ps ih =>
    rw [dropEmpty]
    by_cases hP : (P : Set Q).Nonempty
    · rw [ite_eq_left hP, List.pairwise_cons]
      refine ⟨?_, ih h.tail⟩
      intro S hS
      have hSP : S ∈ Ps := mem_of_mem_dropEmpty Ps S hS
      have hdis := (List.pairwise_cons.mp h).1 S hSP
      grind [Set.disjoint_iff_inter_eq_empty]
    · rw [ite_eq_right hP]; exact ih h.tail

private theorem dropEmpty_all_nonempty : ∀ (L : List (Set Q)) (P : Set Q),
    P ∈ dropEmpty L → P.Nonempty := by
  intro L
  induction L with
  | nil => simp [dropEmpty]
  | cons P Ps ih =>
    intro Q' hQ'
    rw [dropEmpty] at hQ'
    by_cases hP : (P : Set Q).Nonempty
    · rw [ite_eq_left hP] at hQ'
      rcases List.mem_cons.mp hQ' with rfl | hQ'
      · exact hP
      · exact ih Q' hQ'
    · rw [ite_eq_right hP] at hQ'; exact ih Q' hQ'

/-- `reduceLevel` always yields pairwise-disjoint sets. -/
private theorem reduceLevel_pairwise_disjoint (L : List (Set Q)) :
    (reduceLevel L).Pairwise Disjoint :=
  dropEmpty_pairwise _ (dedupLeft_pairwise L)

/-- `reduceLevel` always yields non-empty sets. -/
private theorem reduceLevel_all_nonempty (L : List (Set Q)) (P : Set Q)
    (hP : P ∈ reduceLevel L) : P.Nonempty :=
  dropEmpty_all_nonempty _ P hP

/-- `reduceLevel` has length `≤ |Q|`: pairwise-disjoint non-empty subsets of `Q`. -/
private lemma pairwise_get {α : Type*} (R : α → α → Prop) (l : List α) :
    l.Pairwise R → ∀ (n m : ℕ) (hn : n < l.length) (hm : m < l.length),
      n < m → R (l.get ⟨n, hn⟩) (l.get ⟨m, hm⟩) := by
  intro h
  induction l with
  | nil => intro n _ hn _ _; simp at hn
  | cons a as ih =>
    intro n m hn hm hnm
    by_cases hnz : n = 0
    · subst hnz
      cases m with
      | zero => omega
      | succ k =>
        exact (List.pairwise_cons.mp h).1 _ (as.get_mem ⟨k, Nat.succ_lt_succ_iff.mp hm⟩)
    · cases n with
      | zero => exact absurd rfl hnz
      | succ n' =>
        cases m with
        | zero => omega
        | succ m' =>
          exact ih ((List.pairwise_cons.mp h).2) n' m'
            (Nat.succ_lt_succ_iff.mp hn) (Nat.succ_lt_succ_iff.mp hm) (by omega)

private theorem reduceLevel_length_bound [Fintype Q] (L : List (Set Q)) :
    (reduceLevel L).length ≤ Fintype.card Q := by
  set Lv := reduceLevel L
  have hpw := reduceLevel_pairwise_disjoint L
  have hne : ∀ P ∈ Lv, (P : Set Q).Nonempty := reduceLevel_all_nonempty L
  classical
  choose f hf using fun (P : Set Q) (hP : P ∈ Lv) => hne P hP
  let g (i : Fin Lv.length) : Q := f (Lv.get i) (Lv.get_mem i)
  have hInj : Function.Injective g := by
    intro i j hgij
    by_contra hnej
    have hgi : g i ∈ Lv.get i := hf _ (Lv.get_mem i)
    have hgj : g j ∈ Lv.get j := hf _ (Lv.get_mem j)
    rw [hgij] at hgi
    rcases (by omega : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ)) with hij | hji
    · have hdis := pairwise_get Disjoint Lv hpw (i : ℕ) (j : ℕ) i.isLt j.isLt hij
      exact (Set.disjoint_left.mp hdis hgi) hgj
    · have hdis := pairwise_get Disjoint Lv hpw (j : ℕ) (i : ℕ) j.isLt i.isLt hji
      exact (Set.disjoint_left.mp hdis.symm hgi) hgj
  have hcard := Fintype.card_le_of_injective g hInj
  rw [Fintype.card_fin] at hcard
  exact hcard

/-- The sets at any level are pairwise disjoint. -/
theorem level_pairwise_disjoint (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (i : ℕ) : (level nba w i).Pairwise Disjoint := by
  cases i with
  | zero => exact reduceLevel_pairwise_disjoint _
  | succ i => exact reduceLevel_pairwise_disjoint _

/-- Every set at any level is non-empty (empties are dropped). -/
theorem level_all_nonempty (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (i : ℕ) : ∀ P ∈ level nba w i, P.Nonempty := by
  intro P hP
  cases i with
  | zero => exact reduceLevel_all_nonempty _ _ hP
  | succ i => exact reduceLevel_all_nonempty _ _ hP

/-- Each level has at most `|Q|` nodes. -/
theorem level_length_bound [Fintype Q] (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (i : ℕ) : (level nba w i).length ≤ Fintype.card Q := by
  cases i with
  | zero => exact reduceLevel_length_bound _
  | succ i => exact reduceLevel_length_bound _

/-! ## Raw split-tree and the hinge lemma (Kahler'08, part 2)

The reduced split-tree of the thesis is the *normalized* version of the
following **raw** binary tree. A node at address `addr` (a list of bits;
`false` = left, `true` = right) carries a set of states, built by following the
bits from the root; at depth `|addr|` the **left** child takes the *accepting*
successors `Δ_F` and the **right** child the *non-accepting* successors
`Δ_{F̄}`. Normalization (the `level` machinery above) is what gives the
*reduced* tree its finite-paths property (Kahler'08 part 1). The
acceptance equivalence (part 2) already holds for the raw tree, and that is
where the run-tracking technique lives — a dry-run for **soundness** (⟹) and
**completeness + König** (⟸). -/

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
  · -- (⟸) left-path ⇒ accepting run  [completeness — reduces to `konig_finite`]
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
