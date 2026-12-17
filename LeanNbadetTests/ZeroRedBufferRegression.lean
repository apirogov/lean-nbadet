/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Exec
public import LeanNbadetExec.ZeroRedBuffer

/-!
# Regression: `hzero_red` is false for the unranked rejecting buffer

The obligation `hzero_red` of the former plugin API (rank `0` green infinitely
often implies rank `0` eventually not red) is **false** for `activeSCCSetup`
with an arbitrary merge strategy (the identity strategy suffices).  The reason
is structural rather than technical: the unranked buffer contributes no ranks,
so when every managed tuple is empty the whole rank pool is empty.  A tuple
that is re-populated from the buffer (via `Snew`, whose fresh rank is
`stepPool + i = 0` in that case) acquires rank `0`, and the subsequent
accepting/non-accepting children produce a spurious green-`0` / red-`0`
alternation at the same tuple.

The concrete automaton below has states `x` (rejecting), `a` (accepting) and
`r` (rejecting), with

* `x --keep--> x, a`, `x --kill--> x`,
* `a --keep--> a`, `a --kill--> r`,
* `r --> r` (both letters).

`activeSCCSetup` has the single tuple `prt 0 = {a}`; `x` and `r` are in the
buffer.  Along the periodic word `(keep, keep, kill)^ω` the modular run is
eventually periodic (`… s1, s1, s4, s1, s1, s4, …`):

* `s1 = (pool 1, tuple [({a}, 0)], buffer {x})` with `s1 --keep--> s1`;
* `s1 --kill--> s4`, and `s4 = (pool 0, tuple [], buffer {x, r})`;
* `s4 --keep--> s1`.

At `s1` the prune of tuple `0` has `0 ∈ green` on `keep` and `0 ∈ red` on
`kill`; at `s4` there are no events.  Hence `0` is green infinitely often and
also red infinitely often in tuple `0`: `hzero_red` fails.  The emitted
priorities are `(1, 0, 1, 3, 0, 1, 3, …)`, whose least infinitely-occurring
value is the even `0`, so the DPA *accepts* the word, while the NBA has no
accepting run (every run entering `{a}` is killed at the next `kill` letter,
and `x, r ∉ accept`).  The unranked-buffer construction is therefore unsound;
keeping the rejecting states in a *ranked* tuple (`extSetup`, which is
`SCCPreserving`) avoids the phenomenon.

All counterexample facts are machine-checked below against the executable
mirror `MacroStateE`/`mTransitionE` of `LeanNbadetExec/Exec.lean`; its
faithfulness to the abstract `mRun`/`pruneTuple` is proved there
(`mTransitionE_corr`, `pruneCompE_bridge`, `greenCompE_eq`, `redCompE_eq`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open MacroStateE

variable {Q : Type*}

namespace ZeroRedCounterexample

/-- The three counterexample states `x`, `a`, `r`. -/
abbrev CQ := Fin 3

/-- Letters: `false` is "keep", `true` is "kill". -/
def cδ : CQ → Bool → Finset CQ
  | 0, false => {0, 1}
  | 0, true => {0}
  | 1, false => {1}
  | 1, true => {2}
  | 2, _ => {2}

/-- The accepting states: only `a`. -/
def cF : Finset CQ := {1}

/-- The initial state: only `x`. -/
def cStart : Finset CQ := {0}

/-- `activeSCCSetup`: one tuple, responsible for the accepting SCC `{a}`. -/
def cSetup : SetupE CQ where
  m := 1
  prtE := fun _ => {1}
  prtE_pairwise := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The unique tuple index. -/
def cIdx : Fin cSetup.m := ⟨0, by decide⟩

/-- The identity merge strategy. -/
def cStr := Exec.identityEMergeStrategy (Q := CQ)

/-- A macro-state with an empty tuple and the empty rank pool. -/
def emptyState (B : Finset CQ) : MacroStateE CQ cSetup where
  poolSize := 0
  comps := fun _ =>
    { arity := 0, sets := fun j => Fin.elim0 j, rank := fun j => Fin.elim0 j }
  buffer := B

/-- A macro-state with a single-entry tuple `(S, r)` in a pool of size `p`. -/
def oneState (p : ℕ) (S : Finset CQ) (r : ℕ) (h : r < p) (B : Finset CQ) :
    MacroStateE CQ cSetup where
  poolSize := p
  comps := fun _ => { arity := 1, sets := fun _ => S, rank := fun _ => ⟨r, h⟩ }
  buffer := B

/-- The cycle state `s1`: tuple `{a}` at rank `0`, buffer `{x}`. -/
def cS1 : MacroStateE CQ cSetup := oneState 1 {1} 0 (by decide) {0}

/-- The empty state `s4`: empty tuple, empty pool, buffer `{x, r}`. -/
def cS4 : MacroStateE CQ cSetup := emptyState {0, 2}

/-- Green rank `0` at `s1` on `keep`. -/
example : 0 ∈ (cS1.pruneCompE cδ cF cIdx false).green := by decide

/-- Red rank `0` at `s1` on `kill`. -/
example : 0 ∈ (cS1.pruneCompE cδ cF cIdx true).red := by decide

/-- No events at `s4`. -/
example : (cS4.pruneCompE cδ cF cIdx false).green = [] := by decide
example : (cS4.pruneCompE cδ cF cIdx false).red = [] := by decide

/-- Priorities: even (`0`) on `keep` at `s1`, odd (`1`, `3`) elsewhere. -/
example : cS1.mPrioE cδ cF false = 2 := by decide
example : cS1.mPrioE cδ cF true = 1 := by decide
example : cS4.mPrioE cδ cF false = 5 := by decide
example : (mInitE cStart cSetup).mPrioE cδ cF false = 1 := by decide

/-- `s1 --keep--> s1` (state data, hence the whole state). -/
example : (cS1.mTransitionE cδ cF cStr false).poolSize = 1 := by decide
example : ((cS1.mTransitionE cδ cF cStr false).comps cIdx).arity = 1 := by decide
example : (((cS1.mTransitionE cδ cF cStr false).comps cIdx).sets ⟨0, by decide⟩)
    = {1} := by decide
example : ((((cS1.mTransitionE cδ cF cStr false).comps cIdx).rank ⟨0, by decide⟩) : ℕ)
    = 0 := by decide
example : (cS1.mTransitionE cδ cF cStr false).buffer = {0} := by decide

/-- `s1 --kill--> s4`. -/
example : (cS1.mTransitionE cδ cF cStr true).poolSize = 0 := by decide
example : ((cS1.mTransitionE cδ cF cStr true).comps cIdx).arity = 0 := by decide
example : (cS1.mTransitionE cδ cF cStr true).buffer = {0, 2} := by decide

/-- `s4 --keep--> s1`. -/
example : (cS4.mTransitionE cδ cF cStr false).poolSize = 1 := by decide
example : ((cS4.mTransitionE cδ cF cStr false).comps cIdx).arity = 1 := by decide
example : (((cS4.mTransitionE cδ cF cStr false).comps cIdx).sets ⟨0, by decide⟩)
    = {1} := by decide
example : ((((cS4.mTransitionE cδ cF cStr false).comps cIdx).rank ⟨0, by decide⟩) : ℕ)
    = 0 := by decide
example : (cS4.mTransitionE cδ cF cStr false).buffer = {0, 2} := by decide

/-- The initial step: `mInit --keep--> s1`. -/
example : ((mInitE cStart cSetup).mTransitionE cδ cF cStr false).poolSize = 1 := by decide
example : (((mInitE cStart cSetup).mTransitionE cδ cF cStr false).comps cIdx).arity
    = 1 := by decide
example : ((((mInitE cStart cSetup).mTransitionE cδ cF cStr false).comps cIdx).sets
    ⟨0, by decide⟩) = {1} := by decide
example : (((((mInitE cStart cSetup).mTransitionE cδ cF cStr false).comps cIdx).rank
    ⟨0, by decide⟩) : ℕ) = 0 := by decide
example : ((mInitE cStart cSetup).mTransitionE cδ cF cStr false).buffer = {0} := by decide

end ZeroRedCounterexample

end LeanNbadet.Determinize
