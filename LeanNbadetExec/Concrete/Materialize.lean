/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Automata.Dpa
public import Aesop

/-!
# Fueled reachable-state materialization

A generic computable explorer for any deterministic parity automaton
`A : DPA S X` with decidable equality on `S` and a finite alphabet `X`.
There is no `Fintype S` assumption: the explorer discovers states on demand
from `A.start`, enumerates every letter of `X` from every discovered state,
and only returns a table once no new state has been discovered and every
discovered state has been processed.  Insufficient fuel is an explicit
`MaterializeResult.fuelExhausted` error, never a silently truncated table.
-/

@[expose] public section

namespace LeanNbadet.Determinize

variable {S X : Type*}

/-- One numeric transition/priority row of a materialized DPA table. -/
structure DpaRow (X : Type*) where
  /-- Index of the source state in `DpaTable.states`. -/
  source : ℕ
  /-- The input letter. -/
  letter : X
  /-- Index of the target state in `DpaTable.states`. -/
  target : ℕ
  /-- Priority emitted on this transition. -/
  priority : ℕ
deriving DecidableEq, Repr

/-- A materialized table: all discovered states in discovery order (initial
    state first), the initial state index, and all transition/priority rows. -/
structure DpaTable (S X : Type*) where
  /-- All discovered states, in discovery order. -/
  states : List S
  /-- Index of the initial state in `states`. -/
  startIndex : ℕ
  /-- All discovered `(source, letter, target, priority)` rows. -/
  rows : List (DpaRow X)
deriving DecidableEq, Repr

/-- Result of fueled materialization. -/
inductive MaterializeResult (S X : Type*) where
  /-- A closed table with every reachable state and every letter transition. -/
  | ok (table : DpaTable S X)
  /-- The supplied fuel ran out before closure was reached. -/
  | fuelExhausted
deriving DecidableEq, Repr

/-- A finite decidable alphabet equipped with an explicit computable
    enumeration list.  This is the data needed to enumerate all letters
    without a classical `Finset.toList`. -/
class FiniteAlphabet (X : Type*) where
  /-- The explicit list of letters. -/
  letters : List X
  /-- Every letter occurs in `letters`. -/
  complete : ∀ x : X, x ∈ letters

/-- Canonical finite-alphabet instance for `Bool`. -/
instance : FiniteAlphabet Bool where
  letters := [false, true]
  complete := by intro x; cases x <;> simp

/-- Canonical finite-alphabet instance for `Unit`. -/
instance : FiniteAlphabet Unit where
  letters := [()]
  complete := by intro x; cases x; simp

/-- Canonical finite-alphabet instance for `Fin n`. -/
instance (n : ℕ) : FiniteAlphabet (Fin n) where
  letters := List.finRange n
  complete := by intro x; simp

/-- Option lift of a finite-alphabet instance. -/
instance {α : Type*} [FiniteAlphabet α] : FiniteAlphabet (Option α) where
  letters := none :: (FiniteAlphabet.letters (X := α)).map some
  complete := by
    intro x
    cases x with
    | none => simp
    | some a => simp [FiniteAlphabet.complete a]

/-- Canonical enumeration of all letters of a finite alphabet. -/
def allLetters (X : Type*) [FiniteAlphabet X] : List X :=
  FiniteAlphabet.letters (X := X)

/-- Every letter occurs in `allLetters`. -/
theorem mem_allLetters [FiniteAlphabet X] (x : X) : x ∈ allLetters X :=
  FiniteAlphabet.complete x

/-- Add the row for one letter out of a state, appending the target state when
    it has not been discovered yet. -/
def addLetterRow [DecidableEq S] (A : DPA S X) (src : ℕ) (s : S)
    (x : X) (states : List S) (rows : List (DpaRow X)) :
    List S × List (DpaRow X) :=
  let t := A.tr s x
  let p := A.prio s x
  if t ∈ states then
    (states, rows ++ [DpaRow.mk src x (states.idxOf t) p])
  else
    let idx := states.length
    (states ++ [t], rows ++ [DpaRow.mk src x idx p])

/-- Add the rows for a list of letters out of a state. -/
def addLetterRows [DecidableEq S] (A : DPA S X) (src : ℕ) (s : S) :
    List X → List S → List (DpaRow X) → List S × List (DpaRow X)
  | [], states, rows => (states, rows)
  | x :: xs, states, rows =>
      let r := addLetterRow A src s x states rows
      addLetterRows A src s xs r.1 r.2

/-- Structural exploration driven by fuel.  `processed` is the number of
    states whose outgoing rows have been fully generated; the first
    unprocessed state is expanded, and closure succeeds when every discovered
    state has been processed. -/
def explore [DecidableEq S] (A : DPA S X) [FiniteAlphabet X] :
    ℕ → ℕ → List S → List (DpaRow X) → Option (DpaTable S X)
  | 0, processed, states, rows =>
      if processed < states.length then none
      else some { states := states, startIndex := 0, rows := rows }
  | fuel + 1, processed, states, rows =>
      if h : processed < states.length then
        let s := states[processed]'h
        let r := addLetterRows A processed s (allLetters X) states rows
        explore A fuel (processed + 1) r.1 r.2
      else
        some { states := states, startIndex := 0, rows := rows }

/-- Materialize the reachable table of `A` using at most `fuel` state
    expansions.  Returns `fuelExhausted` if closure is not yet reached. -/
def materialize [DecidableEq S] (A : DPA S X) [FiniteAlphabet X] (fuel : ℕ) :
    MaterializeResult S X :=
  match explore A fuel 0 [A.start] [] with
  | some table => .ok table
  | none => .fuelExhausted

end LeanNbadet.Determinize
