/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadetExec.Concrete.Language
public import LeanNbadetExec.Concrete.Materialize
public import LeanNbadetExec.Concrete.Totalize

/-!
# Certified finite presentation of materialized DPA tables

This module proves that successful materialization produces a closed,
duplicate-free table containing the initial state and every letter transition
and priority row, assembles the table into an indexed `DPA (Fin stateCount) X`,
and proves its language equal to the source macro-state DPA.  It also composes
the result with the certified concrete construction `ConstructionParams.build`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {S X : Type*}

/-- A table row is sound for `A` and `states` when its source and target
    indices both resolve in `states`, and the row records `A`'s transition and
    priority on that source state and letter. -/
def RowSound (A : DPA S X) (states : List S) (r : DpaRow X) : Prop :=
  ∃ s t : S,
    states[r.source]? = some s ∧ states[r.target]? = some t ∧
      A.tr s r.letter = t ∧ A.prio s r.letter = r.priority

/-- Invariant of the fueled explorer at a prefix of processed states. -/
structure ExploreInv [DecidableEq S] (A : DPA S X) (processed : ℕ)
    (states : List S) (rows : List (DpaRow X)) : Prop where
  /-- The initial state is at index zero. -/
  head_eq : states[0]? = some A.start
  /-- Discovered states are pairwise distinct. -/
  nodup : states.Nodup
  /-- Processed states form a prefix of the discovered list. -/
  processed_le : processed ≤ states.length
  /-- Every stored row records the correct transition and priority. -/
  sound : ∀ r ∈ rows, RowSound A states r
  /-- Every processed state has a row for every letter. -/
  complete : ∀ i, i < processed → ∀ x : X,
    ∃ r ∈ rows, r.source = i ∧ r.letter = x

/-- Any list index resolving via `getElem?` is in range. -/
lemma lt_length_of_getElem?_eq_some {α : Type*} {l : List α} {i : ℕ} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  by_contra hnot
  have : l[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hnot)
  rw [this] at h
  simp at h

/-- Appending a suffix preserves every resolving `getElem?` index. -/
lemma getElem?_append_of_getElem?_eq_some {α : Type*} {l₁ l₂ : List α} {i : ℕ} {x : α}
    (h : l₁[i]? = some x) : (l₁ ++ l₂)[i]? = some x := by
  rw [List.getElem?_append, ite_eq_left (lt_length_of_getElem?_eq_some h)]
  exact h

namespace DpaTable

/-- Specification of a successfully materialized table for `A`: it contains
    the initial state at `startIndex`, has no duplicate states, every row is
    sound for `A`, and every state index has a row for every letter. -/
structure Valid (A : DPA S X) (table : DpaTable S X) : Prop where
  /-- The initial-state index is in range. -/
  start_lt : table.startIndex < table.states.length
  /-- The initial-state entry is `A.start`. -/
  start_get : table.states[table.startIndex]? = some A.start
  /-- Discovered states are pairwise distinct. -/
  states_nodup : table.states.Nodup
  /-- Every list row records the correct transition and priority. -/
  rows_sound : ∀ r ∈ table.rows, RowSound A table.states r
  /-- Every state index has a row for every letter. -/
  rows_complete : ∀ i, i < table.states.length → ∀ x : X,
    ∃ r ∈ table.rows, r.source = i ∧ r.letter = x

/-- Every sound row has an in-range source index. -/
theorem Valid.row_source_lt {A : DPA S X} {table : DpaTable S X}
    (h : table.Valid A) {r : DpaRow X} (hr : r ∈ table.rows) :
    r.source < table.states.length := by
  obtain ⟨s, t, hs, ht, htr, hprio⟩ := h.rows_sound r hr
  exact lt_length_of_getElem?_eq_some hs

/-- Every sound row has an in-range target index. -/
theorem Valid.row_target_lt {A : DPA S X} {table : DpaTable S X}
    (h : table.Valid A) {r : DpaRow X} (hr : r ∈ table.rows) :
    r.target < table.states.length := by
  obtain ⟨s, t, hs, ht, htr, hprio⟩ := h.rows_sound r hr
  exact lt_length_of_getElem?_eq_some ht

/-- A valid table is closed under every letter: each state and letter has a
    target state index in the table. -/
theorem Valid.closed {A : DPA S X} {table : DpaTable S X}
    (h : table.Valid A) {i : ℕ} (hi : i < table.states.length) (x : X) :
    ∃ j : Fin table.states.length,
      A.tr (table.states[i]'hi) x = table.states[j.val]'j.isLt := by
  obtain ⟨r, hr, hsrc, hlet⟩ := h.rows_complete i hi x
  obtain ⟨s, t, hs, ht, htr, hprio⟩ := h.rows_sound r hr
  rw [hsrc] at hs
  have hsi : s = table.states[i]'hi := by
    have hget : table.states[i]? = some (table.states[i]'hi) :=
      List.getElem?_eq_getElem hi
    exact (Option.some.inj (hget.symm.trans hs)).symm
  let j : Fin table.states.length := ⟨r.target, h.row_target_lt hr⟩
  refine ⟨j, ?_⟩
  have htj : t = table.states[j.val]'j.isLt := by
    have hget : table.states[r.target]? = some (table.states[r.target]'j.isLt) :=
      List.getElem?_eq_getElem j.isLt
    exact (Option.some.inj (hget.symm.trans ht)).symm
  rw [← hsi, ← hlet, htr, htj]

end DpaTable

namespace DpaTable

/-- First stored row with source index `i` and letter `x`. -/
def findRow [DecidableEq X] (table : DpaTable S X) (i : ℕ) (x : X) :
    Option (DpaRow X) :=
  table.rows.find? fun r => decide (r.source = i) && decide (r.letter = x)

/-- In a valid table, every state index and letter has a stored row and
    `findRow` returns a matching row. -/
theorem findRow_spec [DecidableEq X] {A : DPA S X} {table : DpaTable S X}
    (h : table.Valid A) (i : ℕ) (hi : i < table.states.length) (x : X) :
    ∃ r : DpaRow X, table.findRow i x = some r ∧ r ∈ table.rows ∧
      r.source = i ∧ r.letter = x := by
  have hex : ∃ r ∈ table.rows,
      (fun r : DpaRow X => decide (r.source = i) && decide (r.letter = x)) r = true := by
    obtain ⟨r, hr, hsrc, hlet⟩ := h.rows_complete i hi x
    refine ⟨r, hr, ?_⟩
    simp [hsrc, hlet]
  have hne : table.rows.find?
      (fun r : DpaRow X => decide (r.source = i) && decide (r.letter = x)) ≠ none := by
    intro hnone
    rw [List.find?_eq_none] at hnone
    obtain ⟨r, hr, hp⟩ := hex
    exact hnone r hr hp
  unfold findRow
  cases hf : table.rows.find?
      (fun r : DpaRow X => decide (r.source = i) && decide (r.letter = x)) with
  | none => exact absurd hf hne
  | some r =>
      have hp := List.find?_some hf
      have hp' : r.source = i ∧ r.letter = x := by
        simpa [Bool.and_eq_true] using hp
      exact ⟨r, rfl, List.mem_of_find?_eq_some hf, hp'.1, hp'.2⟩

/-- Numeric target index of the first stored row for `(i, x)`, or `0` if
    absent. -/
def rowTarget [DecidableEq X] (table : DpaTable S X) (i : ℕ) (x : X) : ℕ :=
  match table.findRow i x with
  | some r => r.target
  | none => 0

/-- Priority of the first stored row for `(i, x)`, or `0` if absent. -/
def rowPriority [DecidableEq X] (table : DpaTable S X) (i : ℕ) (x : X) : ℕ :=
  match table.findRow i x with
  | some r => r.priority
  | none => 0

/-- In a valid table, `rowTarget` is in range. -/
theorem rowTarget_lt [DecidableEq X] {A : DPA S X} {table : DpaTable S X}
    (h : table.Valid A) (i : ℕ) (hi : i < table.states.length) (x : X) :
    table.rowTarget i x < table.states.length := by
  obtain ⟨r, hfind, hr, hsrc, hlet⟩ := table.findRow_spec h i hi x
  unfold rowTarget
  rw [hfind]
  exact h.row_target_lt hr

/-- The table lookup functions reproduce `A`'s transition and priority on
    every state index and letter. -/
theorem rowTarget_priority [DecidableEq X] {A : DPA S X} {table : DpaTable S X}
    (h : table.Valid A) (i : ℕ) (hi : i < table.states.length) (x : X) :
    A.tr (table.states[i]'hi) x =
        table.states[table.rowTarget i x]'(table.rowTarget_lt h i hi x) ∧
      A.prio (table.states[i]'hi) x = table.rowPriority i x := by
  obtain ⟨r, hfind, hr, hsrc, hlet⟩ := table.findRow_spec h i hi x
  obtain ⟨s, t, hs, ht, htr, hprio⟩ := h.rows_sound r hr
  rw [hsrc] at hs
  have hsi : s = table.states[i]'hi := by
    have hget : table.states[i]? = some (table.states[i]'hi) :=
      List.getElem?_eq_getElem hi
    exact (Option.some.inj (hget.symm.trans hs)).symm
  have hrt : table.rowTarget i x = r.target := by
    unfold rowTarget
    rw [hfind]
  have hrp : table.rowPriority i x = r.priority := by
    unfold rowPriority
    rw [hfind]
  have htj : t = table.states[r.target]'(h.row_target_lt hr) := by
    have hget : table.states[r.target]? = some (table.states[r.target]'(h.row_target_lt hr)) :=
      List.getElem?_eq_getElem (h.row_target_lt hr)
    exact (Option.some.inj (hget.symm.trans ht)).symm
  constructor
  · calc
      A.tr (table.states[i]'hi) x = A.tr s r.letter := by rw [← hsi, ← hlet]
      _ = t := htr
      _ = table.states[r.target]'(h.row_target_lt hr) := htj
      _ = table.states[table.rowTarget i x]'(table.rowTarget_lt h i hi x) := by
        simp [hrt]
  · calc
      A.prio (table.states[i]'hi) x = A.prio s r.letter := by rw [← hsi, ← hlet]
      _ = r.priority := hprio
      _ = table.rowPriority i x := hrp.symm

/-- Assemble a valid materialized table into an indexed finite DPA over
    `Fin table.states.length`. -/
def toDPA [DecidableEq X] (A : DPA S X) (table : DpaTable S X)
    (h : table.Valid A) : DPA (Fin table.states.length) X where
  tr i x := ⟨table.rowTarget i.val x, table.rowTarget_lt h i.val i.isLt x⟩
  start := ⟨table.startIndex, h.start_lt⟩
  prio i x := table.rowPriority i.val x

end DpaTable

/-- Adding one letter row preserves the exploration invariants for the state
    list and rows, and records the new source/letter pair. -/
lemma addLetterRow_spec [DecidableEq S] (A : DPA S X) (src : ℕ) (s : S) (x : X)
    (states : List S) (rows : List (DpaRow X))
    (hsource : states[src]? = some s)
    (hnodup : states.Nodup)
    (hhead : states[0]? = some A.start)
    (hsound : ∀ r ∈ rows, RowSound A states r) :
    let res := addLetterRow A src s x states rows
    res.1[src]? = some s ∧
    res.1[0]? = some A.start ∧
    res.1.Nodup ∧
    (∀ r ∈ res.2, RowSound A res.1 r) ∧
    (∀ r ∈ rows, r ∈ res.2) ∧
    (∃ r ∈ res.2, r.source = src ∧ r.letter = x) := by
  unfold addLetterRow
  dsimp only
  by_cases hmem : A.tr s x ∈ states
  · simp only [hmem, ↓reduceIte]
    have hidx_lt : states.idxOf (A.tr s x) < states.length :=
      List.idxOf_lt_length_of_mem hmem
    have hidx_get : states[states.idxOf (A.tr s x)]? = some (A.tr s x) := by
      rw [List.getElem?_eq_getElem hidx_lt]
      simp [List.getElem_idxOf hidx_lt]
    refine ⟨hsource, hhead, hnodup, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hsound r hr
      · have rfl' : r = DpaRow.mk src x (states.idxOf (A.tr s x)) (A.prio s x) :=
          List.mem_singleton.mp hr
        subst rfl'
        exact ⟨s, A.tr s x, hsource, hidx_get, rfl, rfl⟩
    · intro r hr
      exact List.mem_append.mpr (Or.inl hr)
    · refine ⟨DpaRow.mk src x (states.idxOf (A.tr s x)) (A.prio s x),
        List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), rfl, rfl⟩
  · simp only [hmem, ↓reduceIte]
    have hnodup' : (states ++ [A.tr s x]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnodup, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hmem (heq ▸ ha)
    have hhead' : (states ++ [A.tr s x])[0]? = some A.start := by
      have hsrc_lt : src < states.length := lt_length_of_getElem?_eq_some hsource
      have h0 : 0 < states.length := Nat.zero_lt_of_lt hsrc_lt
      rw [List.getElem?_append_left h0]
      exact hhead
    have htarget : (states ++ [A.tr s x])[states.length]? = some (A.tr s x) := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hsource' : (states ++ [A.tr s x])[src]? = some s :=
      getElem?_append_of_getElem?_eq_some hsource
    refine ⟨hsource', hhead', hnodup', ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨s', t', hs', ht', htr, hprio⟩ := hsound r hr
        exact ⟨s', t', getElem?_append_of_getElem?_eq_some hs',
          getElem?_append_of_getElem?_eq_some ht', htr, hprio⟩
      · have rfl' : r = DpaRow.mk src x states.length (A.prio s x) :=
          List.mem_singleton.mp hr
        subst rfl'
        exact ⟨s, A.tr s x, hsource', htarget, rfl, rfl⟩
    · intro r hr
      exact List.mem_append.mpr (Or.inl hr)
    · refine ⟨DpaRow.mk src x states.length (A.prio s x),
        List.mem_append.mpr (Or.inr (List.mem_singleton_self _)), rfl, rfl⟩

/-- Adding rows for a list of letters preserves the exploration invariants and
    records every letter in the list. -/
lemma addLetterRows_spec [DecidableEq S] (A : DPA S X) (src : ℕ) (s : S)
    (letters : List X) (states : List S) (rows : List (DpaRow X))
    (hsource : states[src]? = some s)
    (hnodup : states.Nodup)
    (hhead : states[0]? = some A.start)
    (hsound : ∀ r ∈ rows, RowSound A states r) :
    let res := addLetterRows A src s letters states rows
    res.1[src]? = some s ∧
    res.1[0]? = some A.start ∧
    res.1.Nodup ∧
    (∀ r ∈ res.2, RowSound A res.1 r) ∧
    (∀ r ∈ rows, r ∈ res.2) ∧
    (∀ x ∈ letters, ∃ r ∈ res.2, r.source = src ∧ r.letter = x) := by
  induction letters generalizing states rows with
  | nil =>
      simp only [addLetterRows]
      refine ⟨hsource, hhead, hnodup, hsound, ?_, ?_⟩
      · intro r hr
        exact hr
      · intro x hx
        simp at hx
  | cons x xs ih =>
      simp only [addLetterRows]
      obtain ⟨hsource1, hhead1, hnodup1, hsound1, hsubset1, hnew1⟩ :=
        addLetterRow_spec A src s x states rows hsource hnodup hhead hsound
      obtain ⟨hsource2, hhead2, hnodup2, hsound2, hsubset2, hdone2⟩ :=
        ih (states := (addLetterRow A src s x states rows).1)
          (rows := (addLetterRow A src s x states rows).2)
          hsource1 hnodup1 hhead1 hsound1
      refine ⟨hsource2, hhead2, hnodup2, hsound2, ?_, ?_⟩
      · intro r hr
        exact hsubset2 r (hsubset1 r hr)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hyxs
        · obtain ⟨r, hr, hsrc, hlet⟩ := hnew1
          exact ⟨r, hsubset2 r hr, hsrc, hlet⟩
        · exact hdone2 y hyxs

/-- Every successful exploration result satisfies `DpaTable.Valid`. -/
theorem explore_valid [DecidableEq S] [FiniteAlphabet X] (A : DPA S X) :
    ∀ (fuel processed : ℕ) (states : List S) (rows : List (DpaRow X)),
      ExploreInv A processed states rows →
      ∀ table, explore A fuel processed states rows = some table → table.Valid A := by
  intro fuel
  induction fuel with
  | zero =>
      intro processed states rows hinv table hres
      simp only [explore] at hres
      by_cases hlt : processed < states.length
      · simp only [hlt] at hres
        simp at hres
      · simp only [hlt] at hres
        injection hres with htable
        subst htable
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have h0 : 0 < states.length := lt_length_of_getElem?_eq_some hinv.head_eq
          simpa using h0
        · simpa using hinv.head_eq
        · simpa using hinv.nodup
        · simpa using hinv.sound
        · intro i hi x
          dsimp only at hi
          have hle := hinv.processed_le
          have hieq : i < processed := by omega
          exact hinv.complete i hieq x
  | succ fuel ih =>
      intro processed states rows hinv table hres
      simp only [explore] at hres
      by_cases hlt : processed < states.length
      · simp only [hlt] at hres
        let s := states[processed]'hlt
        have hsource : states[processed]? = some s := by
          rw [List.getElem?_eq_getElem hlt]
        have hspec := addLetterRows_spec A processed s (allLetters X) states rows
          hsource hinv.nodup hinv.head_eq hinv.sound
        dsimp only at hspec
        obtain ⟨hsource', hhead', hnodup', hsound', hsubset', hnew'⟩ := hspec
        have hsource_lt : processed <
            (addLetterRows A processed s (allLetters X) states rows).1.length :=
          lt_length_of_getElem?_eq_some hsource'
        have hcomplete' : ∀ i, i < processed + 1 → ∀ x : X,
            ∃ r ∈ (addLetterRows A processed s (allLetters X) states rows).2,
              r.source = i ∧ r.letter = x := by
          intro i hi x
          by_cases hi' : i < processed
          · obtain ⟨r, hr, hs, hl⟩ := hinv.complete i hi' x
            exact ⟨r, hsubset' r hr, hs, hl⟩
          · have hieq : i = processed := by omega
            subst hieq
            exact hnew' x (mem_allLetters x)
        have hinv' : ExploreInv A (processed + 1)
            (addLetterRows A processed s (allLetters X) states rows).1
            (addLetterRows A processed s (allLetters X) states rows).2 :=
          ⟨hhead', hnodup', by omega, hsound', hcomplete'⟩
        exact ih (processed + 1) _ _ hinv' table hres
      · simp only [hlt] at hres
        injection hres with htable
        subst htable
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have h0 : 0 < states.length := lt_length_of_getElem?_eq_some hinv.head_eq
          simpa using h0
        · simpa using hinv.head_eq
        · simpa using hinv.nodup
        · simpa using hinv.sound
        · intro i hi x
          dsimp only at hi
          have hle := hinv.processed_le
          have hieq : i < processed := by omega
          exact hinv.complete i hieq x

/-- A successful `materialize` call returns a valid table. -/
theorem materialize_ok_valid [DecidableEq S] [FiniteAlphabet X]
    (A : DPA S X) (fuel : ℕ) (table : DpaTable S X)
    (h : materialize A fuel = .ok table) : table.Valid A := by
  unfold materialize at h
  split at h
  · rename_i table' hsome
    injection h with heq
    subst heq
    have hinv : ExploreInv A 0 [A.start] [] := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · intro r hr
        simp at hr
      · intro i hi
        omega
    exact explore_valid A fuel 0 [A.start] [] hinv table' hsome
  · simp at h

namespace DpaTable

/-- Run correspondence between the source DPA and the assembled indexed DPA:
    every run state of the table DPA indexes the matching source run state. -/
theorem toDPA_run [DecidableEq X] (A : DPA S X) (table : DpaTable S X)
    (h : table.Valid A) (w : ωSequence X) :
    ∀ n, A.run w n =
      table.states[((table.toDPA A h).run w n).val]'
        ((table.toDPA A h).run w n).isLt := by
  intro n
  induction n with
  | zero =>
      change A.start = table.states[table.startIndex]'h.start_lt
      have hget : table.states[table.startIndex]? =
          some (table.states[table.startIndex]'h.start_lt) :=
        List.getElem?_eq_getElem h.start_lt
      exact (Option.some.inj (hget.symm.trans h.start_get)).symm
  | succ n ih =>
      let B := table.toDPA A h
      let i := B.run w n
      calc
        A.run w (n + 1) = A.tr (A.run w n) (w n) := rfl
        _ = A.tr (table.states[i.val]'i.isLt) (w n) := by rw [ih]
        _ = table.states[table.rowTarget i.val (w n)]'
              (table.rowTarget_lt h i.val i.isLt (w n)) :=
            (table.rowTarget_priority h i.val i.isLt (w n)).1
        _ = table.states[((B.run w (n + 1)).val)]'((B.run w (n + 1)).isLt) := rfl

/-- The assembled indexed DPA has the same priority sequence as the source
    macro-state DPA. -/
theorem toDPA_prioSeq [DecidableEq X] (A : DPA S X) (table : DpaTable S X)
    (h : table.Valid A) (w : ωSequence X) :
    (table.toDPA A h).prioSeq w = A.prioSeq w := by
  funext n
  change table.rowPriority ((table.toDPA A h).run w n).val (w n) =
    A.prio (A.run w n) (w n)
  rw [table.toDPA_run A h w n]
  exact (table.rowTarget_priority h _ ((table.toDPA A h).run w n).isLt (w n)).2.symm

/-- **Indexed finite-DPA language theorem.**  A successfully materialized table
    assembled into `DPA (Fin stateCount) X` recognises exactly the same
    language as the source DPA. -/
theorem toDPA_language [DecidableEq X] (A : DPA S X) (table : DpaTable S X)
    (h : table.Valid A) :
    ωAcceptor.language (table.toDPA A h) = ωAcceptor.language A := by
  ext w
  exact dpa_accepts_congr_prioSeq (table.toDPA A h) A w
    (table.toDPA_prioSeq A h w)

end DpaTable

/-- **Certified materialization language theorem.**  If `materialize A fuel`
    returns `ok table`, then the indexed finite DPA assembled from that exact
    returned table recognises the same language as `A`. -/
theorem DpaTable.materialize_language [DecidableEq S] [FiniteAlphabet X]
    [DecidableEq X] (A : DPA S X) (fuel : ℕ) (table : DpaTable S X)
    (hmat : materialize A fuel = .ok table) :
    ωAcceptor.language
        (table.toDPA A (materialize_ok_valid A fuel table hmat)) =
      ωAcceptor.language A :=
  table.toDPA_language A (materialize_ok_valid A fuel table hmat)

/-- **Certified concrete driver:** composing the concrete construction with a
    successful materialization certifies the *returned finite table* itself
    against the source NBA language. -/
theorem ConstructionParams.materialize_build_language
    {Q Symbol C : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq C]
    [DecidableEq Symbol] [FiniteAlphabet Symbol] {m : ℕ}
    {nba : NA.Buchi Q Symbol}
    (t : ConcreteNBA Q Symbol) (p : ConstructionParams Q C m)
    (fuel : ℕ) (table : DpaTable (FamStateE Q p.toSetupE) Symbol)
    (hmat : materialize (p.build t) fuel = .ok table)
    (hstart : (↑t.start : Set Q) = nba.start)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ t.succ q x ↔ nba.Tr q x q')
    (hF : (↑t.accept : Set Q) = nba.accept)
    (hSCC : SCCPreserving nba p.toSetupE.toSetup)
    (hAdm : AdmissibleKinds nba p.toSetupE p.kinds)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (table.toDPA (p.build t) (materialize_ok_valid (p.build t) fuel table hmat)) w ↔
      ωAcceptor.Accepts nba w := by
  have hvalid := materialize_ok_valid (p.build t) fuel table hmat
  have htab : ωAcceptor.Accepts (table.toDPA (p.build t) hvalid) w ↔
      ωAcceptor.Accepts (p.build t) w := by
    have hmem : w ∈ ωAcceptor.language (table.toDPA (p.build t) hvalid) ↔
        w ∈ ωAcceptor.language (p.build t) := by
      rw [table.toDPA_language (p.build t) hvalid]
    simpa only [ωAcceptor.mem_language] using hmem
  exact htab.trans (p.build_language t hstart hδ hF hSCC hAdm hne htotal w)

/-- Adding one letter row preserves membership in a transition-closed
    predicate. -/
lemma addLetterRow_subset_of_closed [DecidableEq S] (A : DPA S X) (P : S → Prop)
    (hclosed : ∀ s x, P s → P (A.tr s x)) (src : ℕ) (s : S) (x : X)
    (states : List S) (rows : List (DpaRow X))
    (hsub : ∀ u ∈ states, P u) (hs : P s) :
    ∀ u ∈ (addLetterRow A src s x states rows).1, P u := by
  unfold addLetterRow
  dsimp only
  by_cases hmem : A.tr s x ∈ states
  · simp only [hmem, ↓reduceIte]
    exact hsub
  · simp only [hmem, ↓reduceIte]
    intro u hu
    rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hsub u hu
    · exact hclosed s x hs

/-- Adding rows for a list of letters preserves membership in a
    transition-closed predicate. -/
lemma addLetterRows_subset_of_closed [DecidableEq S] (A : DPA S X) (P : S → Prop)
    (hclosed : ∀ s x, P s → P (A.tr s x)) (src : ℕ) (s : S) (letters : List X)
    (states : List S) (rows : List (DpaRow X))
    (hsub : ∀ u ∈ states, P u) (hs : P s) :
    ∀ u ∈ (addLetterRows A src s letters states rows).1, P u := by
  induction letters generalizing states rows hsub hs with
  | nil => simpa [addLetterRows] using hsub
  | cons x xs ih =>
      simp only [addLetterRows]
      exact ih (states := (addLetterRow A src s x states rows).1)
        (rows := (addLetterRow A src s x states rows).2)
        (addLetterRow_subset_of_closed A P hclosed src s x states rows hsub hs) hs

/-- A list of states satisfying a predicate is bounded by the cardinality of
    any finite code injective on that predicate. -/
lemma list_length_le_card_of_code [Fintype C] {P : S → Prop} {code : S → C}
    {states : List S} (hnodup : states.Nodup) (hsub : ∀ s ∈ states, P s)
    (hcode : ∀ s t, P s → P t → code s = code t → s = t) :
    states.length ≤ Fintype.card C := by
  have hndMap : (states.map code).Nodup :=
    List.Nodup.map_on (fun s hs t ht h => hcode s t (hsub s hs) (hsub t ht) h) hnodup
  have hle := hndMap.length_le_card
  simpa using hle

/-- Exploration succeeds with fuel `Fintype.card C` when the state space is
    bounded by an injective code on a transition-closed predicate. -/
theorem explore_succeeds_of_code [DecidableEq S] [FiniteAlphabet X]
    (A : DPA S X) {C : Type*} [Fintype C] (P : S → Prop) (code : S → C)
    (hclosed : ∀ s x, P s → P (A.tr s x))
    (hcode : ∀ s t, P s → P t → code s = code t → s = t) :
    ∀ (fuel processed : ℕ) (states : List S) (rows : List (DpaRow X)),
      ExploreInv A processed states rows →
      (∀ s ∈ states, P s) →
      Fintype.card C ≤ fuel + processed →
      ∃ table, explore A fuel processed states rows = some table := by
  intro fuel
  induction fuel with
  | zero =>
      intro processed states rows hinv hsub hcard
      have hlen : states.length ≤ Fintype.card C :=
        list_length_le_card_of_code hinv.nodup hsub hcode
      have hle := hinv.processed_le
      have hcard' : Fintype.card C ≤ processed := by simpa using hcard
      have hge : states.length ≤ processed := by omega
      have heq : processed = states.length := le_antisymm hle hge
      have hnotlt : ¬ processed < states.length := by omega
      refine ⟨{ states := states, startIndex := 0, rows := rows }, ?_⟩
      simp [explore, hnotlt]
  | succ fuel ih =>
      intro processed states rows hinv hsub hcard
      simp only [explore]
      by_cases hlt : processed < states.length
      · simp only [hlt]
        let s := states[processed]'hlt
        have hsource : states[processed]? = some s := by
          rw [List.getElem?_eq_getElem hlt]
        have hspec := addLetterRows_spec A processed s (allLetters X) states rows
          hsource hinv.nodup hinv.head_eq hinv.sound
        dsimp only at hspec
        obtain ⟨hsource', hhead', hnodup', hsound', hsubset', hnew'⟩ := hspec
        have hsource_lt : processed <
            (addLetterRows A processed s (allLetters X) states rows).1.length :=
          lt_length_of_getElem?_eq_some hsource'
        have hcomplete' : ∀ i, i < processed + 1 → ∀ x : X,
            ∃ r ∈ (addLetterRows A processed s (allLetters X) states rows).2,
              r.source = i ∧ r.letter = x := by
          intro i hi x
          by_cases hi' : i < processed
          · obtain ⟨r, hr, hs, hl⟩ := hinv.complete i hi' x
            exact ⟨r, hsubset' r hr, hs, hl⟩
          · have hieq : i = processed := by omega
            subst hieq
            exact hnew' x (mem_allLetters x)
        have hinv' : ExploreInv A (processed + 1)
            (addLetterRows A processed s (allLetters X) states rows).1
            (addLetterRows A processed s (allLetters X) states rows).2 :=
          ⟨hhead', hnodup', by omega, hsound', hcomplete'⟩
        have hsub' : ∀ u ∈ (addLetterRows A processed s (allLetters X) states rows).1,
            P u :=
          addLetterRows_subset_of_closed A P hclosed processed s (allLetters X) states rows
            hsub (hsub s (List.getElem_mem hlt))
        have hcard' : Fintype.card C ≤ fuel + (processed + 1) := by omega
        exact ih (processed + 1) _ _ hinv' hsub' hcard'
      · simp only [hlt]
        exact ⟨_, rfl⟩

/-- Materialization succeeds once the fuel is at least the cardinality of a
    finite code bounding the transition-closed state space. -/
theorem materialize_succeeds_of_code [DecidableEq S] [FiniteAlphabet X]
    (A : DPA S X) {C : Type*} [Fintype C] (P : S → Prop) (code : S → C)
    (hstart : P A.start)
    (hclosed : ∀ s x, P s → P (A.tr s x))
    (hcode : ∀ s t, P s → P t → code s = code t → s = t)
    (fuel : ℕ) (hfuel : Fintype.card C ≤ fuel) :
    ∃ table, materialize A fuel = .ok table := by
  have hinv : ExploreInv A 0 [A.start] [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro r hr
      simp at hr
    · intro i hi
      omega
  have hsub : ∀ s ∈ [A.start], P s := by
    intro s hs
    rw [List.mem_singleton] at hs
    subst s
    exact hstart
  obtain ⟨table, hres⟩ :=
    explore_succeeds_of_code A P code hclosed hcode fuel 0 [A.start] [] hinv hsub
      (by simpa using hfuel)
  refine ⟨table, ?_⟩
  unfold materialize
  rw [hres]

/-- A finite-state DPA materializes successfully with fuel `|S|`. -/
theorem materialize_fintype_succeeds [Fintype S] [DecidableEq S] [FiniteAlphabet X]
    (A : DPA S X) :
    ∃ table, materialize A (Fintype.card S) = .ok table :=
  materialize_succeeds_of_code A (fun _ => True) id (by trivial)
    (by intro _ _ _; trivial)
    (by intro s t _ _ h; exact h)
    (Fintype.card S) le_rfl

/-- A finite-state DPA materializes successfully with any fuel at least `|S|`. -/
theorem materialize_fintype_succeeds_of_card_le [Fintype S] [DecidableEq S]
    [FiniteAlphabet X] (A : DPA S X) (fuel : ℕ) (hfuel : Fintype.card S ≤ fuel) :
    ∃ table, materialize A fuel = .ok table :=
  materialize_succeeds_of_code A (fun _ => True) id (by trivial)
    (by intro _ _ _; trivial)
    (by intro s t _ _ h; exact h)
    fuel hfuel

/-- No-manual-fuel materialization for finite-state DPAs. -/
def materializeAutoFinite [Fintype S] [DecidableEq S] [FiniteAlphabet X]
    (A : DPA S X) : MaterializeResult S X :=
  materialize A (Fintype.card S)

/-- The no-manual-fuel finite-state materializer always returns a table. -/
theorem materializeAutoFinite_ok [Fintype S] [DecidableEq S] [FiniteAlphabet X]
    (A : DPA S X) :
    ∃ table, materializeAutoFinite A = .ok table :=
  materialize_fintype_succeeds A

end LeanNbadet.Determinize
