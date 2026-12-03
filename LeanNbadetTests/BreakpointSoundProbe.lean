/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicSoundness

/-!
# Probe: the sound breakpoint rule with the background store

`Modular/HeuristicSoundness.lean` equips the executable family mirror
`FamStateE` with the deferred-only store of `emptyStoreRule`: the store is
overwritten by the current step's deferred sets, so a deferred accepting state
can be lost while its tuple stays nonempty.  That produced a kernel-checked
three-state incompleteness witness (the mirror rejected a word the NBA
accepts).

`Plugin.lean` now provides `backgroundStoreRule`: the stepped store
`nba.setImage store x` is retained while no breakpoint tuple empties, and is
released into the emptied breakpoint tuple.  This file re-implements the
per-tuple corrected rule in the executable mirror with that store semantics:

* the acceptance-aware green signal of `soundBreakpointComponentRule`
  (a pruned entry is green iff it contains an accepting state), and
* the `backgroundStoreRule` store update
  `(image store x \ ⋃ released) ∪ ⋃ deferred`.

The previous incompleteness word is now **accepted**
(`backgroundStoreAccepts`), so the deferred-store loss is repaired.  An
external exhaustive probe of all 262144 three-state transition tables (two
letters, all accepting subsets, all tuple orders, all nonempty start subsets,
all periodic words of period at most four) found no remaining soundness
counterexample (DPA accepts / NBA rejects) and no remaining incompleteness
counterexample.  Structured random probes of 4-state (6000 transition tables)
and 5-state (1000 transition tables) NBAs in the same class also found no
soundness counterexample.  The search is external (a C port of the executable
mirror); this file kernel-checks the witness behavior, not the search claim.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

namespace BreakpointSoundProbe

/-- Rule kinds of the probe: the standard buffer rule and the corrected
    accepting-SCC breakpoint rule. -/
inductive KindS where
  /-- The standard managed-component rule (buffer tuple). -/
  | std
  /-- The corrected breakpoint rule (acceptance-aware green, stepped
      release). -/
  | sound
deriving DecidableEq, Repr

end BreakpointSoundProbe

namespace FamStateE

open BreakpointSoundProbe

variable {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] {σ : SetupE Q}

/-- The corrected breakpoint step is the standard split step. -/
def stepSliceS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q :=
  s.stepSlice (fun i => match ks i with
    | .std => .standardRule
    | .sound => .legacyBreakpointRule) δ F i x

/-- Wrongly placed states of tuple `i` after the corrected step. -/
def wiS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : Finset Q :=
  sliceUnion (s.stepSliceS ks δ F i x) \ σ.prtE i

/-- The relocation wall. -/
def wallS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : Finset Q :=
  Finset.univ.biUnion fun i => s.wiS ks δ F i x

/-- New rightmost set of tuple `i`. -/
def snewS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : Finset Q :=
  (s.wallS ks δ F x ∩ σ.prtE i) \ sliceUnion (s.stepSliceS ks δ F i x)

/-- Store-aware relocation of the corrected rule.  The breakpoint branch
    releases the *stepped* store `imageE δ s.store x` when the stepped tuple
    is empty; otherwise it defers `Snew` to the store. -/
def relocStoreS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q × Finset Q × Finset Q :=
  let st := s.stepSliceS ks δ F i x
  let w := s.wiS ks δ F i x
  let sn := s.snewS ks δ F i x
  match ks i with
  | .std =>
    ((st.map fun e => ⟨e.s \ w, e.r⟩) ++ [⟨sn, s.stepPool + i.val⟩], ∅, ∅)
  | .sound =>
    if sliceUnion st = ∅ then
      ((st.map fun e => ⟨e.s \ w, e.r⟩) ++
        [⟨sn ∪ imageE δ s.store x, s.stepPool + i.val⟩], ∅,
        imageE δ s.store x)
    else
      (st.map fun e => ⟨e.s \ w, e.r⟩, sn, ∅)

/-- The relocated tuple `i`. -/
def relocS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q :=
  (s.relocStoreS ks δ F i x).1

/-- Per-tuple prune of the relocated slice. -/
def pruneS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : PruneResultE Q :=
  pruneE (s.relocS ks δ F i x)

/-- Global green ranks under the corrected rule. -/
def greenS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m =>
    match ks i with
    | .std => (s.pruneS ks δ F i x).green
    | .sound =>
        ((s.pruneS ks δ F i x).slice.filter
          fun e => (e.s ∩ F).Nonempty).map (·.r)).flatten

/-- Global red ranks (the ordinary prune red set for every rule). -/
def redS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.pruneS ks δ F i x).red).flatten

/-- Global event ranks. -/
def eventsS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  s.greenS ks δ F x ++ s.redS ks δ F x

/-- The global dominating rank, with the empty-event sentinel. -/
def mKS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : ℕ :=
  (s.eventsS ks δ F x).minD (s.stepPool + σ.m + 1)

/-- The emitted parity priority. -/
def prioS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : ℕ :=
  let k := s.mKS ks δ F x
  if k ∈ s.greenS ks δ F x then 2 * k + 2 else 2 * k + 1

/-- The merged slice (identity merge). -/
def mergedS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q :=
  (s.pruneS ks δ F i x).slice

/-- All merged ranks. -/
def allRanksS (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.mergedS ks δ F i x).map (·.r)).flatten

/-- Corrected family transition with the `backgroundStoreRule` store update:
    the stepped store is retained unless a breakpoint tuple releases it, and
    the deferred sets are added. -/
def transitionSBg (s : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) :
    FamStateE Q σ where
  poolSize := (s.allRanksS ks δ F x).length
  comps := fun i =>
    (s.mergedS ks δ F i x).map
      (fun e => ⟨e.s, rankShift (s.allRanksS ks δ F x) e.r⟩)
  store := (imageE δ s.store x \
      Finset.univ.biUnion
        (fun i : Fin σ.m => (s.relocStoreS ks δ F i x).2.2)) ∪
    Finset.univ.biUnion (fun i : Fin σ.m => (s.relocStoreS ks δ F i x).2.1)

/-- Iterated corrected transition with the background store. -/
def runSBg (s0 : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (w : ωSequence Symbol) : ℕ → FamStateE Q σ
  | 0 => s0
  | n + 1 => (runSBg s0 ks δ F w n).transitionSBg ks δ F (w n)

/-- Priority sequence of the corrected run with the background store. -/
def prioSeqSBg (s0 : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (w : ωSequence Symbol) (n : ℕ) : ℕ :=
  (runSBg s0 ks δ F w n).prioS ks δ F (w n)

@[simp] lemma runSBg_zero (s0 : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) :
    runSBg s0 ks δ F w 0 = s0 := rfl

@[simp] lemma runSBg_succ (s0 : FamStateE Q σ) (ks : Fin σ.m → KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol)
    (n : ℕ) :
    runSBg s0 ks δ F w (n + 1)
      = (runSBg s0 ks δ F w n).transitionSBg ks δ F (w n) := rfl

end FamStateE

/-- The corrected family DPA with the background store. -/
def familyDPAESBg {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] (σ : SetupE Q)
    (start : Finset Q) (ks : Fin σ.m → BreakpointSoundProbe.KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) :
    DPA (FamStateE Q σ) Symbol where
  tr s x := s.transitionSBg ks δ F x
  start := FamStateE.init start σ
  prio s x := s.prioS ks δ F x

namespace FamStateE

/-- The corrected DPA's run is the iterated background-store transition. -/
lemma familyDPAESBgRunEq {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]
    (σ : SetupE Q) (start : Finset Q) (ks : Fin σ.m → BreakpointSoundProbe.KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) (n : ℕ) :
    (familyDPAESBg σ start ks δ F).run w n
      = FamStateE.runSBg (FamStateE.init start σ) ks δ F w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, ih]; rfl

/-- The corrected DPA's priority sequence is the executable one. -/
lemma familyDPAESBgPrioSeqEq {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]
    (σ : SetupE Q) (start : Finset Q) (ks : Fin σ.m → BreakpointSoundProbe.KindS)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) (n : ℕ) :
    (familyDPAESBg σ start ks δ F).prioSeq w n
      = FamStateE.prioSeqSBg (FamStateE.init start σ) ks δ F w n := by
  rw [DPA.prioSeq, familyDPAESBgRunEq]
  rfl

end FamStateE

namespace BreakpointSoundProbe

/-! ## The previous incompleteness witness, with the background store -/

/-- The three states of the witness. -/
abbrev Q := Fin 3

/-- Transitions: `0 --0--> ∅`, `0 --1--> 1`, `1 --0/1--> 0`,
    `2 --0/1--> 0`. -/
def delta : Q → Fin 2 → Finset Q
  | 0, 0 => ∅
  | 0, 1 => {1}
  | 1, 0 => {0}
  | 1, 1 => {0}
  | 2, _ => {0}

/-- Accepting states: the all-accepting SCC `{0,1}`. -/
def accept : Finset Q := {0, 1}

/-- Breakpoint tuple for `{0,1}`, standard buffer tuple for `{2}`. -/
def setup : SetupE Q where
  m := 2
  prtE
    | 0 => {0, 1}
    | 1 => {2}
  prtE_pairwise := by decide

/-- The rule assignment. -/
def kinds : Fin setup.m → KindS := ![.sound, .std]

/-- The initial states. -/
def start : Finset Q := {0, 2}

/-- The previous incompleteness word `(1,1,0,1)^ω`. -/
def word : ωSequence (Fin 2) :=
  ⟨fun n => if n % 4 = 2 then 0 else 1⟩

/-- The NBA of the witness. -/
def nba : NA.Buchi Q (Fin 2) where
  Tr q x q' := q' ∈ delta q x
  start := ↑start
  accept := ↑accept

/-- The initial family state. -/
def s0 : FamStateE Q setup := FamStateE.init start setup

/-- After the first letter `1`: the deferred state `0` is in the store. -/
def s1 : FamStateE Q setup :=
  { poolSize := 1
    comps := ![[⟨{1}, 0⟩], []]
    store := {0} }

/-- After the second letter `1`: the store now holds `1`, and the breakpoint
    tuple tracks `0` (the background store retains the stepped state). -/
def s2 : FamStateE Q setup :=
  { poolSize := 1
    comps := ![[⟨{0}, 0⟩], []]
    store := {1} }

/-- After the letter `0`: the emptied breakpoint tuple releases the stepped
    store and restarts with `{0}`. -/
def s3 : FamStateE Q setup :=
  { poolSize := 1
    comps := ![[⟨{0}, 0⟩], []]
    store := ∅ }

/-- After the letter `1` from `s3`. -/
def s4 : FamStateE Q setup :=
  { poolSize := 1
    comps := ![[⟨{1}, 0⟩], []]
    store := ∅ }

example : FamStateE.init start setup = s0 := by decide

example : s0.transitionSBg kinds delta accept 1 = s1 := by decide

example : s1.transitionSBg kinds delta accept 1 = s2 := by decide

example : s2.transitionSBg kinds delta accept 0 = s3 := by decide

example : s3.transitionSBg kinds delta accept 1 = s4 := by decide

example : s4.transitionSBg kinds delta accept 0 = s3 := by decide

example : s4.transitionSBg kinds delta accept 1 = s3 := by decide

example : s0.prioS kinds delta accept 1 = 2 := by decide

example : s1.prioS kinds delta accept 1 = 2 := by decide

example : s2.prioS kinds delta accept 0 = 1 := by decide

example : s3.prioS kinds delta accept 1 = 2 := by decide

example : s4.prioS kinds delta accept 0 = 2 := by decide

example : s4.prioS kinds delta accept 1 = 2 := by decide

lemma wordZero : word 0 = 1 := by decide

lemma wordOne : word 1 = 1 := by decide

lemma wordTwo : word 2 = 0 := by decide

lemma wordThree : word 3 = 1 := by decide

lemma wordZeroOrOne (n : ℕ) : word n = 0 ∨ word n = 1 := by
  change (if n % 4 = 2 then (0 : Fin 2) else 1) = 0 ∨
    (if n % 4 = 2 then (0 : Fin 2) else 1) = 1
  by_cases h : n % 4 = 2 <;> simp [h]

/-- At odd positions the word is `1`. -/
lemma wordOdd {n : ℕ} (hn : n % 2 = 1) : word n = 1 := by
  unfold word
  have h4 : n % 4 ≠ 2 := by omega
  simp [h4]

lemma runOne : FamStateE.runSBg (FamStateE.init start setup) kinds delta accept word 1
    = s1 := by
  rw [FamStateE.runSBg_succ, FamStateE.runSBg_zero]
  rw [show FamStateE.init start setup = s0 from by decide, wordZero]
  exact (by decide : s0.transitionSBg kinds delta accept 1 = s1)

lemma runTwo : FamStateE.runSBg (FamStateE.init start setup) kinds delta accept word 2
    = s2 := by
  change FamStateE.runSBg (FamStateE.init start setup) kinds delta accept word
    (1 + 1) = s2
  rw [FamStateE.runSBg_succ, runOne, wordOne]
  exact (by decide : s1.transitionSBg kinds delta accept 1 = s2)

lemma runThree : FamStateE.runSBg (FamStateE.init start setup) kinds delta accept word 3
    = s3 := by
  change FamStateE.runSBg (FamStateE.init start setup) kinds delta accept word
    (2 + 1) = s3
  rw [FamStateE.runSBg_succ, runTwo, wordTwo]
  exact (by decide : s2.transitionSBg kinds delta accept 0 = s3)

/-- From step `3` on, the run alternates `s3` (even offset) and `s4` (odd
    offset). -/
lemma runThreeAdd (k : ℕ) :
    FamStateE.runSBg (FamStateE.init start setup) kinds delta accept word (3 + k)
      = if k % 2 = 0 then s3 else s4 := by
  induction k with
  | zero => simpa using runThree
  | succ k ih =>
    rw [show 3 + (k + 1) = (3 + k) + 1 from by omega,
      FamStateE.runSBg_succ, ih]
    by_cases hk : k % 2 = 0
    · rw [ite_eq_left hk]
      have hk1 : (k + 1) % 2 ≠ 0 := by omega
      have hw : word (3 + k) = 1 := wordOdd (by omega)
      rw [hw, ite_eq_right hk1]
      exact (by decide : s3.transitionSBg kinds delta accept 1 = s4)
    · rw [ite_eq_right hk]
      have hk1 : (k + 1) % 2 = 0 := by omega
      rcases wordZeroOrOne (3 + k) with hw | hw
      · rw [hw, ite_eq_left hk1]
        exact (by decide : s4.transitionSBg kinds delta accept 0 = s3)
      · rw [hw, ite_eq_left hk1]
        exact (by decide : s4.transitionSBg kinds delta accept 1 = s3)

/-- Every priority from step `3` on is the even value `0`. -/
lemma prioSeqEqZeroOfThreeLe {n : ℕ} (hn : 3 ≤ n) :
    FamStateE.prioSeqSBg (FamStateE.init start setup) kinds delta accept word n = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [FamStateE.prioSeqSBg, runThreeAdd k]
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk]
    have hw : word (3 + k) = 1 := wordOdd (by omega)
    rw [hw]
    exact (by decide : s3.prioS kinds delta accept 1 = 2)
  · rw [ite_eq_right hk]
    rcases wordZeroOrOne (3 + k) with hw | hw
    · rw [hw]
      exact (by decide : s4.prioS kinds delta accept 0 = 2)
    · rw [hw]
      exact (by decide : s4.prioS kinds delta accept 1 = 2)

/-- The corrected-store family DPA accepts the previous incompleteness
    word. -/
theorem dpaAccepts :
    ωAcceptor.Accepts (familyDPAESBg setup start kinds delta accept) word := by
  refine ⟨2, ⟨1, by omega⟩, ?_, ?_⟩
  · rw [Filter.frequently_atTop]
    intro a
    refine ⟨max 3 a, le_max_right _ _, ?_⟩
    rw [FamStateE.familyDPAESBgPrioSeqEq]
    exact prioSeqEqZeroOfThreeLe (le_max_left _ _)
  · intro p hp
    rw [Filter.not_frequently]
    exact Filter.eventually_atTop.2 ⟨3, fun n hn hpn => by
      have h2 := prioSeqEqZeroOfThreeLe (n := n) hn
      rw [FamStateE.familyDPAESBgPrioSeqEq] at hpn
      omega⟩

/-- The accepting NBA run `2 → 0 → 1 → 0 → 1 → …`. -/
def ss : ωSequence Q :=
  ⟨fun n => if n = 0 then 2 else if n % 2 = 0 then 1 else 0⟩

lemma ss_zero : ss 0 = 2 := by decide

lemma ss_start : ss 0 ∈ nba.start := by
  rw [ss_zero]
  simp [nba, start]

lemma ss_accept_inf : ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  rw [Filter.frequently_atTop]
  intro a
  refine ⟨max 1 a, le_max_right _ _, ?_⟩
  have hne : max 1 a ≠ 0 := by omega
  have hss : ss (max 1 a) =
      if (max 1 a) % 2 = 0 then (1 : Q) else 0 := by
    unfold ss
    simp [hne]
  rw [hss]
  by_cases h : (max 1 a) % 2 = 0
  · simp [h, nba, accept]
  · simp [h, nba, accept]

lemma ss_trans : nba.OmegaExecution ss word := by
  intro n
  unfold nba
  change ss (n + 1) ∈ delta (ss n) (word n)
  by_cases hn0 : n = 0
  · subst hn0
    rw [ss_zero, wordZero]
    decide
  · by_cases hpar : n % 2 = 0
    · have hss : ss n = 1 := by
        unfold ss; simp [hn0, hpar]
      have hss' : ss (n + 1) = 0 := by
        unfold ss
        have hp : (n + 1) % 2 = 1 := by omega
        simp [hp]
      rw [hss, hss']
      rcases wordZeroOrOne n with hw | hw <;> rw [hw] <;> decide
    · have hss : ss n = 0 := by
        unfold ss; simp [hn0, hpar]
      have hss' : ss (n + 1) = 1 := by
        unfold ss
        have hp : (n + 1) % 2 = 0 := by omega
        simp [hp]
      have hw : word n = 1 := wordOdd (by omega)
      rw [hss, hss', hw]
      decide

/-- The NBA accepts `(1,1,0,1)^ω`. -/
theorem nbaAccepts : ωAcceptor.Accepts nba word :=
  ⟨ss, ⟨ss_start, ss_trans⟩, ss_accept_inf⟩

/-- **The background store repairs the previous incompleteness witness:** the
    corrected executable family DPA accepts `(1,1,0,1)^ω`, and so does the
    NBA. -/
theorem backgroundStoreAccepts :
    ωAcceptor.Accepts (familyDPAESBg setup start kinds delta accept) word ∧
      ωAcceptor.Accepts nba word :=
  ⟨dpaAccepts, nbaAccepts⟩

end BreakpointSoundProbe

end LeanNbadet.Determinize
