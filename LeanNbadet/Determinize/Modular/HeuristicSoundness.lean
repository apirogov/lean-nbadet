/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Exec
public import LeanNbadet.Determinize.Modular.Transition

/-!
# Soundness of the deterministic and breakpoint component heuristics

This module investigates the two per-tuple rule families of
`Modular/PluginFamily.lean`:

* the deterministic-SCC rule (`deterministicComponentRule`), and
* the accepting-SCC breakpoint rule (`breakpointComponentRule`) with the
  unranked store of `emptyStoreRule`.

## Result

The breakpoint rule is **unsound as currently formalized**, in two independent
ways.  Under either reading of "accepting SCC" (non-rejecting, i.e. containing
an accepting state, or all-accepting), one of the two witnesses applies.

1. **Wrong class.**  `breakpointComponentRule.signals` marks *every surviving
   pruned rank* green, without inspecting the tracked states.  If the rule is
   used for a non-rejecting SCC that is not all-accepting (an SCC containing
   both accepting and rejecting states), a tuple can survive forever in a
   rejecting cycle and nevertheless emit green.  The two-state-SCC witness below
   (`NonRejecting`) accepts a word whose only run stays in a rejecting state.

2. **Unstepped store release.**  With the packaged `emptyStoreRule`, a
   breakpoint tuple that becomes empty releases the *current* store into its
   freshly appended rightmost set.  The abstract relocation passes `s.store`
   (the store of the current macro-state) to the rule, not the result of
   `StoreRule.step`; the released states therefore miss one letter.  The
   four-state witness below (`StoreRelease`) uses only all-accepting SCCs plus
   one ranked rejecting buffer tuple, and still accepts a word with no
   accepting NBA run.

The deterministic rule is not refuted here.  An exhaustive check of all
two-state NBAs (two letters, all periodic words of period at most four) and a
random search on up to four-state NBAs (two letters, period at most four) found
no mismatch when the rule is restricted to SCCs that are deterministic (that
is, every state has at most one successor inside the SCC).  The abstract
deterministic transfer in the composed family is now proved by
`heuristicDetTailCompleteTransferFam` / `heuristicDPAFam_language`
(`Modular/HeuristicComposition/Generic/DetTransfer.lean`).  The executable
`FamStateE` bridge is mechanized below for arbitrary per-tuple rule kinds; the
legacy breakpoint witnesses remain as regression counterexamples.

## Executable mirror

The abstract transition is stated over `Set` and an arbitrary merge strategy,
so it cannot be `#eval`ed.  `FamStateE` is the verbatim `Finset` mirror of
`RawState`/`PluginFamily` with per-tuple rule kinds.  Two transition functions
coexist: `transition` is the legacy empty-store mirror used by the breakpoint
counterexamples, while `transitionStrategy` is the production mirror with the
stepped background store and an arbitrary executable merge strategy.  The
periodic orbits and priorities below are checked by `by decide`.

The kind-generic bridge from `transitionStrategy` to the abstract
`pluginDPAFam` is mechanized by `transitionStrategy_corr_kindFamily`,
`runStrategy_corr_kindFamily`, and `runStrategyPrio_corr_kindFamily`; the
breakpoint counterexamples below are regressions for the legacy empty-store
transition.  The abstract release mechanism is proved unconditionally
(`breakpointRelocateStoreQtOfEmpty`, `relocStateFamStoreOfEmptyStore`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

/-! ## Rule kinds and the executable family mirror -/

/-- The per-tuple component-rule kinds of the SCC heuristics. -/
inductive RuleKind where
  /-- The standard Muller–Schupp rule (split into accepting/non-accepting
      children, ordinary prune signals). -/
  | standardRule
  /-- The deterministic-SCC rule: no splitting, inherited ranks, and green
      ranks whose set contains an accepting state. -/
  | deterministicRule
  /-- The legacy breakpoint rule used by the regression probes: standard
      splitting, every surviving rank green, and store deferral/release on
      relocation. -/
  | legacyBreakpointRule
  /-- The thesis accepting-breakpoint rule: acceptance-aware green signals,
      `removeWrong`/deferred incoming states on nonempty tuples, and release of
      `store ∩ prt` at a breakpoint. -/
  | acceptingBreakpointRule
deriving DecidableEq, Repr

/-- Executable family macro-state: a shared rank pool, one executable slice per
    tuple, and the unranked store.  The mirror of `RawState` for a
    `PluginFamily` whose store rule is `emptyStoreRule`. -/
structure FamStateE (Q : Type*) [DecidableEq Q] (σ : SetupE Q) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The per-tuple slices, in rank-token order. -/
  comps : Fin σ.m → ESlice Q
  /-- States deferred by the breakpoint rule. -/
  store : Finset Q

/-- Decidable equality of executable family states (for `by decide`). -/
instance {Q : Type*} [DecidableEq Q] (σ : SetupE Q) :
    DecidableEq (FamStateE Q σ) :=
  fun a b =>
    if h : a.poolSize = b.poolSize ∧ a.comps = b.comps ∧ a.store = b.store then
      isTrue (by cases a; cases b; simp_all)
    else isFalse (by intro hc; exact h ⟨hc ▸ rfl, hc ▸ rfl, hc ▸ rfl⟩)

/-- The all-deterministic abstract family over an executable setup. -/
noncomputable def allDetPlugin {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) : PluginFamily Q Symbol σ.toSetup :=
  deterministicPluginFamily σ.toSetup

@[simp] lemma allDetPlugin_ruleOf {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (i : Fin σ.m) :
    (allDetPlugin (Symbol := Symbol) σ).component.ruleOf i = deterministicComponentRule := rfl

@[simp] lemma allDetPlugin_store {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) :
    (allDetPlugin (Symbol := Symbol) σ).store = emptyStoreRule := rfl

/-- The all-standard abstract family over an executable setup. -/
noncomputable def allStdPlugin {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) : PluginFamily Q Symbol σ.toSetup :=
  PluginFamily.ofPlugin (basePlugin (Q := Q) (Symbol := Symbol))

@[simp] lemma allStdPlugin_ruleOf {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (i : Fin σ.m) :
    (allStdPlugin (Symbol := Symbol) σ).component.ruleOf i = standardComponentRule := rfl

@[simp] lemma allStdPlugin_store {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) :
    (allStdPlugin (Symbol := Symbol) σ).store = emptyStoreRule := rfl

/-- The abstract family selected by an arbitrary per-tuple assignment of
executable rule kinds.  Standard, deterministic, and the corrected
acceptance-aware breakpoint rule on the tuple's responsibility are the sound
thesis rules; the `legacyBreakpointRule` branch is kept only so the
regression probes typecheck and is excluded from the executable correctness
theorem.  The unmanaged store is the thesis all-state background store. -/
noncomputable def kindFamily {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) :
    PluginFamily Q Symbol σ.toSetup where
  component :=
    { ruleOf := fun i =>
        match kinds i with
        | .standardRule => standardComponentRule
        | .deterministicRule => deterministicComponentRule
        | .legacyBreakpointRule => breakpointComponentRule
        | .acceptingBreakpointRule =>
            acceptingBreakpointComponentRule (σ.toSetup.prt i) }
  store := backgroundStoreRule (Set.univ : Set Q)

@[simp] lemma kindFamily_store {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) :
    (kindFamily (Symbol := Symbol) σ kinds).store =
      backgroundStoreRule (Set.univ : Set Q) := rfl

@[simp] lemma kindFamily_ruleOf_standard {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .standardRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      standardComponentRule := by
  unfold kindFamily
  simp [h]

@[simp] lemma kindFamily_ruleOf_deterministic {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .deterministicRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      deterministicComponentRule := by
  unfold kindFamily
  simp [h]

@[simp] lemma kindFamily_ruleOf_breakpoint {Q Symbol : Type*} [DecidableEq Q]
    (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .legacyBreakpointRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      breakpointComponentRule := by
  unfold kindFamily
  simp [h]

@[simp] lemma kindFamily_ruleOf_acceptingBreakpoint {Q Symbol : Type*}
    [DecidableEq Q] (σ : SetupE Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m)
    (h : kinds i = .acceptingBreakpointRule) :
    (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
      acceptingBreakpointComponentRule (σ.toSetup.prt i) := by
  unfold kindFamily
  simp [h]

namespace FamStateE

variable {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] {σ : SetupE Q}

/-- Union of the sets in an executable slice. -/
def sliceUnion (c : ESlice Q) : Finset Q :=
  Finset.univ.biUnion fun j : Fin c.length => (c.get j).s

/-- Union of the sets strictly left of position `i`. -/
def sliceLeftUnion (c : ESlice Q) (i : ℕ) : Finset Q :=
  (Finset.univ.filter (fun j : Fin c.length => (j : ℕ) < i)).biUnion
    (fun j => (c.get j).s)

/-- Reduced successor of position `i`: successors already reached from a
    position to the left are removed (the mirror of `MComponent.reducedSucc`). -/
def reducedSuccAt (δ : Q → Symbol → Finset Q) (c : ESlice Q)
    (i : Fin c.length) (x : Symbol) : Finset Q :=
  imageE δ (c.get i).s x \ imageE δ (sliceLeftUnion c i.val) x

/-- Total arity of all executable tuples. -/
def totalArity (s : FamStateE Q σ) : ℕ :=
  (List.ofFn s.comps).foldl (fun acc c => acc + c.length) 0

/-- The post-step rank pool `poolSize + totalArity`. -/
def stepPool (s : FamStateE Q σ) : ℕ :=
  s.poolSize + s.totalArity

/-- Executable per-tuple step, dispatching on the rule kind.  Standard and
    breakpoint split into accepting (fresh rank) and non-accepting (inherited
    rank) children; deterministic keeps one inherited-rank successor per
    position. -/
def stepSlice (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q :=
  let c := s.comps i
  let off := (List.ofFn s.comps).take i.val |>.foldl
    (fun acc c => acc + c.length) 0
  match kinds i with
  | .standardRule | .legacyBreakpointRule | .acceptingBreakpointRule =>
    (List.ofFn fun j : Fin c.length =>
      let e := c.get j
      let red := reducedSuccAt δ c j x
      [⟨red ∩ F, s.poolSize + off + j.val⟩, ⟨red \ F, e.r⟩]).flatten
  | .deterministicRule =>
    List.ofFn fun j : Fin c.length =>
      ⟨reducedSuccAt δ c j x, (c.get j).r⟩

/-- Wrongly placed states of tuple `i` after step. -/
def wi (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : Finset Q :=
  sliceUnion (s.stepSlice kinds δ F i x) \ σ.prtE i

/-- The union of all responsibilities. -/
def setupUniv (σ : SetupE Q) : Finset Q :=
  Finset.univ.biUnion σ.prtE

/-- Relocation wall: the stepped background store restricted to the managed
union (`W₀` in the thesis) together with all wrong states. -/
def wall (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : Finset Q :=
  (imageE δ s.store x ∩ setupUniv σ) ∪
    Finset.univ.biUnion (fun i => s.wi kinds δ F i x)

/-- New rightmost set of tuple `i`. -/
def snew (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : Finset Q :=
  (s.wall kinds δ F x ∩ σ.prtE i) \ sliceUnion (s.stepSlice kinds δ F i x)

/-- Store-aware relocation: the relocated tuple, the states deferred to the
    store, and the states released from it.  The breakpoint branch releases
    `s.store` unchanged when the stepped tuple is empty. -/
def relocStore (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q × Finset Q × Finset Q :=
  let st := s.stepSlice kinds δ F i x
  let w := s.wi kinds δ F i x
  let sn := s.snew kinds δ F i x
  match kinds i with
  | .standardRule | .deterministicRule =>
    ((st.map fun e => ⟨e.s \ w, e.r⟩) ++ [⟨sn, s.stepPool + i.val⟩], ∅, ∅)
  | .legacyBreakpointRule =>
    if sliceUnion st = ∅ then
      ((st.map fun e => ⟨e.s \ w, e.r⟩) ++
        [⟨sn ∪ s.store, s.stepPool + i.val⟩], ∅, s.store)
    else
      (st.map fun e => ⟨e.s \ w, e.r⟩, sn, ∅)
  | .acceptingBreakpointRule =>
    let steppedStore := imageE δ s.store x
    if sliceUnion st = ∅ then
      ((st.map fun e => ⟨e.s \ w, e.r⟩) ++
        [⟨sn ∪ (steppedStore ∩ σ.prtE i), s.stepPool + i.val⟩], ∅,
        steppedStore ∩ σ.prtE i)
    else
      (st.map fun e => ⟨e.s \ w, e.r⟩, w ∪ sn, ∅)

/-- The relocated tuple `i`. -/
def reloc (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q :=
  (s.relocStore kinds δ F i x).1

/-- Per-tuple prune of the relocated slice. -/
def prune (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : PruneResultE Q :=
  pruneE (s.reloc kinds δ F i x)

/-- Global green ranks under the per-tuple signal rules. -/
def green (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m =>
    match kinds i with
    | .standardRule => (s.prune kinds δ F i x).green
    | .legacyBreakpointRule => (s.prune kinds δ F i x).slice.map (·.r)
    | .deterministicRule | .acceptingBreakpointRule =>
        ((s.prune kinds δ F i x).slice.filter
          fun e => (e.s ∩ F).Nonempty).map (·.r)).flatten

/-- Global red ranks (the ordinary prune red set for every rule). -/
def red (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.prune kinds δ F i x).red).flatten

/-- Global event ranks. -/
def events (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  s.green kinds δ F x ++ s.red kinds δ F x

/-- The global dominating rank, including the empty-event sentinel. -/
def mK (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : ℕ :=
  (s.events kinds δ F x).minD (s.stepPool + σ.m + 1)

/-- The emitted parity priority. -/
def prio (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : ℕ :=
  let k := s.mK kinds δ F x
  if k ∈ s.green kinds δ F x then 2 * k + 2 else 2 * k + 1

/-- Thesis-faithful executable priority: internal rank `k` emits `2*(k+1)`
when green and `2*(k+1)-1` when red. -/
def prioFaithful (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : ℕ :=
  let k := s.mK kinds δ F x
  if k ∈ s.green kinds δ F x then 2 * k + 2 else 2 * k + 1

/-- The merged slice.  This mirror uses the identity merge, which is
    definitionally the pruned slice (`mergeSliceGEOpt_identity`). -/
def merged (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (i : Fin σ.m)
    (x : Symbol) : ESlice Q :=
  (s.prune kinds δ F i x).slice

/-- The merged slice under an arbitrary executable merge strategy. -/
def mergedStrategy (s : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (i : Fin σ.m) (x : Symbol) : ESlice Q :=
  mergeSliceGEOpt (s.prune kinds δ F i x).slice (s.mK kinds δ F x)
    (s.green kinds δ F x) σs

/-- All merged ranks under an arbitrary executable merge strategy. -/
def allRanksStrategy (s : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.mergedStrategy kinds δ F σs i x).map (·.r)).flatten

/-- Executable family transition under an arbitrary executable merge strategy. -/
def transitionStrategy (s : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (x : Symbol) : FamStateE Q σ where
  poolSize := (s.allRanksStrategy kinds δ F σs x).length
  comps := fun i =>
    (s.mergedStrategy kinds δ F σs i x).map
      (fun e => ⟨e.s, rankShift (s.allRanksStrategy kinds δ F σs x) e.r⟩)
  store := (imageE δ s.store x \
      Finset.univ.biUnion (fun i => (s.relocStore kinds δ F i x).2.2)) ∪
    Finset.univ.biUnion (fun i => (s.relocStore kinds δ F i x).2.1)

/-- Iterated executable family transition under a merge strategy. -/
def runStrategy (s0 : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (w : ωSequence Symbol) : ℕ → FamStateE Q σ
  | 0 => s0
  | n + 1 => (runStrategy s0 kinds δ F σs w n).transitionStrategy kinds δ F σs (w n)

@[simp] lemma runStrategy_zero (s0 : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (w : ωSequence Symbol) :
    runStrategy s0 kinds δ F σs w 0 = s0 := rfl

@[simp] lemma runStrategy_succ (s0 : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    runStrategy s0 kinds δ F σs w (n + 1) =
      (runStrategy s0 kinds δ F σs w n).transitionStrategy kinds δ F σs (w n) := rfl

/-- All merged ranks, in tuple order. -/
def allRanks (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.merged kinds δ F i x).map (·.r)).flatten

/-- Executable family transition: relocation, prune, signal dispatch, merge
    and dense global rerank.  The successor store is the union of the current
    deferred sets (`emptyStoreRule`). -/
def transition (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) :
    FamStateE Q σ where
  poolSize := (s.allRanks kinds δ F x).length
  comps := fun i =>
    (s.merged kinds δ F i x).map
      (fun e => ⟨e.s, rankShift (s.allRanks kinds δ F x) e.r⟩)
  store := Finset.univ.biUnion fun i => (s.relocStore kinds δ F i x).2.1

/-- Executable family initial state. -/
def init (start : Finset Q) (σ : SetupE Q) : FamStateE Q σ where
  poolSize := σ.m
  comps := fun i => [⟨start ∩ σ.prtE i, i.val⟩]
  store := ∅

/-- Iterated family transition. -/
def run (s0 : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) :
    ℕ → FamStateE Q σ
  | 0 => s0
  | n + 1 => (run s0 kinds δ F w n).transition kinds δ F (w n)

@[simp] lemma runZero (s0 : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) :
    run s0 kinds δ F w 0 = s0 := rfl

@[simp] lemma runSucc (s0 : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol)
    (n : ℕ) :
    run s0 kinds δ F w (n + 1)
      = (run s0 kinds δ F w n).transition kinds δ F (w n) := rfl

omit [Fintype Q] in
/-- With an empty store the relocation wall is just the union of wrong
states. -/
lemma wall_of_store_empty (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol)
    (hstore : s.store = ∅) :
    s.wall kinds δ F x = Finset.univ.biUnion fun i => s.wi kinds δ F i x := by
  ext q
  simp [FamStateE.wall, hstore, imageE]

omit [Fintype Q] in
/-- The deterministic rule never defers states to the store. -/
lemma relocStore_deferred_empty_of_det (s : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (i : Fin σ.m) (x : Symbol) (h : kinds i = .deterministicRule) :
    (s.relocStore kinds δ F i x).2.1 = ∅ := by
  simp [FamStateE.relocStore, h]

omit [Fintype Q] in
/-- The standard rule never defers states to the store. -/
lemma relocStore_deferred_empty_of_std (s : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (i : Fin σ.m) (x : Symbol) (h : kinds i = .standardRule) :
    (s.relocStore kinds δ F i x).2.1 = ∅ := by
  simp [FamStateE.relocStore, h]

/-- A transition with no deferred sets has an empty store. -/
lemma transition_store_eq_empty_of_deferred (s : FamStateE Q σ)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (x : Symbol) (hdefer : ∀ i, (s.relocStore kinds δ F i x).2.1 = ∅) :
    (s.transition kinds δ F x).store = ∅ := by
  ext q
  simp [FamStateE.transition, hdefer]

/-- An all-deterministic run from an empty store keeps the store empty. -/
lemma run_store_empty_of_det {s0 : FamStateE Q σ} (hs0 : s0.store = ∅)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (hdet : ∀ i, kinds i = .deterministicRule) (w : ωSequence Symbol) :
    ∀ n, (run s0 kinds δ F w n).store = ∅ := by
  intro n
  induction n with
  | zero => simpa [FamStateE.runZero] using hs0
  | succ n ih =>
      rw [FamStateE.runSucc]
      exact transition_store_eq_empty_of_deferred _ _ _ _ _
        (fun i => relocStore_deferred_empty_of_det _ _ _ _ _ _ (hdet i))

/-- An all-standard run from an empty store keeps the store empty. -/
lemma run_store_empty_of_std {s0 : FamStateE Q σ} (hs0 : s0.store = ∅)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (hstd : ∀ i, kinds i = .standardRule) (w : ωSequence Symbol) :
    ∀ n, (run s0 kinds δ F w n).store = ∅ := by
  intro n
  induction n with
  | zero => simpa [FamStateE.runZero] using hs0
  | succ n ih =>
      rw [FamStateE.runSucc]
      exact transition_store_eq_empty_of_deferred _ _ _ _ _
        (fun i => relocStore_deferred_empty_of_std _ _ _ _ _ _ (hstd i))

/-- Priority sequence of the executable family run. -/
def prioSeq (s0 : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol)
    (n : ℕ) : ℕ :=
  (run s0 kinds δ F w n).prio kinds δ F (w n)

/-- Pointwise correspondence between an abstract tuple and an executable slice:
same length, sets and rank values. -/
structure SliceCorr {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q) : Prop where
  length_eq : c.arity = ps.length
  sets_eq : ∀ j : Fin ps.length,
    (↑(ps.get j).s : Set Q) = c.sets (Fin.cast length_eq.symm j)
  rank_eq : ∀ j : Fin ps.length,
    (ps.get j).r = (c.rank (Fin.cast length_eq.symm j)).val

/-- Correspondence between an abstract raw family state and an executable
family state over the same executable setup. -/
structure Corr [DecidableEq Q] (σ : SetupE Q)
    (s : RawState Q σ.toSetup) (sE : FamStateE Q σ) : Prop where
  pool_eq : s.poolSize = sE.poolSize
  stepPool_eq : s.stepPool = sE.stepPool
  comps : ∀ i : Fin σ.m, SliceCorr (s.comps i) (sE.comps i)
  store_eq : s.store = (↑sE.store : Set Q)

omit [Fintype Q] in
/-- The executable left union corresponds to the abstract tuple left union. -/
lemma coe_sliceLeftUnion {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (j : Fin ps.length) :
    (↑(sliceLeftUnion ps j.val) : Set Q) =
      c.leftUnion (Fin.cast h.length_eq.symm j) := by
  ext q
  simp only [sliceLeftUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, MComponent.leftUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk, hq⟩
    refine ⟨⟨Fin.cast h.length_eq.symm k, ?_⟩, ?_⟩
    · simpa using hk
    · rw [← h.sets_eq k]
      exact hq
  · rintro ⟨⟨k, hk⟩, hq⟩
    let kE : Fin ps.length := Fin.cast h.length_eq k
    refine ⟨kE, ?_, ?_⟩
    · rw [Fin.val_cast]
      simpa using hk
    · change q ∈ (↑(List.get ps kE).s : Set Q)
      rw [h.sets_eq kE]
      have hcast : Fin.cast h.length_eq.symm kE = k := by
        apply Fin.ext
        rfl
      rw [hcast]
      exact hq

omit [Fintype Q] in
/-- Executable reduced successors agree with the abstract operation. -/
lemma coe_reducedSuccAt {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (j : Fin ps.length) (x : Symbol) :
    (↑(reducedSuccAt δ ps j x) : Set Q) =
      c.reducedSucc nba (Fin.cast h.length_eq.symm j) x := by
  unfold reducedSuccAt MComponent.reducedSucc
  rw [Finset.coe_sdiff, coe_imageE δ hδ (ps.get j).s x,
    coe_imageE δ hδ (sliceLeftUnion ps j.val) x, coe_sliceLeftUnion c ps h j,
    h.sets_eq j]

omit [Fintype Q] in
/-- The executable deterministic step slice corresponds to the abstract
deterministic component step. -/
lemma detStepSlice_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize poolSize' off : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (x : Symbol) (hle : poolSize + off + c.arity ≤ poolSize') :
    SliceCorr (deterministicComponentRule.step nba c x off poolSize' hle)
      (List.ofFn fun j : Fin ps.length =>
        (⟨reducedSuccAt δ ps j x, (ps.get j).r⟩ : EEntry Q)) := by
  let ps' : ESlice Q := List.ofFn fun j : Fin ps.length =>
    (⟨reducedSuccAt δ ps j x, (ps.get j).r⟩ : EEntry Q)
  change SliceCorr (deterministicComponentRule.step nba c x off poolSize' hle) ps'
  have hlen : (deterministicComponentRule.step nba c x off poolSize' hle).arity = ps'.length := by
    simp [ps', deterministicComponentRule, h.length_eq]
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hj : (j : ℕ) < ps.length := by simpa [ps'] using j.isLt
    let jp : Fin ps.length := ⟨j, hj⟩
    have hget : ps'.get j = (⟨reducedSuccAt δ ps jp x, (ps.get jp).r⟩ : EEntry Q) := by
      simp [ps', jp]
    change (↑(ps'.get j).s : Set Q) = _
    rw [hget]
    have hidx : (Fin.cast h.length_eq.symm jp : Fin c.arity) =
        (Fin.cast hlen.symm j : Fin (deterministicComponentRule.step
          nba c x off poolSize' hle).arity) := Fin.ext rfl
    change (↑(reducedSuccAt δ ps jp x) : Set Q) =
      (deterministicComponentRule.step nba c x off poolSize' hle).sets
        (Fin.cast h.length_eq.symm jp)
    exact coe_reducedSuccAt δ hδ c ps h jp x
  · intro j
    have hj : (j : ℕ) < ps.length := by simpa [ps'] using j.isLt
    let jp : Fin ps.length := ⟨j, hj⟩
    have hget : ps'.get j = (⟨reducedSuccAt δ ps jp x, (ps.get jp).r⟩ : EEntry Q) := by
      simp [ps', jp]
    change (ps'.get j).r = _
    rw [hget]
    change (ps.get jp).r =
      ((deterministicComponentRule.step nba c x off poolSize' hle).rank
        (Fin.cast h.length_eq.symm jp)).val
    rw [h.rank_eq jp]
    simp [deterministicComponentRule]

omit [Fintype Q] in
/-- Executable standard relocation corresponds to the abstract one. -/
lemma standardRelocateSlice_corr {poolSize poolSize' freshRank : ℕ}
    (c : MComponent Q poolSize) (ps : ESlice Q) (h : SliceCorr c ps)
    (wrongE : Finset Q) (wrongS : Set Q) (incomingE : Finset Q)
    (incomingS : Set Q)
    (hwrong : (↑wrongE : Set Q) = wrongS)
    (hincoming : (↑incomingE : Set Q) = incomingS)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incomingS c.Qt) :
    SliceCorr (standardRelocate c wrongS incomingS freshRank poolSize'
      hfresh hle hpoolFresh hin)
      (ps.map (fun e => (⟨e.s \ wrongE, e.r⟩ : EEntry Q))
        ++ [(⟨incomingE, freshRank⟩ : EEntry Q)]) := by
  let out : ESlice Q :=
    ps.map (fun e => (⟨e.s \ wrongE, e.r⟩ : EEntry Q))
      ++ [(⟨incomingE, freshRank⟩ : EEntry Q)]
  change SliceCorr (standardRelocate c wrongS incomingS freshRank poolSize'
    hfresh hle hpoolFresh hin) out
  have hlen : (standardRelocate c wrongS incomingS freshRank poolSize'
      hfresh hle hpoolFresh hin).arity = out.length := by
    simp [out, standardRelocate, h.length_eq]
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hjlt : (j : ℕ) < ps.length + 1 := by
      simpa [out] using j.isLt
    by_cases hlast : (j : ℕ) = ps.length
    · have hout : out.get j = (⟨incomingE, freshRank⟩ : EEntry Q) := by
        dsimp only [out]
        rw [List.get_eq_getElem]
        rw [List.getElem_append_right (by simp [hlast])]
        simp [hlast]
      change (↑(out.get j).s : Set Q) =
        (standardRelocate c wrongS incomingS freshRank poolSize'
          hfresh hle hpoolFresh hin).sets (Fin.cast hlen.symm j)
      have hidx : (Fin.cast hlen.symm j : Fin
          (standardRelocate c wrongS incomingS freshRank poolSize'
            hfresh hle hpoolFresh hin).arity) = Fin.last c.arity := by
        apply Fin.ext
        rw [Fin.val_cast, hlast]
        exact h.length_eq.symm
      rw [hidx, standardRelocate_sets_last, hout]
      exact hincoming
    · have hjlt' : (j : ℕ) < ps.length := by omega
      let jp : Fin ps.length := ⟨j, hjlt'⟩
      have hout : out.get j =
          (⟨(ps.get jp).s \ wrongE, (ps.get jp).r⟩ : EEntry Q) := by
        dsimp only [out]
        rw [List.get_eq_getElem, List.getElem_append_left (by simp [hjlt'])]
        rw [List.getElem_map]
        simp [jp]
      change (↑(out.get j).s : Set Q) =
        (standardRelocate c wrongS incomingS freshRank poolSize'
          hfresh hle hpoolFresh hin).sets (Fin.cast hlen.symm j)
      have hidx : (Fin.cast hlen.symm j : Fin
          (standardRelocate c wrongS incomingS freshRank poolSize'
            hfresh hle hpoolFresh hin).arity) = Fin.castSucc (Fin.cast h.length_eq.symm jp) := by
        apply Fin.ext
        simp [out, jp]
      rw [hidx, standardRelocate_sets_castSucc, hout]
      simp only [Finset.coe_sdiff, h.sets_eq jp, hwrong]
  · intro j
    have hjlt : (j : ℕ) < ps.length + 1 := by
      simpa [out] using j.isLt
    by_cases hlast : (j : ℕ) = ps.length
    · have hout : out.get j = (⟨incomingE, freshRank⟩ : EEntry Q) := by
        dsimp only [out]
        rw [List.get_eq_getElem]
        rw [List.getElem_append_right (by simp [hlast])]
        simp [hlast]
      change (out.get j).r =
        ((standardRelocate c wrongS incomingS freshRank poolSize'
          hfresh hle hpoolFresh hin).rank (Fin.cast hlen.symm j)).val
      have hidx : (Fin.cast hlen.symm j : Fin
          (standardRelocate c wrongS incomingS freshRank poolSize'
            hfresh hle hpoolFresh hin).arity) = Fin.last c.arity := by
        apply Fin.ext
        rw [Fin.val_cast, hlast]
        exact h.length_eq.symm
      rw [hidx, hout]
      simp [standardRelocate]
    · have hjlt' : (j : ℕ) < ps.length := by omega
      let jp : Fin ps.length := ⟨j, hjlt'⟩
      have hout : out.get j =
          (⟨(ps.get jp).s \ wrongE, (ps.get jp).r⟩ : EEntry Q) := by
        dsimp only [out]
        rw [List.get_eq_getElem, List.getElem_append_left (by simp [hjlt'])]
        rw [List.getElem_map]
        simp [jp]
      change (out.get j).r =
        ((standardRelocate c wrongS incomingS freshRank poolSize'
          hfresh hle hpoolFresh hin).rank (Fin.cast hlen.symm j)).val
      have hidx : (Fin.cast hlen.symm j : Fin
          (standardRelocate c wrongS incomingS freshRank poolSize'
            hfresh hle hpoolFresh hin).arity) = Fin.castSucc (Fin.cast h.length_eq.symm jp) := by
        apply Fin.ext
        simp [out, jp]
      rw [hidx, hout, standardRelocate_rank_castSucc]
      change (ps.get jp).r = (c.rank (Fin.cast h.length_eq.symm jp)).val
      exact h.rank_eq jp

omit [DecidableEq Q] [Fintype Q] in
/-- Folding executable slice lengths computes the sum of those lengths. -/
lemma foldl_add_length_eq_sum (l : List (ESlice Q)) (acc : ℕ) :
    l.foldl (fun acc c => acc + c.length) acc = acc + (l.map List.length).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons c t ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      omega

omit [DecidableEq Q] [Fintype Q] in
/-- Recursive fresh-rank offsets as a finite sum of tuple arities. -/
lemma rawOffsetNatOf_eq_finSum {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) :
    ∀ (n : ℕ) (hn : n ≤ σ.m),
      rawOffsetNatOf comps n hn
        = ∑ i : Fin n, (comps ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).arity
  | 0, _ => by simp [rawOffsetNatOf]
  | n + 1, h => by
    rw [rawOffsetNatOf, rawOffsetNatOf_eq_finSum comps n (Nat.le_of_succ_le h)]
    rw [Fin.sum_univ_castSucc]
    simp

omit [Fintype Q] in
/-- Corresponding family states have equal total arity. -/
lemma totalArity_corr {σ : SetupE Q}
    {s : RawState Q σ.toSetup} {sE : FamStateE Q σ} (h : Corr σ s sE) :
    s.totalArity = sE.totalArity := by
  rw [RawState.totalArity, RawState.rawOffsetNat]
  simp only [SetupE.toSetup_m]
  rw [rawOffsetNatOf_eq_finSum s.comps σ.m le_rfl]
  unfold FamStateE.totalArity
  rw [foldl_add_length_eq_sum]
  simp only [Nat.zero_add, List.map_ofFn, List.sum_ofFn, SetupE.toSetup_m]
  exact Finset.sum_congr rfl fun i _ => (h.comps i).length_eq

omit [DecidableEq Q] [Fintype Q] in
/-- Taking a prefix of `List.ofFn` is the `ofFn` over the restricted index type. -/
lemma take_ofFn {α : Type*} {n m : ℕ} (hm : m ≤ n) (f : Fin n → α) :
    (List.ofFn f).take m =
      List.ofFn fun j : Fin m => f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hm]
  · intro k h1 h2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]

omit [Fintype Q] in
/-- Executable and abstract tuple-local fresh-rank offsets agree. -/
lemma offset_corr {σ : SetupE Q} {s : RawState Q σ.toSetup} {sE : FamStateE Q σ}
    (h : Corr σ s sE) (i : Fin σ.m) :
    s.offset i = ((List.ofFn sE.comps).take i.val).foldl
      (fun acc c => acc + c.length) 0 := by
  simp only [RawState.offset, RawState.rawOffsetNat]
  rw [rawOffsetNatOf_eq_finSum s.comps i.val (Nat.le_of_lt i.isLt),
    take_ofFn (Nat.le_of_lt i.isLt) sE.comps, foldl_add_length_eq_sum]
  simp only [Nat.zero_add, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  exact (h.comps ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩).length_eq

omit [Fintype Q] in
/-- The executable slice union corresponds to the abstract tuple's tracked set. -/
lemma coe_sliceUnion {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) :
    (↑(sliceUnion ps) : Set Q) = c.Qt := by
  ext q
  simp only [sliceUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
    true_and, MComponent.Qt, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hq⟩
    refine ⟨Fin.cast h.length_eq.symm j, ?_⟩
    rw [← h.sets_eq j]
    exact hq
  · rintro ⟨k, hq⟩
    let kE : Fin ps.length := Fin.cast h.length_eq k
    refine ⟨kE, ?_⟩
    change q ∈ (↑(List.get ps kE).s : Set Q)
    rw [h.sets_eq kE]
    have hcast : Fin.cast h.length_eq.symm kE = k := Fin.ext rfl
    rwa [hcast]

omit [Fintype Q] in
/-- Removing wrong states preserves the executable/abstract slice
correspondence. -/
lemma removeWrongSlice_corr {poolSize poolSize' : ℕ}
    (c : MComponent Q poolSize) (ps : ESlice Q) (h : SliceCorr c ps)
    (wrongE : Finset Q) (wrongS : Set Q)
    (hwrong : (↑wrongE : Set Q) = wrongS) (hle : poolSize ≤ poolSize') :
    SliceCorr (MComponent.removeWrong hle c wrongS)
      (ps.map fun e => (⟨e.s \ wrongE, e.r⟩ : EEntry Q)) := by
  let out : ESlice Q := ps.map fun e => (⟨e.s \ wrongE, e.r⟩ : EEntry Q)
  change SliceCorr (MComponent.removeWrong hle c wrongS) out
  have hlen : (MComponent.removeWrong hle c wrongS).arity = out.length := by
    simp [out, MComponent.removeWrong, h.length_eq]
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hj : (j : ℕ) < ps.length := by simpa [out] using j.isLt
    let jp : Fin ps.length := ⟨j, hj⟩
    have hout : out.get j = (⟨(ps.get jp).s \ wrongE, (ps.get jp).r⟩ : EEntry Q) := by
      simp [out, jp]
    change (↑(out.get j).s : Set Q) =
      (MComponent.removeWrong hle c wrongS).sets (Fin.cast hlen.symm j)
    rw [hout]
    have hidx : (Fin.cast hlen.symm j : Fin (MComponent.removeWrong hle c wrongS).arity) =
        Fin.cast h.length_eq.symm jp := Fin.ext rfl
    rw [hidx]
    simp only [MComponent.removeWrong, Finset.coe_sdiff, h.sets_eq jp, hwrong]
  · intro j
    have hj : (j : ℕ) < ps.length := by simpa [out] using j.isLt
    let jp : Fin ps.length := ⟨j, hj⟩
    have hout : out.get j = (⟨(ps.get jp).s \ wrongE, (ps.get jp).r⟩ : EEntry Q) := by
      simp [out, jp]
    change (out.get j).r =
      ((MComponent.removeWrong hle c wrongS).rank (Fin.cast hlen.symm j)).val
    rw [hout]
    have hidx : (Fin.cast hlen.symm j : Fin (MComponent.removeWrong hle c wrongS).arity) =
        Fin.cast h.length_eq.symm jp := Fin.ext rfl
    rw [hidx]
    simp only [MComponent.removeWrong, Fin.val_castLE]
    exact h.rank_eq jp

omit [Fintype Q] in
/-- The corrected accepting-breakpoint store relocation corresponds to the
executable branch, including the deferred and released sets. -/
lemma acceptingBreakpointRelocStore_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hrule : p.component.ruleOf i =
      acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q))
    (hkind : kinds i = .acceptingBreakpointRule)
    (hstore : (↑(imageE δ s.store x) : Set Q) = sAbs.stepStoreFam p nba x)
    (hstep : SliceCorr (sAbs.stepCompFam p nba x i)
      (s.stepSlice kinds δ F i x))
    (hwi : (↑(s.wi kinds δ F i x) : Set Q) = sAbs.WiFam p nba x i)
    (hsnew : (↑(s.snew kinds δ F i x) : Set Q) = sAbs.SnewFam p nba x i) :
    SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) ∧
      (↑(s.relocStore kinds δ F i x).2.1 : Set Q) =
        (sAbs.relocCompStoreFam p nba x i).2.1 ∧
      (↑(s.relocStore kinds δ F i x).2.2 : Set Q) =
        (sAbs.relocCompStoreFam p nba x i).2.2 := by
  classical
  have hsp := hcorr.stepPool_eq
  have hc := coe_sliceUnion (sAbs.stepCompFam p nba x i)
    (s.stepSlice kinds δ F i x) hstep
  have hempty : sliceUnion (s.stepSlice kinds δ F i x) = ∅ ↔
      (sAbs.stepCompFam p nba x i).Qt = ∅ := by
    constructor
    · intro h
      have h' : (↑(sliceUnion (s.stepSlice kinds δ F i x)) : Set Q) = (∅ : Set Q) := by
        simp [h]
      rw [hc] at h'
      simpa using h'
    · intro h
      have h' : (sAbs.stepCompFam p nba x i).Qt = (∅ : Set Q) := h
      rw [← hc] at h'
      simpa using h'
  simp only [RawState.relocCompFam, RawState.relocCompStoreFam, hrule,
    acceptingBreakpointComponentRule, FamStateE.reloc, FamStateE.relocStore,
    hkind]
  by_cases h : sliceUnion (s.stepSlice kinds δ F i x) = ∅
  · have hQt : (sAbs.stepCompFam p nba x i).Qt = ∅ := hempty.mp h
    simp only [acceptingBreakpointRelocateStore, h, hQt, ↓reduceIte, dite_true]
    have hfresh : s.stepPool + (i : ℕ) < sAbs.stepPool + σ.toSetup.m := by
      change s.stepPool + (i : ℕ) < sAbs.stepPool + σ.m
      omega
    have hle : sAbs.stepPool ≤ sAbs.stepPool + σ.toSetup.m := by
      change sAbs.stepPool ≤ sAbs.stepPool + σ.m
      omega
    have hpoolFresh : sAbs.stepPool ≤ s.stepPool + (i : ℕ) := by omega
    have hrank : s.stepPool + (i : ℕ) = sAbs.stepPool + (i : ℕ) := by omega
    rw [hrank]
    refine ⟨?_, ?_, ?_⟩
    · apply standardRelocateSlice_corr
        (c := sAbs.stepCompFam p nba x i)
        (ps := s.stepSlice kinds δ F i x)
        (poolSize' := sAbs.stepPool + σ.toSetup.m)
        (freshRank := sAbs.stepPool + (i : ℕ))
        hstep
        (wrongE := s.wi kinds δ F i x)
        (wrongS := sAbs.WiFam p nba x i)
        (incomingE := s.snew kinds δ F i x ∪
          (imageE δ s.store x ∩ σ.prtE i))
        (incomingS := sAbs.SnewFam p nba x i ∪
          (sAbs.stepStoreFam p nba x ∩ σ.toSetup.prt i))
        (hwrong := hwi)
        (hincoming := by
          simp only [Finset.coe_union, Finset.coe_inter, hsnew, hstore,
            SetupE.toSetup_prt])
        (hfresh := by omega) (hle := hle) (hpoolFresh := by omega)
        (hin := by rw [hQt]; exact Set.disjoint_empty _)
    · simp
    · simp only [Finset.coe_inter, hstore]
  · have hQt : (sAbs.stepCompFam p nba x i).Qt ≠ ∅ := fun hq => h (hempty.mpr hq)
    simp only [acceptingBreakpointRelocateStore, h, hQt, ↓reduceIte, dite_false]
    have hle : sAbs.stepPool ≤ sAbs.stepPool + σ.toSetup.m := by
      change sAbs.stepPool ≤ sAbs.stepPool + σ.m
      omega
    refine ⟨?_, ?_, ?_⟩
    · exact removeWrongSlice_corr _ _ hstep _ _ hwi hle
    · simp only [Finset.coe_union, hwi, hsnew]
    · simp

omit [Fintype Q] in
/-- Generic standard relocation correspondence, including the store sets. -/
lemma stdRelocStore_corr_gen {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hrule : p.component.ruleOf i = standardComponentRule)
    (hkind : kinds i = .standardRule)
    (hstep : SliceCorr (sAbs.stepCompFam p nba x i)
      (s.stepSlice kinds δ F i x))
    (hwi : (↑(s.wi kinds δ F i x) : Set Q) = sAbs.WiFam p nba x i)
    (hsnew : (↑(s.snew kinds δ F i x) : Set Q) = sAbs.SnewFam p nba x i) :
    SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) ∧
      (↑(s.relocStore kinds δ F i x).2.1 : Set Q) =
        (sAbs.relocCompStoreFam p nba x i).2.1 ∧
      (↑(s.relocStore kinds δ F i x).2.2 : Set Q) =
        (sAbs.relocCompStoreFam p nba x i).2.2 := by
  classical
  have hsp := hcorr.stepPool_eq
  simp only [RawState.relocCompFam, RawState.relocCompStoreFam, hrule,
    standardComponentRule, FamStateE.reloc, FamStateE.relocStore, hkind]
  have hfresh : sAbs.stepPool + (i : ℕ) < sAbs.stepPool + σ.toSetup.m := by
    change sAbs.stepPool + (i : ℕ) < sAbs.stepPool + σ.m
    omega
  have hle : sAbs.stepPool ≤ sAbs.stepPool + σ.toSetup.m := by
    change sAbs.stepPool ≤ sAbs.stepPool + σ.m
    omega
  have hrank : s.stepPool + (i : ℕ) = sAbs.stepPool + (i : ℕ) := by omega
  rw [hrank]
  refine ⟨?_, ?_, ?_⟩
  · apply standardRelocateSlice_corr
      (c := sAbs.stepCompFam p nba x i)
      (ps := s.stepSlice kinds δ F i x)
      (poolSize' := sAbs.stepPool + σ.toSetup.m)
      (freshRank := sAbs.stepPool + (i : ℕ))
      hstep
      (wrongE := s.wi kinds δ F i x) (wrongS := sAbs.WiFam p nba x i)
      (incomingE := s.snew kinds δ F i x)
      (incomingS := sAbs.SnewFam p nba x i)
      (hwrong := hwi) (hincoming := hsnew)
      (hfresh := hfresh) (hle := hle) (hpoolFresh := by omega)
      (hin := by
        unfold RawState.SnewFam
        exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq'))
  · simp
  · simp

omit [Fintype Q] in
/-- Generic deterministic relocation correspondence, including the store
sets. -/
lemma detRelocStore_corr_gen {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hrule : p.component.ruleOf i = deterministicComponentRule)
    (hkind : kinds i = .deterministicRule)
    (hstep : SliceCorr (sAbs.stepCompFam p nba x i)
      (s.stepSlice kinds δ F i x))
    (hwi : (↑(s.wi kinds δ F i x) : Set Q) = sAbs.WiFam p nba x i)
    (hsnew : (↑(s.snew kinds δ F i x) : Set Q) = sAbs.SnewFam p nba x i) :
    SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) ∧
      (↑(s.relocStore kinds δ F i x).2.1 : Set Q) =
        (sAbs.relocCompStoreFam p nba x i).2.1 ∧
      (↑(s.relocStore kinds δ F i x).2.2 : Set Q) =
        (sAbs.relocCompStoreFam p nba x i).2.2 := by
  classical
  have hsp := hcorr.stepPool_eq
  simp only [RawState.relocCompFam, RawState.relocCompStoreFam, hrule,
    deterministicComponentRule, FamStateE.reloc, FamStateE.relocStore, hkind]
  have hfresh : sAbs.stepPool + (i : ℕ) < sAbs.stepPool + σ.toSetup.m := by
    change sAbs.stepPool + (i : ℕ) < sAbs.stepPool + σ.m
    omega
  have hle : sAbs.stepPool ≤ sAbs.stepPool + σ.toSetup.m := by
    change sAbs.stepPool ≤ sAbs.stepPool + σ.m
    omega
  have hrank : s.stepPool + (i : ℕ) = sAbs.stepPool + (i : ℕ) := by omega
  rw [hrank]
  refine ⟨?_, ?_, ?_⟩
  · apply standardRelocateSlice_corr
      (c := sAbs.stepCompFam p nba x i)
      (ps := s.stepSlice kinds δ F i x)
      (poolSize' := sAbs.stepPool + σ.toSetup.m)
      (freshRank := sAbs.stepPool + (i : ℕ))
      hstep
      (wrongE := s.wi kinds δ F i x) (wrongS := sAbs.WiFam p nba x i)
      (incomingE := s.snew kinds δ F i x)
      (incomingS := sAbs.SnewFam p nba x i)
      (hwrong := hwi) (hincoming := hsnew)
      (hfresh := hfresh) (hle := hle) (hpoolFresh := by omega)
      (hin := by
        unfold RawState.SnewFam
        exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq'))
  · simp
  · simp

omit [DecidableEq Q] [Fintype Q] in
/-- A corresponding slice maps to the abstract tuple's pre-slice. -/
lemma map_toPre_eq {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) : ps.map toPre = c.toPreSlice := by
  apply List.ext_getElem
  · simp [h.length_eq]
  · intro j hj1 hj2
    have hj : (j : ℕ) < c.arity := by
      simpa [h.length_eq] using hj1
    have hjp : j < ps.length := by simpa using hj1
    have hget : ps[j] = ps.get ⟨j, hjp⟩ := rfl
    have hgetA : c.toPreSlice[j] = (⟨c.sets ⟨j, hj⟩, (c.rank ⟨j, hj⟩).val⟩ : PreEntry Q) := by
      simp [MComponent.toPreSlice]
    rw [List.getElem_map, hgetA]
    change (⟨(ps.get ⟨j, hjp⟩).s, (ps.get ⟨j, hjp⟩).r⟩ : PreEntry Q) = _
    rw [h.sets_eq ⟨j, hjp⟩, h.rank_eq ⟨j, hjp⟩]
    congr 1

omit [Fintype Q] in
/-- Removing the executable responsibility set corresponds to removing the
abstract tuple responsibility. -/
lemma coe_wrongSet {poolSize : ℕ} (σ : SetupE Q) (c : MComponent Q poolSize)
    (ps : ESlice Q) (h : SliceCorr c ps) (i : Fin σ.m) :
    (↑(sliceUnion ps \ σ.prtE i) : Set Q) = c.Qt \ σ.toSetup.prt i := by
  rw [Finset.coe_sdiff, coe_sliceUnion c ps h]
  rfl

omit [Fintype Q] in
/-- A finite union of corresponding wrong-state sets corresponds to the
abstract relocation wall. -/
lemma coe_wallUnion (σ : SetupE Q) (wiE : Fin σ.m → Finset Q)
    (wiS : Fin σ.m → Set Q) (h : ∀ i, (↑(wiE i) : Set Q) = wiS i) :
    (↑(Finset.univ.biUnion wiE) : Set Q) = ⋃ i, wiS i := by
  ext q
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [← h i]; exact hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by
      change q ∈ (↑(wiE i) : Set Q)
      rw [h i]
      exact hi⟩

omit [Fintype Q] in
/-- The fresh incoming set is the wall/ responsibility intersection minus the
stepped tracked set. -/
lemma coe_snew {wallE prtE stepE : Finset Q} {wallS prtS stepS : Set Q}
    (hwall : (↑wallE : Set Q) = wallS) (hprt : (↑prtE : Set Q) = prtS)
    (hstep : (↑stepE : Set Q) = stepS) :
    (↑((wallE ∩ prtE) \ stepE) : Set Q) = (wallS ∩ prtS) \ stepS := by
  rw [Finset.coe_sdiff, Finset.coe_inter, hwall, hprt, hstep]

omit [Fintype Q] in
/-- Standard relocation preserves the executable/abstract correspondence. -/
lemma stdReloc_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hstd : kinds i = .standardRule)
    (hstep : SliceCorr (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x))
    (hwi : (↑(s.wi kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
    (hsnew : (↑(s.snew kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allStdPlugin (Symbol := Symbol) σ) nba x i) :
    SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x) := by
  classical
  simp only [RawState.relocCompFam, RawState.relocCompStoreFam, allStdPlugin_ruleOf,
    hcorr.stepPool_eq]
  simp only [standardComponentRule, FamStateE.reloc, FamStateE.relocStore, hstd]
  apply standardRelocateSlice_corr
    (c := sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
    (ps := s.stepSlice kinds (fun q x => δ q x) F i x)
    (poolSize' := sAbs.stepPool + σ.toSetup.m) (freshRank := s.stepPool + (i : ℕ)) hstep
    (s.wi kinds (fun q x => δ q x) F i x) (sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
    (s.snew kinds (fun q x => δ q x) F i x)
    (sAbs.SnewFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
    (hincoming := hsnew)
    (hwrong := hwi)
    (hfresh := by
      have hsp := hcorr.stepPool_eq
      change s.stepPool + (i : ℕ) < sAbs.stepPool + σ.m
      omega)
    (hle := by
      change sAbs.stepPool ≤ sAbs.stepPool + σ.m
      omega)
    (hpoolFresh := by
      have hsp := hcorr.stepPool_eq
      change sAbs.stepPool ≤ s.stepPool + (i : ℕ)
      omega)
    (hin := by
      unfold RawState.SnewFam
      apply Set.disjoint_left.mpr
      intro q hq hq'
      exact hq.2 hq')


omit [Fintype Q] in
/-- Deterministic relocation preserves the executable/abstract correspondence. -/
lemma detReloc_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hdet : kinds i = .deterministicRule)
    (hstep : SliceCorr (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x))
    (hwi : (↑(s.wi kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
    (hsnew : (↑(s.snew kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allDetPlugin (Symbol := Symbol) σ) nba x i) :
    SliceCorr (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x) := by
  classical
  simp only [RawState.relocCompFam, RawState.relocCompStoreFam, allDetPlugin_ruleOf,
    hcorr.stepPool_eq]
  simp only [deterministicComponentRule, FamStateE.reloc, FamStateE.relocStore, hdet]
  apply standardRelocateSlice_corr
    (c := sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
    (ps := s.stepSlice kinds (fun q x => δ q x) F i x)
    (poolSize' := sAbs.stepPool + σ.toSetup.m) (freshRank := s.stepPool + (i : ℕ)) hstep
    (s.wi kinds (fun q x => δ q x) F i x) (sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
    (s.snew kinds (fun q x => δ q x) F i x)
    (sAbs.SnewFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
    (hincoming := hsnew)
    (hwrong := hwi)
    (hfresh := by
      have hsp := hcorr.stepPool_eq
      change s.stepPool + (i : ℕ) < sAbs.stepPool + σ.m
      omega)
    (hle := by
      change sAbs.stepPool ≤ sAbs.stepPool + σ.m
      omega)
    (hpoolFresh := by
      have hsp := hcorr.stepPool_eq
      change sAbs.stepPool ≤ s.stepPool + (i : ℕ)
      omega)
    (hin := by
      unfold RawState.SnewFam
      apply Set.disjoint_left.mpr
      intro q hq hq'
      exact hq.2 hq')

omit [DecidableEq Q] in
/-- Executable pruning maps to abstract pruning of a corresponding pre-slice. -/
lemma prune_slice_map_eq {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    (pruneE ps).slice.map toPre =
      (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).slice := by
  have hbridge := prune_bridge dec ps
  have hsl := congrArg PruneResult.slice hbridge
  simpa [toPruneResult, map_toPre_eq c ps h] using hsl

/-- Identity merge preserves the executable/abstract pre-slice correspondence. -/
lemma mergedIdentity_map_eq {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x)) :
    (s.merged kinds (fun q x => δ q x) F i x).map toPre =
      sAbs.mergedFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i := by
  classical
  have hpr := prune_slice_map_eq
    (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
    (s.reloc kinds (fun q x => δ q x) F i x) hreloc dec
  change (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice.map toPre =
    sAbs.mergedFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i
  by_cases hm : 0 < (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice.length
  · have hmAbs : 0 < (sAbs.pruneCompFam
        (allDetPlugin (Symbol := Symbol) σ) nba x dec i).slice.length := by
      have hlen := congrArg List.length hpr
      have hm' : 0 < (List.map toPre
          (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice).length := by
        simpa using hm
      rw [hlen] at hm'
      exact hm'
    rw [RawState.mergedPosFam sAbs (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i hmAbs,
      MacroState.identityMergeStrategy_mergeSlice _ _ _ hmAbs]
    exact hpr
  · have hnil : (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice = [] :=
      List.length_eq_zero_iff.mp (by omega)
    have hmAbs : ¬ 0 < (sAbs.pruneCompFam
        (allDetPlugin (Symbol := Symbol) σ) nba x dec i).slice.length := by
      intro hpos
      have hnilAbs : (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).slice = [] := by
        have hlen := congrArg List.length hpr
        rw [hnil] at hlen
        exact List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      change 0 < (LeanNbadet.Determinize.prune
        (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
        (dec := dec)).slice.length at hpos
      rw [hnilAbs] at hpos
      simp at hpos
    rw [RawState.mergedNegFam sAbs (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i hmAbs]
    simp [hnil]

/-- The executable merged rank pool equals the abstract pooled rank list. -/
lemma allRanks_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x)) :
    s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) := by
  classical
  unfold FamStateE.allRanks RawState.allRanksFam
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  have hm := mergedIdentity_map_eq δ s sAbs F kinds i x dec (hreloc i)
  have hr := congrArg (List.map PreEntry.r) hm
  have hcomp : (PreEntry.r ∘ toPre) = (fun e : EEntry Q => e.r) := by
    funext e
    rfl
  simpa only [List.map_map, hcomp] using hr

/-- The final reranked executable slice corresponds to the abstract final
component. -/
lemma finalComp_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmerged : (s.merged kinds (fun q x => δ q x) F i x).map toPre =
      sAbs.mergedFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i)
    (hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q)) :
    SliceCorr (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) := by
  classical
  let pm := s.merged kinds (fun q x => δ q x) F i x
  let pa := sAbs.mergedFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
    (identityMergeStrategy Q) i
  let pf : ESlice Q := pm.map fun e =>
    (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)
  change SliceCorr (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
    (identityMergeStrategy Q) i) pf
  have hmerged' : pm.map toPre = pa := by simpa [pm, pa] using hmerged
  have hlenpa : pa.length = pm.length := by
    simpa only [List.length_map] using (congrArg List.length hmerged').symm
  have hlen : (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i).arity = pf.length := by
    change pa.length = pf.length
    simp only [pf, List.length_map]
    exact hlenpa
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hjp : (j : ℕ) < pm.length := by simpa [pf] using j.isLt
    have hjpa : (j : ℕ) < pa.length := by
      rw [hlenpa]
      exact hjp
    let jp : Fin pm.length := ⟨j, hjp⟩
    let jpa : Fin pa.length := ⟨j, hjpa⟩
    have hidx : (Fin.cast hlen.symm j : Fin
        (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hset : (↑(pm.get jp).s : Set Q) = (pa.get jpa).s := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.s hget
    change (↑(pf.get j).s : Set Q) = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change (↑(pm.get jp).s : Set Q) =
      ((sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i).sets jpa)
    change (↑(pm.get jp).s : Set Q) = (pa.get jpa).s
    exact hset
  · intro j
    have hjp : (j : ℕ) < pm.length := by simpa [pf] using j.isLt
    have hjpa : (j : ℕ) < pa.length := by
      rw [hlenpa]
      exact hjp
    let jp : Fin pm.length := ⟨j, hjp⟩
    let jpa : Fin pa.length := ⟨j, hjpa⟩
    have hidx : (Fin.cast hlen.symm j : Fin
        (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hraw : (pm.get jp).r = (pa.get jpa).r := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.r hget
    change (pf.get j).r = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change rankShift (s.allRanks kinds (fun q x => δ q x) F x) (pm.get jp).r =
      ((sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i).rank jpa).val
    change rankShift (s.allRanks kinds (fun q x => δ q x) F x) (pm.get jp).r =
      rankShift (sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q)) (pa.get jpa).r
    rw [hranks, hraw]

/-- The successor step pools agree once final slices correspond. -/
lemma detStepPool_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q))
    (hcomps : ∀ i : Fin σ.toSetup.m, SliceCorr
      (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q))) :
    (sAbs.finalStepFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q)).stepPool =
      (s.transition kinds (fun q x => δ q x) F x).stepPool := by
  classical
  simp only [RawState.finalStepFam, FamStateE.transition, FamStateE.stepPool,
    FamStateE.totalArity, SetupE.toSetup_m]
  have hAlen : (sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q)).length =
      (s.allRanks kinds (fun q x => δ q x) F x).length := by
    rw [hranks]
  nth_rewrite 1 [hAlen]
  change (s.allRanks kinds (fun q x => δ q x) F x).length +
      rawOffsetNatOf (fun i : Fin σ.toSetup.m =>
        sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i) σ.toSetup.m _ =
    (s.allRanks kinds (fun q x => δ q x) F x).length +
      List.foldl (fun acc c => acc + List.length c) 0
        (List.ofFn fun i : Fin σ.toSetup.m =>
          List.map (fun e =>
            (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q))
            (s.merged kinds (fun q x => δ q x) F i x))
  rw [rawOffsetNatOf_eq_finSum, foldl_add_length_eq_sum]
  simp only [Nat.zero_add, List.map_ofFn, List.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hcomps i).length_eq

/-- A full deterministic executable transition preserves the abstract
correspondence.  The successor `stepPool` equality is kept explicit; the
remaining components are derived from the slice bridges. -/
theorem detTransition_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hdet : ∀ i, kinds i = .deterministicRule)
    (hstep : ∀ i, SliceCorr
      (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x))
    (hwi : ∀ i, (↑(s.wi kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
    (hsnew : ∀ i, (↑(s.snew kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allDetPlugin (Symbol := Symbol) σ) nba x i) :
    Corr σ (sAbs.finalStepFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q))
      (s.transition kinds (fun q x => δ q x) F x) := by
  classical
  have hreloc : ∀ i, SliceCorr
      (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x) :=
    fun i => detReloc_corr δ s sAbs hcorr F kinds i x (hdet i) (hstep i) (hwi i) (hsnew i)
  have hmerged : ∀ i,
      (s.merged kinds (fun q x => δ q x) F i x).map toPre =
        sAbs.mergedFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i :=
    fun i => mergedIdentity_map_eq δ s sAbs F kinds i x dec (hreloc i)
  have hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) :=
    allRanks_corr δ s sAbs F kinds x dec hreloc
  have hcomps : ∀ i, SliceCorr
      (sAbs.finalCompCFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) :=
    fun i => finalComp_corr δ s sAbs F kinds i x dec (hmerged i) hranks
  have hsp := detStepPool_corr δ s sAbs F kinds x dec hranks hcomps
  refine ⟨?_, hsp, ?_, ?_⟩
  · change (sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q)).length =
      (s.allRanks kinds (fun q x => δ q x) F x).length
    rw [hranks]
  · intro i
    exact hcomps i
  · have hempty := RawState.storeEmptyFinalStepFamOfNoDeferral
      (allDetPlugin (Symbol := Symbol) σ) nba
      (fun i => Or.inr (allDetPlugin_ruleOf σ i))
      (allDetPlugin_store σ) sAbs x dec (identityMergeStrategy Q)
    rw [hempty]
    have hdefer : ∀ i, (s.relocStore kinds (fun q x => δ q x) F i x).2.1 = ∅ := by
      intro i
      simp [FamStateE.relocStore, hdet i]
    simp [FamStateE.transition, hdefer]

/-- Standard identity merge preserves the executable/abstract pre-slice correspondence. -/
lemma mergedIdentity_map_eq_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x)) :
    (s.merged kinds (fun q x => δ q x) F i x).map toPre =
      sAbs.mergedFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i := by
  classical
  have hpr := prune_slice_map_eq
    (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
    (s.reloc kinds (fun q x => δ q x) F i x) hreloc dec
  change (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice.map toPre =
    sAbs.mergedFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i
  by_cases hm : 0 < (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice.length
  · have hmAbs : 0 < (sAbs.pruneCompFam
        (allStdPlugin (Symbol := Symbol) σ) nba x dec i).slice.length := by
      have hlen := congrArg List.length hpr
      have hm' : 0 < (List.map toPre
          (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice).length := by
        simpa using hm
      rw [hlen] at hm'
      exact hm'
    rw [RawState.mergedPosFam sAbs (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i hmAbs,
      MacroState.identityMergeStrategy_mergeSlice _ _ _ hmAbs]
    exact hpr
  · have hnil : (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice = [] :=
      List.length_eq_zero_iff.mp (by omega)
    have hmAbs : ¬ 0 < (sAbs.pruneCompFam
        (allStdPlugin (Symbol := Symbol) σ) nba x dec i).slice.length := by
      intro hpos
      have hnilAbs : (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).slice = [] := by
        have hlen := congrArg List.length hpr
        rw [hnil] at hlen
        exact List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      change 0 < (LeanNbadet.Determinize.prune
        (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
        (dec := dec)).slice.length at hpos
      rw [hnilAbs] at hpos
      simp at hpos
    rw [RawState.mergedNegFam sAbs (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i hmAbs]
    simp [hnil]

/-- The executable standard merged rank pool equals the abstract pooled rank list. -/
lemma allRanks_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x)) :
    s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) := by
  classical
  unfold FamStateE.allRanks RawState.allRanksFam
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  have hm := mergedIdentity_map_eq_std δ s sAbs F kinds i x dec (hreloc i)
  have hr := congrArg (List.map PreEntry.r) hm
  have hcomp : (PreEntry.r ∘ toPre) = (fun e : EEntry Q => e.r) := by
    funext e
    rfl
  simpa only [List.map_map, hcomp] using hr

/-- The final reranked standard executable slice corresponds to the abstract final
component. -/
lemma finalComp_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmerged : (s.merged kinds (fun q x => δ q x) F i x).map toPre =
      sAbs.mergedFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i)
    (hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q)) :
    SliceCorr (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) := by
  classical
  let pm := s.merged kinds (fun q x => δ q x) F i x
  let pa := sAbs.mergedFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
    (identityMergeStrategy Q) i
  let pf : ESlice Q := pm.map fun e =>
    (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)
  change SliceCorr (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
    (identityMergeStrategy Q) i) pf
  have hmerged' : pm.map toPre = pa := by simpa [pm, pa] using hmerged
  have hlenpa : pa.length = pm.length := by
    simpa only [List.length_map] using (congrArg List.length hmerged').symm
  have hlen : (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q) i).arity = pf.length := by
    change pa.length = pf.length
    simp only [pf, List.length_map]
    exact hlenpa
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hjp : (j : ℕ) < pm.length := by simpa [pf] using j.isLt
    have hjpa : (j : ℕ) < pa.length := by
      rw [hlenpa]
      exact hjp
    let jp : Fin pm.length := ⟨j, hjp⟩
    let jpa : Fin pa.length := ⟨j, hjpa⟩
    have hidx : (Fin.cast hlen.symm j : Fin
        (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hset : (↑(pm.get jp).s : Set Q) = (pa.get jpa).s := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.s hget
    change (↑(pf.get j).s : Set Q) = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change (↑(pm.get jp).s : Set Q) =
      ((sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i).sets jpa)
    change (↑(pm.get jp).s : Set Q) = (pa.get jpa).s
    exact hset
  · intro j
    have hjp : (j : ℕ) < pm.length := by simpa [pf] using j.isLt
    have hjpa : (j : ℕ) < pa.length := by
      rw [hlenpa]
      exact hjp
    let jp : Fin pm.length := ⟨j, hjp⟩
    let jpa : Fin pa.length := ⟨j, hjpa⟩
    have hidx : (Fin.cast hlen.symm j : Fin
        (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hraw : (pm.get jp).r = (pa.get jpa).r := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.r hget
    change (pf.get j).r = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change rankShift (s.allRanks kinds (fun q x => δ q x) F x) (pm.get jp).r =
      ((sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i).rank jpa).val
    change rankShift (s.allRanks kinds (fun q x => δ q x) F x) (pm.get jp).r =
      rankShift (sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q)) (pa.get jpa).r
    rw [hranks, hraw]

/-- The standard successor step pools agree once final slices correspond. -/
lemma stdStepPool_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q))
    (hcomps : ∀ i : Fin σ.toSetup.m, SliceCorr
      (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q))) :
    (sAbs.finalStepFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q)).stepPool =
      (s.transition kinds (fun q x => δ q x) F x).stepPool := by
  classical
  simp only [RawState.finalStepFam, FamStateE.transition, FamStateE.stepPool,
    FamStateE.totalArity, SetupE.toSetup_m]
  have hAlen : (sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q)).length =
      (s.allRanks kinds (fun q x => δ q x) F x).length := by
    rw [hranks]
  nth_rewrite 1 [hAlen]
  change (s.allRanks kinds (fun q x => δ q x) F x).length +
      rawOffsetNatOf (fun i : Fin σ.toSetup.m =>
        sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i) σ.toSetup.m _ =
    (s.allRanks kinds (fun q x => δ q x) F x).length +
      List.foldl (fun acc c => acc + List.length c) 0
        (List.ofFn fun i : Fin σ.toSetup.m =>
          List.map (fun e =>
            (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q))
            (s.merged kinds (fun q x => δ q x) F i x))
  rw [rawOffsetNatOf_eq_finSum, foldl_add_length_eq_sum]
  simp only [Nat.zero_add, List.map_ofFn, List.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hcomps i).length_eq


/-- A full standard executable transition preserves the abstract
correspondence.  The successor `stepPool` equality is kept explicit; the
remaining components are derived from the slice bridges. -/
theorem stdTransition_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : ∀ i, kinds i = .standardRule)
    (hstep : ∀ i, SliceCorr
      (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x))
    (hwi : ∀ i, (↑(s.wi kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
    (hsnew : ∀ i, (↑(s.snew kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allStdPlugin (Symbol := Symbol) σ) nba x i) :
    Corr σ (sAbs.finalStepFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q))
      (s.transition kinds (fun q x => δ q x) F x) := by
  classical
  have hreloc : ∀ i, SliceCorr
      (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x) :=
    fun i => stdReloc_corr δ s sAbs hcorr F kinds i x (hstd i) (hstep i) (hwi i) (hsnew i)
  have hmerged : ∀ i,
      (s.merged kinds (fun q x => δ q x) F i x).map toPre =
        sAbs.mergedFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
          (identityMergeStrategy Q) i :=
    fun i => mergedIdentity_map_eq_std δ s sAbs F kinds i x dec (hreloc i)
  have hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) :=
    allRanks_corr_std δ s sAbs F kinds x dec hreloc
  have hcomps : ∀ i, SliceCorr
      (sAbs.finalCompCFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
        (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) :=
    fun i => finalComp_corr_std δ s sAbs F kinds i x dec (hmerged i) hranks
  have hsp := stdStepPool_corr δ s sAbs F kinds x dec hranks hcomps
  refine ⟨?_, hsp, ?_, ?_⟩
  · change (sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q)).length =
      (s.allRanks kinds (fun q x => δ q x) F x).length
    rw [hranks]
  · intro i
    exact hcomps i
  · have hempty := RawState.storeEmptyFinalStepFamOfNoDeferral
      (allStdPlugin (Symbol := Symbol) σ) nba
      (fun i => Or.inl (allStdPlugin_ruleOf σ i))
      (allStdPlugin_store σ) sAbs x dec (identityMergeStrategy Q)
    rw [hempty]
    have hdefer : ∀ i, (s.relocStore kinds (fun q x => δ q x) F i x).2.1 = ∅ := by
      intro i
      simp [FamStateE.relocStore, hstd i]
    simp [FamStateE.transition, hdefer]


/-- The deterministic executable transition corresponds to the abstract
all-deterministic family transition, with all step/relocation inputs derived. -/
theorem detTransition_corr_auto {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hdet : ∀ i, kinds i = .deterministicRule) (hstore : s.store = ∅) :
    Corr σ (sAbs.finalStepFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q))
      (s.transition kinds (fun q x => δ q x) F x) := by
  classical
  have hstep : ∀ i, SliceCorr
      (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x) := by
    intro i
    have hslice : s.stepSlice kinds (fun q x => δ q x) F i x =
        List.ofFn fun j : Fin (s.comps i).length =>
          (⟨reducedSuccAt (fun q x => δ q x) (s.comps i) j x,
            (s.comps i).get j |>.r⟩ : EEntry Q) := by
      simp [FamStateE.stepSlice, hdet i]
    rw [hslice]
    have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
    exact detStepSlice_corr (fun q x => δ q x) hδ (sAbs.comps i) (s.comps i)
      (hcorr.comps i) x hle
  have hwi : ∀ i, (↑(s.wi kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have h := coe_wrongSet σ (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x) (hstep i) i
    simpa [FamStateE.wi, RawState.WiFam] using h
  have hsnew : ∀ i, (↑(s.snew kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allDetPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have hwallExec : (↑(s.wall kinds (fun q x => δ q x) F x) : Set Q) =
        ⋃ j, sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x j := by
      rw [wall_of_store_empty s kinds (fun q x => δ q x) F x hstore]
      exact coe_wallUnion σ (fun j => s.wi kinds (fun q x => δ q x) F j x)
        (fun j => sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x j) hwi
    have hwallAbs : sAbs.WallFam (allDetPlugin (Symbol := Symbol) σ) nba x =
        ⋃ j, sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x j := by
      simp [RawState.WallFam, allDetPlugin_store, emptyStoreRule]
    have hstepU := coe_sliceUnion (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x) (hstep i)
    have h := coe_snew (wallE := s.wall kinds (fun q x => δ q x) F x)
      (prtE := σ.prtE i) (stepE := sliceUnion
        (s.stepSlice kinds (fun q x => δ q x) F i x))
      (wallS := sAbs.WallFam (allDetPlugin (Symbol := Symbol) σ) nba x)
      (prtS := (σ.toSetup).prt i)
      (stepS := (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).Qt)
      (by rw [hwallExec, hwallAbs]) (by rfl) hstepU
    simpa [FamStateE.snew, RawState.SnewFam] using h
  exact detTransition_corr (fun q x => δ q x) s sAbs hcorr F kinds x dec hdet
    hstep hwi hsnew

/-- Executable red ranks agree with the abstract all-deterministic red set. -/
lemma red_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.red kinds (fun q x => δ q x) F x} =
      sAbs.redFam (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  ext r
  simp only [FamStateE.red, List.mem_flatten, List.mem_ofFn, RawState.redFam,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    have hmap : (s.reloc kinds (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hred : {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (((allDetPlugin (Symbol := Symbol) σ).component.ruleOf i).signals nba
          (sAbs.pruneCompFam (allDetPlugin (Symbol := Symbol) σ) nba x dec i)).2 := by
      have h := congrArg PruneResult.red (prune_bridge dec
        (s.reloc kinds (fun q x => δ q x) F i x))
      rw [hmap] at h
      change {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).red
      simpa [toPruneResult] using h
    exact hred ▸ hr
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have hmap : (s.reloc kinds (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hred : {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (((allDetPlugin (Symbol := Symbol) σ).component.ruleOf i).signals nba
          (sAbs.pruneCompFam (allDetPlugin (Symbol := Symbol) σ) nba x dec i)).2 := by
      have h := congrArg PruneResult.red (prune_bridge dec
        (s.reloc kinds (fun q x => δ q x) F i x))
      rw [hmap] at h
      change {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).red
      simpa [toPruneResult] using h
    rw [← hred] at hr
    exact hr

/-- Executable red ranks agree with the abstract all-standard red set. -/
lemma red_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.red kinds (fun q x => δ q x) F x} =
      sAbs.redFam (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  ext r
  simp only [FamStateE.red, List.mem_flatten, List.mem_ofFn, RawState.redFam,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    have hmap : (s.reloc kinds (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hred : {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (((allStdPlugin (Symbol := Symbol) σ).component.ruleOf i).signals nba
          (sAbs.pruneCompFam (allStdPlugin (Symbol := Symbol) σ) nba x dec i)).2 := by
      have h := congrArg PruneResult.red (prune_bridge dec
        (s.reloc kinds (fun q x => δ q x) F i x))
      rw [hmap] at h
      change {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).red
      simpa [toPruneResult] using h
    exact hred ▸ hr
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have hmap : (s.reloc kinds (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hred : {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (((allStdPlugin (Symbol := Symbol) σ).component.ruleOf i).signals nba
          (sAbs.pruneCompFam (allStdPlugin (Symbol := Symbol) σ) nba x dec i)).2 := by
      have h := congrArg PruneResult.red (prune_bridge dec
        (s.reloc kinds (fun q x => δ q x) F i x))
      rw [hmap] at h
      change {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).red
      simpa [toPruneResult] using h
    rw [← hred] at hr
    exact hr


/-- Executable deterministic green ranks agree with the abstract green set. -/
lemma green_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F x} =
      sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  ext r
  simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    have hpr := prune_slice_map_eq
      (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x) (hreloc i) dec
    obtain ⟨e, he, her⟩ := List.mem_map.mp hr
    rw [List.mem_filter] at he
    obtain ⟨hem, hne⟩ := he
    rw [decide_eq_true_eq] at hne
    let q := Classical.choose hne
    obtain ⟨hq1, hq2⟩ := Finset.mem_inter.mp (Classical.choose_spec hne)
    refine ⟨i, ?_⟩
    change ∃ e' ∈ (sAbs.pruneCompFam (allDetPlugin (Symbol := Symbol) σ) nba x dec i).slice,
      e'.r = r ∧ ∃ q ∈ e'.s, q ∈ nba.accept
    refine ⟨toPre e, ?_, ?_, q, ?_, ?_⟩
    · change toPre e ∈ (LeanNbadet.Determinize.prune
        (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
        (dec := dec)).slice
      rw [← hpr]
      exact List.mem_map.mpr ⟨e, hem, rfl⟩
    · simpa [toPre] using her
    · simpa [toPre] using hq1
    · have : q ∈ (↑F : Set Q) := hq2
      rwa [hF] at this
  · rintro ⟨i, e, he, her, q, hq, hqacc⟩
    have hpr := prune_slice_map_eq
      (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x) (hreloc i) dec
    have he' : e ∈ List.map toPre
        (pruneE (s.reloc (fun _ : Fin σ.m => RuleKind.deterministicRule)
          (fun q x => δ q x) F i x)).slice := by
      rw [hpr]
      exact he
    obtain ⟨eE, heE, heq⟩ := List.mem_map.mp he'
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    refine List.mem_map.mpr ⟨eE, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨heE, ?_⟩
      rw [decide_eq_true_eq]
      refine ⟨q, ?_⟩
      rw [Finset.mem_inter]
      constructor
      · have hq' : q ∈ (toPre eE).s := by
          rw [heq]
          exact hq
        simpa [toPre] using hq'
      · have : q ∈ nba.accept := hqacc
        rwa [← hF] at this
    · have her' : (toPre eE).r = r := by rw [heq]; exact her
      simpa [toPre] using her'

/-- Executable events equal the abstract event set. -/
lemma events_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec)
    (hred : {r : ℕ | r ∈ s.red (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.redFam (allDetPlugin (Symbol := Symbol) σ) nba x dec) :
    {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
  ext r
  simp only [FamStateE.events, List.mem_append, RawState.eventsFam, Set.mem_union,
    Set.mem_ofPred_eq]
  rw [show (r ∈ s.green (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x) ↔
      r ∈ sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec from
    Set.ext_iff.mp hgreen r]
  rw [show (r ∈ s.red (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x) ↔
      r ∈ sAbs.redFam (allDetPlugin (Symbol := Symbol) σ) nba x dec from
    Set.ext_iff.mp hred r]

/-- Executable and abstract dominating ranks agree for corresponding states. -/
lemma mK_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstepPool : s.stepPool = sAbs.stepPool)
    (hevents : {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allDetPlugin (Symbol := Symbol) σ) nba x dec) :
    s.mK (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F x =
      sAbs.mKFam (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  unfold FamStateE.mK RawState.mKFam
  by_cases h : s.events (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x = []
  · have hset : ¬ (sAbs.eventsFam (allDetPlugin (Symbol := Symbol) σ) nba x dec).Nonempty := by
      intro hc
      obtain ⟨r, hr⟩ := hc
      have : r ∈ s.events (fun _ : Fin σ.m => RuleKind.deterministicRule)
          (fun q x => δ q x) F x := (Set.ext_iff.mp hevents r).mpr hr
      rw [h] at this
      simp at this
    rw [dite_eq_right hset, h]
    simp [List.minD, hstepPool, SetupE.toSetup_m]
  · have hset : (sAbs.eventsFam (allDetPlugin (Symbol := Symbol) σ) nba x dec).Nonempty := by
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨r, (Set.ext_iff.mp hevents r).mp hr⟩
    rw [dite_eq_left hset, minD_eq_sInf_of_ne_nil h]
    rw [hevents]

/-- Executable faithful priority equals the abstract faithful priority. -/
lemma prioFaithful_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmK : s.mK (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x = sAbs.mKFam (allDetPlugin (Symbol := Symbol) σ) nba x dec)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec) :
    s.prioFaithful (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x =
      sAbs.prioFamFaithful (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
  unfold FamStateE.prioFaithful RawState.prioFamFaithful
  dsimp only
  rw [hmK]
  let k := sAbs.mKFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
  by_cases hg : k ∈ s.green (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x
  · have hg' : k ∈ sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec :=
      (Set.ext_iff.mp hgreen k).mp hg
    simp [k, hg, hg']
  · have hg' : k ∉ sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
      intro h
      exact hg ((Set.ext_iff.mp hgreen k).mpr h)
    simp [k, hg, hg']

/-- Executable standard events equal the abstract event set. -/
lemma events_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec)
    (hred : {r : ℕ | r ∈ s.red (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.redFam (allStdPlugin (Symbol := Symbol) σ) nba x dec) :
    {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
  ext r
  simp only [FamStateE.events, List.mem_append, RawState.eventsFam, Set.mem_union,
    Set.mem_ofPred_eq]
  rw [show (r ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x) ↔
      r ∈ sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec from
    Set.ext_iff.mp hgreen r]
  rw [show (r ∈ s.red (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x) ↔
      r ∈ sAbs.redFam (allStdPlugin (Symbol := Symbol) σ) nba x dec from
    Set.ext_iff.mp hred r]

/-- Executable and abstract standard dominating ranks agree for corresponding states. -/
lemma mK_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstepPool : s.stepPool = sAbs.stepPool)
    (hevents : {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allStdPlugin (Symbol := Symbol) σ) nba x dec) :
    s.mK (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F x =
      sAbs.mKFam (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  unfold FamStateE.mK RawState.mKFam
  by_cases h : s.events (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x = []
  · have hset : ¬ (sAbs.eventsFam (allStdPlugin (Symbol := Symbol) σ) nba x dec).Nonempty := by
      intro hc
      obtain ⟨r, hr⟩ := hc
      have : r ∈ s.events (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F x := (Set.ext_iff.mp hevents r).mpr hr
      rw [h] at this
      simp at this
    rw [dite_eq_right hset, h]
    simp [List.minD, hstepPool, SetupE.toSetup_m]
  · have hset : (sAbs.eventsFam (allStdPlugin (Symbol := Symbol) σ) nba x dec).Nonempty := by
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨r, (Set.ext_iff.mp hevents r).mp hr⟩
    rw [dite_eq_left hset, minD_eq_sInf_of_ne_nil h]
    rw [hevents]

omit [DecidableEq Q] in
/-- Executable prune green ranks are the abstract prune green set. -/
lemma prune_green_corr {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    {r : ℕ | r ∈ (pruneE ps).green} =
      (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).green := by
  have hbridge := prune_bridge dec ps
  have hsl := congrArg PruneResult.green hbridge
  simpa [toPruneResult, map_toPre_eq c ps h] using hsl

omit [DecidableEq Q] in
/-- Executable prune red ranks are the abstract prune red set. -/
lemma prune_red_corr {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    {r : ℕ | r ∈ (pruneE ps).red} =
      (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).red := by
  have hbridge := prune_bridge dec ps
  have hsl := congrArg PruneResult.red hbridge
  simpa [toPruneResult, map_toPre_eq c ps h] using hsl

omit [DecidableEq Q] in
/-- All surviving executable ranks equal the abstract all-surviving signal. -/
lemma prune_allGreen_corr {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    {r : ℕ | r ∈ (pruneE ps).slice.map (·.r)} =
      {r : ℕ | ∃ e ∈ (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).slice,
        e.r = r} := by
  classical
  have hmap := prune_slice_map_eq c ps h dec
  ext r
  simp only [List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨toPre e, by rw [← hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
  · rintro ⟨e', he', rfl⟩
    have hpre : e' ∈ (pruneE ps).slice.map toPre := by
      rw [hmap]
      exact he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpre
    exact ⟨e, he, rfl⟩

/-- Acceptance-aware executable green ranks are the abstract deterministic
signal set. -/
lemma prune_acceptGreen_corr {nba : NA.Buchi Q Symbol} {poolSize : ℕ}
    (c : MComponent Q poolSize) (ps : ESlice Q) (h : SliceCorr c ps)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    {r : ℕ | r ∈ ((pruneE ps).slice.filter
        fun e => (e.s ∩ F).Nonempty).map (·.r)} =
      {r : ℕ | ∃ e ∈ (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).slice,
        e.r = r ∧ ∃ q ∈ e.s, q ∈ nba.accept} := by
  classical
  have hmap := prune_slice_map_eq c ps h dec
  ext r
  simp only [List.mem_map, List.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, ⟨he, hne⟩, rfl⟩
    have hpre : toPre e ∈ (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).slice := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    refine ⟨toPre e, hpre, rfl, ?_⟩
    obtain ⟨q, hq⟩ := of_decide_eq_true hne
    rw [Finset.mem_inter] at hq
    exact ⟨q, hq.1, by rw [← hF]; exact hq.2⟩
  · rintro ⟨e', he', rfl, q, hq, hacc⟩
    have hpre : e' ∈ (pruneE ps).slice.map toPre := by
      rw [hmap]
      exact he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hpre
    refine ⟨e, ⟨he, ?_⟩, rfl⟩
    have hmem : q ∈ e.s ∩ F := by
      rw [Finset.mem_inter]
      refine ⟨hq, ?_⟩
      exact show q ∈ (↑F : Set Q) from hF.symm ▸ hacc
    exact decide_eq_true ⟨q, hmem⟩

/-- Per-kind standard green set correspondence. -/
lemma greenSet_std_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = standardComponentRule) :
    {r : ℕ | r ∈ (s.prune kinds δ F i x).green} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).1 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, standardComponentRule] using
    prune_green_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) hreloc dec

/-- Per-kind breakpoint (all-surviving) green set correspondence. -/
lemma greenSet_breakpoint_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = breakpointComponentRule) :
    {r : ℕ | r ∈ (s.prune kinds δ F i x).slice.map (·.r)} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).1 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, breakpointComponentRule] using
    prune_allGreen_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) hreloc dec

/-- Per-kind deterministic green set correspondence. -/
lemma greenSet_det_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = deterministicComponentRule) :
    {r : ℕ | r ∈ ((s.prune kinds δ F i x).slice.filter
        fun e => (e.s ∩ F).Nonempty).map (·.r)} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).1 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, deterministicComponentRule] using
    prune_acceptGreen_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x)
      hreloc F hF dec

/-- Per-kind accepting-breakpoint green set correspondence. -/
lemma greenSet_acc_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = acceptingBreakpointComponentRule A) :
    {r : ℕ | r ∈ ((s.prune kinds δ F i x).slice.filter
        fun e => (e.s ∩ F).Nonempty).map (·.r)} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).1 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, acceptingBreakpointComponentRule,
    deterministicComponentRule] using
    prune_acceptGreen_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x)
      hreloc F hF dec

/-- Per-kind standard red set correspondence. -/
lemma redSet_std_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = standardComponentRule) :
    {r : ℕ | r ∈ (s.prune kinds δ F i x).red} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).2 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, standardComponentRule] using
    prune_red_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) hreloc dec

/-- Per-kind deterministic red set correspondence. -/
lemma redSet_det_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = deterministicComponentRule) :
    {r : ℕ | r ∈ (s.prune kinds δ F i x).red} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).2 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, deterministicComponentRule] using
    prune_red_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) hreloc dec

/-- Per-kind breakpoint red set correspondence. -/
lemma redSet_breakpoint_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = breakpointComponentRule) :
    {r : ℕ | r ∈ (s.prune kinds δ F i x).red} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).2 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, breakpointComponentRule] using
    prune_red_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) hreloc dec

/-- Per-kind accepting-breakpoint red set correspondence. -/
lemma redSet_acc_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x))
    (hrule : p.component.ruleOf i = acceptingBreakpointComponentRule A) :
    {r : ℕ | r ∈ (s.prune kinds δ F i x).red} =
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).2 := by
  rw [hrule]
  simpa [FamStateE.prune, RawState.pruneCompFam, acceptingBreakpointComponentRule,
    deterministicComponentRule] using
    prune_red_corr (sAbs.relocCompFam p nba x i) (s.reloc kinds δ F i x) hreloc dec

/-- Executable green ranks agree with the kind-generic abstract family. -/
lemma green_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.reloc kinds δ F i x)) :
    {r : ℕ | r ∈ s.green kinds δ F x} =
      sAbs.greenFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec := by
  classical
  ext r
  simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    rcases hki : kinds i with _ | _ | _ | _
    · rw [hki] at hr
      have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          standardComponentRule := by simp [kindFamily, hki]
      rw [← greenSet_std_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule]
      exact hr
    · rw [hki] at hr
      have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          deterministicComponentRule := by simp [kindFamily, hki]
      rw [← greenSet_det_corr δ s sAbs _ F hF kinds i x dec (hreloc i) hrule]
      exact hr
    · rw [hki] at hr
      have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          breakpointComponentRule := by simp [kindFamily, hki]
      rw [← greenSet_breakpoint_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule]
      exact hr
    · rw [hki] at hr
      have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q) := by
        simp [kindFamily, hki]
      rw [← greenSet_acc_corr δ s sAbs _ F hF kinds i x _ dec (hreloc i) hrule]
      exact hr
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rcases hki : kinds i with _ | _ | _ | _
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          standardComponentRule := by simp [kindFamily, hki]
      rw [← greenSet_std_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule] at hr
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          deterministicComponentRule := by simp [kindFamily, hki]
      rw [← greenSet_det_corr δ s sAbs _ F hF kinds i x dec (hreloc i) hrule] at hr
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          breakpointComponentRule := by simp [kindFamily, hki]
      rw [← greenSet_breakpoint_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule] at hr
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q) := by
        simp [kindFamily, hki]
      rw [← greenSet_acc_corr δ s sAbs _ F hF kinds i x _ dec (hreloc i) hrule] at hr
      exact hr

/-- Executable red ranks agree with the kind-generic abstract family. -/
lemma red_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.reloc kinds δ F i x)) :
    {r : ℕ | r ∈ s.red kinds δ F x} =
      sAbs.redFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec := by
  classical
  rw [show sAbs.redFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec =
      ⋃ i : Fin σ.m,
        (((kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i).signals nba
          (sAbs.pruneCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec i)).2
      from rfl]
  ext r
  simp only [FamStateE.red, List.mem_flatten, List.mem_ofFn,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    rcases hki : kinds i with _ | _ | _ | _
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          standardComponentRule := by simp [kindFamily, hki]
      rw [← redSet_std_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule]
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          deterministicComponentRule := by simp [kindFamily, hki]
      rw [← redSet_det_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule]
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          breakpointComponentRule := by simp [kindFamily, hki]
      rw [← redSet_breakpoint_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule]
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q) := by
        simp [kindFamily, hki]
      rw [← redSet_acc_corr δ s sAbs _ F kinds i x _ dec (hreloc i) hrule]
      exact hr
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rcases hki : kinds i with _ | _ | _ | _
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          standardComponentRule := by simp [kindFamily, hki]
      rw [← redSet_std_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule] at hr
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          deterministicComponentRule := by simp [kindFamily, hki]
      rw [← redSet_det_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule] at hr
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          breakpointComponentRule := by simp [kindFamily, hki]
      rw [← redSet_breakpoint_corr δ s sAbs _ F kinds i x dec (hreloc i) hrule] at hr
      exact hr
    · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
          acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q) := by
        simp [kindFamily, hki]
      rw [← redSet_acc_corr δ s sAbs _ F kinds i x _ dec (hreloc i) hrule] at hr
      exact hr

/-- Executable events agree with the kind-generic abstract family. -/
lemma events_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hgreen : {r : ℕ | r ∈ s.green kinds δ F x} =
      sAbs.greenFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec)
    (hred : {r : ℕ | r ∈ s.red kinds δ F x} =
      sAbs.redFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec) :
    {r : ℕ | r ∈ s.events kinds δ F x} =
      sAbs.eventsFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec := by
  ext r
  simp only [FamStateE.events, List.mem_append, RawState.eventsFam, Set.mem_union,
    Set.mem_ofPred_eq]
  rw [show (r ∈ s.green kinds δ F x) ↔
      r ∈ sAbs.greenFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec from
    Set.ext_iff.mp hgreen r]
  rw [show (r ∈ s.red kinds δ F x) ↔
      r ∈ sAbs.redFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec from
    Set.ext_iff.mp hred r]

/-- Executable and abstract dominating ranks agree for the kind-generic
family. -/
lemma mK_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstepPool : s.stepPool = sAbs.stepPool)
    (hevents : {r : ℕ | r ∈ s.events kinds δ F x} =
      sAbs.eventsFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec) :
    s.mK kinds δ F x =
      sAbs.mKFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec := by
  classical
  unfold FamStateE.mK RawState.mKFam
  by_cases h : s.events kinds δ F x = []
  · have hset : ¬ (sAbs.eventsFam (kindFamily (Symbol := Symbol) σ kinds)
        nba x dec).Nonempty := by
      intro hc
      obtain ⟨r, hr⟩ := hc
      have : r ∈ s.events kinds δ F x := (Set.ext_iff.mp hevents r).mpr hr
      rw [h] at this
      simp at this
    rw [dite_eq_right hset, h]
    simp [List.minD, hstepPool, SetupE.toSetup_m]
  · have hset : (sAbs.eventsFam (kindFamily (Symbol := Symbol) σ kinds)
        nba x dec).Nonempty := by
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨r, (Set.ext_iff.mp hevents r).mp hr⟩
    rw [dite_eq_left hset, minD_eq_sInf_of_ne_nil h]
    rw [hevents]

/-- Store correspondence for the kind-generic family with the background
store. -/
lemma store_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hdefer : ∀ i : Fin σ.m,
      (↑(s.relocStore kinds δ F i x).2.1 : Set Q) =
        (sAbs.relocCompStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).2.1)
    (hrelease : ∀ i : Fin σ.m,
      (↑(s.relocStore kinds δ F i x).2.2 : Set Q) =
        (sAbs.relocCompStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).2.2) :
    (sAbs.finalStepFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec σsAbs).store =
      (↑(s.transitionStrategy kinds δ F σsE x).store : Set Q) := by
  classical
  have himg : (↑(imageE δ s.store x) : Set Q) = nba.setImage (↑s.store) x :=
    coe_imageE δ hδ s.store x
  have hunionD := coe_wallUnion σ
    (fun i : Fin σ.m => (s.relocStore kinds δ F i x).2.1)
    (fun i : Fin σ.m =>
      (sAbs.relocCompStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).2.1)
    hdefer
  have hunionR := coe_wallUnion σ
    (fun i : Fin σ.m => (s.relocStore kinds δ F i x).2.2)
    (fun i : Fin σ.m =>
      (sAbs.relocCompStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).2.2)
    hrelease
  simp only [RawState.finalStepFam, RawState.relocStateFam, kindFamily_store,
    backgroundStoreRule, RawState.stepStoreFam, FamStateE.transitionStrategy,
    hcorr.store_eq, SetupE.toSetup_m, Finset.coe_union, Finset.coe_sdiff]
  rw [himg, hunionR, hunionD]
  simp

/-- Executable standard faithful priority equals the abstract faithful priority. -/
lemma prioFaithful_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmK : s.mK (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x = sAbs.mKFam (allStdPlugin (Symbol := Symbol) σ) nba x dec)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec) :
    s.prioFaithful (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x =
      sAbs.prioFamFaithful (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
  unfold FamStateE.prioFaithful RawState.prioFamFaithful
  dsimp only
  rw [hmK]
  let k := sAbs.mKFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
  by_cases hg : k ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x
  · have hg' : k ∈ sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec :=
      (Set.ext_iff.mp hgreen k).mp hg
    simp [k, hg, hg']
  · have hg' : k ∉ sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
      intro h
      exact hg ((Set.ext_iff.mp hgreen k).mpr h)
    simp [k, hg, hg']


/-- Faithful priorities agree at any corresponding deterministic states. -/
lemma detPrio_corr_of_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstore : s.store = ∅) :
    s.prioFaithful (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x =
      sAbs.prioFamFaithful (allDetPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  have hstep : ∀ i, SliceCorr
      (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x) := by
    intro i
    have hslice : s.stepSlice (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x =
        List.ofFn fun j : Fin (s.comps i).length =>
          (⟨reducedSuccAt (fun q x => δ q x) (s.comps i) j x,
            (s.comps i).get j |>.r⟩ : EEntry Q) := by
      simp [FamStateE.stepSlice]
    rw [hslice]
    have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
    exact detStepSlice_corr (fun q x => δ q x) hδ (sAbs.comps i) (s.comps i)
      (hcorr.comps i) x hle
  have hwi : ∀ i, (↑(s.wi (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have h := coe_wrongSet σ (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x) (hstep i) i
    simpa [FamStateE.wi, RawState.WiFam] using h
  have hsnew : ∀ i, (↑(s.snew (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allDetPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have hwallExec : (↑(s.wall (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F x) : Set Q) =
        ⋃ j, sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x j := by
      rw [wall_of_store_empty s (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F x hstore]
      exact coe_wallUnion σ (fun j => s.wi (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F j x)
        (fun j => sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x j) hwi
    have hwallAbs : sAbs.WallFam (allDetPlugin (Symbol := Symbol) σ) nba x =
        ⋃ j, sAbs.WiFam (allDetPlugin (Symbol := Symbol) σ) nba x j := by
      simp [RawState.WallFam, allDetPlugin_store, emptyStoreRule]
    have hstepU := coe_sliceUnion (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x) (hstep i)
    have h := coe_snew (wallE := s.wall (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F x)
      (prtE := σ.prtE i) (stepE := sliceUnion
        (s.stepSlice (fun _ : Fin σ.m => RuleKind.deterministicRule)
          (fun q x => δ q x) F i x))
      (wallS := sAbs.WallFam (allDetPlugin (Symbol := Symbol) σ) nba x)
      (prtS := (σ.toSetup).prt i)
      (stepS := (sAbs.stepCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i).Qt)
      (by rw [hwallExec, hwallAbs]) (by rfl) hstepU
    simpa [FamStateE.snew, RawState.SnewFam] using h
  have hreloc : ∀ i, SliceCorr
      (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc (fun _ : Fin σ.m => RuleKind.deterministicRule)
        (fun q x => δ q x) F i x) :=
    fun i => detReloc_corr δ s sAbs hcorr F
      (fun _ : Fin σ.m => RuleKind.deterministicRule) i x rfl (hstep i) (hwi i) (hsnew i)
  have hgreen := green_corr (fun q x => δ q x) s sAbs F hF x dec hreloc
  have hred := red_corr (fun q x => δ q x) s sAbs F
    (fun _ : Fin σ.m => RuleKind.deterministicRule) x dec hreloc
  have hev := events_corr (fun q x => δ q x) s sAbs F x dec hgreen hred
  have hmK := mK_corr (fun q x => δ q x) s sAbs F x dec
    (by simpa [FamStateE.stepPool, RawState.stepPool] using hcorr.stepPool_eq.symm) hev
  exact prioFaithful_corr (fun q x => δ q x) s sAbs F x dec hmK hgreen

omit [Fintype Q] in
/-- The executable split step in product order is the flattened left/right
pair order used by `FamStateE.stepSlice`. -/
lemma stepSliceE_flatten {poolSize : ℕ} (δ : Q → Symbol → Finset Q)
    (F : Finset Q) (c : EComponent Q poolSize) (off : ℕ) (x : Symbol) :
    stepSliceE δ F c off x =
      (List.ofFn fun i : Fin c.arity =>
        [(⟨leftChildE δ F c i x, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨rightChildE δ F c i x, (c.rank i : ℕ)⟩ : EEntry Q)]).flatten := by
  rw [stepSliceE, List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.coe_modNat,
    Nat.mul_add_mod_self_right, List.ofFn_succ, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    reduceIte, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_div_cancel_right₀, Fin.val_succ, Fin.val_eq_zero, zero_add, Nat.mod_succ,
    one_ne_zero, List.ofFn_zero, List.cons.injEq, EEntry.mk.injEq,
    and_true]
  have hdiv : (↑i * 2 + 1) / 2 = (i : ℕ) := by omega
  repeat' first
    | rfl
    | constructor
    | (simp only [true_and])
    | (congr 1; apply Fin.ext; simp [hdiv])

/-- Executable component associated with a corresponding executable slice. -/
def componentOfSliceCorr {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) : EComponent Q poolSize where
  arity := ps.length
  sets := fun j => (ps.get j).s
  rank := fun j => ⟨(ps.get j).r, by
    rw [h.rank_eq j]
    exact (c.rank (Fin.cast h.length_eq.symm j)).isLt⟩

omit [DecidableEq Q] [Fintype Q] in
/-- The constructed executable component corresponds to the abstract tuple. -/
lemma componentOfSliceCorr_corr {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) : EComponentCorr c (componentOfSliceCorr c ps h) := by
  refine ⟨rfl, h.length_eq, ?_, ?_⟩
  · intro j hj hjE
    have hidx : Fin.cast h.length_eq.symm ⟨j, hjE⟩ = ⟨j, hj⟩ := Fin.ext rfl
    simpa [componentOfSliceCorr, hidx] using h.sets_eq ⟨j, hjE⟩
  · intro j hj hjE
    have hidx : Fin.cast h.length_eq.symm ⟨j, hjE⟩ = ⟨j, hj⟩ := Fin.ext rfl
    simpa [componentOfSliceCorr, hidx] using h.rank_eq ⟨j, hjE⟩

omit [Fintype Q] in
/-- Executable reduced successors of the reconstructed component agree with the
slice-level reduced successors. -/
lemma reducedSuccE_componentOfSliceCorr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (j : Fin ps.length) (x : Symbol) :
    reducedSuccE δ (componentOfSliceCorr c ps h) j x = reducedSuccAt δ ps j x := by
  apply Finset.coe_injective
  trans MComponent.reducedSucc nba c (Fin.cast h.length_eq.symm j) x
  · have hc := coe_reducedSuccE_mcomp δ hδ c (componentOfSliceCorr c ps h)
        (componentOfSliceCorr_corr c ps h) j x
    have hidx : (Fin.cast (componentOfSliceCorr_corr c ps h).arity_eq.symm j
        : Fin c.arity) = Fin.cast h.length_eq.symm j := Fin.ext rfl
    rwa [hidx] at hc
  · exact (coe_reducedSuccAt δ hδ c ps h j x).symm

omit [Fintype Q] in
/-- Executable left children agree with the reduced successor intersect the
acceptance set. -/
lemma leftChildE_componentOfSliceCorr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (F : Finset Q) (j : Fin ps.length) (x : Symbol) :
    leftChildE δ F (componentOfSliceCorr c ps h) j x = reducedSuccAt δ ps j x ∩ F := by
  apply Finset.coe_injective
  change (↑(reducedSuccE δ (componentOfSliceCorr c ps h) j x ∩ F) : Set Q) =
    ↑(reducedSuccAt δ ps j x ∩ F)
  rw [Finset.coe_inter, Finset.coe_inter,
    reducedSuccE_componentOfSliceCorr δ hδ c ps h j x]

omit [Fintype Q] in
/-- Executable right children agree with the reduced successor minus the
acceptance set. -/
lemma rightChildE_componentOfSliceCorr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (F : Finset Q) (j : Fin ps.length) (x : Symbol) :
    rightChildE δ F (componentOfSliceCorr c ps h) j x = reducedSuccAt δ ps j x \ F := by
  apply Finset.coe_injective
  change (↑(reducedSuccE δ (componentOfSliceCorr c ps h) j x \ F) : Set Q) =
    ↑(reducedSuccAt δ ps j x \ F)
  rw [Finset.coe_sdiff, Finset.coe_sdiff,
    reducedSuccE_componentOfSliceCorr δ hδ c ps h j x]

omit [DecidableEq Q] [Fintype Q] in
/-- A mapped executable slice equal to an abstract pre-slice is a corresponding
slice. -/
lemma sliceCorr_of_map_toPre {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : ps.map toPre = c.toPreSlice) : SliceCorr c ps := by
  have hlen : c.arity = ps.length := by
    have := congrArg List.length h.symm
    simpa [MComponent.toPreSlice_length] using this
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hjp : (j : ℕ) < ps.length := j.isLt
    have hj2 : (j : ℕ) < c.toPreSlice.length := by
      rw [MComponent.toPreSlice_length]
      exact Fin.cast hlen.symm j |>.isLt
    have hget := getElem_toPre_of_map_eq h hjp hj2
    have hidx : Fin.cast hlen.symm j =
        (⟨j, by simpa [MComponent.toPreSlice_length] using hj2⟩ : Fin c.arity) :=
      Fin.ext rfl
    simpa [toPre, MComponent.toPreSlice, hidx] using congrArg PreEntry.s hget
  · intro j
    have hjp : (j : ℕ) < ps.length := j.isLt
    have hj2 : (j : ℕ) < c.toPreSlice.length := by
      rw [MComponent.toPreSlice_length]
      exact Fin.cast hlen.symm j |>.isLt
    have hget := getElem_toPre_of_map_eq h hjp hj2
    have hidx : Fin.cast hlen.symm j =
        (⟨j, by simpa [MComponent.toPreSlice_length] using hj2⟩ : Fin c.arity) :=
      Fin.ext rfl
    simpa [toPre, MComponent.toPreSlice, hidx] using congrArg PreEntry.r hget

omit [Fintype Q] in
/-- The executable standard step corresponds to `MComponent.step`. -/
lemma stdStepSlice_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize poolSize' off : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (x : Symbol) (hle : poolSize + off + c.arity ≤ poolSize') :
    SliceCorr (MComponent.step nba c x off poolSize' hle)
      ((List.ofFn fun i : Fin ps.length =>
        [(⟨reducedSuccAt δ ps i x ∩ F, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨reducedSuccAt δ ps i x \ F, (ps.get i).r⟩ : EEntry Q)]).flatten) := by
  let cE := componentOfSliceCorr c ps h
  have hcorr := componentOfSliceCorr_corr c ps h
  have hpool : poolSize = poolSize := rfl
  have hflat := stepSliceE_flatten δ F cE off x
  have hmap := stepSliceE_bridge δ hδ F hF c cE hcorr hpool hle x
  rw [hflat] at hmap
  have hlist : (List.ofFn fun i : Fin ps.length =>
        [(⟨leftChildE δ F cE i x, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨rightChildE δ F cE i x, (cE.rank i : ℕ)⟩ : EEntry Q)]).flatten =
      (List.ofFn fun i : Fin ps.length =>
        [(⟨reducedSuccAt δ ps i x ∩ F, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨reducedSuccAt δ ps i x \ F, (ps.get i).r⟩ : EEntry Q)]).flatten := by
    apply congrArg List.flatten
    apply List.ofFn_inj.mpr
    funext i
    have hl := leftChildE_componentOfSliceCorr δ hδ c ps h F i x
    have hr := rightChildE_componentOfSliceCorr δ hδ c ps h F i x
    have hrank : (cE.rank i : ℕ) = (ps.get i).r := by
      simp [cE, componentOfSliceCorr]
    simp [cE, hl, hr, hrank]
  have hmapeq : List.map toPre
      (List.ofFn fun i : Fin ps.length =>
        [(⟨leftChildE δ F cE i x, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨rightChildE δ F cE i x, (cE.rank i : ℕ)⟩ : EEntry Q)]).flatten =
      List.map toPre
      (List.ofFn fun i : Fin ps.length =>
        [(⟨reducedSuccAt δ ps i x ∩ F, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨reducedSuccAt δ ps i x \ F, (ps.get i).r⟩ : EEntry Q)]).flatten :=
    congrArg (List.map toPre) hlist
  have hmap' : List.map toPre
      (List.ofFn fun i : Fin ps.length =>
        [(⟨reducedSuccAt δ ps i x ∩ F, poolSize + off + (i : ℕ)⟩ : EEntry Q),
          (⟨reducedSuccAt δ ps i x \ F, (ps.get i).r⟩ : EEntry Q)]).flatten =
      (MComponent.step nba c x off poolSize' hle).toPreSlice := by
    rw [← hmapeq]
    exact hmap
  exact sliceCorr_of_map_toPre _ _ hmap'

omit [Fintype Q] in
/-- Generic standard step-slice correspondence. -/
lemma stdStepSlice_corr_gen {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hrule : p.component.ruleOf i = standardComponentRule)
    (hkind : kinds i = .standardRule) :
    SliceCorr (sAbs.stepCompFam p nba x i) (s.stepSlice kinds δ F i x) := by
  classical
  let offE := ((List.ofFn s.comps).take i.val).foldl
    (fun acc c => acc + c.length) 0
  have hslice : s.stepSlice kinds δ F i x =
      (List.ofFn fun j : Fin (s.comps i).length =>
        [(⟨reducedSuccAt δ (s.comps i) j x ∩ F,
            s.poolSize + offE + (j : ℕ)⟩ : EEntry Q),
          (⟨reducedSuccAt δ (s.comps i) j x \ F,
            (s.comps i).get j |>.r⟩ : EEntry Q)]).flatten := by
    simp [FamStateE.stepSlice, hkind, offE]
  rw [hslice]
  have hoff : offE = sAbs.offset i := by
    exact (offset_corr hcorr i).symm
  rw [hoff, ← hcorr.pool_eq]
  have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
  have hstepEq : sAbs.stepCompFam p nba x i =
      MComponent.step nba (sAbs.comps i) x (sAbs.offset i) sAbs.stepPool hle := by
    simp only [RawState.stepCompFam, hrule, standardComponentRule]
  rw [hstepEq]
  exact stdStepSlice_corr δ hδ (sAbs.comps i) (s.comps i) (hcorr.comps i) F hF x hle

omit [Fintype Q] in
/-- Generic deterministic step-slice correspondence. -/
lemma detStepSlice_corr_gen {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (p : PluginFamily Q Symbol σ.toSetup)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (hrule : p.component.ruleOf i = deterministicComponentRule)
    (hkind : kinds i = .deterministicRule) :
    SliceCorr (sAbs.stepCompFam p nba x i) (s.stepSlice kinds δ F i x) := by
  classical
  let offE := ((List.ofFn s.comps).take i.val).foldl
    (fun acc c => acc + c.length) 0
  have hslice : s.stepSlice kinds δ F i x =
      List.ofFn fun j : Fin (s.comps i).length =>
        (⟨reducedSuccAt δ (s.comps i) j x, (s.comps i).get j |>.r⟩ : EEntry Q) := by
    simp [FamStateE.stepSlice, hkind]
  rw [hslice]
  have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
  have hstepEq : sAbs.stepCompFam p nba x i =
      deterministicComponentRule.step nba (sAbs.comps i) x (sAbs.offset i)
        sAbs.stepPool hle := by
    simp only [RawState.stepCompFam, hrule]
  rw [hstepEq]
  exact detStepSlice_corr δ hδ (sAbs.comps i) (s.comps i) (hcorr.comps i) x hle

omit [Fintype Q] in
/-- Generic accepting-breakpoint step-slice correspondence. -/
lemma acceptingBreakpointStepSlice_corr_gen {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (p : PluginFamily Q Symbol σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol) (A : Set Q)
    (hrule : p.component.ruleOf i = acceptingBreakpointComponentRule A)
    (hkind : kinds i = .acceptingBreakpointRule) :
    SliceCorr (sAbs.stepCompFam p nba x i) (s.stepSlice kinds δ F i x) := by
  classical
  let offE := ((List.ofFn s.comps).take i.val).foldl
    (fun acc c => acc + c.length) 0
  have hslice : s.stepSlice kinds δ F i x =
      (List.ofFn fun j : Fin (s.comps i).length =>
        [(⟨reducedSuccAt δ (s.comps i) j x ∩ F,
            s.poolSize + offE + (j : ℕ)⟩ : EEntry Q),
          (⟨reducedSuccAt δ (s.comps i) j x \ F,
            (s.comps i).get j |>.r⟩ : EEntry Q)]).flatten := by
    simp [FamStateE.stepSlice, hkind, offE]
  rw [hslice]
  have hoff : offE = sAbs.offset i := by
    exact (offset_corr hcorr i).symm
  rw [hoff, ← hcorr.pool_eq]
  have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
  have hstepEq : sAbs.stepCompFam p nba x i =
      MComponent.step nba (sAbs.comps i) x (sAbs.offset i) sAbs.stepPool hle := by
    simp only [RawState.stepCompFam, hrule, acceptingBreakpointComponentRule]
  rw [hstepEq]
  exact stdStepSlice_corr δ hδ (sAbs.comps i) (s.comps i) (hcorr.comps i) F hF x hle

/-- The standard executable transition corresponds to the abstract
all-deterministic family transition, with all step/relocation inputs derived. -/
theorem stdTransition_corr_auto {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstd : ∀ i, kinds i = .standardRule) (hstore : s.store = ∅) :
    Corr σ (sAbs.finalStepFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q))
      (s.transition kinds (fun q x => δ q x) F x) := by
  classical
  have hstep : ∀ i, SliceCorr
      (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x) := by
    intro i
    let offE := ((List.ofFn s.comps).take i.val).foldl
      (fun acc c => acc + c.length) 0
    have hslice : s.stepSlice kinds (fun q x => δ q x) F i x =
        (List.ofFn fun j : Fin (s.comps i).length =>
          [(⟨reducedSuccAt (fun q x => δ q x) (s.comps i) j x ∩ F,
              s.poolSize + offE + (j : ℕ)⟩ : EEntry Q),
            (⟨reducedSuccAt (fun q x => δ q x) (s.comps i) j x \ F,
              (s.comps i).get j |>.r⟩ : EEntry Q)]).flatten := by
      simp [FamStateE.stepSlice, hstd i, offE]
    rw [hslice]
    have hoff : offE = sAbs.offset i := by
      let i' : Fin σ.m := ⟨i.val, by simpa using i.isLt⟩
      exact (offset_corr hcorr i').symm
    rw [hoff, ← hcorr.pool_eq]
    have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
    exact stdStepSlice_corr (fun q x => δ q x) hδ (sAbs.comps i) (s.comps i)
      (hcorr.comps i) F hF x hle
  have hwi : ∀ i, (↑(s.wi kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have h := coe_wrongSet σ (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x) (hstep i) i
    simpa [FamStateE.wi, RawState.WiFam] using h
  have hsnew : ∀ i, (↑(s.snew kinds (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allStdPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have hwallExec : (↑(s.wall kinds (fun q x => δ q x) F x) : Set Q) =
        ⋃ j, sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x j := by
      rw [wall_of_store_empty s kinds (fun q x => δ q x) F x hstore]
      exact coe_wallUnion σ (fun j => s.wi kinds (fun q x => δ q x) F j x)
        (fun j => sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x j) hwi
    have hwallAbs : sAbs.WallFam (allStdPlugin (Symbol := Symbol) σ) nba x =
        ⋃ j, sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x j := by
      simp [RawState.WallFam, allStdPlugin_store, emptyStoreRule]
    have hstepU := coe_sliceUnion (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice kinds (fun q x => δ q x) F i x) (hstep i)
    have h := coe_snew (wallE := s.wall kinds (fun q x => δ q x) F x)
      (prtE := σ.prtE i) (stepE := sliceUnion
        (s.stepSlice kinds (fun q x => δ q x) F i x))
      (wallS := sAbs.WallFam (allStdPlugin (Symbol := Symbol) σ) nba x)
      (prtS := (σ.toSetup).prt i)
      (stepS := (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).Qt)
      (by rw [hwallExec, hwallAbs]) (by rfl) hstepU
    simpa [FamStateE.snew, RawState.SnewFam] using h
  exact stdTransition_corr (fun q x => δ q x) s sAbs hcorr F kinds x dec hstd
    hstep hwi hsnew



/-- Executable standard green ranks agree with the abstract green set. -/
lemma green_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F x} =
      sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  ext r
  simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    have hmap : (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hgreen : {r : ℕ | r ∈ (pruneE
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x)).green} =
        (sAbs.pruneCompFam (allStdPlugin (Symbol := Symbol) σ) nba x dec i).green := by
      have h := congrArg PruneResult.green (prune_bridge dec
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x))
      rw [hmap] at h
      change {r : ℕ | r ∈ (pruneE
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x)).green} =
        (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).green
      simpa [toPruneResult] using h
    simpa [FamStateE.prune, allStdPlugin_ruleOf, standardComponentRule] using hgreen ▸ hr
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have hmap : (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hgreen : {r : ℕ | r ∈ (pruneE
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x)).green} =
        (sAbs.pruneCompFam (allStdPlugin (Symbol := Symbol) σ) nba x dec i).green := by
      have h := congrArg PruneResult.green (prune_bridge dec
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x))
      rw [hmap] at h
      change {r : ℕ | r ∈ (pruneE
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x)).green} =
        (LeanNbadet.Determinize.prune
          (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).toPreSlice
          (dec := dec)).green
      simpa [toPruneResult] using h
    have hr' : r ∈ (sAbs.pruneCompFam
        (allStdPlugin (Symbol := Symbol) σ) nba x dec i).green := by
      change r ∈ (((allStdPlugin (Symbol := Symbol) σ).component.ruleOf i).signals nba
        (sAbs.pruneCompFam (allStdPlugin (Symbol := Symbol) σ) nba x dec i)).1 at hr
      exact hr
    rw [← hgreen] at hr'
    simpa [FamStateE.prune] using hr'

/-- Faithful priorities agree at any corresponding standard states. -/
lemma stdPrio_corr_of_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstore : s.store = ∅) :
    s.prioFaithful (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x =
      sAbs.prioFamFaithful (allStdPlugin (Symbol := Symbol) σ) nba x dec := by
  classical
  have hstep : ∀ i, SliceCorr
      (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x) := by
    intro i
    let offE := ((List.ofFn s.comps).take i.val).foldl
      (fun acc c => acc + c.length) 0
    have hslice : s.stepSlice (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x =
        (List.ofFn fun j : Fin (s.comps i).length =>
          [(⟨reducedSuccAt (fun q x => δ q x) (s.comps i) j x ∩ F,
              s.poolSize + offE + (j : ℕ)⟩ : EEntry Q),
            (⟨reducedSuccAt (fun q x => δ q x) (s.comps i) j x \ F,
              (s.comps i).get j |>.r⟩ : EEntry Q)]).flatten := by
      simp [FamStateE.stepSlice, offE]
    rw [hslice]
    have hoff : offE = sAbs.offset i := by
      let i' : Fin σ.m := ⟨i.val, by simpa using i.isLt⟩
      exact (offset_corr hcorr i').symm
    rw [hoff, ← hcorr.pool_eq]
    have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
    exact stdStepSlice_corr (fun q x => δ q x) hδ (sAbs.comps i) (s.comps i)
      (hcorr.comps i) F hF x hle
  have hwi : ∀ i, (↑(s.wi (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F i x) : Set Q) =
      sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have h := coe_wrongSet σ (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x) (hstep i) i
    simpa [FamStateE.wi, RawState.WiFam] using h
  have hsnew : ∀ i, (↑(s.snew (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F i x) : Set Q) =
      sAbs.SnewFam (allStdPlugin (Symbol := Symbol) σ) nba x i := by
    intro i
    have hwallExec : (↑(s.wall (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F x) : Set Q) =
        ⋃ j, sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x j := by
      rw [wall_of_store_empty s (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F x hstore]
      exact coe_wallUnion σ (fun j => s.wi (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F j x)
        (fun j => sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x j) hwi
    have hwallAbs : sAbs.WallFam (allStdPlugin (Symbol := Symbol) σ) nba x =
        ⋃ j, sAbs.WiFam (allStdPlugin (Symbol := Symbol) σ) nba x j := by
      simp [RawState.WallFam, allStdPlugin_store, emptyStoreRule]
    have hstepU := coe_sliceUnion (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.stepSlice (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x) (hstep i)
    have h := coe_snew (wallE := s.wall (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F x)
      (prtE := σ.prtE i) (stepE := sliceUnion
        (s.stepSlice (fun _ : Fin σ.m => RuleKind.standardRule)
          (fun q x => δ q x) F i x))
      (wallS := sAbs.WallFam (allStdPlugin (Symbol := Symbol) σ) nba x)
      (prtS := (σ.toSetup).prt i)
      (stepS := (sAbs.stepCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i).Qt)
      (by rw [hwallExec, hwallAbs]) (by rfl) hstepU
    simpa [FamStateE.snew, RawState.SnewFam] using h
  have hreloc : ∀ i, SliceCorr
      (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x) :=
    fun i => stdReloc_corr δ s sAbs hcorr F
      (fun _ : Fin σ.m => RuleKind.standardRule) i x rfl (hstep i) (hwi i) (hsnew i)
  have hgreen := green_corr_std (fun q x => δ q x) s sAbs F x dec hreloc
  have hred := red_corr_std (fun q x => δ q x) s sAbs F
    (fun _ : Fin σ.m => RuleKind.standardRule) x dec hreloc
  have hev := events_corr_std (fun q x => δ q x) s sAbs F x dec hgreen hred
  have hmK := mK_corr_std (fun q x => δ q x) s sAbs F x dec
    (by simpa [FamStateE.stepPool, RawState.stepPool] using hcorr.stepPool_eq.symm) hev
  exact prioFaithful_corr_std (fun q x => δ q x) s sAbs F x dec hmK hgreen

/-- Merge correspondence for an arbitrary compatible executable/abstract
strategy pair. -/
lemma mergedStrategy_map_eq {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.toSetup.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs)
    (hreloc : SliceCorr (sAbs.relocCompFam p nba x i)
      (s.reloc kinds (fun q x => δ q x) F i x))
    (hmK : s.mK kinds (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : {n : ℕ | n ∈ s.green kinds (fun q x => δ q x) F x} =
      sAbs.greenFam p nba x dec) :
    (s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map toPre =
      sAbs.mergedFam p nba x dec σsAbs i := by
  classical
  have hpr := prune_slice_map_eq (sAbs.relocCompFam p nba x i)
    (s.reloc kinds (fun q x => δ q x) F i x) hreloc dec
  change (mergeSliceGEOpt
      (pruneE (s.reloc kinds (fun q x => δ q x) F i x)).slice
      (s.mK kinds (fun q x => δ q x) F x)
      (s.green kinds (fun q x => δ q x) F x) σsE).map toPre =
    sAbs.mergedFam p nba x dec σsAbs i
  by_cases hmE : 0 < (pruneE
      (s.reloc kinds (fun q x => δ q x) F i x)).slice.length
  · have hmA : 0 < (sAbs.pruneCompFam p nba x dec i).slice.length := by
      change 0 < (LeanNbadet.Determinize.prune
        (sAbs.relocCompFam p nba x i).toPreSlice (dec := dec)).slice.length
      have hlen := congrArg List.length hpr
      rw [← hlen]
      simpa using hmE
    rw [mergeSliceGEOpt, dite_eq_left hmE,
      RawState.mergedPosFam sAbs p nba x dec σsAbs i hmA]
    rw [mergeSlice_bridge_gen]
    exact (hσ.compat _ _ _ hmE _
      (sAbs.mKFam p nba x dec) (sAbs.greenFam p nba x dec) hmA
      hpr.symm hmK.symm hgreen.symm).symm
  · have hmA : ¬ 0 < (sAbs.pruneCompFam p nba x dec i).slice.length := by
      change ¬ 0 < (LeanNbadet.Determinize.prune
        (sAbs.relocCompFam p nba x i).toPreSlice (dec := dec)).slice.length
      intro hpos
      have hlen := congrArg List.length hpr
      rw [← hlen] at hpos
      exact hmE (by simpa using hpos)
    rw [mergeSliceGEOpt, dite_eq_right hmE,
      RawState.mergedNegFam sAbs p nba x dec σsAbs i hmA]
    simp

/-- Pools agree under an arbitrary merge strategy. -/
lemma allRanksStrategy_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hmerged : ∀ i : Fin σ.m,
      (s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map toPre =
        sAbs.mergedFam p nba x dec σsAbs i) :
    s.allRanksStrategy kinds (fun q x => δ q x) F σsE x =
      sAbs.allRanksFam p nba x dec σsAbs := by
  classical
  unfold FamStateE.allRanksStrategy RawState.allRanksFam
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  have hm := hmerged i
  have hr := congrArg (List.map PreEntry.r) hm
  have hcomp : (PreEntry.r ∘ toPre) = (fun e : EEntry Q => e.r) := by
    funext e
    rfl
  simpa only [List.map_map, hcomp] using hr

/-- Final reranked slices agree under an arbitrary merge strategy. -/
lemma finalCompStrategy_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hmerged : (s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map toPre =
      sAbs.mergedFam p nba x dec σsAbs i)
    (hranks : s.allRanksStrategy kinds (fun q x => δ q x) F σsE x =
      sAbs.allRanksFam p nba x dec σsAbs) :
    SliceCorr (sAbs.finalCompCFam p nba x dec σsAbs i)
      ((s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map fun e =>
        (⟨e.s, rankShift (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) e.r⟩ :
          EEntry Q)) := by
  classical
  let pm := s.mergedStrategy kinds (fun q x => δ q x) F σsE i x
  let pa := sAbs.mergedFam p nba x dec σsAbs i
  let pf : ESlice Q := pm.map fun e =>
    (⟨e.s, rankShift (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) e.r⟩ :
      EEntry Q)
  change SliceCorr (sAbs.finalCompCFam p nba x dec σsAbs i) pf
  have hmerged' : pm.map toPre = pa := by simpa [pm, pa] using hmerged
  have hlenpa : pa.length = pm.length := by
    simpa only [List.length_map] using (congrArg List.length hmerged').symm
  have hlen : (sAbs.finalCompCFam p nba x dec σsAbs i).arity = pf.length := by
    change pa.length = pf.length
    simp only [pf, List.length_map]
    exact hlenpa
  refine ⟨hlen, ?_, ?_⟩
  · intro j
    have hjp : (j : ℕ) < pm.length := by simpa [pf] using j.isLt
    have hjpa : (j : ℕ) < pa.length := by rw [hlenpa]; exact hjp
    let jp : Fin pm.length := ⟨j, hjp⟩
    let jpa : Fin pa.length := ⟨j, hjpa⟩
    have hidx : (Fin.cast hlen.symm j : Fin
        (sAbs.finalCompCFam p nba x dec σsAbs i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hset : (↑(pm.get jp).s : Set Q) = (pa.get jpa).s := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.s hget
    change (↑(pf.get j).s : Set Q) = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change (↑(pm.get jp).s : Set Q) = (sAbs.finalCompCFam p nba x dec σsAbs i).sets jpa
    change (↑(pm.get jp).s : Set Q) = (pa.get jpa).s
    exact hset
  · intro j
    have hjp : (j : ℕ) < pm.length := by simpa [pf] using j.isLt
    have hjpa : (j : ℕ) < pa.length := by rw [hlenpa]; exact hjp
    let jp : Fin pm.length := ⟨j, hjp⟩
    let jpa : Fin pa.length := ⟨j, hjpa⟩
    have hidx : (Fin.cast hlen.symm j : Fin
        (sAbs.finalCompCFam p nba x dec σsAbs i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hraw : (pm.get jp).r = (pa.get jpa).r := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.r hget
    change (pf.get j).r = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change rankShift (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) (pm.get jp).r =
      ((sAbs.finalCompCFam p nba x dec σsAbs i).rank jpa).val
    change rankShift (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) (pm.get jp).r =
      rankShift (sAbs.allRanksFam p nba x dec σsAbs) (pa.get jpa).r
    rw [hranks, hraw]

/-- Successor step pools agree under an arbitrary merge strategy. -/
lemma stepPoolStrategy_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hranks : s.allRanksStrategy kinds (fun q x => δ q x) F σsE x =
      sAbs.allRanksFam p nba x dec σsAbs)
    (hcomps : ∀ i : Fin σ.m, SliceCorr
      (sAbs.finalCompCFam p nba x dec σsAbs i)
      ((s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map fun e =>
        (⟨e.s, rankShift (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) e.r⟩ :
          EEntry Q))) :
    (sAbs.finalStepFam p nba x dec σsAbs).stepPool =
      (s.transitionStrategy kinds (fun q x => δ q x) F σsE x).stepPool := by
  classical
  simp only [RawState.finalStepFam, FamStateE.transitionStrategy,
    FamStateE.stepPool, FamStateE.totalArity, SetupE.toSetup_m]
  have hAlen : (sAbs.allRanksFam p nba x dec σsAbs).length =
      (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x).length := by
    rw [hranks]
  nth_rewrite 1 [hAlen]
  change (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x).length +
      rawOffsetNatOf (fun i : Fin σ.toSetup.m =>
        sAbs.finalCompCFam p nba x dec σsAbs i) σ.toSetup.m _ =
    (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x).length +
      List.foldl (fun acc c => acc + List.length c) 0
        (List.ofFn fun i : Fin σ.toSetup.m =>
          List.map (fun e =>
            (⟨e.s, rankShift (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) e.r⟩ :
              EEntry Q))
            (s.mergedStrategy kinds (fun q x => δ q x) F σsE i x))
  rw [rawOffsetNatOf_eq_finSum, foldl_add_length_eq_sum]
  simp only [Nat.zero_add, List.map_ofFn, List.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hcomps i).length_eq

/-- **Generic executable transition correspondence.**  It is parameterized by
an arbitrary abstract `PluginFamily`, arbitrary per-tuple rule kinds, and an
arbitrary compatible merge strategy. -/
theorem transitionStrategy_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam p nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x))
    (hmK : s.mK kinds (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : {n : ℕ | n ∈ s.green kinds (fun q x => δ q x) F x} =
      sAbs.greenFam p nba x dec)
    (hstore : (sAbs.finalStepFam p nba x dec σsAbs).store =
      (↑(s.transitionStrategy kinds (fun q x => δ q x) F σsE x).store : Set Q)) :
    Corr σ (sAbs.finalStepFam p nba x dec σsAbs)
      (s.transitionStrategy kinds (fun q x => δ q x) F σsE x) := by
  classical
  have hmerged : ∀ i,
      (s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map toPre =
        sAbs.mergedFam p nba x dec σsAbs i :=
    fun i => mergedStrategy_map_eq δ s sAbs p F kinds i x dec σsE σsAbs hσ
      (hreloc i) hmK hgreen
  have hranks := allRanksStrategy_corr δ s sAbs p F kinds x dec σsE σsAbs hmerged
  have hcomps : ∀ i, SliceCorr (sAbs.finalCompCFam p nba x dec σsAbs i)
      ((s.mergedStrategy kinds (fun q x => δ q x) F σsE i x).map fun e =>
        (⟨e.s, rankShift
          (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x) e.r⟩ : EEntry Q)) :=
    fun i => finalCompStrategy_corr δ s sAbs p F kinds i x dec σsE σsAbs
      (hmerged i) hranks
  have hsp := stepPoolStrategy_corr δ s sAbs p F kinds x dec σsE σsAbs hranks hcomps
  refine ⟨?_, hsp, ?_, hstore⟩
  · change (sAbs.allRanksFam p nba x dec σsAbs).length =
      (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x).length
    rw [hranks]
  · intro i
    exact hcomps i

/-- Generic executable-run correspondence.  The per-step facts are uniform over
all corresponding states, so this theorem is independent of the concrete rule
assignment, partition, and merge strategy. -/
theorem runStrategy_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (w : ωSequence Symbol)
    (s0 : FamStateE Q σ) (s0Abs : RawState Q σ.toSetup)
    (h0 : Corr σ s0Abs s0)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs)
    (hreloc : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ (x : Symbol) (i : Fin σ.m),
        SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc kinds (fun q x => δ q x) F i x))
    (hmK : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        s.mK kinds (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        {r : ℕ | r ∈ s.green kinds (fun q x => δ q x) F x} =
          sAbs.greenFam p nba x dec)
    (hstore : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        (sAbs.finalStepFam p nba x dec σsAbs).store =
          (↑(s.transitionStrategy kinds (fun q x => δ q x) F σsE x).store : Set Q)) :
    ∀ n, Corr σ
      (RawState.runFam p nba dec σsAbs s0Abs w n)
      (FamStateE.runStrategy s0 kinds (fun q x => δ q x) F σsE w n) := by
  classical
  intro n
  induction n with
  | zero => simpa only [RawState.runFam_zero, FamStateE.runStrategy_zero] using h0
  | succ n ih =>
      rw [RawState.runFam_succ, FamStateE.runStrategy_succ]
      exact transitionStrategy_corr (fun q x => δ q x)
        (FamStateE.runStrategy s0 kinds (fun q x => δ q x) F σsE w n)
        (RawState.runFam p nba dec σsAbs s0Abs w n) p F kinds (w n) dec
        σsE σsAbs hσ
        (hreloc _ _ ih (w n)) (hmK _ _ ih (w n)) (hgreen _ _ ih (w n))
        (hstore _ _ ih (w n))

/-- Fully generic faithful-priority correspondence. -/
lemma prioFaithful_corr_gen {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmK : s.mK kinds (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : {n : ℕ | n ∈ s.green kinds (fun q x => δ q x) F x} =
      sAbs.greenFam p nba x dec) :
    s.prioFaithful kinds (fun q x => δ q x) F x =
      sAbs.prioFamFaithful p nba x dec := by
  unfold FamStateE.prioFaithful RawState.prioFamFaithful
  dsimp only
  rw [hmK]
  let k := sAbs.mKFam p nba x dec
  by_cases hg : k ∈ s.green kinds (fun q x => δ q x) F x
  · have hg' : k ∈ sAbs.greenFam p nba x dec := (Set.ext_iff.mp hgreen k).mp hg
    simp [k, hg, hg']
  · have hg' : k ∉ sAbs.greenFam p nba x dec := by
      intro h
      exact hg ((Set.ext_iff.mp hgreen k).mpr h)
    simp [k, hg, hg']

/-- Generic executable priority sequence from a generic run correspondence. -/
theorem runStrategyPrio_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (w : ωSequence Symbol)
    (s0 : FamStateE Q σ) (s0Abs : RawState Q σ.toSetup)
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hrun : ∀ n, Corr σ
      (RawState.runFam p nba dec σsAbs s0Abs w n)
      (FamStateE.runStrategy s0 kinds (fun q x => δ q x) F σsE w n))
    (hmK : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        s.mK kinds (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        {r : ℕ | r ∈ s.green kinds (fun q x => δ q x) F x} =
          sAbs.greenFam p nba x dec) :
    ∀ n,
      (FamStateE.runStrategy s0 kinds (fun q x => δ q x) F σsE w n).prioFaithful
        kinds (fun q x => δ q x) F (w n) =
      (RawState.runFam p nba dec σsAbs s0Abs w n).prioFamFaithful p nba (w n) dec := by
  intro n
  exact prioFaithful_corr_gen (fun q x => δ q x)
    (FamStateE.runStrategy s0 kinds (fun q x => δ q x) F σsE w n)
    (RawState.runFam p nba dec σsAbs s0Abs w n) p F kinds (w n) dec
    (hmK _ _ (hrun n) (w n)) (hgreen _ _ (hrun n) (w n))

omit [Fintype Q] in
/-- The executable responsibility union is the abstract managed union. -/
lemma coe_setupUniv : (↑(setupUniv σ) : Set Q) = Relocate.U σ.toSetup := by
  rw [setupUniv, coe_wallUnion σ σ.prtE (fun i => σ.toSetup.prt i) (fun i => rfl)]
  rfl

omit [Fintype Q] in
/-- Generic step-slice correspondence for the kind family. -/
lemma stepSlice_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (x : Symbol) :
    ∀ i : Fin σ.m,
      SliceCorr (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.stepSlice kinds δ F i x) := by
  intro i
  rcases hki : kinds i with _ | _ | _ | _
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        standardComponentRule := by simp [kindFamily, hki]
    exact stdStepSlice_corr_gen δ hδ s sAbs hcorr _ F hF kinds i x hrule hki
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        deterministicComponentRule := by simp [kindFamily, hki]
    exact detStepSlice_corr_gen δ hδ s sAbs hcorr _ kinds i x hrule hki
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        breakpointComponentRule := by simp [kindFamily, hki]
    rw [show s.stepSlice kinds δ F i x =
        (List.ofFn fun j : Fin (s.comps i).length =>
          [(⟨reducedSuccAt δ (s.comps i) j x ∩ F,
              s.poolSize + (((List.ofFn s.comps).take i.val).foldl
                (fun acc c => acc + c.length) 0) + (j : ℕ)⟩ : EEntry Q),
            (⟨reducedSuccAt δ (s.comps i) j x \ F,
              (s.comps i).get j |>.r⟩ : EEntry Q)]).flatten from by
      simp [FamStateE.stepSlice, hki]]
    have hoff : ((List.ofFn s.comps).take i.val).foldl
        (fun acc c => acc + c.length) 0 = sAbs.offset i := (offset_corr hcorr i).symm
    rw [hoff, ← hcorr.pool_eq]
    have hle : sAbs.poolSize + sAbs.offset i + (sAbs.comps i).arity ≤ sAbs.stepPool := by
      simpa [RawState.offset, RawState.rawOffsetNat] using sAbs.stepPool_bound i
    have hstepEq : sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i =
        MComponent.step nba (sAbs.comps i) x (sAbs.offset i) sAbs.stepPool hle := by
      simp only [RawState.stepCompFam, hrule, breakpointComponentRule]
    rw [hstepEq]
    exact stdStepSlice_corr δ hδ (sAbs.comps i) (s.comps i) (hcorr.comps i) F hF x hle
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q) := by
      simp [kindFamily, hki]
    exact acceptingBreakpointStepSlice_corr_gen δ hδ s sAbs hcorr _ F hF kinds i x _
      hrule hki

omit [Fintype Q] in
/-- The executable wrong-state set corresponds to the abstract `Wi`. -/
lemma wi_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (hstep : ∀ i : Fin σ.m,
      SliceCorr (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.stepSlice kinds δ F i x)) :
    ∀ i : Fin σ.m,
      (↑(s.wi kinds δ F i x) : Set Q) =
        sAbs.WiFam (kindFamily (Symbol := Symbol) σ kinds) nba x i := by
  intro i
  have h := coe_wrongSet σ
    (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
    (s.stepSlice kinds δ F i x) (hstep i) i
  simpa [FamStateE.wi, RawState.WiFam] using h

omit [Fintype Q] in
/-- The executable new rightmost set corresponds to the abstract `Snew`,
including the background-store contribution to the wall. -/
lemma snew_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (hstep : ∀ i : Fin σ.m,
      SliceCorr (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.stepSlice kinds δ F i x)) :
    ∀ i : Fin σ.m,
      (↑(s.snew kinds δ F i x) : Set Q) =
        sAbs.SnewFam (kindFamily (Symbol := Symbol) σ kinds) nba x i := by
  intro i
  have hwi := wi_corr_kindFamily δ s sAbs F kinds x hstep
  have hunionWi : (↑(Finset.univ.biUnion (fun j : Fin σ.m => s.wi kinds δ F j x)) : Set Q) =
      ⋃ j, sAbs.WiFam (kindFamily (Symbol := Symbol) σ kinds) nba x j :=
    coe_wallUnion σ (fun j => s.wi kinds δ F j x)
      (fun j => sAbs.WiFam (kindFamily (Symbol := Symbol) σ kinds) nba x j) hwi
  have hwallExec : (↑(s.wall kinds δ F x) : Set Q) =
      (sAbs.stepStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x ∩
          Relocate.U σ.toSetup) ∪
        ⋃ j, sAbs.WiFam (kindFamily (Symbol := Symbol) σ kinds) nba x j := by
    rw [FamStateE.wall, Finset.coe_union, Finset.coe_inter,
      coe_imageE δ hδ s.store x, ← hcorr.store_eq, coe_setupUniv, hunionWi]
    simp [RawState.stepStoreFam, kindFamily_store, backgroundStoreRule]
  have hwallAbs : sAbs.WallFam (kindFamily (Symbol := Symbol) σ kinds) nba x =
      (sAbs.stepStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x ∩
          Relocate.U σ.toSetup) ∪
        ⋃ j, sAbs.WiFam (kindFamily (Symbol := Symbol) σ kinds) nba x j := by
    simp [RawState.WallFam, kindFamily_store, backgroundStoreRule]
  have hstepU := coe_sliceUnion
    (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
    (s.stepSlice kinds δ F i x) (hstep i)
  have h := coe_snew (wallE := s.wall kinds δ F x)
    (prtE := σ.prtE i) (stepE := sliceUnion (s.stepSlice kinds δ F i x))
    (wallS := sAbs.WallFam (kindFamily (Symbol := Symbol) σ kinds) nba x)
    (prtS := σ.toSetup.prt i)
    (stepS := (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).Qt)
    (by rw [hwallExec, hwallAbs]) (by rfl) hstepU
  simpa [FamStateE.snew, RawState.SnewFam] using h

omit [Fintype Q] in
/-- Generic relocation and store-set correspondence for the kind family. -/
lemma relocStore_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (hnoLegacy : ∀ i : Fin σ.m, kinds i ≠ .legacyBreakpointRule)
    (hstep : ∀ i : Fin σ.m,
      SliceCorr (sAbs.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.stepSlice kinds δ F i x)) :
    ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.reloc kinds δ F i x) ∧
      (↑(s.relocStore kinds δ F i x).2.1 : Set Q) =
        (sAbs.relocCompStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).2.1 ∧
      (↑(s.relocStore kinds δ F i x).2.2 : Set Q) =
        (sAbs.relocCompStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x i).2.2 := by
  intro i
  have hwi := wi_corr_kindFamily δ s sAbs F kinds x hstep
  have hsnew := snew_corr_kindFamily δ hδ s sAbs hcorr F kinds x hstep
  have hstoreImg : (↑(imageE δ s.store x) : Set Q) =
      sAbs.stepStoreFam (kindFamily (Symbol := Symbol) σ kinds) nba x := by
    rw [coe_imageE δ hδ s.store x, ← hcorr.store_eq]
    simp [RawState.stepStoreFam, kindFamily_store, backgroundStoreRule]
  rcases hki : kinds i with _ | _ | _ | _
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        standardComponentRule := by simp [kindFamily, hki]
    exact stdRelocStore_corr_gen δ s sAbs hcorr _ F kinds i x hrule hki
      (hstep i) (hwi i) (hsnew i)
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        deterministicComponentRule := by simp [kindFamily, hki]
    exact detRelocStore_corr_gen δ s sAbs hcorr _ F kinds i x hrule hki
      (hstep i) (hwi i) (hsnew i)
  · exact absurd hki (hnoLegacy i)
  · have hrule : (kindFamily (Symbol := Symbol) σ kinds).component.ruleOf i =
        acceptingBreakpointComponentRule (↑(σ.prtE i) : Set Q) := by
      simp [kindFamily, hki]
    exact acceptingBreakpointRelocStore_corr δ s sAbs hcorr _ F kinds i x hrule hki
      hstoreImg (hstep i) (hwi i) (hsnew i)

/-- **Generic executable transition correspondence for the kind family.** -/
theorem transitionStrategy_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (hcorr : Corr σ sAbs s)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs)
    (hnoLegacy : ∀ i : Fin σ.m, kinds i ≠ .legacyBreakpointRule) :
    Corr σ
      (sAbs.finalStepFam (kindFamily (Symbol := Symbol) σ kinds) nba x dec σsAbs)
      (s.transitionStrategy kinds δ F σsE x) := by
  classical
  have hstep := stepSlice_corr_kindFamily δ hδ s sAbs hcorr F hF kinds x
  have hrelocStore := relocStore_corr_kindFamily δ hδ s sAbs hcorr F kinds x hnoLegacy hstep
  have hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (kindFamily (Symbol := Symbol) σ kinds) nba x i)
        (s.reloc kinds δ F i x) := fun i => (hrelocStore i).1
  have hgreen := green_corr_kindFamily δ s sAbs F hF kinds x dec hreloc
  have hred := red_corr_kindFamily δ s sAbs F kinds x dec hreloc
  have hevents := events_corr_kindFamily δ s sAbs F kinds x dec hgreen hred
  have hmK := mK_corr_kindFamily δ s sAbs F kinds x dec hcorr.stepPool_eq.symm hevents
  have hstore := store_corr_kindFamily δ hδ s sAbs hcorr F kinds x dec σsE σsAbs
    (fun i => (hrelocStore i).2.1) (fun i => (hrelocStore i).2.2)
  exact transitionStrategy_corr δ s sAbs (kindFamily (Symbol := Symbol) σ kinds) F
    kinds x dec σsE σsAbs hσ hreloc hmK hgreen hstore


/-- Generic executable-run correspondence for the kind family. -/
theorem runStrategy_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (w : ωSequence Symbol) (s0 : FamStateE Q σ)
    (s0Abs : RawState Q σ.toSetup) (h0 : Corr σ s0Abs s0)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs)
    (hnoLegacy : ∀ i : Fin σ.m, kinds i ≠ .legacyBreakpointRule) :
    ∀ n, Corr σ
      (RawState.runFam (kindFamily (Symbol := Symbol) σ kinds) nba dec σsAbs s0Abs w n)
      (FamStateE.runStrategy s0 kinds δ F σsE w n) := by
  intro n
  induction n with
  | zero => simpa only [RawState.runFam_zero, FamStateE.runStrategy_zero] using h0
  | succ n ih =>
      rw [RawState.runFam_succ, FamStateE.runStrategy_succ]
      exact transitionStrategy_corr_kindFamily δ hδ _ _ ih F hF kinds (w n) dec
        σsE σsAbs hσ hnoLegacy

/-- Generic faithful-priority sequence correspondence for the kind family. -/
theorem runStrategyPrio_corr_kindFamily {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (w : ωSequence Symbol) (s0 : FamStateE Q σ)
    (s0Abs : RawState Q σ.toSetup) (h0 : Corr σ s0Abs s0)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σsE σsAbs)
    (hnoLegacy : ∀ i : Fin σ.m, kinds i ≠ .legacyBreakpointRule) :
    ∀ n,
      (FamStateE.runStrategy s0 kinds δ F σsE w n).prioFaithful
        kinds δ F (w n) =
      (RawState.runFam (kindFamily (Symbol := Symbol) σ kinds) nba dec σsAbs
        s0Abs w n).prioFamFaithful (kindFamily (Symbol := Symbol) σ kinds)
          nba (w n) dec := by
  intro n
  let sE := FamStateE.runStrategy s0 kinds δ F σsE w n
  let sA := RawState.runFam (kindFamily (Symbol := Symbol) σ kinds) nba dec σsAbs
    s0Abs w n
  have hcorr : Corr σ sA sE :=
    runStrategy_corr_kindFamily δ hδ w s0 s0Abs h0 F hF kinds dec σsE σsAbs
      hσ hnoLegacy n
  have hstep : ∀ i : Fin σ.m,
      SliceCorr (sA.stepCompFam (kindFamily (Symbol := Symbol) σ kinds) nba (w n) i)
        (sE.stepSlice kinds δ F i (w n)) :=
    stepSlice_corr_kindFamily δ hδ sE sA hcorr F hF kinds (w n)
  have hrelocStore := relocStore_corr_kindFamily δ hδ sE sA hcorr F kinds (w n)
    hnoLegacy hstep
  have hreloc : ∀ i : Fin σ.m,
      SliceCorr (sA.relocCompFam (kindFamily (Symbol := Symbol) σ kinds) nba (w n) i)
        (sE.reloc kinds δ F i (w n)) := fun i => (hrelocStore i).1
  have hgreen := green_corr_kindFamily δ sE sA F hF kinds (w n) dec hreloc
  have hred := red_corr_kindFamily δ sE sA F kinds (w n) dec hreloc
  have hevents := events_corr_kindFamily δ sE sA F kinds (w n) dec hgreen hred
  have hmK := mK_corr_kindFamily δ sE sA F kinds (w n) dec hcorr.stepPool_eq.symm hevents
  exact prioFaithful_corr_gen δ sE sA (kindFamily (Symbol := Symbol) σ kinds) F
    kinds (w n) dec hmK hgreen

omit [Fintype Q] in
/-- The executable and abstract family initial states correspond. -/
lemma init_corr (nba : NA.Buchi Q Symbol) (σ : SetupE Q)
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start) :
    Corr σ (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup)
      (FamStateE.init startE σ) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [FamStateE.init, FamStateE.stepPool, FamStateE.totalArity, RawState.initFam]
    rw [foldl_add_length_eq_sum]
    simp [Function.comp_def, List.ofFn_const, List.sum_replicate]
  · intro i
    refine ⟨rfl, ?_, ?_⟩
    · intro j
      have hj0 : (j : ℕ) = 0 := by
        have := j.isLt
        simpa [FamStateE.init] using this
      have hj : j = ⟨0, by simp [FamStateE.init]⟩ := Fin.ext hj0
      rw [hj]
      change ((startE ∩ σ.prtE i : Finset Q) : Set Q) = nba.start ∩ ↑(σ.prtE i)
      rw [← hstart]
      simp
    · intro j
      have hj0 : (j : ℕ) = 0 := by
        have := j.isLt
        simpa [FamStateE.init] using this
      have hj : j = ⟨0, by simp [FamStateE.init]⟩ := Fin.ext hj0
      rw [hj]
      simp [FamStateE.init, RawState.initFam]
  · simp [FamStateE.init, RawState.initFam, emptyStoreRule]

/-- The all-deterministic executable run corresponds to the abstract family run. -/
theorem detRun_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (σ : SetupE Q) {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind)
    (hdet : ∀ i, kinds i = .deterministicRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) :
    ∀ n, Corr σ
      (RawState.runFam (allDetPlugin (Symbol := Symbol) σ) nba dec
        (identityMergeStrategy Q)
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup) w n)
      (FamStateE.run (FamStateE.init startE σ) kinds (fun q x => δ q x) F w n) := by
  intro n
  induction n with
  | zero =>
      simpa only [RawState.runFam_zero, FamStateE.runZero] using
        init_corr nba σ hstart
  | succ n ih =>
      rw [RawState.runFam_succ, FamStateE.runSucc]
      exact detTransition_corr_auto (fun q x => δ q x) hδ _ _ ih F kinds (w n) dec hdet
        (run_store_empty_of_det (s0 := FamStateE.init startE σ) rfl kinds
          (fun q x => δ q x) F hdet w n)

/-- The all-standard executable run corresponds to the abstract family run. -/
theorem stdRun_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (σ : SetupE Q) {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (kinds : Fin σ.m → RuleKind)
    (hstd : ∀ i, kinds i = .standardRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) :
    ∀ n, Corr σ
      (RawState.runFam (allStdPlugin (Symbol := Symbol) σ) nba dec
        (identityMergeStrategy Q)
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup) w n)
      (FamStateE.run (FamStateE.init startE σ) kinds (fun q x => δ q x) F w n) := by
  intro n
  induction n with
  | zero =>
      simpa only [RawState.runFam_zero, FamStateE.runZero] using
        init_corr nba σ hstart
  | succ n ih =>
      rw [RawState.runFam_succ, FamStateE.runSucc]
      exact stdTransition_corr_auto (fun q x => δ q x) hδ _ _ ih F hF kinds (w n) dec hstd
        (run_store_empty_of_std (s0 := FamStateE.init startE σ) rfl kinds
          (fun q x => δ q x) F hstd w n)


/-- Executable and abstract deterministic priority sequences agree. -/
theorem detRunPrio_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (σ : SetupE Q) {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (n : ℕ) :
    (FamStateE.run (FamStateE.init startE σ)
        (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F w n).prioFaithful
        (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F (w n) =
      (RawState.runFam (allDetPlugin (Symbol := Symbol) σ) nba dec
        (identityMergeStrategy Q)
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup)
        w n).prioFamFaithful (allDetPlugin (Symbol := Symbol) σ) nba (w n) dec := by
  classical
  have hcorr := detRun_corr δ hδ σ hstart F
    (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun _ => rfl) dec w n
  exact detPrio_corr_of_corr δ hδ _ _ hcorr F hF (w n) dec
    (run_store_empty_of_det (s0 := FamStateE.init startE σ) rfl
      (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F
      (fun _ => rfl) w n)


/-- Executable and abstract standard priority sequences agree. -/
theorem stdRunPrio_corr {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (σ : SetupE Q) {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (n : ℕ) :
    (FamStateE.run (FamStateE.init startE σ)
        (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F w n).prioFaithful
        (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F (w n) =
      (RawState.runFam (allStdPlugin (Symbol := Symbol) σ) nba dec
        (identityMergeStrategy Q)
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup)
        w n).prioFamFaithful (allStdPlugin (Symbol := Symbol) σ) nba (w n) dec := by
  classical
  have hcorr := stdRun_corr δ hδ σ hstart F hF
    (fun _ : Fin σ.m => RuleKind.standardRule) (fun _ => rfl) dec w n
  exact stdPrio_corr_of_corr δ hδ _ _ hcorr F hF (w n) dec
    (run_store_empty_of_std (s0 := FamStateE.init startE σ) rfl
      (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F
      (fun _ => rfl) w n)

end FamStateE

/-- Legacy regression DPA: the executable family with the empty-store
    `FamStateE.transition`.  This is used only by the breakpoint
    counterexamples; production uses `familyDPAEFaithfulStrategy`. -/
def legacyFamilyDPAE {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] (σ : SetupE Q)
    (start : Finset Q) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) :
    DPA (FamStateE Q σ) Symbol where
  tr s x := s.transition kinds δ F x
  start := FamStateE.init start σ
  prio s x := s.prio kinds δ F x

/-- Legacy regression DPA with the faithful priority encoding but the
    empty-store `FamStateE.transition`.  Production uses
    `familyDPAEFaithfulStrategy`. -/
def legacyFamilyDPAEFaithful {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] (σ : SetupE Q)
    (start : Finset Q) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) :
    DPA (FamStateE Q σ) Symbol where
  tr s x := s.transition kinds δ F x
  start := FamStateE.init start σ
  prio s x := s.prioFaithful kinds δ F x

/-- Generic faithful executable DPA: arbitrary setup, per-tuple rule kinds, and
executable merge strategy. -/
def familyDPAEFaithfulStrategy {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]
    (σ : SetupE Q) (start : Finset Q) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (σsE : EMergeStrategy Q) :
    DPA (FamStateE Q σ) Symbol where
  tr s x := s.transitionStrategy kinds δ F σsE x
  start := FamStateE.init start σ
  prio s x := s.prioFaithful kinds δ F x

namespace FamStateE

variable {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]

/-- Generic faithful executable DPA run. -/
lemma familyDPAEFaithfulStrategyRunEq (σ : SetupE Q) (start : Finset Q)
    (kinds : Fin σ.m → RuleKind) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σsE : EMergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (familyDPAEFaithfulStrategy σ start kinds δ F σsE).run w n =
      FamStateE.runStrategy (FamStateE.init start σ) kinds δ F σsE w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, ih]; rfl

/-- Generic faithful executable priority sequence. -/
theorem familyDPAEFaithfulStrategy_prioSeq_eq {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (σ : SetupE Q) {startE : Finset Q}
    (p : PluginFamily Q Symbol σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σsE : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (w : ωSequence Symbol)
    (hrun : ∀ n, Corr σ
      (RawState.runFam p nba dec σsAbs
        (RawState.initFam p.store nba σ.toSetup) w n)
      (FamStateE.runStrategy (FamStateE.init startE σ) kinds
        (fun q x => δ q x) F σsE w n))
    (hmK : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        s.mK kinds (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : ∀ (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup),
      Corr σ sAbs s → ∀ x : Symbol,
        {r : ℕ | r ∈ s.green kinds (fun q x => δ q x) F x} =
          sAbs.greenFam p nba x dec) :
    ∀ n,
      (familyDPAEFaithfulStrategy σ startE kinds (fun q x => δ q x) F σsE).prioSeq w n =
      (RawState.runFam p nba dec σsAbs
        (RawState.initFam p.store nba σ.toSetup) w n).prioFamFaithful
          p nba (w n) dec := by
  intro n
  rw [DPA.prioSeq, familyDPAEFaithfulStrategyRunEq]
  exact runStrategyPrio_corr (fun q x => δ q x) w
    (FamStateE.init startE σ) (RawState.initFam p.store nba σ.toSetup)
    p F kinds dec σsE σsAbs hrun hmK hgreen n

/-- The faithful executable family DPA run is the executable family run. -/
lemma legacyFamilyDPAEFaithfulRunEq {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]
    (σ : SetupE Q) (start : Finset Q) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) (n : ℕ) :
    (legacyFamilyDPAEFaithful σ start kinds δ F).run w n =
      FamStateE.run (FamStateE.init start σ) kinds δ F w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, ih]; rfl

/-- Faithful executable priority sequence equals the abstract deterministic
family priority sequence. -/
theorem legacyFamilyDPAEFaithful_prioSeq_eq {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (σ : SetupE Q) {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (n : ℕ) :
    (legacyFamilyDPAEFaithful σ startE
        (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F).prioSeq w n =
      (RawState.runFam (allDetPlugin (Symbol := Symbol) σ) nba dec
        (identityMergeStrategy Q)
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup)
        w n).prioFamFaithful (allDetPlugin (Symbol := Symbol) σ) nba (w n) dec := by
  classical
  rw [DPA.prioSeq, legacyFamilyDPAEFaithfulRunEq]
  exact detRunPrio_corr δ hδ σ hstart F hF dec w n


/-- Faithful executable priority sequence equals the abstract all-standard
family priority sequence. -/
theorem legacyFamilyDPAEFaithful_prioSeq_eq_std {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (σ : SetupE Q) {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start)
    (F : Finset Q) (hF : (↑F : Set Q) = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (w : ωSequence Symbol) (n : ℕ) :
    (legacyFamilyDPAEFaithful σ startE
        (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F).prioSeq w n =
      (RawState.runFam (allStdPlugin (Symbol := Symbol) σ) nba dec
        (identityMergeStrategy Q)
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ.toSetup)
        w n).prioFamFaithful (allStdPlugin (Symbol := Symbol) σ) nba (w n) dec := by
  classical
  rw [DPA.prioSeq, legacyFamilyDPAEFaithfulRunEq]
  exact stdRunPrio_corr δ hδ σ hstart F hF dec w n

end FamStateE

/-- The family DPA's run is the iterated executable family transition. -/
lemma legacyFamilyDPAERunEq {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]
    (σ : SetupE Q) (start : Finset Q) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) (n : ℕ) :
    (legacyFamilyDPAE σ start kinds δ F).run w n
      = FamStateE.run (FamStateE.init start σ) kinds δ F w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, ih]; rfl

/-- The family DPA's priority sequence is the executable priority sequence. -/
lemma legacyFamilyDPAEPrioSeqEq {Q Symbol : Type*} [DecidableEq Q] [Fintype Q]
    (σ : SetupE Q) (start : Finset Q) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (w : ωSequence Symbol) (n : ℕ) :
    (legacyFamilyDPAE σ start kinds δ F).prioSeq w n
      = FamStateE.prioSeq (FamStateE.init start σ) kinds δ F w n := by
  rw [DPA.prioSeq, legacyFamilyDPAERunEq]
  rfl

/-! ## The abstract mechanism behind the store-release counterexample

The breakpoint rule receives `s.store` (the store of the *current* macro-state)
and, when the stepped tuple is empty, inserts it into the freshly appended
rightmost set without a `StoreRule.step`.  With the packaged `emptyStoreRule`
the successor store is exactly the union of the deferred sets, so a deferred
state misses one letter before it is released.
-/

/-- A component with empty tracked set has empty sets. -/
lemma setsEqEmptyOfQtEqEmpty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (h : c.Qt = ∅) (j : Fin c.arity) :
    c.sets j = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hmem : q ∈ c.Qt := Set.mem_iUnion.mpr ⟨j, hq⟩
  rw [h] at hmem
  exact hmem

/-- Standard relocation of an empty component tracks exactly the incoming set. -/
lemma standardRelocateQtOfEmpty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).Qt = incoming := by
  ext q
  constructor
  · intro hq
    rw [MComponent.Qt, Set.mem_iUnion] at hq
    obtain ⟨j, hj⟩ := hq
    cases j using Fin.lastCases with
    | last => simpa [standardRelocate, Fin.lastCases_last] using hj
    | cast j' =>
      have hset := setsEqEmptyOfQtEqEmpty c hQt j'
      simp [standardRelocate, Fin.lastCases_castSucc, hset] at hj
  · intro hq
    exact Set.mem_iUnion.mpr ⟨Fin.last c.arity,
      by simpa [standardRelocate, Fin.lastCases_last] using hq⟩

/-- **Root cause of the breakpoint store-release counterexample.**  If the
    stepped component is empty, `breakpointRelocateStore` puts the *current*
    store (not a stepped store) into the relocated tuple, together with the
    incoming set. -/
lemma breakpointRelocateStoreQtOfEmpty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1.Qt = incoming ∪ store := by
  have hinU : Disjoint (incoming ∪ store) c.Qt := by
    rw [hQt]
    exact Set.disjoint_empty _
  have h : breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin
      = (standardRelocate c wrong (incoming ∪ store) freshRank poolSize'
          hfresh hle hpoolFresh hinU, ∅, store) := by
    simp [breakpointRelocateStore, hQt]
  rw [h]
  exact standardRelocateQtOfEmpty c wrong (incoming ∪ store) freshRank poolSize'
    hfresh hle hpoolFresh hinU hQt

/-- With the packaged `emptyStoreRule`, the successor store is exactly the
    union of the deferred sets.  (The released part is dropped by the store
    rule, so it can only re-enter through a component.) -/
lemma relocStateFamStoreOfEmptyStore {Q Symbol : Type*} {σ : ModularSetup Q}
    (p : PluginFamily Q Symbol σ)
    (hstore : p.store = emptyStoreRule (Q := Q) (Symbol := Symbol))
    (s : RawState Q σ) (nba : NA.Buchi Q Symbol) (x : Symbol) :
    (s.relocStateFam p nba x).store
      = ⋃ i, (s.relocCompStoreFam p nba x i).2.1 := by
  unfold RawState.relocStateFam
  rw [hstore]
  simp [emptyStoreRule]

/-- **Abstract breakpoint release.**  If tuple `i` uses the breakpoint rule and
    its stepped component is empty, its relocated tracked set is exactly
    `Snew ∪ s.store`, where `s.store` is the current (unstepped) store. -/
lemma breakpointFamRelocCompQtOfStepEmpty {Q Symbol : Type*}
    {σ : ModularSetup Q} (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m)
    (hrule : p.component.ruleOf i
      = breakpointComponentRule (Q := Q) (Symbol := Symbol))
    (hQt : (s.stepCompFam p nba x i).Qt = ∅) :
    (s.relocCompFam p nba x i).Qt = s.SnewFam p nba x i ∪ s.stepStoreFam p nba x := by
  classical
  unfold RawState.relocCompFam RawState.relocCompStoreFam
  rw [hrule]
  exact breakpointRelocateStoreQtOfEmpty (s.stepCompFam p nba x i)
    (s.WiFam p nba x i) (s.SnewFam p nba x i) (s.stepStoreFam p nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq')
    hQt

/-! ## Counterexample 1: breakpoint on a non-rejecting (not all-accepting) SCC

The NBA has an SCC `{0, 1}` containing the accepting state `0`.  On the word
`1^ω` the only run is `0 → 1 → 1 → …`, which never returns to `0`; the NBA
rejects.  The breakpoint tuple for `{0, 1}` survives at rank `0` and marks the
surviving (non-accepting!) set green, so the DPA emits priority `2` forever and
accepts.
-/

namespace BreakpointNonRejecting

/-- The three states of the witness. -/
abbrev Q := Fin 3

/-- Transitions: `0 --0--> 2`, `0 --1--> 1`, `1 --0--> 0`, `1 --1--> 1`,
    and the sink `2` loops on both letters. -/
def delta : Q → Fin 2 → Finset Q
  | 0, 0 => {2}
  | 0, 1 => {1}
  | 1, 0 => {0}
  | 1, 1 => {1}
  | 2, _ => {2}

/-- The accepting states. -/
def accept : Finset Q := {0}

/-- One tuple for the non-rejecting SCC `{0, 1}` (breakpoint rule) and one
    ranked tuple for the rejecting sink `{2}` (standard rule). -/
def setup : SetupE Q where
  m := 2
  prtE
    | 0 => {0, 1}
    | 1 => {2}
  prtE_pairwise := by decide

/-- The rule assignment: breakpoint for the active SCC, standard for the
    rejecting buffer tuple. -/
def kinds : Fin setup.m → RuleKind := ![.legacyBreakpointRule, .standardRule]

/-- The initial states. -/
def start : Finset Q := {0}

/-- The NBA of the witness. -/
def nba : NA.Buchi Q (Fin 2) where
  Tr q x q' := q' ∈ delta q x
  start := ↑start
  accept := ↑accept

/-- The periodic word `1^ω`. -/
def word : ωSequence (Fin 2) := ⟨fun _ => 1⟩

/-- The initial executable family state. -/
def s0 : FamStateE Q setup :=
  { poolSize := 2
    comps := ![[⟨{0}, 0⟩], [⟨∅, 1⟩]]
    store := ∅ }

/-- The fixed point of the run: one tracked state `1` at rank `0`. -/
def s1 : FamStateE Q setup :=
  { poolSize := 1
    comps := ![[⟨{1}, 0⟩], []]
    store := ∅ }

/-- Initial state agrees with `init`. -/
example : FamStateE.init start setup = s0 := by decide

/-- One step reaches the fixed point. -/
example : s0.transition kinds delta accept 1 = s1 := by decide

/-- The fixed point is preserved by `1`. -/
example : s1.transition kinds delta accept 1 = s1 := by decide

/-- The first priority is even. -/
example : s0.prio kinds delta accept 1 = 2 := by decide

/-- The fixed-point priority is even. -/
example : s1.prio kinds delta accept 1 = 2 := by decide

/-- The run reaches `s1` after one step. -/
lemma runOne : FamStateE.run (FamStateE.init start setup) kinds delta accept word 1
    = s1 := by
  rw [FamStateE.runSucc, FamStateE.runZero]
  rw [show FamStateE.init start setup = s0 from by decide]
  exact (by decide : s0.transition kinds delta accept 1 = s1)

/-- The run stays at `s1`. -/
lemma runAddOne (k : ℕ) :
    FamStateE.run (FamStateE.init start setup) kinds delta accept word (1 + k)
      = s1 := by
  induction k with
  | zero => simpa using runOne
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 from by omega,
      FamStateE.runSucc, ih]
    exact (by decide : s1.transition kinds delta accept 1 = s1)

/-- Every priority from step `1` on is `2`. -/
lemma prioSeqEqTwo {n : ℕ} (hn : 1 ≤ n) :
    FamStateE.prioSeq (FamStateE.init start setup) kinds delta accept word n = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [FamStateE.prioSeq, runAddOne k]
  exact (by decide : s1.prio kinds delta accept 1 = 2)

/-- The executable family DPA accepts `1^ω`. -/
theorem dpaAccepts :
    ωAcceptor.Accepts (legacyFamilyDPAE setup start kinds delta accept) word := by
  refine ⟨2, ⟨1, by omega⟩, ?_, ?_⟩
  · rw [Filter.frequently_atTop]
    intro a
    refine ⟨max 1 a, le_max_right _ _, ?_⟩
    rw [legacyFamilyDPAEPrioSeqEq]
    exact prioSeqEqTwo (le_max_left _ _)
  · intro p hp
    rw [Filter.not_frequently]
    exact Filter.eventually_atTop.2 ⟨1, fun n hn => by
      have h2 : (legacyFamilyDPAE setup start kinds delta accept).prioSeq word n = 2 := by
        rw [legacyFamilyDPAEPrioSeqEq]
        exact prioSeqEqTwo hn
      omega⟩

/-- The NBA rejects `1^ω`: the only run is `0 → 1 → 1 → …`. -/
theorem nbaRejects : ¬ ωAcceptor.Accepts nba word := by
  rintro ⟨ss, hrun, hfreq⟩
  have hstart : ss 0 ∈ start := hrun.start
  have htrans := hrun.trans
  have h0 : ss 0 = 0 := by simpa [nba, start] using hstart
  have h1 : ss 1 = 1 := by
    have ht := htrans 0
    rw [h0] at ht
    change nba.Tr 0 (1 : Fin 2) (ss 1) at ht
    simpa [nba, delta] using ht
  have hge : ∀ n, ss (1 + n) = 1 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [show 1 + (n + 1) = (1 + n) + 1 from by omega]
      have ht := htrans (1 + n)
      rw [ih] at ht
      change nba.Tr 1 (1 : Fin 2) (ss (1 + n + 1)) at ht
      simpa [nba, delta] using ht
  have hev : ∀ᶠ n in atTop, ss n ∉ nba.accept := by
    refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hge k]
    simp [nba, accept]
  exact (Filter.not_frequently.mpr hev) hfreq

/-- **Breakpoint is unsound on non-rejecting, not all-accepting SCCs:** the
    executable breakpoint family DPA accepts `1^ω` while the NBA rejects it. -/
theorem breakpointNonRejectingCounterexample :
    ωAcceptor.Accepts (legacyFamilyDPAE setup start kinds delta accept) word ∧
      ¬ ωAcceptor.Accepts nba word :=
  ⟨dpaAccepts, nbaRejects⟩

end BreakpointNonRejecting

/-! ## Counterexample 2: breakpoint on all-accepting SCCs with the unstepped store

All three active SCCs `{0}`, `{1}`, `{2}` are singleton all-accepting SCCs, and
the only rejecting state `{3}` sits in one ranked standard buffer tuple.  The
word is `(0, 0, 1)^ω`.

The store-release bug: at the first `0`, the tuple of `{1}` steps to the sink
`3` (so its stepped component is empty) and defers the incoming state `2` to
the store.  At the next `0`, that tuple is empty and releases the stored `2`
*without stepping it*, so the letter `0` (which would send `2` to the sink `3`)
is skipped.  The released `2` is then in place for the following `1`, which
sends it to `0`; from there `0` loops and the DPA accepts.  The NBA has no
accepting run: every run reaches the sink and stays there.
-/

namespace BreakpointStoreRelease

/-- The four states of the witness. -/
abbrev Q := Fin 4

/-- Transitions: `0` loops, `1 --0--> 2`, `1 --1--> 3`, `2 --0--> 3`,
    `2 --1--> 0`, and the sink `3` loops. -/
def delta : Q → Fin 2 → Finset Q
  | 0, _ => {0}
  | 1, 0 => {2}
  | 1, 1 => {3}
  | 2, 0 => {3}
  | 2, 1 => {0}
  | 3, _ => {3}

/-- The accepting states. -/
def accept : Finset Q := {0, 1, 2}

/-- Three all-accepting SCC tuples (breakpoint rule) plus one ranked rejecting
    buffer tuple `{3}` (standard rule). -/
def setup : SetupE Q where
  m := 4
  prtE
    | 0 => {0}
    | 1 => {2}
    | 2 => {1}
    | 3 => {3}
  prtE_pairwise := by decide

/-- The rule assignment. -/
def kinds : Fin setup.m → RuleKind :=
  ![.legacyBreakpointRule, .legacyBreakpointRule, .legacyBreakpointRule, .standardRule]

/-- The initial states. -/
def start : Finset Q := {1, 2}

/-- The NBA of the witness. -/
def nba : NA.Buchi Q (Fin 2) where
  Tr q x q' := q' ∈ delta q x
  start := ↑start
  accept := ↑accept

/-- The periodic word `(0, 0, 1)^ω`. -/
def word : ωSequence (Fin 2) :=
  ⟨fun n => if n % 3 = 2 then 1 else 0⟩

/-- The initial executable family state. -/
def s0 : FamStateE Q setup :=
  { poolSize := 4
    comps := ![[⟨∅, 0⟩], [⟨{2}, 1⟩], [⟨{1}, 2⟩], [⟨∅, 3⟩]]
    store := ∅ }

/-- After the first `0`: the store holds `2`, the buffer holds the sink `3`. -/
def s1 : FamStateE Q setup :=
  { poolSize := 1
    comps := ![[], [], [], [⟨{3}, 0⟩]]
    store := {2} }

/-- After the second `0`: the stored `2` has been released (unstepped), and the
    other tuples are repopulated. -/
def s2 : FamStateE Q setup :=
  { poolSize := 4
    comps := ![[⟨{2}, 1⟩], [⟨{2}, 2⟩], [⟨{2}, 3⟩], [⟨{3}, 0⟩]]
    store := ∅ }

/-- After the `1`: the released `2` reaches `0`; the state is a fixed point. -/
def s3 : FamStateE Q setup :=
  { poolSize := 2
    comps := ![[⟨{0}, 1⟩], [], [], [⟨{3}, 0⟩]]
    store := ∅ }

/-- Initial state agrees with `init`. -/
example : FamStateE.init start setup = s0 := by decide

/-- First step (letter `0`): defer `2`, empty the active tuples. -/
example : s0.transition kinds delta accept 0 = s1 := by decide

/-- Second step (letter `0`): release the unstepped `2`. -/
example : s1.transition kinds delta accept 0 = s2 := by decide

/-- Third step (letter `1`): the released `2` reaches `0`. -/
example : s2.transition kinds delta accept 1 = s3 := by decide

/-- The fixed point is preserved by `0`. -/
example : s3.transition kinds delta accept 0 = s3 := by decide

/-- The fixed point is preserved by `1`. -/
example : s3.transition kinds delta accept 1 = s3 := by decide

/-- The first priority is `1` (odd). -/
example : s0.prio kinds delta accept 0 = 1 := by decide

/-- The second priority is `3` (odd). -/
example : s1.prio kinds delta accept 0 = 3 := by decide

/-- The third priority is `2` (even). -/
example : s2.prio kinds delta accept 1 = 4 := by decide

/-- The fixed-point priorities are `2` (even). -/
example : s3.prio kinds delta accept 0 = 4 := by decide

example : s3.prio kinds delta accept 1 = 4 := by decide

/-- `word 0 = 0`. -/
lemma wordZero : word 0 = 0 := by decide

/-- `word 1 = 0`. -/
lemma wordOne : word 1 = 0 := by decide

/-- `word 2 = 1`. -/
lemma wordTwo : word 2 = 1 := by decide

/-- Every letter is either `0` or `1`. -/
lemma wordZeroOrOne (n : ℕ) : word n = 0 ∨ word n = 1 := by
  change (if n % 3 = 2 then (1 : Fin 2) else 0) = 0 ∨
    (if n % 3 = 2 then (1 : Fin 2) else 0) = 1
  by_cases h : n % 3 = 2 <;> simp [h]

/-- One step reaches `s1`. -/
lemma runOne : FamStateE.run (FamStateE.init start setup) kinds delta accept word 1
    = s1 := by
  rw [FamStateE.runSucc, FamStateE.runZero]
  rw [show FamStateE.init start setup = s0 from by decide, wordZero]
  exact (by decide : s0.transition kinds delta accept 0 = s1)

/-- Two steps reach `s2`. -/
lemma runTwo : FamStateE.run (FamStateE.init start setup) kinds delta accept word 2
    = s2 := by
  rw [FamStateE.runSucc, runOne, wordOne]
  exact (by decide : s1.transition kinds delta accept 0 = s2)

/-- Three steps reach the fixed point `s3`. -/
lemma runThree : FamStateE.run (FamStateE.init start setup) kinds delta accept word 3
    = s3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, FamStateE.runSucc, runTwo, wordTwo]
  exact (by decide : s2.transition kinds delta accept 1 = s3)

/-- The fixed point is reached from step `3` on. -/
lemma runThreeAdd (k : ℕ) :
    FamStateE.run (FamStateE.init start setup) kinds delta accept word (3 + k)
      = s3 := by
  induction k with
  | zero => simpa using runThree
  | succ k ih =>
    rw [show 3 + (k + 1) = (3 + k) + 1 from by omega,
      FamStateE.runSucc, ih]
    rcases wordZeroOrOne (3 + k) with h | h
    · rw [h]; exact (by decide : s3.transition kinds delta accept 0 = s3)
    · rw [h]; exact (by decide : s3.transition kinds delta accept 1 = s3)

/-- Every priority from step `3` on is the even value `4`. -/
lemma prioSeqEqFourOfThreeLe {n : ℕ} (hn : 3 ≤ n) :
    FamStateE.prioSeq (FamStateE.init start setup) kinds delta accept word n = 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [FamStateE.prioSeq, runThreeAdd k]
  rcases wordZeroOrOne (3 + k) with h | h
  · rw [h]; exact (by decide : s3.prio kinds delta accept 0 = 4)
  · rw [h]; exact (by decide : s3.prio kinds delta accept 1 = 4)

/-- The executable family DPA accepts `(0, 0, 1)^ω`. -/
theorem dpaAccepts :
    ωAcceptor.Accepts (legacyFamilyDPAE setup start kinds delta accept) word := by
  refine ⟨4, ⟨2, by omega⟩, ?_, ?_⟩
  · rw [Filter.frequently_atTop]
    intro a
    refine ⟨max 3 a, le_max_right _ _, ?_⟩
    rw [legacyFamilyDPAEPrioSeqEq]
    exact prioSeqEqFourOfThreeLe (le_max_left _ _)
  · intro p hp
    rw [Filter.not_frequently]
    exact Filter.eventually_atTop.2 ⟨3, fun n hn hpn => by
      have h2 := prioSeqEqFourOfThreeLe (n := n) hn
      rw [legacyFamilyDPAEPrioSeqEq] at hpn
      omega⟩

/-- The NBA rejects `(0, 0, 1)^ω`: every run reaches the sink `3` and stays. -/
theorem nbaRejects : ¬ ωAcceptor.Accepts nba word := by
  rintro ⟨ss, hrun, hfreq⟩
  have hstart : ss 0 ∈ start := hrun.start
  have htrans := hrun.trans
  have h0 : ss 0 = 1 ∨ ss 0 = 2 := by
    simpa [nba, start] using hstart
  have hsink : ∀ {q : Q} {x : Fin 2}, nba.Tr 3 x q → q = 3 := by
    intro q x h
    fin_cases x <;> simpa [nba, delta] using h
  have h2 : ss 2 = 3 := by
    rcases h0 with h | h
    · have h1 : ss 1 = 2 := by
        have ht := htrans 0
        rw [h] at ht
        change nba.Tr 1 (word 0) (ss 1) at ht
        rw [wordZero] at ht
        simpa [nba, delta] using ht
      have ht := htrans 1
      rw [h1] at ht
      change nba.Tr 2 (word 1) (ss 2) at ht
      rw [wordOne] at ht
      simpa [nba, delta] using ht
    · have h1 : ss 1 = 3 := by
        have ht := htrans 0
        rw [h] at ht
        change nba.Tr 2 (word 0) (ss 1) at ht
        rw [wordZero] at ht
        simpa [nba, delta] using ht
      exact hsink (by
        have ht := htrans 1
        rw [h1] at ht
        change nba.Tr 3 (word 1) (ss 2) at ht
        rw [wordOne] at ht
        exact ht)
  have hge : ∀ n, ss (2 + n) = 3 := by
    intro n
    induction n with
    | zero => simpa using h2
    | succ n ih =>
      rw [show 2 + (n + 1) = (2 + n) + 1 from by omega]
      exact hsink (by rw [← ih]; exact htrans (2 + n))
  have hev : ∀ᶠ n in atTop, ss n ∉ nba.accept := by
    refine Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hge k]
    simp [nba, accept]
  exact (Filter.not_frequently.mpr hev) hfreq

/-- **Breakpoint is unsound even on all-accepting SCCs:** the packaged
    `emptyStoreRule` releases deferred states without stepping them, so the
    executable family DPA accepts `(0, 0, 1)^ω` while the NBA rejects it. -/
theorem breakpointStoreReleaseCounterexample :
    ωAcceptor.Accepts (legacyFamilyDPAE setup start kinds delta accept) word ∧
      ¬ ωAcceptor.Accepts nba word :=
  ⟨dpaAccepts, nbaRejects⟩

end BreakpointStoreRelease

/-! ## Status of the deterministic rule

No counterexample to `deterministicComponentRule` on deterministic SCCs was
found by search (exhaustive for two-state NBAs, random for up to four-state
NBAs; two letters; periodic words of period at most four; rejecting states in
one ranked standard buffer tuple).  The abstract rank-lineage obligation is
resolved by the fixed-tracked-set/König transfer in
`Modular/HeuristicComposition/Generic/DetTransfer.lean`.  The executable deterministic transition
and whole-run correspondence is mechanized by `detTransition_corr_auto` and
`detRun_corr`: `SliceCorr`, `Wi`, wall, `Snew`, standard relocation, pruning,
identity merge, reranking, total arity and successor `stepPool` all bridge to
the abstract all-deterministic family.

The executable bridge is complete for the deterministic and standard branches.
For deterministic tuples: `green_corr`, `red_corr`, `events_corr`, `mK_corr`,
`prioFaithful_corr`, `detRunPrio_corr`, and
`legacyFamilyDPAEFaithful_prioSeq_eq`.  For standard tuples: `stdStepSlice_corr`,
`stdReloc_corr`, `stdTransition_corr_auto`, `stdRun_corr`, `red_corr_std`,
`green_corr_std`, `events_corr_std`, `mK_corr_std`,
`prioFaithful_corr_std`, `stdRunPrio_corr`, and
`legacyFamilyDPAEFaithful_prioSeq_eq_std`.  The corrected accepting-breakpoint rule
and the full per-SCC dispatch layer are mechanized by `kindFamily`,
`transitionStrategy_corr_kindFamily`, `runStrategyPrio_corr_kindFamily`, and
`legacyFamilyDPAEFaithful_prioSeq_eq`.

The breakpoint witnesses above are checked against the `Finset` mirror and
remain regression checks for the legacy rules.  The abstract release mechanism
is proved unconditionally
(`breakpointRelocateStoreQtOfEmpty`, `relocStateFamStoreOfEmptyStore`); the
sound accepting-breakpoint rule is handled by the kind-generic executable
bridge.
-/

end LeanNbadet.Determinize
