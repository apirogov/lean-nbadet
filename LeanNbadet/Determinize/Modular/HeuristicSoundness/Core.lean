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
   rejecting cycle and nevertheless emit green.  The two-state-SCC witness
   (now in `LeanNbadetTests/LegacyBreakpoint.lean`)
   (`NonRejecting`) accepts a word whose only run stays in a rejecting state.

2. **Unstepped store release.**  With the packaged `emptyStoreRule`, a
   breakpoint tuple that becomes empty releases the *current* store into its
   freshly appended rightmost set.  The abstract relocation passes `s.store`
   (the store of the current macro-state) to the rule, not the result of
   `StoreRule.step`; the released states therefore miss one letter.  The
   four-state witness (`StoreRelease`, now in
   `LeanNbadetTests/LegacyBreakpoint.lean`) uses only all-accepting SCCs plus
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
legacy empty-store det/std bridge and breakpoint witnesses are regression
material in `LeanNbadetTests/LegacyBreakpoint.lean`.

## Executable mirror

The abstract transition is stated over `Set` and an arbitrary merge strategy,
so it cannot be `#eval`ed.  `FamStateE` is the verbatim `Finset` mirror of
`RawState`/`PluginFamily` with per-tuple rule kinds.  Two transition functions
coexist: `transition` is the legacy empty-store mirror used only by the moved
regression witnesses, while `transitionStrategy` is the production mirror with
the stepped background store and an arbitrary executable merge strategy.  The
moved test module checks its periodic orbits and priorities by `by decide`.

The kind-generic bridge from `transitionStrategy` to the abstract
`pluginDPAFam` is mechanized by `transitionStrategy_corr_kindFamily`,
`runStrategy_corr_kindFamily`, and `runStrategyPrio_corr_kindFamily`; the
breakpoint counterexamples in `LeanNbadetTests/LegacyBreakpoint.lean` are
regressions for the legacy empty-store transition.  The abstract release
mechanism is proved unconditionally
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

/-- Thesis-faithful executable priority: internal rank `k` emits green
`2k+2` and red `2k+1`. -/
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

/-- Executable family initial state. -/
def init (start : Finset Q) (σ : SetupE Q) : FamStateE Q σ where
  poolSize := σ.m
  comps := fun i => [⟨start ∩ σ.prtE i, i.val⟩]
  store := ∅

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
  rw [MComponent.leftUnion, RankTuple.leftUnion]
  simp only [sliceLeftUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_iUnion]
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
  unfold reducedSuccAt MComponent.reducedSucc RankTuple.reducedSucc
  rw [Finset.coe_sdiff, coe_imageE δ hδ (ps.get j).s x,
    coe_imageE δ hδ (sliceLeftUnion ps j.val) x, coe_sliceLeftUnion c ps h j,
    h.sets_eq j]
  rfl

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
  simp only [RawState.relocCompFam, RawState.relocCompOf,
    RawState.relocCompStoreFam, RawState.relocCompStoreOf, hrule,
    acceptingBreakpointComponentRule, FamStateE.reloc, FamStateE.relocStore,
    hkind]
  by_cases h : sliceUnion (s.stepSlice kinds δ F i x) = ∅
  · have hQt : (sAbs.stepCompFam p nba x i).Qt = ∅ := hempty.mp h
    have hQt' : (sAbs.stepCompOf p.component.ruleOf nba x i).Qt = ∅ := by
      simpa only [RawState.stepCompFam] using hQt
    simp only [acceptingBreakpointRelocateStore, h, hQt', ↓reduceIte, dite_true]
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
    · simp only [Finset.coe_inter, hstore, RawState.stepStoreFam]
  · have hQt : (sAbs.stepCompFam p nba x i).Qt ≠ ∅ := fun hq => h (hempty.mpr hq)
    have hQt' : (sAbs.stepCompOf p.component.ruleOf nba x i).Qt ≠ ∅ := by
      simpa only [RawState.stepCompFam] using hQt
    simp only [acceptingBreakpointRelocateStore, h, hQt', ↓reduceIte, dite_false]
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
  simp only [RawState.relocCompFam, RawState.relocCompOf,
    RawState.relocCompStoreFam, RawState.relocCompStoreOf, hrule,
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
        unfold RawState.SnewFam RawState.SnewOf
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
  simp only [RawState.relocCompFam, RawState.relocCompOf,
    RawState.relocCompStoreFam, RawState.relocCompStoreOf, hrule,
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
        unfold RawState.SnewFam RawState.SnewOf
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

omit [DecidableEq Q] in
/-- Executable pruning maps to abstract pruning of a corresponding pre-slice. -/
lemma prune_slice_map_eq {poolSize : ℕ} (c : MComponent Q poolSize) (ps : ESlice Q)
    (h : SliceCorr c ps) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    (pruneE ps).slice.map toPre =
      (LeanNbadet.Determinize.prune c.toPreSlice (dec := dec)).slice := by
  have hbridge := prune_bridge dec ps
  have hsl := congrArg PruneResult.slice hbridge
  simpa [toPruneResult, map_toPre_eq c ps h] using hsl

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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf, standardComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf,
    breakpointComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf,
    deterministicComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf,
    acceptingBreakpointComponentRule, deterministicComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf, standardComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf,
    deterministicComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf,
    breakpointComponentRule] using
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
  simpa [FamStateE.prune, RawState.pruneCompFam, RawState.pruneCompOf,
    acceptingBreakpointComponentRule, deterministicComponentRule] using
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
  simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam_eq,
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
  simp only [FamStateE.events, List.mem_append, RawState.eventsFam_eq, Set.mem_union,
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
  simp only [RawState.finalStepFam, RawState.finalStepOf, RawState.relocStateFam,
    RawState.relocStoreOf, kindFamily_store,
    backgroundStoreRule, RawState.stepStoreFam, RawState.stepStoreOf, FamStateE.transitionStrategy,
    hcorr.store_eq, SetupE.toSetup_m, Finset.coe_union, Finset.coe_sdiff]
  rw [himg, hunionR, hunionD]
  simp


end FamStateE

end LeanNbadet.Determinize
