/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Rule
public import LeanNbadet.Determinize.Modular.Exec
public import LeanNbadet.Determinize.Data.MComponent

/-!
# Executable family state and transition

The `Finset` mirror of the modular raw state, its rule-dispatch step, and the
production `transitionStrategy`/`runStrategy` machine.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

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


end FamStateE

end LeanNbadet.Determinize
