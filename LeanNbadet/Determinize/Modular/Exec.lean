/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Determinize.Exec
public import LeanNbadet.Determinize.Correctness.Packaging
public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.Dpa
public import LeanNbadet.Determinize.Modular.ProfileMono
public import LeanNbadet.Determinize.Modular.PoolFrom

/-!
# Executable modular determinization (WP-EXEC)

The abstract modular construction (`Modular/State.lean`,
`Modular/Transition.lean`) works over `Set Q` and an abstract `MergeStrategy`,
so it cannot be `#eval`ed.  This module is the executable refinement: finite
partition tables, per-tuple `EComponent`s, an executable relocation, and (in
later stages) the executable global prune/merge/rerank pipeline.

The representation reuses the base executable mirror types (`EEntry`,
`ESlice`, `EComponent`, `EMergeStrategy`) from `Determinize/Exec.lean`.  The
correspondence lemmas (`*_corr`) relate the executable data to the abstract
`MComponent`/`MacroState`/`Relocate` definitions, so the correctness theorems
of the abstract construction transfer without re-proving the language theory.

## Correspondence conventions

Executable components carry no proof fields (their ranks are `Fin poolSize`,
so bounds are automatic).  `EComponentCorr c cE` records that the abstract
component `c` and the executable component `cE` have the same arity, equal
sets under the `Finset`/`Set` coercion, and equal rank values.  All comparison
lemmas are stated at natural-number indices to keep the `Fin` casts confined
to the proofs.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Exec

variable {Q : Type*} {Symbol : Type*}

/-! ## Executable finite partition tables -/

/-- An executable modular setup: the tuple count and the responsibility table
    as finite sets (the mirror of `ModularSetup`).  Responsibilities are
    pairwise disjoint. -/
structure SetupE (Q : Type*) [DecidableEq Q] where
  /-- Number of determinization tuples. -/
  m : ℕ
  /-- The executable responsibility table `prt`. -/
  prtE : Fin m → Finset Q
  /-- Responsibilities are pairwise disjoint. -/
  prtE_pairwise : ∀ i j : Fin m, i ≠ j → Disjoint (prtE i) (prtE j)

namespace SetupE

variable [DecidableEq Q] (σ : SetupE Q)

/-- The abstract setup represented by an executable table. -/
def toSetup : ModularSetup Q where
  m := σ.m
  prt := fun i => ↑(σ.prtE i)
  prt_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    exact Finset.disjoint_left.mp (σ.prtE_pairwise i j hij) hqi hqj

@[simp] lemma toSetup_m : σ.toSetup.m = σ.m := rfl

@[simp] lemma toSetup_prt (i : Fin σ.m) : σ.toSetup.prt i = ↑(σ.prtE i) := rfl

end SetupE

/-! ## Executable macro-states -/

/-- An executable modular macro-state: a shared rank pool, one executable
    component per tuple, and a finite buffer.  The abstract invariants
    (`rank_disjoint`, `sets_disjoint`, …) are not stored — they are needed only
    when transferring results back to `MacroState`. -/
structure MacroStateE (Q : Type*) [DecidableEq Q] (σ : SetupE Q) where
  /-- Size of the shared rank pool. -/
  poolSize : ℕ
  /-- The `m` executable components. -/
  comps : Fin σ.m → EComponent Q poolSize
  /-- States not managed by any tuple. -/
  buffer : Finset Q

/-! ## Component correspondence -/

/-- Correspondence between an abstract modular component and an executable
    one: same arity, equal sets under the `Finset`/`Set` coercion, and equal
    rank values.  The pool sizes are related explicitly because they are
    parameters of `MComponent`/`EComponent`. -/
structure EComponentCorr {poolSize poolSizeE : ℕ} (c : MComponent Q poolSize)
    (cE : EComponent Q poolSizeE) : Prop where
  /-- The shared rank pools have the same size. -/
  pool_eq : poolSize = poolSizeE
  /-- The tuple lengths agree. -/
  arity_eq : c.arity = cE.arity
  /-- Position-wise set agreement. -/
  sets_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ↑(cE.sets ⟨j, hjE⟩) = c.sets ⟨j, hj⟩
  /-- Position-wise rank-value agreement. -/
  rank_eq : ∀ (j : ℕ) (hj : j < c.arity) (hjE : j < cE.arity),
    ((cE.rank ⟨j, hjE⟩ : ℕ) = (c.rank ⟨j, hj⟩ : ℕ))

/-- Correspondence of a whole executable macro-state to an abstract one. -/
structure MacroStateECorr [DecidableEq Q] (σ : SetupE Q)
    (s : MacroState Q σ.toSetup) (sE : MacroStateE Q σ) : Prop where
  /-- Shared pool size agreement. -/
  pool_eq : s.poolSize = sE.poolSize
  /-- Component-wise correspondence. -/
  comps : ∀ i : Fin σ.m, EComponentCorr (s.comps i) (sE.comps i)
  /-- Buffer agreement. -/
  buffer_eq : s.buffer = ↑sE.buffer

namespace EComponent

variable [DecidableEq Q] {poolSize : ℕ}

/-- The union of an executable component's sets — the mirror of
    `MComponent.Qt`. -/
def qtE (c : EComponent Q poolSize) : Finset Q :=
  Finset.univ.biUnion c.sets

end EComponent

/-- The tracked set of an executable component is the coercion of the
    abstract tracked set. -/
theorem coe_qtE [DecidableEq Q] {poolSize poolSizeE : ℕ} {c : MComponent Q poolSize}
    {cE : EComponent Q poolSizeE} (h : EComponentCorr c cE) :
    ↑(EComponent.qtE cE) = c.Qt := by
  ext q
  simp only [EComponent.qtE, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
    true_and, MComponent.Qt, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hq⟩
    let jA : Fin c.arity := ⟨j.1, by have := j.2; have := h.arity_eq; omega⟩
    refine ⟨jA, ?_⟩
    have hq' : q ∈ (↑(cE.sets j) : Set Q) := hq
    exact h.sets_eq j.1 jA.2 j.2 ▸ hq'
  · rintro ⟨j, hq⟩
    let jE : Fin cE.arity := ⟨j.1, by have := j.2; have := h.arity_eq; omega⟩
    refine ⟨jE, ?_⟩
    have hq' : q ∈ (↑(cE.sets jE) : Set Q) := (h.sets_eq j.1 j.2 jE.2).symm ▸ hq
    exact hq'

/-- Shift an executable component's rank pool to make room for a tuple-local
    offset (so `stepE` creates the modular fresh left ranks). -/
def shiftComponentE {Q : Type*} {poolSize : ℕ}
    (c : EComponent Q poolSize) (off : ℕ) : EComponent Q (poolSize + off) where
  arity := c.arity
  sets := c.sets
  rank := fun i => ⟨(c.rank i : ℕ), by have := (c.rank i).isLt; omega⟩

/-- Executable per-component step, position-by-position mirroring
    `MComponent.step` (left child at even positions, right child at odd
    positions, fresh ranks `poolSize + off + i`). -/
def stepSliceE [DecidableEq Q] (δ : Q → Symbol → Finset Q) (F : Finset Q)
    {poolSize : ℕ} (c : EComponent Q poolSize) (off : ℕ) (x : Symbol) : ESlice Q :=
  List.ofFn fun j : Fin (c.arity * 2) =>
    let p := (finProdFinEquiv (m := c.arity) (n := 2)).symm j
    if p.2.val = 0 then
      ⟨leftChildE δ F c p.1 x, poolSize + off + (p.1 : ℕ)⟩
    else
      ⟨rightChildE δ F c p.1 x, (c.rank p.1 : ℕ)⟩

namespace MacroStateE

variable [DecidableEq Q] {σ : SetupE Q}

/-- Recursive tuple-local rank-pool offset in an executable macro-state
    (mirror of `MacroState.offsetNat`). -/
def offsetNatE (s : MacroStateE Q σ) : (n : ℕ) → n ≤ σ.m → ℕ
  | 0, _ => 0
  | n + 1, h =>
      s.offsetNatE n (Nat.le_of_succ_le h) + (s.comps ⟨n, Nat.lt_of_succ_le h⟩).arity

/-- Tuple-local rank-pool offset in an executable macro-state. -/
def offsetE (s : MacroStateE Q σ) (i : Fin σ.m) : ℕ :=
  s.offsetNatE i.val (Nat.le_of_lt i.isLt)

/-- Total arity of all executable tuples. -/
def totalArityE (s : MacroStateE Q σ) : ℕ :=
  s.offsetNatE σ.m le_rfl

/-- The post-step rank pool of the modular construction. -/
def stepPoolE (s : MacroStateE Q σ) : ℕ :=
  s.poolSize + s.totalArityE

/-- The union of all responsibilities in an executable setup. -/
def setupUnivE (σ : SetupE Q) : Finset Q :=
  Finset.univ.biUnion σ.prtE

/-- Union of the sets in an executable slice. -/
def sliceUnionE (ps : ESlice Q) : Finset Q :=
  ps.foldl (fun acc e => acc ∪ e.s) ∅

/-- The executable per-tuple step, with the modular offset and fresh ranks. -/
def stepCompE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : ESlice Q :=
  stepSliceE δ F (s.comps i) (s.offsetE i) x

/-- Executable wrong states for tuple `i`: tracked states outside `prt i`. -/
def WiE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : Finset Q :=
  sliceUnionE (s.stepCompE δ F i x) \ σ.prtE i

/-- Executable relocation wall (buffer image restricted to the managed
    responsibility union, mirroring `Relocate.W0`). -/
def WallE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : Finset Q :=
  (imageE δ s.buffer x ∩ setupUnivE σ) ∪ Finset.univ.biUnion (fun i => s.WiE δ F i x)

/-- Executable fresh set of tuple `i`. -/
def SnewE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : Finset Q :=
  (s.WallE δ F x ∩ σ.prtE i) \ sliceUnionE (s.stepCompE δ F i x)

/-- One relocated tuple: remove wrong states and append the fresh set with its
    modular fresh rank. -/
def relocCompE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : ESlice Q :=
  (s.stepCompE δ F i x).map (fun e => ⟨e.s \ s.WiE δ F i x, e.r⟩)
    ++ [⟨s.SnewE δ F i x, s.stepPoolE + (i : ℕ)⟩]

/-- The new executable buffer after relocation. -/
def bufferE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : Finset Q :=
  (imageE δ s.buffer x \ setupUnivE σ)
    ∪ (Finset.univ.biUnion (fun i => s.WiE δ F i x) \ setupUnivE σ)

/-- Build an executable component from a slice whose ranks all fit the given
    pool. -/
def componentOfSliceE (ps : ESlice Q) (N : ℕ)
    (h : ∀ j : Fin ps.length, (ps.get j).r < N) : EComponent Q N where
  arity := ps.length
  sets := fun j => (ps.get j).s
  rank := fun j => ⟨(ps.get j).r, h j⟩

variable [Fintype Q]

/-- Per-tuple prune of the relocated executable slice. -/
def pruneCompE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : PruneResultE Q :=
  pruneE (s.relocCompE δ F i x)

/-- Global executable green rank list. -/
def greenE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.pruneCompE δ F i x).green).flatten

/-- Global executable red rank list. -/
def redE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.pruneCompE δ F i x).red).flatten

/-- Global event ranks. -/
def eventsE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : List ℕ :=
  s.greenE δ F x ++ s.redE δ F x

/-- Executable global dominating rank, with the same empty-event sentinel as
    the abstract construction. -/
def mKE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : ℕ :=
  (s.eventsE δ F x).minD (s.stepPoolE + σ.m + 1)

/-- Per-tuple merge at the global executable dominating rank. -/
def mergedCompE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : ESlice Q :=
  mergeSliceGEOpt (s.pruneCompE δ F i x).slice (s.mKE δ F x) (s.greenE δ F x) σs

/-- All raw merged ranks, in tuple order. -/
def allRanksE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (s : MacroStateE Q σ) (x : Symbol) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.mergedCompE δ F σs i x).map (·.r)).flatten

/-- A merged tuple after global order-preserving reranking. -/
def finalSliceE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) : ESlice Q :=
  (s.mergedCompE δ F σs i x).map
    (fun e => ⟨e.s, rankShift (s.allRanksE δ F σs x) e.r⟩)

/-- The successor executable component after global reranking. -/
def finalCompE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (s : MacroStateE Q σ) (i : Fin σ.m) (x : Symbol) :
    EComponent Q (s.allRanksE δ F σs x).length where
  arity := (s.finalSliceE δ F σs i x).length
  sets := fun j => (s.finalSliceE δ F σs i x).get j |>.s
  rank := fun j => by
    let jm : Fin (s.mergedCompE δ F σs i x).length :=
      ⟨j.1, by simpa only [finalSliceE, List.length_map] using j.2⟩
    refine ⟨rankShift (s.allRanksE δ F σs x) ((s.mergedCompE δ F σs i x).get jm).r, ?_⟩
    have hmem : ((s.mergedCompE δ F σs i x).get jm).r ∈ s.allRanksE δ F σs x := by
      rw [allRanksE, List.mem_flatten]
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩,
        List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩⟩
    exact rankShift_lt_length hmem

/-- The executable modular transition. -/
def mTransitionE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (s : MacroStateE Q σ) (x : Symbol) : MacroStateE Q σ where
  poolSize := (s.allRanksE δ F σs x).length
  comps := fun i => s.finalCompE δ F σs i x
  buffer := s.bufferE δ F x

/-- Executable modular priority (mirror of `mPrio`). -/
def mPrioE (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (s : MacroStateE Q σ) (x : Symbol) : ℕ :=
  let k := s.mKE δ F x
  if k ∈ s.greenE δ F x then 2 * k + 2 else 2 * k + 1

/-- The executable modular initial macro-state (mirror of `mInit`). -/
def mInitE (startE : Finset Q) (σ : SetupE Q) : MacroStateE Q σ where
  poolSize := σ.m
  comps := fun i =>
    { arity := 1
      sets := fun _ => startE ∩ σ.prtE i
      rank := fun _ => ⟨i.val, i.isLt⟩ }
  buffer := startE \ setupUnivE σ

/-- The executable modular DPA. -/
def mDPAE (startE : Finset Q) (δ : Q → Symbol → Finset Q) (F : Finset Q)
    (σs : EMergeStrategy Q) (σ : SetupE Q) : DPA (MacroStateE Q σ) Symbol where
  tr := fun s x => s.mTransitionE δ F σs x
  start := mInitE startE σ
  prio := fun s x => s.mPrioE δ F x

end MacroStateE

/-- Executable and abstract fresh-rank offsets agree. -/
lemma offsetNatE_eq [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE) (n : ℕ) :
    ∀ (hn : n ≤ σ.m), s.offsetNat n hn = sE.offsetNatE n hn := by
  induction n with
  | zero =>
    intro hn
    simp [MacroState.offsetNat, MacroStateE.offsetNatE]
  | succ n ih =>
    intro hn
    change s.offsetNat n (Nat.le_of_succ_le hn)
        + (s.comps ⟨n, Nat.lt_of_succ_le hn⟩).arity
      = sE.offsetNatE n (Nat.le_of_succ_le hn)
        + (sE.comps ⟨n, Nat.lt_of_succ_le hn⟩).arity
    rw [ih (Nat.le_of_succ_le hn)]
    congr 1
    exact (h.comps ⟨n, Nat.lt_of_succ_le hn⟩).arity_eq

/-- The tuple-local offsets agree. -/
lemma offsetE_eq [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE) (i : Fin σ.m) :
    s.offset i = sE.offsetE i :=
  offsetNatE_eq h i.val (Nat.le_of_lt i.isLt)

/-- The total arities agree. -/
lemma totalArityE_eq [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE) :
    s.totalArity = sE.totalArityE := by
  simpa only [MacroState.totalArity, MacroStateE.totalArityE, SetupE.toSetup_m] using
    offsetNatE_eq h σ.m le_rfl

/-- The post-step pool sizes agree. -/
lemma stepPoolE_eq [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE) :
    s.stepPool = sE.stepPoolE := by
  simp only [MacroState.stepPool, MacroStateE.stepPoolE, h.pool_eq, totalArityE_eq h]

/-- The executable responsibility union is the abstract `Relocate.U`. -/
lemma coe_setupUnivE [DecidableEq Q] (σ : SetupE Q) :
    (↑(MacroStateE.setupUnivE σ) : Set Q) = Relocate.U σ.toSetup := by
  ext q
  simp only [MacroStateE.setupUnivE, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Relocate.U, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simpa only [SetupE.toSetup_prt] using (Finset.mem_coe.mpr hi)⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change q ∈ (↑(σ.prtE i) : Set Q) at hi
    exact hi

/-- Coercion of a folded union of executable sets. -/
lemma coe_foldl_union [DecidableEq Q] (ps : ESlice Q) (acc : Finset Q) :
    (↑(ps.foldl (fun acc e => acc ∪ e.s) acc) : Set Q)
      = ↑acc ∪ ⋃ e ∈ ps, (↑e.s : Set Q) := by
  induction ps generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih]
    ext q
    simp only [Finset.coe_union, Set.mem_union, Set.mem_iUnion, List.mem_cons]
    constructor
    · rintro ((hacc | ha) | ⟨e, het, hq⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨a, Or.inl rfl, ha⟩
      · exact Or.inr ⟨e, Or.inr het, hq⟩
    · rintro (hacc | ⟨e, he, hq⟩)
      · exact Or.inl (Or.inl hacc)
      · rcases he with rfl | het
        · exact Or.inl (Or.inr hq)
        · exact Or.inr ⟨e, het, hq⟩

/-- The executable slice union is the union of its entries. -/
lemma coe_sliceUnionE [DecidableEq Q] (ps : ESlice Q) :
    (↑(MacroStateE.sliceUnionE ps) : Set Q) = ⋃ e ∈ ps, (↑e.s : Set Q) := by
  rw [MacroStateE.sliceUnionE, coe_foldl_union]
  simp

/-- Membership in a list whose entries track an abstract component's tuple. -/
lemma mem_slice_iff {poolSize : ℕ} {ps : ESlice Q} {c : MComponent Q poolSize}
    (hps : ps.map toPre = c.toPreSlice) {q : Q} :
    (∃ e ∈ ps, q ∈ e.s) ↔ ∃ i : Fin c.arity, q ∈ c.sets i := by
  constructor
  · rintro ⟨e, he, hq⟩
    have hmem : toPre e ∈ c.toPreSlice := by
      rw [← hps]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    rw [MComponent.toPreSlice, List.mem_ofFn] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_⟩
    have hcoe : (↑e.s : Set Q) = c.sets i := by
      have := congrArg PreEntry.s hi
      simpa [toPre] using this.symm
    rwa [← hcoe]
  · rintro ⟨i, hq⟩
    have hmem : (⟨c.sets i, (c.rank i).val⟩ : PreEntry Q) ∈ c.toPreSlice := by
      rw [MComponent.toPreSlice, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hmem' : (⟨c.sets i, (c.rank i).val⟩ : PreEntry Q) ∈ ps.map toPre := by
      rwa [hps]
    obtain ⟨e, he, hee⟩ := List.mem_map.mp hmem'
    refine ⟨e, he, ?_⟩
    have hcoe : (↑e.s : Set Q) = c.sets i := by
      have := congrArg PreEntry.s hee
      simpa [toPre] using this
    change q ∈ (↑e.s : Set Q)
    rw [hcoe]
    exact hq

/-- The executable slice union equals the abstract tuple's tracked set. -/
lemma coe_sliceUnionE_toPreSlice [DecidableEq Q] {poolSize : ℕ} (ps : ESlice Q)
    (c : MComponent Q poolSize) (hps : ps.map toPre = c.toPreSlice) :
    (↑(MacroStateE.sliceUnionE ps) : Set Q) = c.Qt := by
  rw [coe_sliceUnionE, MComponent.Qt]
  ext q
  simpa only [Set.mem_iUnion, exists_prop, Finset.mem_coe] using mem_slice_iff hps

/-- `leftUnionE` computes `MComponent.leftUnion`. -/
lemma coe_leftUnionE_mcomp [DecidableEq Q] {poolSize poolSizeE : ℕ}
    (c : MComponent Q poolSize) (cE : EComponent Q poolSizeE)
    (h : EComponentCorr c cE) (i : Fin cE.arity) :
    ↑(leftUnionE cE i) = c.leftUnion (Fin.cast h.arity_eq.symm i) := by
  ext q
  rw [MComponent.leftUnion, RankTuple.leftUnion]
  simp only [leftUnionE, Finset.mem_coe, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hjlt, hq⟩
    refine ⟨⟨⟨(j : ℕ), by have har := h.arity_eq; have := j.isLt; omega⟩, ?_⟩, ?_⟩
    · change (j : ℕ) < (Fin.cast h.arity_eq.symm i : ℕ)
      rw [Fin.val_cast]; exact hjlt
    · have hcoe := h.sets_eq (j : ℕ)
        (by have har := h.arity_eq; have := j.isLt; omega) j.isLt
      rw [← hcoe]; exact hq
  · rintro ⟨⟨j, hjlt⟩, hq⟩
    refine ⟨⟨(j : ℕ), by have har := h.arity_eq; have := j.isLt; omega⟩, ?_, ?_⟩
    · change (j : ℕ) < (i : ℕ)
      have := hjlt
      rw [Fin.val_cast] at this
      exact this
    · have hcoe := h.sets_eq (j : ℕ) j.isLt
        (by have har := h.arity_eq; have := j.isLt; omega)
      rw [← Finset.mem_coe, hcoe]; exact hq

/-- `reducedSuccE` computes `MComponent.reducedSucc`. -/
lemma coe_reducedSuccE_mcomp [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    {poolSize poolSizeE : ℕ} (c : MComponent Q poolSize) (cE : EComponent Q poolSizeE)
    (h : EComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(reducedSuccE δ cE i x) = c.reducedSucc nba (Fin.cast h.arity_eq.symm i) x := by
  unfold reducedSuccE MComponent.reducedSucc
  rw [Finset.coe_sdiff, coe_imageE δ hδ (cE.sets i) x,
    coe_imageE δ hδ (leftUnionE cE i) x, coe_leftUnionE_mcomp c cE h i,
    h.sets_eq (i : ℕ)
      (by have har := h.arity_eq; have := i.isLt; omega) i.isLt]
  all_goals rfl

/-- `leftChildE` computes `MComponent.leftChild`. -/
lemma coe_leftChildE_mcomp [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : MComponent Q poolSize) (cE : EComponent Q poolSizeE)
    (h : EComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(leftChildE δ F cE i x) = c.leftChild nba (Fin.cast h.arity_eq.symm i) x := by
  unfold leftChildE MComponent.leftChild
  rw [Finset.coe_inter, coe_reducedSuccE_mcomp δ hδ c cE h i x, hF]

/-- `rightChildE` computes `MComponent.rightChild`. -/
lemma coe_rightChildE_mcomp [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE : ℕ} (c : MComponent Q poolSize) (cE : EComponent Q poolSizeE)
    (h : EComponentCorr c cE) (i : Fin cE.arity) (x : Symbol) :
    ↑(rightChildE δ F cE i x) = c.rightChild nba (Fin.cast h.arity_eq.symm i) x := by
  unfold rightChildE MComponent.rightChild
  rw [Finset.coe_sdiff, coe_reducedSuccE_mcomp δ hδ c cE h i x, hF]

/-- `stepSliceE` computes `MComponent.step` position by position. -/
lemma stepSliceE_bridge [DecidableEq Q] {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    {poolSize poolSizeE poolSize' off : ℕ} (c : MComponent Q poolSize)
    (cE : EComponent Q poolSizeE) (h : EComponentCorr c cE)
    (hpool : poolSize = poolSizeE)
    (hle : poolSize + off + c.arity ≤ poolSize') (x : Symbol) :
    (stepSliceE δ F cE off x).map toPre =
      (c.step nba x off poolSize' hle).toPreSlice := by
  let h2 : cE.arity * 2 = c.arity * 2 := by rw [h.arity_eq.symm]
  let e : c.arity * 2 = cE.arity * 2 := by rw [h.arity_eq]
  unfold stepSliceE MComponent.toPreSlice MComponent.step
  rw [List.map_ofFn]
  rw [List.ofFn_congr h2]
  rw [List.ofFn_inj]
  funext j
  rw [show Fin.cast h2.symm j = Fin.cast e j from rfl]
  simp only [MComponent.stepSplit, MComponent.stepSet, MComponent.stepRank,
    finProdFinEquiv_symm_apply, Function.comp_apply, Fin.coe_modNat, Fin.coe_divNat,
    Fin.val_cast]
  by_cases hc : (j : ℕ) % 2 = 0
  · simp only [hc, ite_true, toPre, Fin.val_mk]
    apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
    · have hdiv : Fin.cast h.arity_eq.symm ((Fin.cast e j).divNat) = j.divNat := by
        apply Fin.ext
        simp [Fin.coe_divNat, Fin.val_cast]
      rw [coe_leftChildE_mcomp δ hδ F hF c cE h ((Fin.cast e j).divNat) x, hdiv]
    · omega
  · simp only [hc, ite_false, toPre, Fin.val_mk]
    apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
    · have hdiv : Fin.cast h.arity_eq.symm ((Fin.cast e j).divNat) = j.divNat := by
        apply Fin.ext
        simp [Fin.coe_divNat, Fin.val_cast]
      rw [coe_rightChildE_mcomp δ hδ F hF c cE h ((Fin.cast e j).divNat) x, hdiv]
    · have hn : (j : ℕ) / 2 < c.arity := by
        have := j.isLt; omega
      have hnE : (j : ℕ) / 2 < cE.arity := by
        have := h.arity_eq.symm; omega
      have hrr := h.rank_eq ((j : ℕ) / 2) hn hnE
      convert hrr using 2 <;> apply Fin.ext <;> rfl

/-- `stepCompE` computes the tuple of the abstract post-step state. -/
lemma stepCompE_bridge [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept) (i : Fin σ.m) (x : Symbol) :
    (sE.stepCompE δ F i x).map toPre = ((MacroState.mStep nba s x).comps i).toPreSlice := by
  rw [show sE.stepCompE δ F i x = stepSliceE δ F (sE.comps i) (s.offset i) x from by
    simp [MacroStateE.stepCompE, offsetE_eq h i]]
  refine stepSliceE_bridge δ hδ F hF (s.comps i) (sE.comps i) (h.comps i) h.pool_eq
    (by
      have h := s.offset_add_arity_le_total i
      change s.poolSize + s.offset i + (s.comps i).arity
        ≤ s.poolSize + s.totalArity
      omega) x

/-- `WiE` computes the abstract wrongly-placed set `Relocate.Wi`. -/
lemma coe_WiE [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept) (i : Fin σ.m) (x : Symbol) :
    ↑(sE.WiE δ F i x) = Relocate.Wi σ.toSetup
      (fun j => (MacroState.mStep nba s x).comps j) i := by
  unfold MacroStateE.WiE Relocate.Wi
  rw [Finset.coe_sdiff, coe_sliceUnionE_toPreSlice _ _
    (stepCompE_bridge h δ hδ F hF i x), SetupE.toSetup_prt]

/-- `WallE` computes the abstract relocation wall `Relocate.Wall`. -/
lemma coe_WallE [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept) (x : Symbol) :
    ↑(sE.WallE δ F x) = Relocate.Wall σ.toSetup
      (fun j => (MacroState.mStep nba s x).comps j) (nba.setImage s.buffer x) := by
  unfold MacroStateE.WallE Relocate.Wall Relocate.W0
  rw [Finset.coe_union, Finset.coe_inter, coe_imageE δ hδ sE.buffer x, h.buffer_eq,
    coe_setupUnivE, Finset.coe_biUnion]
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, coe_WiE h δ hδ F hF]
  rfl

/-- `SnewE` computes the abstract fresh set `Relocate.Snew`. -/
lemma coe_SnewE [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept) (i : Fin σ.m) (x : Symbol) :
    ↑(sE.SnewE δ F i x) = Relocate.Snew σ.toSetup
      (fun j => (MacroState.mStep nba s x).comps j) (nba.setImage s.buffer x) i := by
  unfold MacroStateE.SnewE Relocate.Snew
  rw [Finset.coe_sdiff, Finset.coe_inter, coe_WallE h δ hδ F hF x, SetupE.toSetup_prt,
    coe_sliceUnionE_toPreSlice _ _ (stepCompE_bridge h δ hδ F hF i x)]

/-- `bufferE` computes the abstract new buffer `Relocate.Bcircle`. -/
lemma coe_bufferE [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept) (x : Symbol) :
    ↑(sE.bufferE δ F x) = Relocate.Bcircle σ.toSetup
      (fun j => (MacroState.mStep nba s x).comps j) (nba.setImage s.buffer x) := by
  unfold MacroStateE.bufferE Relocate.Bcircle Relocate.W0
  rw [Finset.coe_union, Finset.coe_sdiff, Finset.coe_sdiff, coe_imageE δ hδ sE.buffer x,
    h.buffer_eq, Finset.coe_biUnion, coe_setupUnivE]
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, coe_WiE h δ hδ F hF]
  congr 1
  ext q
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  tauto

/-- Relocating a slice pointwise agrees with relocating the abstract slice. -/
lemma map_reloc_slice_eq [DecidableEq Q] {poolSize : ℕ} (ps : ESlice Q)
    (c : MComponent Q poolSize) (hps : ps.map toPre = c.toPreSlice)
    (W : Set Q) (WE : Finset Q) (hW : (↑WE : Set Q) = W) :
    ps.map (fun e => toPre ⟨e.s \ WE, e.r⟩) =
      c.toPreSlice.map (fun p => (⟨p.s \ W, p.r⟩ : PreEntry Q)) := by
  rw [← hps, List.map_map]
  apply List.map_congr_left
  intro e _
  simp [Function.comp_apply, toPre, Finset.coe_sdiff, hW]

/-- `relocCompE` computes the abstract relocated tuple. -/
lemma relocCompE_bridge [DecidableEq Q] {σ : SetupE Q} {s : MacroState Q σ.toSetup}
    {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept) (i : Fin σ.m) (x : Symbol) :
    (sE.relocCompE δ F i x).map toPre =
      (StepState.relocatedComp (MacroState.mStep nba s x) i).toPreSlice := by
  let t : StepState Q σ.toSetup := MacroState.mStep nba s x
  have hW : (↑(sE.WiE δ F i x) : Set Q) =
      Relocate.Wi σ.toSetup (fun j => t.comps j) i := coe_WiE h δ hδ F hF i x
  have hleft : (sE.stepCompE δ F i x).map
        (fun e => toPre ⟨e.s \ sE.WiE δ F i x, e.r⟩)
      = (t.comps i).toPreSlice.map
          (fun p => (⟨p.s \ Relocate.Wi σ.toSetup (fun j => t.comps j) i,
            p.r⟩ : PreEntry Q)) :=
    map_reloc_slice_eq (sE.stepCompE δ F i x) (t.comps i)
      (stepCompE_bridge h δ hδ F hF i x) _ _ hW
  unfold MacroStateE.relocCompE
  rw [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rw [show List.map (toPre ∘ fun e => (⟨e.s \ sE.WiE δ F i x, e.r⟩ : EEntry Q))
        (sE.stepCompE δ F i x)
      = List.map (fun e => toPre ⟨e.s \ sE.WiE δ F i x, e.r⟩)
        (sE.stepCompE δ F i x) from rfl]
  rw [hleft]
  rw [MComponent.toPreSlice, List.map_ofFn]
  rw [show (StepState.relocatedComp t i).toPreSlice
      = List.ofFn (fun j : Fin ((t.comps i).arity + 1) =>
          (⟨StepState.relocatedSets t i j, (StepState.relocatedRank t i j).val⟩ :
            PreEntry Q)) from rfl]
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · apply List.ofFn_inj.mpr
    funext j
    apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
    · rw [StepState.relocatedSets_castSucc t i j]
      rfl
    · rw [StepState.relocatedRank_castSucc t i j]
      rfl
  · rw [List.cons.injEq]
    constructor
    · apply congrArg₂ (fun (s : Set Q) (r : ℕ) => (⟨s, r⟩ : PreEntry Q))
      · rw [StepState.relocatedSets_last t i]
        change (↑(sE.SnewE δ F i x) : Set Q) = Relocate.Snew σ.toSetup
          (fun j => t.comps j) (nba.setImage s.buffer x) i
        exact coe_SnewE h δ hδ F hF i x
      · rw [StepState.relocatedRank_last t i]
        change sE.stepPoolE + (i : ℕ) = t.poolSize + (i : ℕ)
        rw [show t.poolSize = sE.stepPoolE from stepPoolE_eq h]
    · rfl

/-- `pruneCompE` computes the abstract per-tuple prune result. -/
lemma pruneCompE_bridge [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) (x : Symbol) :
    toPruneResult (sE.pruneCompE δ F i x) = MacroState.mPruneOf nba s x dec i := by
  unfold MacroStateE.pruneCompE MacroState.mPruneOf MComponent.mPrune
  rw [prune_bridge (dec := dec), relocCompE_bridge h δ hδ F hF i x]
  rfl

/-- A fold of binary minimum is below its initial value. -/
lemma foldl_min_le_init (a : ℕ) (l : List ℕ) :
    l.foldl (fun a b => if a ≤ b then a else b) a ≤ a := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons]
    by_cases h : a ≤ b
    · rw [ite_eq_left h]
      exact ih a
    · rw [ite_eq_right h]
      exact le_trans (ih b) (le_of_lt (lt_of_not_ge h))

/-- A fold of binary minimum is below every member of the folded list. -/
lemma foldl_min_le_mem (a x : ℕ) (l : List ℕ) (hx : x ∈ l) :
    l.foldl (fun a b => if a ≤ b then a else b) a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with hxb | hxt
    · rw [hxb]
      by_cases h : a ≤ b
      · rw [ite_eq_left h]
        exact le_trans (foldl_min_le_init a t) h
      · rw [ite_eq_right h]
        exact foldl_min_le_init b t
    · by_cases h : a ≤ b
      · rw [ite_eq_left h]
        exact ih a hxt
      · rw [ite_eq_right h]
        exact ih b hxt

/-- The minimum-with-default of a nonempty natural-number list is the `sInf`
    of its element set. -/
lemma minD_eq_sInf_of_ne_nil {d : ℕ} {l : List ℕ} (h : l ≠ []) :
    l.minD d = sInf {n : ℕ | n ∈ l} := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  apply le_antisymm
  · change t.foldl (fun a b => if a ≤ b then a else b) a ≤ sInf {n : ℕ | n ∈ a :: t}
    apply le_csInf
    · exact ⟨a, List.mem_cons_self⟩
    · intro b hb
      rcases List.mem_cons.mp hb with hba | hbt
      · rw [hba]
        exact foldl_min_le_init a t
      · exact foldl_min_le_mem a b t hbt
  · exact Nat.sInf_le (List.minD_mem t)

/-- Executable per-tuple green ranks are the abstract green set. -/
lemma greenCompE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) (x : Symbol) :
    {n : ℕ | n ∈ (sE.pruneCompE δ F i x).green} =
      (MacroState.mPruneOf nba s x dec i).green := by
  have := congrArg PruneResult.green (pruneCompE_bridge h δ hδ F hF dec i x)
  simpa [toPruneResult] using this

/-- Executable per-tuple red ranks are the abstract red set. -/
lemma redCompE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) (x : Symbol) :
    {n : ℕ | n ∈ (sE.pruneCompE δ F i x).red} =
      (MacroState.mPruneOf nba s x dec i).red := by
  have := congrArg PruneResult.red (pruneCompE_bridge h δ hδ F hF dec i x)
  simpa [toPruneResult] using this

/-- Executable global green ranks are the abstract green set. -/
lemma greenE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (x : Symbol) :
    {n : ℕ | n ∈ sE.greenE δ F x} = MacroState.mGreen nba s x dec := by
  unfold MacroStateE.greenE MacroState.mGreen
  ext r
  simp only [List.mem_flatten, List.mem_ofFn, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    have hr' : r ∈ ({n : ℕ | n ∈ (sE.pruneCompE δ F i x).green} : Set ℕ) := hr
    exact (greenCompE_eq h δ hδ F hF dec i x) ▸ hr'
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have hr' : r ∈ (MacroState.mPruneOf nba s x dec i).green := hr
    have := (greenCompE_eq h δ hδ F hF dec i x).symm ▸ hr'
    simpa using this

/-- Executable global red ranks are the abstract red set. -/
lemma redE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (x : Symbol) :
    {n : ℕ | n ∈ sE.redE δ F x} = MacroState.mRed nba s x dec := by
  unfold MacroStateE.redE MacroState.mRed
  ext r
  simp only [List.mem_flatten, List.mem_ofFn, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    have hr' : r ∈ ({n : ℕ | n ∈ (sE.pruneCompE δ F i x).red} : Set ℕ) := hr
    exact (redCompE_eq h δ hδ F hF dec i x) ▸ hr'
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have hr' : r ∈ (MacroState.mPruneOf nba s x dec i).red := hr
    have := (redCompE_eq h δ hδ F hF dec i x).symm ▸ hr'
    simpa using this

/-- Executable global signal ranks are the abstract event set. -/
lemma eventsE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (x : Symbol) :
    {n : ℕ | n ∈ sE.eventsE δ F x} = MacroState.mEvents nba s x dec := by
  unfold MacroStateE.eventsE MacroState.mEvents
  rw [show {n : ℕ | n ∈ sE.greenE δ F x ++ sE.redE δ F x}
      = {n : ℕ | n ∈ sE.greenE δ F x} ∪ {n : ℕ | n ∈ sE.redE δ F x} by
        ext n
        simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]]
  rw [greenE_eq h δ hδ F hF dec x, redE_eq h δ hδ F hF dec x]

/-- The executable dominating rank equals the abstract `mK`. -/
lemma mKE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (x : Symbol) :
    sE.mKE δ F x = MacroState.mK nba s x dec := by
  have hne : sE.eventsE δ F x ≠ [] ↔ (MacroState.mEvents nba s x dec).Nonempty := by
    rw [← eventsE_eq h δ hδ F hF dec x]
    constructor
    · intro hnil
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hnil
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩ hnil
      rw [hnil] at ha
      simp at ha
  unfold MacroStateE.mKE MacroState.mK
  by_cases hl : sE.eventsE δ F x = []
  · have hset : ¬ (MacroState.mEvents nba s x dec).Nonempty := fun hc => (hne.mpr hc) hl
    rw [dite_eq_right hset, hl]
    simp only [List.minD]
    rw [stepPoolE_eq h]
    simp only [SetupE.toSetup_m]
  · have hset : (MacroState.mEvents nba s x dec).Nonempty := hne.mp hl
    rw [dite_eq_left hset, minD_eq_sInf_of_ne_nil hl]
    rw [eventsE_eq h δ hδ F hF dec x]

/-- `mergedCompE` computes the abstract merged slice (for a compatible
    executable/abstract strategy pair). -/
lemma mergedCompE_bridge [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : EMergeStrategy Q)
    (σsAbs : MergeStrategy Q) (hσ : Packaging.StrategyCorr σs σsAbs)
    (i : Fin σ.m) (x : Symbol) :
    (sE.mergedCompE δ F σs i x).map toPre =
      MacroState.mergedSlices nba s x dec σsAbs i := by
  have hslice : (sE.pruneCompE δ F i x).slice.map toPre =
      (MacroState.mPruneOf nba s x dec i).slice := by
    have := congrArg PruneResult.slice (pruneCompE_bridge h δ hδ F hF dec i x)
    simpa [toPruneResult] using this
  have hlen : (sE.pruneCompE δ F i x).slice.length =
      (MacroState.mPruneOf nba s x dec i).slice.length := by
    simpa only [List.length_map] using congrArg List.length hslice
  have hk : MacroState.mK nba s x dec = sE.mKE δ F x := (mKE_eq h δ hδ F hF dec x).symm
  have hG : MacroState.mGreen nba s x dec = {n : ℕ | n ∈ sE.greenE δ F x} :=
    (greenE_eq h δ hδ F hF dec x).symm
  unfold MacroStateE.mergedCompE mergeSliceGEOpt MacroState.mergedSlices
  by_cases hE : 0 < (sE.pruneCompE δ F i x).slice.length
  · have hA : 0 < (MacroState.mPruneOf nba s x dec i).slice.length := by omega
    rw [dite_eq_left hE, dite_eq_left hA]
    rw [mergeSlice_bridge_gen]
    exact (hσ.compat _ _ _ hE _ _ _ hA hslice.symm hk hG).symm
  · have hA : ¬ 0 < (MacroState.mPruneOf nba s x dec i).slice.length := by omega
    rw [dite_eq_right hE, dite_eq_right hA]
    rfl

/-- The executable and abstract global rank lists agree. -/
lemma allRanksE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : EMergeStrategy Q)
    (σsAbs : MergeStrategy Q) (hσ : Packaging.StrategyCorr σs σsAbs) (x : Symbol) :
    sE.allRanksE δ F σs x = MacroState.allRanks nba s x dec σsAbs := by
  unfold MacroStateE.allRanksE MacroState.allRanks
  simp only [SetupE.toSetup_m]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  have hb := congrArg (List.map (·.r))
    (mergedCompE_bridge h δ hδ F hF dec σs σsAbs hσ i x)
  simpa only [map_toPre_r] using hb

/-- Pointwise form of a mapped-slice equality. -/
lemma getElem_toPre_of_map_eq {l1 : ESlice Q} {l2 : PreSlice Q}
    (h : l1.map toPre = l2) {j : ℕ} (hj1 : j < l1.length) (hj2 : j < l2.length) :
    toPre (l1[j]'hj1) = l2[j]'hj2 := by
  have h' := congrArg (fun l : List (PreEntry Q) => l[j]?) h
  rw [List.getElem?_map, List.getElem?_eq_getElem hj1,
    List.getElem?_eq_getElem hj2] at h'
  simpa using h'

/-- The executable final component corresponds to the abstract final component. -/
lemma finalCompE_corr [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : EMergeStrategy Q)
    (σsAbs : MergeStrategy Q) (hσ : Packaging.StrategyCorr σs σsAbs)
    (i : Fin σ.m) (x : Symbol) :
    EComponentCorr (MacroState.finalComp nba s x dec σsAbs i)
      (sE.finalCompE δ F σs i x) := by
  have hmerge := mergedCompE_bridge h δ hδ F hF dec σs σsAbs hσ i x
  have hranks := allRanksE_eq h δ hδ F hF dec σs σsAbs hσ x
  have hlen : (MacroState.mergedSlices nba s x dec σsAbs i).length =
      (sE.mergedCompE δ F σs i x).length := by
    simpa only [List.length_map] using (congrArg List.length hmerge).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MacroState.mPool
    rw [← hranks]
  · simpa only [MacroState.finalComp, MacroStateE.finalCompE, MacroStateE.finalSliceE,
      List.length_map] using hlen
  · intro j hj hjE
    have hjE' : j < (sE.mergedCompE δ F σs i x).length := by
      simpa only [MacroStateE.finalCompE, MacroStateE.finalSliceE, List.length_map] using hjE
    have hjA' : j < (MacroState.mergedSlices nba s x dec σsAbs i).length := by
      rw [hlen]
      exact hjE'
    have hget := getElem_toPre_of_map_eq hmerge hjE' hjA'
    simpa only [toPre, MacroState.finalComp, MacroStateE.finalCompE,
      MacroStateE.finalSliceE, List.get_eq_getElem, List.getElem_map] using
      congrArg PreEntry.s hget
  · intro j hj hjE
    have hjE' : j < (sE.mergedCompE δ F σs i x).length := by
      simpa only [MacroStateE.finalCompE, MacroStateE.finalSliceE, List.length_map] using hjE
    have hjA' : j < (MacroState.mergedSlices nba s x dec σsAbs i).length := by
      rw [hlen]
      exact hjE'
    have hget := getElem_toPre_of_map_eq hmerge hjE' hjA'
    have hr : ((sE.mergedCompE δ F σs i x)[j]'hjE').r =
        ((MacroState.mergedSlices nba s x dec σsAbs i)[j]'hjA').r := by
      simpa only [toPre] using congrArg PreEntry.r hget
    change rankShift (sE.allRanksE δ F σs x)
        ((sE.mergedCompE δ F σs i x)[j]'hjE').r =
      rankShift (MacroState.allRanks nba s x dec σsAbs)
        ((MacroState.mergedSlices nba s x dec σsAbs i)[j]'hjA').r
    rw [hranks, hr]

/-- The executable successor macro-state corresponds to the abstract one. -/
lemma mTransitionE_corr [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : EMergeStrategy Q)
    (σsAbs : MergeStrategy Q) (hσ : Packaging.StrategyCorr σs σsAbs) (x : Symbol) :
    MacroStateECorr σ (MacroState.mTransition nba s x dec σsAbs)
      (sE.mTransitionE δ F σs x) := by
  refine ⟨?_, ?_, ?_⟩
  · change (MacroState.allRanks nba s x dec σsAbs).length =
      (sE.allRanksE δ F σs x).length
    rw [← allRanksE_eq h δ hδ F hF dec σs σsAbs hσ x]
  · intro i
    exact finalCompE_corr h δ hδ F hF dec σs σsAbs hσ i x
  · change Relocate.Bcircle σ.toSetup (fun j => (MacroState.mStep nba s x).comps j)
      (nba.setImage s.buffer x) = ↑(sE.bufferE δ F x)
    exact (coe_bufferE h δ hδ F hF x).symm

/-- The executable initial macro-state corresponds to the abstract one. -/
lemma mInitE_corr [DecidableEq Q] {nba : NA.Buchi Q Symbol} {σ : SetupE Q}
    {startE : Finset Q} (hstart : (↑startE : Set Q) = nba.start) :
    MacroStateECorr σ (MacroState.mInit nba σ.toSetup)
      (MacroStateE.mInitE startE σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro j hj hjE
      have hj0 : j = 0 := by
        have h := hj
        simp only [MacroState.mInit] at h
        omega
      subst j
      simp only [MacroStateE.mInitE, MacroState.mInit, Finset.coe_inter, hstart,
        SetupE.toSetup_prt]
    · intro j hj hjE
      have hj0 : j = 0 := by
        have h := hj
        simp only [MacroState.mInit] at h
        omega
      subst j
      rfl
  · simp only [MacroState.mInit, MacroStateE.mInitE, Finset.coe_sdiff,
      coe_setupUnivE, Relocate.U, hstart]

/-- The executable priority equals the abstract `mPrio`. -/
lemma mPrioE_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {s : MacroState Q σ.toSetup} {sE : MacroStateE Q σ} (h : MacroStateECorr σ s sE)
    {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (x : Symbol) :
    sE.mPrioE δ F x = MacroState.mPrio nba s x dec := by
  unfold MacroStateE.mPrioE MacroState.mPrio
  rw [mKE_eq h δ hδ F hF dec x, ← greenE_eq h δ hδ F hF dec x]
  dsimp only
  by_cases hk : MacroState.mK nba s x dec ∈ sE.greenE δ F x
  · simp only [hk, Set.mem_ofPred_eq, ite_true]
  · simp only [hk, Set.mem_ofPred_eq, ite_false]

/-- The executable and abstract modular runs correspond at every step. -/
lemma mDPAE_run_corr [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : EMergeStrategy Q)
    (σsAbs : MergeStrategy Q) (hσ : Packaging.StrategyCorr σs σsAbs)
    (w : ωSequence Symbol) (n : ℕ) :
    MacroStateECorr σ
      ((MacroState.mDPA nba σ.toSetup dec σsAbs).run w n)
      ((MacroStateE.mDPAE startE δ F σs σ).run w n) := by
  induction n with
  | zero => exact mInitE_corr hstart
  | succ n ih =>
    rw [DA.run_succ, DA.run_succ]
    exact mTransitionE_corr ih δ hδ F hF dec σs σsAbs hσ (w n)

/-- The executable and abstract modular priority sequences agree. -/
lemma mDPAE_prioSeq_eq [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : EMergeStrategy Q)
    (σsAbs : MergeStrategy Q) (hσ : Packaging.StrategyCorr σs σsAbs)
    (w : ωSequence Symbol) :
    (MacroStateE.mDPAE startE δ F σs σ).prioSeq w =
      (MacroState.mDPA nba σ.toSetup dec σsAbs).prioSeq w := by
  funext n
  rw [DPA.prioSeq, DPA.prioSeq]
  exact mPrioE_eq (mDPAE_run_corr hstart δ hδ F hF dec σs σsAbs hσ w n)
    δ hδ F hF dec (w n)

/-- DPA acceptance depends only on the priority sequence. -/
lemma dpa_accepts_congr_prioSeq {State₁ State₂ Symbol : Type*}
    (A : DPA State₁ Symbol) (B : DPA State₂ Symbol)
    (w : ωSequence Symbol) (h : A.prioSeq w = B.prioSeq w) :
    ωAcceptor.Accepts A w ↔ ωAcceptor.Accepts B w := by
  constructor
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · rwa [h] at hfreq
    · intro p hp
      rw [← h]
      exact hmin p hp
  · rintro ⟨e, he, hfreq, hmin⟩
    refine ⟨e, he, ?_, ?_⟩
    · rwa [← h] at hfreq
    · intro p hp
      rw [h]
      exact hmin p hp

/-- **Executable modular language theorem:** the executable tuple-per-SCC DPA
    accepts exactly the NBA's words, for any compatible merge strategy. -/
theorem mDPAE_language [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (σs : EMergeStrategy Q) (σsAbs : MergeStrategy Q)
    (hσ : Packaging.StrategyCorr σs σsAbs)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ.toSetup) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (MacroStateE.mDPAE startE δ F σs σ) w ↔
      ωAcceptor.Accepts nba w := by
  have hseq := mDPAE_prioSeq_eq (σ := σ) hstart δ hδ F hF (ambientDec Q) σs σsAbs hσ w
  exact (dpa_accepts_congr_prioSeq (MacroStateE.mDPAE startE δ F σs σ)
    (MacroState.mDPA nba σ.toSetup (ambientDec Q) σsAbs) w hseq).trans
    (modular_language_of_nonempty_total nba σ.toSetup σsAbs w hne htotal hSCC)

/-- Identity merge: the executable modular DPA is language-correct. -/
theorem mDPAE_language_identity [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ.toSetup) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE startE δ F (identityEMergeStrategy (Q := Q)) σ) w ↔
      ωAcceptor.Accepts nba w :=
  mDPAE_language hstart δ hδ F hF _ _ Packaging.strategyCorr_identity
    hne htotal hSCC w

/-- Safra merge: the executable modular DPA is language-correct. -/
theorem mDPAE_language_safra [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ.toSetup) (w : ωSequence Symbol) :
    ωAcceptor.Accepts (MacroStateE.mDPAE startE δ F (safraEMergeStrategy Q) σ) w ↔
      ωAcceptor.Accepts nba w :=
  mDPAE_language hstart δ hδ F hF _ _ Packaging.strategyCorr_safra hne htotal hSCC w

/-- Max-collapse merge: the executable modular DPA is language-correct. -/
theorem mDPAE_language_maxCollapse [DecidableEq Q] [Fintype Q] {σ : SetupE Q}
    {nba : NA.Buchi Q Symbol} {startE : Finset Q}
    (hstart : (↑startE : Set Q) = nba.start)
    (δ : Q → Symbol → Finset Q)
    (hδ : ∀ (q : Q) (x : Symbol) (q' : Q), q' ∈ δ q x ↔ nba.Tr q x q')
    (F : Finset Q) (hF : ↑F = nba.accept)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hSCC : SCCPreserving nba σ.toSetup) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (MacroStateE.mDPAE startE δ F (maxCollapseEMergeStrategy (Q := Q)) σ) w ↔
      ωAcceptor.Accepts nba w :=
  mDPAE_language hstart δ hδ F hF _ _ Packaging.strategyCorr_maxCollapse
    hne htotal hSCC w

end LeanNbadet.Determinize
