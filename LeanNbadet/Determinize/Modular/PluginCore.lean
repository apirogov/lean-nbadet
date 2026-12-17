/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Plugin

/-!
# Generic modular core: step and relocation

This file starts the plugin-parametric transition core.  `RawState` is the
un-invariant macro-state data, so the generic core can describe the behaviour
of a plugin before the component-specific invariants are proved.  The
base instance is the standard component rule with the empty store.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- Recursive tuple-local fresh-rank offset for a family of components. -/
def rawOffsetNatOf {Q : Type*} {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) : (n : ℕ) → n ≤ σ.m → ℕ
  | 0, _ => 0
  | n + 1, h =>
      rawOffsetNatOf comps n (Nat.le_of_succ_le h)
        + (comps ⟨n, Nat.lt_of_succ_le h⟩).arity

lemma rawOffsetNatOf_mono {Q : Type*} {σ : ModularSetup Q} {poolSize : ℕ}
    (comps : Fin σ.m → MComponent Q poolSize) :
    ∀ {n k : ℕ} (hn : n ≤ σ.m) (hk : k ≤ σ.m), n ≤ k →
      rawOffsetNatOf comps n hn ≤ rawOffsetNatOf comps k hk := by
  intro n k hn hk hnk
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this
    simp
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · have hnk' : n ≤ k := by omega
      have hmono := ih (Nat.le_of_succ_le hk) hnk'
      rw [show rawOffsetNatOf comps (k + 1) hk
          = rawOffsetNatOf comps k (Nat.le_of_succ_le hk)
            + (comps ⟨k, Nat.lt_of_succ_le hk⟩).arity from rfl]
      omega
    · have : n = k + 1 := by omega
      subst this
      rfl

lemma rawOffsetNatOf_add_arity_le_total {Q : Type*} {σ : ModularSetup Q}
    {poolSize : ℕ} (comps : Fin σ.m → MComponent Q poolSize) (i : Fin σ.m) :
    rawOffsetNatOf comps i.val (Nat.le_of_lt i.isLt) + (comps i).arity
      ≤ rawOffsetNatOf comps σ.m le_rfl := by
  have h := rawOffsetNatOf_mono comps (n := i.val + 1) (k := σ.m)
    (by omega) le_rfl (by omega)
  rw [show rawOffsetNatOf comps (i.val + 1) (by omega)
      = rawOffsetNatOf comps i.val (by omega) + (comps i).arity from rfl] at h
  simpa using h

lemma rawOffsetNatOf_add_arity_le_of_lt {Q : Type*} {σ : ModularSetup Q}
    {poolSize : ℕ} (comps : Fin σ.m → MComponent Q poolSize)
    {i j : Fin σ.m} (hij : (i : ℕ) < (j : ℕ)) :
    rawOffsetNatOf comps i.val (Nat.le_of_lt i.isLt) + (comps i).arity
      ≤ rawOffsetNatOf comps j.val (Nat.le_of_lt j.isLt) := by
  have h := rawOffsetNatOf_mono comps (n := i.val + 1) (k := j.val)
    (by omega) (Nat.le_of_lt j.isLt) (by omega)
  simpa only [rawOffsetNatOf] using h

/-- Un-invariant macro-state data: a shared pool, one managed tuple per
    component, the unmanaged store, and the step pool with its offset bound. -/
structure RawState (Q : Type*) (σ : ModularSetup Q) where
  /-- Shared rank pool. -/
  poolSize : ℕ
  /-- Managed components. -/
  comps : Fin σ.m → MComponent Q poolSize
  /-- Unmanaged states. -/
  store : Set Q
  /-- The rank pool after the next step. -/
  stepPool : ℕ
  /-- Fresh-rank offsets fit into the step pool. -/
  stepPool_bound : ∀ i : Fin σ.m,
    poolSize + rawOffsetNatOf comps i.val (Nat.le_of_lt i.isLt) + (comps i).arity
      ≤ stepPool
  /-- Different managed tuples reserve disjoint ranks. -/
  rank_disjoint : ∀ i j : Fin σ.m, i ≠ j → Disjoint (comps i).rankSet (comps j).rankSet

namespace RawState

/-- Store-generic initial raw state: one singleton set per responsibility and
    the store rule's initial unmanaged store.  Shared by `init` and `initFam`. -/
noncomputable def initFam (st : StoreRule Q Symbol) (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) : RawState Q σ where
  poolSize := σ.m
  comps := fun i =>
    { arity := 1
      sets := fun _ => nba.start ∩ σ.prt i
      rank := fun _ => ⟨i.val, i.isLt⟩
      rank_injective := by
        intro a b _
        apply Fin.ext
        have ha := a.isLt
        have hb := b.isLt
        omega
      disjoint := by
        intro a b hab
        exact absurd (Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)) hab }
  store := st.init (nba.start \ ⋃ i, σ.prt i)
  rank_disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro r hr hr'
    change r ∈ Set.range (fun _ : Fin 1 => (⟨i.val, i.isLt⟩ : Fin σ.m)) at hr
    change r ∈ Set.range (fun _ : Fin 1 => (⟨j.val, j.isLt⟩ : Fin σ.m)) at hr'
    simp only [Set.mem_range] at hr hr'
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hr'
    have hav : (i : ℕ) = (r : ℕ) := by simpa using congrArg Fin.val ha
    have hbv : (j : ℕ) = (r : ℕ) := by simpa using congrArg Fin.val hb
    exact hij (Fin.ext (by omega))
  stepPool := σ.m + σ.m
  stepPool_bound := by
    intro i
    have hoff : ∀ {n : ℕ} (hn : n ≤ σ.m),
        rawOffsetNatOf (fun j : Fin σ.m =>
          ({ arity := 1
             sets := fun _ => nba.start ∩ σ.prt j
             rank := fun _ => ⟨j.val, j.isLt⟩
             rank_injective := by
               intro a b _
               apply Fin.ext
               have ha := a.isLt
               have hb := b.isLt
               omega
             disjoint := by
               intro a b hab
               exact absurd (Fin.ext (by
                 have ha := a.isLt
                 have hb := b.isLt
                 omega)) hab } : MComponent Q σ.m)) n hn = n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [rawOffsetNatOf, ih (Nat.le_of_succ_le hn)]
    change σ.m + rawOffsetNatOf _ i.val (Nat.le_of_lt i.isLt) + 1 ≤ σ.m + σ.m
    rw [hoff (Nat.le_of_lt i.isLt)]
    omega

variable {σ : ModularSetup Q} (s : RawState Q σ)

/-- Recursive tuple-local fresh-rank offset. -/
def rawOffsetNat (s : RawState Q σ) : (n : ℕ) → n ≤ σ.m → ℕ :=
  rawOffsetNatOf s.comps

/-- Total arity of all managed tuples. -/
def totalArity : ℕ := s.rawOffsetNat σ.m le_rfl

/-- Tuple-local fresh-rank offset. -/
def offset (i : Fin σ.m) : ℕ := s.rawOffsetNat i.val (Nat.le_of_lt i.isLt)

/-- Per-component post-step tuple for a per-tuple rule family. -/
def stepCompOf (rules : Fin σ.m → ComponentRule Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) : MComponent Q s.stepPool :=
  (rules i).step nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [offset, RawState.rawOffsetNat] using s.stepPool_bound i)

/-- Post-step unmanaged store for a store rule. -/
def stepStoreOf (store : StoreRule Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol) : Set Q :=
  store.step nba s.store x

/-- Wrong states of a stepped component. -/
def WiOf (s : RawState Q σ) (stepComp : Fin σ.m → MComponent Q s.stepPool)
    (i : Fin σ.m) : Set Q :=
  (stepComp i).Qt \ σ.prt i

@[simp] lemma WiOf_eq (s : RawState Q σ) (stepComp : Fin σ.m → MComponent Q s.stepPool)
    (i : Fin σ.m) : WiOf s stepComp i = (stepComp i).Qt \ σ.prt i := rfl

/-- Relocation wall from a carrier and wrong-set family. -/
def WallOf (carrier : Set Q) (wi : Fin σ.m → Set Q) : Set Q :=
  (carrier ∩ Relocate.U σ) ∪ ⋃ i, wi i

@[simp] lemma WallOf_eq (carrier : Set Q)
    (wi : Fin σ.m → Set Q) : WallOf carrier wi = (carrier ∩ Relocate.U σ) ∪ ⋃ i, wi i :=
  rfl

/-- New rightmost set of a stepped component. -/
def SnewOf (s : RawState Q σ) (wall : Set Q) (stepComp : Fin σ.m → MComponent Q s.stepPool)
    (i : Fin σ.m) : Set Q :=
  (wall ∩ σ.prt i) \ (stepComp i).Qt

@[simp] lemma SnewOf_eq (s : RawState Q σ) (wall : Set Q)
    (stepComp : Fin σ.m → MComponent Q s.stepPool) (i : Fin σ.m) :
    SnewOf s wall stepComp i = (wall ∩ σ.prt i) \ (stepComp i).Qt := rfl

/-- Store-aware relocated component for a generic rule family, store, and
    `wi`/`snew` suppliers. -/
noncomputable def relocCompStoreOf (rules : Fin σ.m → ComponentRule Q Symbol)
    (store : StoreRule Q Symbol) (wi snew : Fin σ.m → Set Q)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (hdisj : ∀ i : Fin σ.m,
      Disjoint (snew i) (s.stepCompOf rules nba x i).Qt) (i : Fin σ.m) :
    MComponent Q (s.stepPool + σ.m) × Set Q × Set Q :=
  (rules i).relocateStore (s.stepCompOf rules nba x i) (wi i) (snew i)
    (s.stepStoreOf store nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) (hdisj i)

/-- Store-aware relocated component `i` for a generic rule family. -/
noncomputable def relocCompOf (rules : Fin σ.m → ComponentRule Q Symbol)
    (store : StoreRule Q Symbol) (wi snew : Fin σ.m → Set Q)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (hdisj : ∀ i : Fin σ.m,
      Disjoint (snew i) (s.stepCompOf rules nba x i).Qt) (i : Fin σ.m) :
    MComponent Q (s.stepPool + σ.m) :=
  (s.relocCompStoreOf rules store wi snew nba x hdisj i).1

/-- The step transition preserves global rank-set disjointness for any
    per-tuple rule family. -/
lemma stepCompOf_rank_disjoint (rules : Fin σ.m → ComponentRule Q Symbol)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.comps i).rankSet (s.comps j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompOf rules nba x i).rankSet
        (s.stepCompOf rules nba x j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have bound_i : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have bound_j : s.poolSize + s.offset j + (s.comps j).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j
  have hi := (rules i).step_rank_old_or_fresh nba (s.comps i) x
    (s.offset i) s.stepPool bound_i a
  have hj := (rules j).step_rank_old_or_fresh nba (s.comps j) x
    (s.offset j) s.stepPool bound_j b
  have hi' : ((s.stepCompOf rules nba x i).rank a).val ∈
      Set.range (fun k : Fin (s.comps i).arity => ((s.comps i).rank k).val) ∨
        (s.poolSize + s.offset i ≤ ((s.stepCompOf rules nba x i).rank a).val ∧
          ((s.stepCompOf rules nba x i).rank a).val
            < s.poolSize + s.offset i + (s.comps i).arity) := by
    simpa [RawState.stepCompOf] using hi
  have hj' : ((s.stepCompOf rules nba x j).rank b).val ∈
      Set.range (fun k : Fin (s.comps j).arity => ((s.comps j).rank k).val) ∨
        (s.poolSize + s.offset j ≤ ((s.stepCompOf rules nba x j).rank b).val ∧
          ((s.stepCompOf rules nba x j).rank b).val
            < s.poolSize + s.offset j + (s.comps j).arity) := by
    simpa [RawState.stepCompOf] using hj
  rw [show ((s.stepCompOf rules nba x i).rank a).val = (r : ℕ) from congrArg Fin.val ha] at hi'
  rw [show ((s.stepCompOf rules nba x j).rank b).val = (r : ℕ) from congrArg Fin.val hb] at hj'
  rcases hi' with hi_old | hi_fresh
  · rcases hj' with hj_old | hj_fresh
    · obtain ⟨a', ha'⟩ := hi_old
      obtain ⟨b', hb'⟩ := hj_old
      have heq : (s.comps i).rank a' = (s.comps j).rank b' := Fin.ext (ha'.trans hb'.symm)
      exact (Set.disjoint_left.mp (hdisj i j hij) ⟨a', rfl⟩) ⟨b', heq.symm⟩
    · have hrank_i : (r : ℕ) < s.poolSize := by
        obtain ⟨a', ha'⟩ := hi_old
        rw [← ha']
        exact (s.comps i).rank a' |>.isLt
      omega
  · rcases hj' with hj_old | hj_fresh
    · have hrank_j : (r : ℕ) < s.poolSize := by
        obtain ⟨b', hb'⟩ := hj_old
        rw [← hb']
        exact (s.comps j).rank b' |>.isLt
      omega
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hgap := rawOffsetNatOf_add_arity_le_of_lt (s.comps) hlt
        have hoffi : s.offset i = rawOffsetNatOf (s.comps) i.val (Nat.le_of_lt i.isLt) := rfl
        have hoffj : s.offset j = rawOffsetNatOf (s.comps) j.val (Nat.le_of_lt j.isLt) := rfl
        omega
      · have hgap := rawOffsetNatOf_add_arity_le_of_lt (s.comps) hgt
        have hoffi : s.offset i = rawOffsetNatOf (s.comps) i.val (Nat.le_of_lt i.isLt) := rfl
        have hoffj : s.offset j = rawOffsetNatOf (s.comps) j.val (Nat.le_of_lt j.isLt) := rfl
        omega

/-- Generic relocation preserves global rank-set disjointness. -/
lemma relocCompOf_rank_disjoint (rules : Fin σ.m → ComponentRule Q Symbol)
    (store : StoreRule Q Symbol) (wi snew : Fin σ.m → Set Q)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i : Fin σ.m,
      Disjoint (snew i) (s.stepCompOf rules nba x i).Qt)
    (hrank : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompOf rules nba x i).rankSet
        (s.stepCompOf rules nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompOf rules store wi snew nba x hdisj i).rankSet
        (s.relocCompOf rules store wi snew nba x hdisj j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hi := (rules i).relocateStore_rank_old_or_fresh
    (s.stepCompOf rules nba x i) (wi i) (snew i)
    (s.stepStoreOf store nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega) (hdisj i) a
  have hj := (rules j).relocateStore_rank_old_or_fresh
    (s.stepCompOf rules nba x j) (wi j) (snew j)
    (s.stepStoreOf store nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
    (by have := j.isLt; omega) (by omega) (by omega) (hdisj j) b
  have hi' : ((s.relocCompOf rules store wi snew nba x hdisj i).rank a).val ∈
      Set.range (fun k : Fin (s.stepCompOf rules nba x i).arity =>
        ((s.stepCompOf rules nba x i).rank k).val) ∨
        ((s.relocCompOf rules store wi snew nba x hdisj i).rank a).val =
          s.stepPool + i.val := by
    simpa [RawState.relocCompOf, RawState.relocCompStoreOf] using hi
  have hj' : ((s.relocCompOf rules store wi snew nba x hdisj j).rank b).val ∈
      Set.range (fun k : Fin (s.stepCompOf rules nba x j).arity =>
        ((s.stepCompOf rules nba x j).rank k).val) ∨
        ((s.relocCompOf rules store wi snew nba x hdisj j).rank b).val =
          s.stepPool + j.val := by
    simpa [RawState.relocCompOf, RawState.relocCompStoreOf] using hj
  rw [show ((s.relocCompOf rules store wi snew nba x hdisj i).rank a).val = (r : ℕ)
    from congrArg Fin.val ha] at hi'
  rw [show ((s.relocCompOf rules store wi snew nba x hdisj j).rank b).val = (r : ℕ)
    from congrArg Fin.val hb] at hj'
  rcases hi' with hi_old | hi_fresh
  · rcases hj' with hj_old | hj_fresh
    · obtain ⟨a', ha'⟩ := hi_old
      obtain ⟨b', hb'⟩ := hj_old
      have heq : (s.stepCompOf rules nba x i).rank a' =
          (s.stepCompOf rules nba x j).rank b' := Fin.ext (ha'.trans hb'.symm)
      exact (Set.disjoint_left.mp (hrank i j hij) ⟨a', rfl⟩) ⟨b', heq.symm⟩
    · have hlt : (r : ℕ) < s.stepPool := by
        obtain ⟨a', ha'⟩ := hi_old
        rw [← ha']
        exact (s.stepCompOf rules nba x i).rank a' |>.isLt
      omega
  · rcases hj' with hj_old | hj_fresh
    · have hlt : (r : ℕ) < s.stepPool := by
        obtain ⟨b', hb'⟩ := hj_old
        rw [← hb']
        exact (s.stepCompOf rules nba x j).rank b' |>.isLt
      omega
    · have hvals : s.stepPool + i.val = s.stepPool + j.val := by omega
      exact hij (Fin.ext (by omega))

/-- Store update for a store-aware relocation. -/
noncomputable def relocStoreOf (s : RawState Q σ) (store : StoreRule Q Symbol)
    (stepStore : Set Q) (wi : Fin σ.m → Set Q)
    (relocCompStore : Fin σ.m → MComponent Q (s.stepPool + σ.m) × Set Q × Set Q) : Set Q :=
  (store.relocate stepStore (store.carrier stepStore ∩ Relocate.U σ)
      (⋃ i, wi i) (Relocate.U σ)
    \ ⋃ i, (relocCompStore i).2.2)
  ∪ ⋃ i, (relocCompStore i).2.1

/-- All states represented by a raw state: the store plus every tuple. -/
def Tracked (s : RawState Q σ) : Set Q :=
  s.store ∪ ⋃ i, (s.comps i).Qt

@[simp] lemma mem_tracked {s : RawState Q σ} {q : Q} :
    q ∈ s.Tracked ↔ q ∈ s.store ∨ ∃ i : Fin σ.m, q ∈ (s.comps i).Qt := by
  simp [Tracked]

end RawState

/-- A raw component used at the generic-core boundary: the rank values are
    known to be in the pool, but the structural invariants are left to the
    plugin instantiation. -/
@[ext] structure RawComp (Q : Type*) where
  /-- The raw component as a pre-slice. -/
  entries : PreSlice Q

/-- Final raw state after the generic transition. -/
@[ext] structure FinalState (Q : Type*) (σ : ModularSetup Q) where
  /-- Shared rank pool. -/
  poolSize : ℕ
  /-- Raw final components. -/
  comps : Fin σ.m → RawComp Q
  /-- Unmanaged store. -/
  store : Set Q


namespace RawState

variable {σ : ModularSetup Q} (s : RawState Q σ)

/-- Per-component prune for any relocated-component family. -/
noncomputable abbrev pruneCompOf [Fintype Q]
    (relocComp : Fin σ.m → MComponent Q (s.stepPool + σ.m))
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) : PruneResult Q :=
  prune ((relocComp i).toPreSlice) (dec := dec)

/-- Global green ranks from any per-tuple signal family. -/
def greenOf (signals : Fin σ.m → PruneResult Q → Set ℕ)
    (pruneComp : Fin σ.m → PruneResult Q) : Set ℕ :=
  ⋃ i, signals i (pruneComp i)

/-- Global red ranks from any per-tuple signal family. -/
def redOf (signals : Fin σ.m → PruneResult Q → Set ℕ)
    (pruneComp : Fin σ.m → PruneResult Q) : Set ℕ :=
  ⋃ i, signals i (pruneComp i)

/-- Global event ranks from any green/red pair. -/
def eventsOf (green red : Set ℕ) : Set ℕ := green ∪ red

/-- Per-component merged slice from a pruned tuple, dominating rank, and
    green set. -/
noncomputable def mergedOf (pruneComp : PruneResult Q) (dominantRank : ℕ)
    (green : Set ℕ) (σs : MergeStrategy Q) : PreSlice Q :=
  if h : 0 < pruneComp.slice.length then
    mergeSlice pruneComp.slice (σs.choose pruneComp.slice dominantRank green h)
  else []

/-- The generic merge at a nonempty pruned tuple. -/
lemma mergedPosOf (pruneComp : PruneResult Q) (dominantRank : ℕ)
    (green : Set ℕ) (σs : MergeStrategy Q) (hm : 0 < pruneComp.slice.length) :
    mergedOf pruneComp dominantRank green σs =
      mergeSlice pruneComp.slice (σs.choose pruneComp.slice dominantRank green hm) := by
  unfold mergedOf
  exact dite_eq_left hm

/-- The generic merge at an empty pruned tuple. -/
lemma mergedNegOf (pruneComp : PruneResult Q) (dominantRank : ℕ)
    (green : Set ℕ) (σs : MergeStrategy Q) (hm : ¬ 0 < pruneComp.slice.length) :
    mergedOf pruneComp dominantRank green σs = [] := by
  unfold mergedOf
  exact dite_eq_right hm

/-- Merged ranks come from the pruned slice's ranks. -/
lemma mergedRanksSubsetOf (pruneComp : PruneResult Q) (dominantRank : ℕ) (green : Set ℕ)
    (σs : MergeStrategy Q) :
    ∀ r ∈ (mergedOf pruneComp dominantRank green σs).map (·.r),
      r ∈ pruneComp.slice.map (·.r) := by
  intro r hr
  by_cases hm : 0 < pruneComp.slice.length
  · rw [mergedPosOf pruneComp dominantRank green σs hm] at hr
    exact mergeSlice_ranks_subset _ _ hr
  · rw [mergedNegOf pruneComp dominantRank green σs hm] at hr
    exact absurd hr (by simp)

/-- Merged ranks within a tuple are distinct when the pruned ranks are. -/
lemma mergedRanksNodupOf (pruneComp : PruneResult Q) (dominantRank : ℕ) (green : Set ℕ)
    (σs : MergeStrategy Q) (hprune : (pruneComp.slice.map (·.r)).Nodup) :
    ((mergedOf pruneComp dominantRank green σs).map (·.r)).Nodup := by
  by_cases hm : 0 < pruneComp.slice.length
  · rw [mergedPosOf pruneComp dominantRank green σs hm]
    exact mergeSlice_ranks_nodup _ (ranks_injective_of_map_nodup hprune)
  · rw [mergedNegOf pruneComp dominantRank green σs hm]
    simp

/-- Merged sets are pairwise disjoint when the pruned sets are. -/
lemma mergedPairwiseDisjointOf (pruneComp : PruneResult Q) (dominantRank : ℕ) (green : Set ℕ)
    (σs : MergeStrategy Q)
    (hpair : pruneComp.slice.Pairwise (fun a b => Disjoint a.s b.s)) :
    (mergedOf pruneComp dominantRank green σs).Pairwise (fun a b => Disjoint a.s b.s) := by
  by_cases hm : 0 < pruneComp.slice.length
  · rw [mergedPosOf pruneComp dominantRank green σs hm]
    exact mergeSlice_pairwise_disjoint _ hpair
  · rw [mergedNegOf pruneComp dominantRank green σs hm]
    simp

/-- All merged ranks, in tuple order, from any merged-slice family. -/
def allRanksOf (merged : Fin σ.m → PreSlice Q) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (merged i).map (·.r)).flatten

@[simp] lemma allRanksOf_eq (merged : Fin σ.m → PreSlice Q) :
    allRanksOf merged = (List.ofFn fun i : Fin σ.m => (merged i).map (·.r)).flatten := rfl

/-- A merged rank comes from the relocated component's rank set. -/
lemma mergedRankMemRelocOf [Fintype Q] (s : RawState Q σ)
    (merged : Fin σ.m → PreSlice Q) (pruneComp : Fin σ.m → PruneResult Q)
    (relocComp : Fin σ.m → MComponent Q (s.stepPool + σ.m))
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hsub : ∀ i r, r ∈ (merged i).map (·.r) → r ∈ (pruneComp i).slice.map (·.r))
    (hprune : ∀ i, pruneComp i = prune (relocComp i).toPreSlice (dec := dec))
    (i : Fin σ.m) (j : Fin (merged i).length) :
    ∃ k : Fin (relocComp i).arity, ((relocComp i).rank k).val = ((merged i).get j).r := by
  have hm1 : ((merged i).get j).r ∈ (pruneComp i).slice.map (·.r) :=
    hsub i _ (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have hm1' : ((merged i).get j).r
      ∈ (prune (relocComp i).toPreSlice (dec := dec)).slice.map (·.r) := by
    simpa [hprune i] using hm1
  have hm2 : ((merged i).get j).r ∈ ((relocComp i).toPreSlice.map (·.r)) :=
    prune_slice_ranks_subset (relocComp i).toPreSlice (dec := dec) _ hm1'
  rw [List.mem_map] at hm2
  obtain ⟨e, he, her⟩ := hm2
  rw [MComponent.toPreSlice, List.mem_ofFn] at he
  obtain ⟨k, rfl⟩ := he
  exact ⟨k, her⟩

/-- A merged rank of tuple `i` belongs to the global rank pool. -/
lemma memAllRanksGetOf (merged : Fin σ.m → PreSlice Q)
    (i : Fin σ.m) (j : Fin (merged i).length) :
    ((merged i).get j).r ∈ allRanksOf merged := by
  rw [allRanksOf]
  refine List.mem_flatten.mpr ⟨(merged i).map (·.r), ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

/-- Proof-carrying final component from generic merged slices. -/
noncomputable def finalCompCOf (merged : Fin σ.m → PreSlice Q)
    (hmergedNodup : ∀ i : Fin σ.m, ((merged i).map (·.r)).Nodup)
    (hmergedPair : ∀ i : Fin σ.m,
      (merged i).Pairwise (fun a b => Disjoint a.s b.s))
    (i : Fin σ.m) : MComponent Q (allRanksOf merged).length where
  arity := (merged i).length
  sets := fun j => ((merged i).get j).s
  rank := fun j =>
    ⟨rankShift (allRanksOf merged) ((merged i).get j).r,
      rankShift_lt_length (memAllRanksGetOf merged i j)⟩
  rank_injective := by
    intro j k h
    have hmemj := memAllRanksGetOf merged i j
    have hmemk := memAllRanksGetOf merged i k
    have hraw : ((merged i).get j).r = ((merged i).get k).r :=
      rankShift_inj_of_mem hmemj hmemk (congrArg Fin.val h)
    have hnod := hmergedNodup i
    by_contra hjk
    have hraw' : (List.map (·.r) (merged i))[j.val]'(by simp)
        = (List.map (·.r) (merged i))[k.val]'(by simp) := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hraw
    exact (pointwise_ne_of_nodup hnod j.val k.val (by simp) (by simp)
      (fun hh => hjk (Fin.ext hh))) hraw'
  disjoint := by
    intro j k hjk
    have hpair := hmergedPair i
    rcases Nat.lt_or_gt_of_ne (fun hh => hjk (Fin.ext hh)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair j.val k.val j.isLt k.isLt hlt
    · exact Disjoint.symm (List.pairwise_iff_getElem.mp hpair k.val j.val k.isLt j.isLt hgt)

/-- A proof-carrying successor raw state from generic component data. -/
noncomputable def finalStepOf (poolSize : ℕ)
    (comps : Fin σ.m → MComponent Q poolSize) (store : Set Q)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (comps i).rankSet (comps j).rankSet) : RawState Q σ where
  poolSize := poolSize
  comps := comps
  store := store
  stepPool := poolSize + rawOffsetNatOf comps σ.m le_rfl
  stepPool_bound := by
    intro i
    have h := rawOffsetNatOf_add_arity_le_total (comps := comps) i
    omega
  rank_disjoint := hdisj

/-- The global merged-rank list is duplicate-free when the per-tuple merged
    ranks are duplicate-free and the relocated components have disjoint rank
    sets. -/
lemma allRanksOf_nodup (s : RawState Q σ) (merged : Fin σ.m → PreSlice Q)
    (hnodup : ∀ i : Fin σ.m, ((merged i).map (·.r)).Nodup)
    (relocComp : Fin σ.m → MComponent Q (s.stepPool + σ.m))
    (hreloc : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (relocComp i).rankSet (relocComp j).rankSet)
    (hrankMem : ∀ (i : Fin σ.m) (j : Fin (merged i).length),
      ∃ k : Fin (relocComp i).arity,
        ((relocComp i).rank k).val = ((merged i).get j).r) :
    (allRanksOf merged).Nodup := by
  rw [allRanksOf_eq, List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hnodup i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < σ.m := by simpa using hi
    have hj' : j < σ.m := by simpa using hj
    let ii : Fin σ.m := ⟨i, hi'⟩
    let jj : Fin σ.m := ⟨j, hj'⟩
    rw [List.disjoint_left]
    intro r hr hs
    have hri : r ∈ (merged ii).map (·.r) := by simpa [ii] using hr
    have hrj : r ∈ (merged jj).map (·.r) := by simpa [jj] using hs
    obtain ⟨a, ha, har⟩ := List.mem_map.mp hri
    obtain ⟨b, hb, hbr⟩ := List.mem_map.mp hrj
    obtain ⟨ai, hai, haieq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨bj, hbj, hbjeq⟩ := List.mem_iff_getElem.mp hb
    have harg : ((merged ii).get ⟨ai, by simpa using hai⟩).r = r := by
      rw [List.get_eq_getElem, haieq, har]
    have hbrg : ((merged jj).get ⟨bj, by simpa using hbj⟩).r = r := by
      rw [List.get_eq_getElem, hbjeq, hbr]
    obtain ⟨ka, hka⟩ := hrankMem ii ⟨ai, by simpa using hai⟩
    obtain ⟨kb, hkb⟩ := hrankMem jj ⟨bj, by simpa using hbj⟩
    have heq : (relocComp ii).rank ka = (relocComp jj).rank kb :=
      Fin.ext ((hka.trans harg).trans (hkb.trans hbrg).symm)
    have hne : ii ≠ jj := by
      intro hEq
      have hvals : i = j := by simpa [ii, jj] using congrArg Fin.val hEq
      omega
    exact (Set.disjoint_left.mp (hreloc ii jj hne) ⟨ka, rfl⟩) ⟨kb, heq.symm⟩

/-- Final reranking preserves rank-set disjointness. -/
lemma finalCompCOf_rank_disjoint (s : RawState Q σ)
    (merged : Fin σ.m → PreSlice Q)
    (hnod : ∀ i : Fin σ.m, ((merged i).map (·.r)).Nodup)
    (hpair : ∀ i : Fin σ.m, (merged i).Pairwise (fun a b => Disjoint a.s b.s))
    (relocComp : Fin σ.m → MComponent Q (s.stepPool + σ.m))
    (hreloc : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (relocComp i).rankSet (relocComp j).rankSet)
    (hrankMem : ∀ (i : Fin σ.m) (j : Fin (merged i).length),
      ∃ k : Fin (relocComp i).arity,
        ((relocComp i).rank k).val = ((merged i).get j).r) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (finalCompCOf merged hnod hpair i).rankSet
        (finalCompCOf merged hnod hpair j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hma := memAllRanksGetOf merged i a
  have hmb := memAllRanksGetOf merged j b
  have hval : rankShift (allRanksOf merged) ((merged i).get a).r
      = rankShift (allRanksOf merged) ((merged j).get b).r := by
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    exact h1.trans h2.symm
  have hraw := rankShift_inj_of_mem hma hmb hval
  obtain ⟨ka, hka⟩ := hrankMem i a
  obtain ⟨kb, hkb⟩ := hrankMem j b
  have heq : (relocComp i).rank ka = (relocComp j).rank kb :=
    Fin.ext (hka.trans (hraw.trans hkb.symm))
  exact (Set.disjoint_left.mp (hreloc i j hij) ⟨ka, rfl⟩) ⟨kb, heq.symm⟩

/-- Iterated raw-state transition from an arbitrary step function. -/
noncomputable def runOf (step : RawState Q σ → Symbol → RawState Q σ)
    (s0 : RawState Q σ) (w : ωSequence Symbol) : ℕ → RawState Q σ
  | 0 => s0
  | n + 1 => step (runOf step s0 w n) (w n)

end RawState


end LeanNbadet.Determinize
