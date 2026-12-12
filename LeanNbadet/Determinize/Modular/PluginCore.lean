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

lemma rawOffsetNatOf_macroState {Q : Type*} {σ : ModularSetup Q}
    (s : MacroState Q σ) : ∀ {n : ℕ} (hn : n ≤ σ.m),
      rawOffsetNatOf s.comps n hn = s.offsetNat n hn := by
  intro n hn
  induction n with
  | zero => simp [rawOffsetNatOf, MacroState.offsetNat]
  | succ n ih =>
    simp only [rawOffsetNatOf, MacroState.offsetNat]
    rw [ih (Nat.le_of_succ_le hn)]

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

/-- The generic initial raw state for a plugin. -/
noncomputable def init (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) : RawState Q σ :=
  initFam p.store nba σ

variable {σ : ModularSetup Q} (s : RawState Q σ)

/-- Recursive tuple-local fresh-rank offset. -/
def rawOffsetNat (s : RawState Q σ) : (n : ℕ) → n ≤ σ.m → ℕ :=
  rawOffsetNatOf s.comps

/-- Total arity of all managed tuples. -/
def totalArity : ℕ := s.rawOffsetNat σ.m le_rfl

/-- Tuple-local fresh-rank offset. -/
def offset (i : Fin σ.m) : ℕ := s.rawOffsetNat i.val (Nat.le_of_lt i.isLt)

lemma rawOffsetNat_mono : ∀ {n k : ℕ} (hn : n ≤ σ.m) (hk : k ≤ σ.m), n ≤ k →
    s.rawOffsetNat n hn ≤ s.rawOffsetNat k hk :=
  rawOffsetNatOf_mono s.comps

lemma offset_add_arity_le_total (i : Fin σ.m) :
    s.offset i + (s.comps i).arity ≤ s.totalArity :=
  rawOffsetNatOf_add_arity_le_total s.comps i

/-- Per-component post-step tuple for a per-tuple rule family. -/
def stepCompOf (rules : Fin σ.m → ComponentRule Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) : MComponent Q s.stepPool :=
  (rules i).step nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [offset, RawState.rawOffsetNat] using s.stepPool_bound i)

/-- Per-component post-step tuple (constant rule family). -/
def stepComp (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : MComponent Q s.stepPool :=
  s.stepCompOf (fun _ => p.component) nba x i

/-- Post-step unmanaged store for a store rule. -/
def stepStoreOf (store : StoreRule Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol) : Set Q :=
  store.step nba s.store x

/-- Post-step unmanaged store (plugin). -/
def stepStore (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol) : Set Q :=
  s.stepStoreOf p.store nba x

/-- Wrong states of a stepped component. -/
def WiOf (s : RawState Q σ) (stepComp : Fin σ.m → MComponent Q s.stepPool)
    (i : Fin σ.m) : Set Q :=
  (stepComp i).Qt \ σ.prt i

@[simp] lemma WiOf_eq (s : RawState Q σ) (stepComp : Fin σ.m → MComponent Q s.stepPool)
    (i : Fin σ.m) : WiOf s stepComp i = (stepComp i).Qt \ σ.prt i := rfl

/-- Wrong states of component `i` after step. -/
def Wi (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : Set Q :=
  WiOf s (s.stepComp p nba x) i

/-- Relocation wall from a carrier and wrong-set family. -/
def WallOf (carrier : Set Q) (wi : Fin σ.m → Set Q) : Set Q :=
  (carrier ∩ Relocate.U σ) ∪ ⋃ i, wi i

@[simp] lemma WallOf_eq (carrier : Set Q)
    (wi : Fin σ.m → Set Q) : WallOf carrier wi = (carrier ∩ Relocate.U σ) ∪ ⋃ i, wi i :=
  rfl

/-- Relocation wall. -/
def Wall (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol) : Set Q :=
  WallOf (p.store.carrier (s.stepStore p nba x)) (s.Wi p nba x)

/-- New rightmost set of a stepped component. -/
def SnewOf (s : RawState Q σ) (wall : Set Q) (stepComp : Fin σ.m → MComponent Q s.stepPool)
    (i : Fin σ.m) : Set Q :=
  (wall ∩ σ.prt i) \ (stepComp i).Qt

@[simp] lemma SnewOf_eq (s : RawState Q σ) (wall : Set Q)
    (stepComp : Fin σ.m → MComponent Q s.stepPool) (i : Fin σ.m) :
    SnewOf s wall stepComp i = (wall ∩ σ.prt i) \ (stepComp i).Qt := rfl

/-- New rightmost set of component `i`. -/
def Snew (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : Set Q :=
  SnewOf s (s.Wall p nba x) (s.stepComp p nba x) i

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

/-- Old non-store-aware relocated component (bridge helper). -/
def relocCompOld (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : MComponent Q (s.stepPool + σ.m) :=
  p.component.relocate (s.stepComp p nba x i) (s.Wi p nba x i) (s.Snew p nba x i)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [Snew]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq')

/-- Store-aware relocated component: component, states deferred to the store,
    and states released from it. -/
noncomputable def relocCompStore (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) :
    MComponent Q (s.stepPool + σ.m) × Set Q × Set Q :=
  s.relocCompStoreOf (fun _ => p.component) p.store (s.Wi p nba x) (s.Snew p nba x) nba x
    (fun i => by
      rw [Snew]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq') i

/-- Store-aware relocated component `i`. -/
noncomputable def relocComp (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : MComponent Q (s.stepPool + σ.m) :=
  s.relocCompOf (fun _ => p.component) p.store (s.Wi p nba x) (s.Snew p nba x) nba x
    (fun i => by
      rw [Snew]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq') i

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

/-- Relocation preserves global rank-set disjointness of stepped tuples. -/
lemma stepComp_rank_disjoint (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.comps i).rankSet (s.comps j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepComp p nba x i).rankSet
        (s.stepComp p nba x j).rankSet := by
  simpa only [RawState.stepComp, RawState.stepCompOf] using
    stepCompOf_rank_disjoint (fun _ => p.component) nba s x hdisj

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

/-- Relocation preserves global rank-set disjointness of stepped tuples. -/
lemma relocComp_rank_disjoint (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepComp p nba x i).rankSet
        (s.stepComp p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocComp p nba x i).rankSet
        (s.relocComp p nba x j).rankSet := by
  simpa only [RawState.relocComp] using
    relocCompOf_rank_disjoint (fun _ => p.component) p.store (s.Wi p nba x)
      (s.Snew p nba x) nba s x
      (fun i => by
        rw [RawState.Snew]
        exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq'))
      (fun i j hij => by
        simpa only [RawState.stepComp, RawState.stepCompOf] using hdisj i j hij)

/-- Store update for a store-aware relocation. -/
noncomputable def relocStoreOf (s : RawState Q σ) (store : StoreRule Q Symbol)
    (stepStore : Set Q) (wi : Fin σ.m → Set Q)
    (relocCompStore : Fin σ.m → MComponent Q (s.stepPool + σ.m) × Set Q × Set Q) : Set Q :=
  (store.relocate stepStore (store.carrier stepStore ∩ Relocate.U σ)
      (⋃ i, wi i) (Relocate.U σ)
    \ ⋃ i, (relocCompStore i).2.2)
  ∪ ⋃ i, (relocCompStore i).2.1

/-- Generic post-step + relocation state. -/
noncomputable def relocState (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) (x : Symbol) :
    RawState Q σ where
  poolSize := s.stepPool + σ.m
  comps := fun i => s.relocComp p nba x i
  store :=
    relocStoreOf s p.store (s.stepStore p nba x) (s.Wi p nba x)
      (s.relocCompStore p nba x)
  stepPool := (s.stepPool + σ.m)
    + rawOffsetNatOf (fun i => s.relocComp p nba x i) σ.m le_rfl
  stepPool_bound := by
    intro i
    have h := rawOffsetNatOf_add_arity_le_total
      (comps := fun i => s.relocComp p nba x i) i
    omega
  rank_disjoint := relocComp_rank_disjoint p nba s x
    (stepComp_rank_disjoint p nba s x (fun i j hij => s.rank_disjoint i j hij))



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

@[simp] lemma pruneCompOf_eq [Fintype Q]
    (relocComp : Fin σ.m → MComponent Q (s.stepPool + σ.m))
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) :
    s.pruneCompOf relocComp dec i = prune ((relocComp i).toPreSlice) (dec := dec) := rfl

/-- Per-component prune after plugin relocation. -/
noncomputable abbrev pruneComp [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) : PruneResult Q :=
  s.pruneCompOf (s.relocComp p nba x) dec i

/-- Global green ranks from any per-tuple signal family. -/
def greenOf (signals : Fin σ.m → PruneResult Q → Set ℕ)
    (pruneComp : Fin σ.m → PruneResult Q) : Set ℕ :=
  ⋃ i, signals i (pruneComp i)

@[simp] lemma greenOf_eq (signals : Fin σ.m → PruneResult Q → Set ℕ)
    (pruneComp : Fin σ.m → PruneResult Q) :
    greenOf signals pruneComp = ⋃ i, signals i (pruneComp i) := rfl

/-- Global red ranks from any per-tuple signal family. -/
def redOf (signals : Fin σ.m → PruneResult Q → Set ℕ)
    (pruneComp : Fin σ.m → PruneResult Q) : Set ℕ :=
  ⋃ i, signals i (pruneComp i)

@[simp] lemma redOf_eq (signals : Fin σ.m → PruneResult Q → Set ℕ)
    (pruneComp : Fin σ.m → PruneResult Q) :
    redOf signals pruneComp = ⋃ i, signals i (pruneComp i) := rfl

/-- Global green ranks from the plugin signal rules. -/
def green [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  greenOf (fun _ r => (p.component.signals nba r).1) (s.pruneComp p nba x dec)

/-- Global red ranks from the plugin signal rules. -/
def red [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  redOf (fun _ r => (p.component.signals nba r).2) (s.pruneComp p nba x dec)

/-- The plugin green set unfolds to the per-rule signal union. -/
lemma green_eq [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.green p nba x dec =
      ⋃ i, (p.component.signals nba (s.pruneComp p nba x dec i)).1 := by
  simp [green, greenOf, pruneComp, pruneCompOf]

/-- The plugin red set unfolds to the per-rule signal union. -/
lemma red_eq [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.red p nba x dec =
      ⋃ i, (p.component.signals nba (s.pruneComp p nba x dec i)).2 := by
  simp [red, redOf, pruneComp, pruneCompOf]

/-- Global event ranks from any green/red pair. -/
def eventsOf (green red : Set ℕ) : Set ℕ := green ∪ red

@[simp] lemma eventsOf_eq (green red : Set ℕ) : eventsOf green red = green ∪ red := rfl

/-- Global event ranks. -/
def events [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  eventsOf (s.green p nba x dec) (s.red p nba x dec)

/-- Global dominating rank. -/
noncomputable def mK [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact if h : (s.events p nba x dec).Nonempty then sInf (s.events p nba x dec)
    else s.stepPool + σ.m + 1

/-- Generic emitted priority from the plugin's global signals. -/
noncomputable def prio [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact let k := s.mK p nba x dec
    if k ∈ s.green p nba x dec then 2 * k + 2 else 2 * k + 1

/-- The plugin event set unfolds to the green/red union. -/
lemma events_eq [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.events p nba x dec = s.green p nba x dec ∪ s.red p nba x dec := rfl

/-- Per-component merged slice from a pruned tuple, dominating rank, and
    green set. -/
noncomputable def mergedOf (pruneComp : PruneResult Q) (mK : ℕ)
    (green : Set ℕ) (σs : MergeStrategy Q) : PreSlice Q :=
  if h : 0 < pruneComp.slice.length then
    mergeSlice pruneComp.slice (σs.choose pruneComp.slice mK green h)
  else []

/-- Per-component merged slice at the global dominating rank. -/
noncomputable def merged [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : PreSlice Q :=
  mergedOf (s.pruneComp p nba x dec i) (s.mK p nba x dec)
    (s.green p nba x dec) σs

/-- The plugin merge unfolds to the generic merge constructor. -/
lemma merged_eq [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    s.merged p nba x dec σs i =
      mergedOf (s.pruneComp p nba x dec i) (s.mK p nba x dec)
        (s.green p nba x dec) σs := rfl

/-- The generic merge at a nonempty pruned tuple. -/
lemma mergedPosOf (pruneComp : PruneResult Q) (mK : ℕ)
    (green : Set ℕ) (σs : MergeStrategy Q) (hm : 0 < pruneComp.slice.length) :
    mergedOf pruneComp mK green σs =
      mergeSlice pruneComp.slice (σs.choose pruneComp.slice mK green hm) := by
  unfold mergedOf
  exact dite_eq_left hm

/-- The generic merge at an empty pruned tuple. -/
lemma mergedNegOf (pruneComp : PruneResult Q) (mK : ℕ)
    (green : Set ℕ) (σs : MergeStrategy Q) (hm : ¬ 0 < pruneComp.slice.length) :
    mergedOf pruneComp mK green σs = [] := by
  unfold mergedOf
  exact dite_eq_right hm

/-- Merged ranks come from the pruned slice's ranks. -/
lemma mergedRanksSubsetOf (pruneComp : PruneResult Q) (mK : ℕ) (green : Set ℕ)
    (σs : MergeStrategy Q) :
    ∀ r ∈ (mergedOf pruneComp mK green σs).map (·.r),
      r ∈ pruneComp.slice.map (·.r) := by
  intro r hr
  by_cases hm : 0 < pruneComp.slice.length
  · rw [mergedPosOf pruneComp mK green σs hm] at hr
    exact mergeSlice_ranks_subset _ _ hr
  · rw [mergedNegOf pruneComp mK green σs hm] at hr
    exact absurd hr (by simp)

/-- Merged ranks within a tuple are distinct when the pruned ranks are. -/
lemma mergedRanksNodupOf (pruneComp : PruneResult Q) (mK : ℕ) (green : Set ℕ)
    (σs : MergeStrategy Q) (hprune : (pruneComp.slice.map (·.r)).Nodup) :
    ((mergedOf pruneComp mK green σs).map (·.r)).Nodup := by
  by_cases hm : 0 < pruneComp.slice.length
  · rw [mergedPosOf pruneComp mK green σs hm]
    exact mergeSlice_ranks_nodup _ (ranks_injective_of_map_nodup hprune)
  · rw [mergedNegOf pruneComp mK green σs hm]
    simp

/-- Merged sets are pairwise disjoint when the pruned sets are. -/
lemma mergedPairwiseDisjointOf (pruneComp : PruneResult Q) (mK : ℕ) (green : Set ℕ)
    (σs : MergeStrategy Q)
    (hpair : pruneComp.slice.Pairwise (fun a b => Disjoint a.s b.s)) :
    (mergedOf pruneComp mK green σs).Pairwise (fun a b => Disjoint a.s b.s) := by
  by_cases hm : 0 < pruneComp.slice.length
  · rw [mergedPosOf pruneComp mK green σs hm]
    exact mergeSlice_pairwise_disjoint _ hpair
  · rw [mergedNegOf pruneComp mK green σs hm]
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

/-- All merged ranks, in tuple order. -/
noncomputable def allRanks [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : List ℕ :=
  allRanksOf (s.merged p nba x dec σs)

/-- The plugin rank list unfolds to the generic merged-rank list. -/
lemma allRanks_eq [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    s.allRanks p nba x dec σs = allRanksOf (s.merged p nba x dec σs) := rfl

/-- A merged rank of tuple `i` belongs to the global rank pool. -/
lemma memAllRanksGetOf (merged : Fin σ.m → PreSlice Q)
    (i : Fin σ.m) (j : Fin (merged i).length) :
    ((merged i).get j).r ∈ allRanksOf merged := by
  rw [allRanksOf]
  refine List.mem_flatten.mpr ⟨(merged i).map (·.r), ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

/-- The final raw component after global reranking, from generic merged
    slices and rank list. -/
noncomputable def finalCompOf (merged : Fin σ.m → PreSlice Q) (allRanks : List ℕ)
    (i : Fin σ.m) : RawComp Q where
  entries := List.ofFn fun j : Fin (merged i).length =>
    (⟨(merged i).get j |>.s, rankShift allRanks ((merged i).get j).r⟩ : PreEntry Q)

/-- The final raw component after global reranking. -/
noncomputable def finalComp [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : RawComp Q :=
  finalCompOf (s.merged p nba x dec σs) (s.allRanks p nba x dec σs) i

/-- The plugin final component unfolds to the generic constructor. -/
lemma finalComp_eq [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    s.finalComp p nba x dec σs i =
      finalCompOf (s.merged p nba x dec σs) (s.allRanks p nba x dec σs) i := rfl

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
    have hraw' : (List.map (·.r) (merged i))[j.1]'(by simp)
        = (List.map (·.r) (merged i))[k.1]'(by simp) := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hraw
    exact (pointwise_ne_of_nodup hnod j.1 k.1 (by simp) (by simp)
      (fun hh => hjk (Fin.ext hh))) hraw'
  disjoint := by
    intro j k hjk
    have hpair := hmergedPair i
    rcases Nat.lt_or_gt_of_ne (fun hh => hjk (Fin.ext hh)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair j.1 k.1 j.2 k.2 hlt
    · exact Disjoint.symm (List.pairwise_iff_getElem.mp hpair k.1 j.1 k.2 j.2 hgt)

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

/-- A final raw state from generic pool/component/store data. -/
def transitionOf (poolSize : ℕ) (comps : Fin σ.m → RawComp Q) (store : Set Q) :
    FinalState Q σ where
  poolSize := poolSize
  comps := comps
  store := store

/-- The generic raw transition. -/
noncomputable def transition [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    FinalState Q σ :=
  transitionOf (s.allRanks p nba x dec σs).length
    (fun i => s.finalComp p nba x dec σs i) (s.relocState p nba x).store

/-- Iterated raw-state transition from an arbitrary step function. -/
noncomputable def runOf (step : RawState Q σ → Symbol → RawState Q σ)
    (s0 : RawState Q σ) (w : ωSequence Symbol) : ℕ → RawState Q σ
  | 0 => s0
  | n + 1 => step (runOf step s0 w n) (w n)

end RawState


/-- The standard plugin relocation agrees with the base `StepState.relocatedComp`
    when the wrong/incoming sets are the base relocation sets. -/
lemma standardRelocate_eq_relocatedComp {σ : ModularSetup Q} (t : StepState Q σ)
    (i : Fin σ.m) :
    standardRelocate (t.comps i) (Relocate.Wi σ t.comps i)
      (Relocate.Snew σ t.comps t.buffer i) (t.poolSize + i.val) (t.poolSize + σ.m)
      (by have := i.isLt; omega) (by omega) (by omega)
      (by
        rw [Relocate.Snew]
        refine Set.disjoint_left.mpr ?_
        intro q hq hq'
        exact hq.2 hq') =
    t.relocatedComp i := by
  apply MComponent.ext
  · rfl
  · apply heq_of_eq
    funext j
    cases j using Fin.lastCases with
    | last => simp [standardRelocate, StepState.relocatedComp]
    | cast j' => simp [standardRelocate, StepState.relocatedComp, Relocate.Scircle]
  · apply heq_of_eq
    funext j
    apply Fin.ext
    cases j using Fin.lastCases with
    | last => simp [standardRelocate, StepState.relocatedComp]
    | cast j' => simp [standardRelocate, StepState.relocatedComp]


/-- View a proof-carrying macro-state as raw core data. -/
def RawState.ofMacroState {σ : ModularSetup Q} (s : MacroState Q σ) : RawState Q σ where
  poolSize := s.poolSize
  comps := s.comps
  store := s.buffer
  stepPool := s.stepPool
  stepPool_bound := by
    intro i
    have hoff := rawOffsetNatOf_macroState s (n := i.val) (Nat.le_of_lt i.isLt)
    have h := s.offset_add_arity_le_total i
    rw [hoff]
    rw [MacroState.stepPool]
    have hoff2 : s.offset i = s.offsetNat i.val (Nat.le_of_lt i.isLt) := rfl
    omega
  rank_disjoint := s.rank_disjoint

/-- Convert a proof-carrying component to a raw component. -/
def RawComp.ofMComponent {poolSize : ℕ} (c : MComponent Q poolSize) : RawComp Q where
  entries := c.toPreSlice

/-- View a proof-carrying macro-state as raw final data. -/
def FinalState.ofMacroState {σ : ModularSetup Q} (s : MacroState Q σ) : FinalState Q σ where
  poolSize := s.poolSize
  comps := fun i => RawComp.ofMComponent (s.comps i)
  store := s.buffer


/-- Raw offsets of a proof-carrying macro-state agree with the abstract
    `MacroState` offsets. -/
lemma ofMacroState_rawOffsetNat {σ : ModularSetup Q} (s : MacroState Q σ)
    {n : ℕ} (hn : n ≤ σ.m) :
    RawState.rawOffsetNat (RawState.ofMacroState s) n hn = s.offsetNat n hn := by
  change rawOffsetNatOf s.comps n hn = s.offsetNat n hn
  exact rawOffsetNatOf_macroState s hn

lemma ofMacroState_totalArity {σ : ModularSetup Q} (s : MacroState Q σ) :
    (RawState.ofMacroState s).totalArity = s.totalArity := by
  simpa [RawState.totalArity, MacroState.totalArity] using
    ofMacroState_rawOffsetNat s (n := σ.m) le_rfl

lemma ofMacroState_offset {σ : ModularSetup Q} (s : MacroState Q σ) (i : Fin σ.m) :
    (RawState.ofMacroState s).offset i = s.offset i :=
  ofMacroState_rawOffsetNat s (n := i.val) (Nat.le_of_lt i.isLt)

lemma ofMacroState_stepPool {σ : ModularSetup Q} (s : MacroState Q σ) :
    (RawState.ofMacroState s).stepPool = s.stepPool := by
  rfl



/-- The base plugin's step is the existing `MacroState.mStep` component. -/
lemma base_stepComp_eq_mStep {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    RawState.stepComp (RawState.ofMacroState s)
        (basePlugin (Q := Q) (Symbol := Symbol)) nba x i =
      (show MComponent Q s.stepPool from (MacroState.mStep nba s x).comps i) := by
  simp only [RawState.stepComp, RawState.stepCompOf, basePlugin,
    standardComponentRule, RawState.ofMacroState]
  apply MComponent.ext
  · rfl
  · apply heq_of_eq
    funext j
    simp [MComponent.step, MacroState.mStep]
  · apply heq_of_eq
    funext j
    apply Fin.ext
    change ((s.comps i).stepRank ((RawState.ofMacroState s).offset i) s.stepPool
        (by
          rw [ofMacroState_offset]
          have h := s.offset_add_arity_le_total i
          change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
          omega) j).val =
      ((s.comps i).stepRank (s.offset i) s.stepPool
        (by
          have h := s.offset_add_arity_le_total i
          change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
          omega) j).val
    simp only [ofMacroState_offset]


/-- Base-plugin wrong states agree with the abstract relocation set. -/
lemma base_Wi_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) :
    RawState.Wi (RawState.ofMacroState s)
        (basePlugin (Q := Q) (Symbol := Symbol)) nba x i =
      Relocate.Wi σ (fun j => (MacroState.mStep nba s x).comps j) i := by
  simp only [RawState.Wi, RawState.WiOf, Relocate.Wi]
  rw [base_stepComp_eq_mStep]
  rfl


/-- A plugin whose carrier is the buffer image has the macro relocation wall,
    provided its `Wi` sets match the macro `Wi` sets. -/
lemma wall_eq_of_store {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (hcarrier : p.store.carrier ((RawState.ofMacroState s).stepStore p nba x)
      = nba.setImage s.buffer x)
    (hWi : ∀ i, RawState.Wi (RawState.ofMacroState s) p nba x i
      = Relocate.Wi σ (fun j => (MacroState.mStep nba s x).comps j) i) :
    RawState.Wall (RawState.ofMacroState s) p nba x =
      Relocate.Wall σ (fun j => (MacroState.mStep nba s x).comps j)
        (nba.setImage s.buffer x) := by
  simp only [RawState.Wall, RawState.WallOf, Relocate.Wall, Relocate.W0]
  rw [hcarrier]
  congr 1
  apply Set.iUnion_congr
  intro i
  exact hWi i

/-- A plugin whose wall and stepped components match the macro state has the
    macro fresh set. -/
lemma snew_eq_of_store {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol) (i : Fin σ.m)
    (hwall : RawState.Wall (RawState.ofMacroState s) p nba x =
      Relocate.Wall σ (fun j => (MacroState.mStep nba s x).comps j)
        (nba.setImage s.buffer x))
    (hstep : RawState.stepComp (RawState.ofMacroState s) p nba x i
      = (MacroState.mStep nba s x).comps i) :
    RawState.Snew (RawState.ofMacroState s) p nba x i =
      Relocate.Snew σ (fun j => (MacroState.mStep nba s x).comps j)
        (nba.setImage s.buffer x) i := by
  simp only [RawState.Snew, RawState.SnewOf, Relocate.Snew, hwall, hstep]
  rfl

lemma base_Wall_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅) :
    RawState.Wall (RawState.ofMacroState s)
        (basePlugin (Q := Q) (Symbol := Symbol)) nba x =
      Relocate.Wall σ (fun j => (MacroState.mStep nba s x).comps j)
        (nba.setImage s.buffer x) :=
  wall_eq_of_store nba s basePlugin x
    (by simp [basePlugin, emptyStoreRule, hbuffer, LTS.setImage_empty])
    (fun i => base_Wi_eq nba s x i)

/-- Base-plugin fresh set agrees with the abstract `Relocate.Snew`. -/
lemma base_Snew_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (hbuffer : s.buffer = ∅) :
    RawState.Snew (RawState.ofMacroState s)
        (basePlugin (Q := Q) (Symbol := Symbol)) nba x i =
      Relocate.Snew σ (fun j => (MacroState.mStep nba s x).comps j)
        (nba.setImage s.buffer x) i :=
  snew_eq_of_store nba s basePlugin x i (base_Wall_eq nba s x hbuffer)
    (base_stepComp_eq_mStep nba s x i)


/-- Standard relocation agrees with `StepState.relocatedComp` for arbitrary
    offset-bound proofs. -/
lemma standardRelocate_eq_relocatedComp_of {σ : ModularSetup Q} (t : StepState Q σ)
    (i : Fin σ.m)
    (hfresh : t.poolSize + i.val < t.poolSize + σ.m)
    (hle : t.poolSize ≤ t.poolSize + σ.m)
    (hpoolFresh : t.poolSize ≤ t.poolSize + i.val)
    (hin : Disjoint (Relocate.Snew σ t.comps t.buffer i) (t.comps i).Qt) :
    standardRelocate (t.comps i) (Relocate.Wi σ t.comps i)
      (Relocate.Snew σ t.comps t.buffer i) (t.poolSize + i.val) (t.poolSize + σ.m)
      hfresh hle hpoolFresh hin = t.relocatedComp i := by
  apply MComponent.ext
  · rfl
  · apply heq_of_eq
    funext j
    cases j using Fin.lastCases with
    | last => simp [standardRelocate, StepState.relocatedComp]
    | cast j' => simp [standardRelocate, StepState.relocatedComp, Relocate.Scircle]
  · apply heq_of_eq
    funext j
    apply Fin.ext
    cases j using Fin.lastCases with
    | last => simp [standardRelocate, StepState.relocatedComp]
    | cast j' => simp [standardRelocate, StepState.relocatedComp]


/-- Base relocation target with the raw-core pool parameter. -/
def baseMRelocCompRaw {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (i : Fin σ.m) :
    MComponent Q ((RawState.ofMacroState s).stepPool + σ.m) :=
  (MacroState.mStep nba s x).relocatedComp i

lemma base_relocCompOld_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (hbuffer : s.buffer = ∅) :
    RawState.relocCompOld (RawState.ofMacroState s)
        (basePlugin (Q := Q) (Symbol := Symbol)) nba x i =
      baseMRelocCompRaw nba s x i := by
  let t := MacroState.mStep nba s x
  simp only [RawState.relocCompOld]
  simp only [base_stepComp_eq_mStep, base_Wi_eq, base_Snew_eq nba s x i hbuffer]
  exact standardRelocate_eq_relocatedComp_of t i (by omega) (by omega) (by omega)
    (by
      rw [Relocate.Snew]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq')


/-- Store-aware base relocation returns the standard component and no deferral. -/
lemma base_relocCompStore_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (hbuffer : s.buffer = ∅) :
    RawState.relocCompStore (RawState.ofMacroState s) basePlugin nba x i
      = (baseMRelocCompRaw nba s x i, ∅, ∅) := by
  simp only [RawState.relocCompStore, basePlugin, standardComponentRule]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  change RawState.relocCompOld (RawState.ofMacroState s) basePlugin nba x i
      = baseMRelocCompRaw nba s x i
  exact base_relocCompOld_eq nba s x i hbuffer

/-- Base-plugin relocation agrees with the existing relocated component. -/
lemma base_relocComp_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (hbuffer : s.buffer = ∅) :
    RawState.relocComp (RawState.ofMacroState s) basePlugin nba x i
      = baseMRelocCompRaw nba s x i := by
  rw [RawState.relocComp, RawState.relocCompOf]
  change (RawState.relocCompStore (RawState.ofMacroState s) basePlugin nba x i).1
      = baseMRelocCompRaw nba s x i
  rw [base_relocCompStore_eq nba s x i hbuffer]

/-- A standard-component plugin's per-tuple prune agrees with the macro prune
    whenever its relocated pre-slices do. -/
lemma pruneComp_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hreloc : (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice) :
    RawState.pruneComp (RawState.ofMacroState s) p nba x dec i =
      MacroState.mPruneOf nba s x dec i := by
  simp only [RawState.pruneComp, RawState.pruneCompOf, MacroState.mPruneOf,
    MComponent.mPrune, hreloc]

/-- A standard-component plugin's green ranks agree with the macro green set
    whenever its relocated pre-slices agree. -/
lemma green_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice) :
    RawState.green (RawState.ofMacroState s) p nba x dec = MacroState.mGreen nba s x dec := by
  simp only [RawState.green_eq, MacroState.mGreen, hcomp, standardComponentRule]
  apply Set.iUnion_congr
  intro i
  rw [pruneComp_eq_of_relocComp_eq nba s p x dec i (hreloc i)]

/-- A standard-component plugin's red ranks agree with the macro red set
    whenever its relocated pre-slices agree. -/
lemma red_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice) :
    RawState.red (RawState.ofMacroState s) p nba x dec = MacroState.mRed nba s x dec := by
  simp only [RawState.red_eq, MacroState.mRed, hcomp, standardComponentRule]
  apply Set.iUnion_congr
  intro i
  rw [pruneComp_eq_of_relocComp_eq nba s p x dec i (hreloc i)]

/-- Base-plugin relocated pre-slices agree with the macro relocation. -/
lemma base_relocComp_toPreSlice_eq {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (hbuffer : s.buffer = ∅) :
    (RawState.relocComp (RawState.ofMacroState s) basePlugin nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice := by
  rw [base_relocComp_eq nba s x i hbuffer]
  rfl

/-- A standard-component plugin's events agree with the macro events whenever
    its relocated pre-slices agree. -/
lemma events_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice) :
    RawState.events (RawState.ofMacroState s) p nba x dec = MacroState.mEvents nba s x dec := by
  simp only [RawState.events, RawState.eventsOf_eq, MacroState.mEvents]
  rw [green_eq_of_relocComp_eq nba s p x dec hcomp hreloc,
    red_eq_of_relocComp_eq nba s p x dec hcomp hreloc]

/-- A standard-component plugin's dominating rank agrees with the macro rank
    whenever its relocated pre-slices agree. -/
lemma mK_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice) :
    RawState.mK (RawState.ofMacroState s) p nba x dec = MacroState.mK nba s x dec := by
  simp only [RawState.mK, MacroState.mK]
  rw [events_eq_of_relocComp_eq nba s p x dec hcomp hreloc]
  rfl

/-- A standard-component plugin's merged slice agrees with the macro merge when
    its relocated pre-slices agree. -/
lemma merged_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    RawState.merged (RawState.ofMacroState s) p nba x dec σs i =
      MacroState.mergedSlices nba s x dec σs i := by
  simp only [RawState.merged, RawState.mergedOf, MacroState.mergedSlices]
  rw [pruneComp_eq_of_relocComp_eq nba s p x dec i (hreloc i),
    mK_eq_of_relocComp_eq nba s p x dec hcomp hreloc,
    green_eq_of_relocComp_eq nba s p x dec hcomp hreloc]

/-- A standard-component plugin's global rank list agrees with the macro rank
    list whenever its relocated pre-slices agree. -/
lemma allRanks_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice)
    (σs : MergeStrategy Q) :
    RawState.allRanks (RawState.ofMacroState s) p nba x dec σs =
      MacroState.allRanks nba s x dec σs := by
  simp only [RawState.allRanks, RawState.allRanksOf, MacroState.allRanks]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  rw [merged_eq_of_relocComp_eq nba s p x dec hcomp hreloc σs i]

/-- A standard-component plugin's final component agrees with the macro final
    component whenever its relocated pre-slices agree. -/
lemma finalComp_eq_of_relocComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hcomp : p.component = standardComponentRule)
    (hreloc : ∀ i, (RawState.relocComp (RawState.ofMacroState s) p nba x i).toPreSlice
      = ((MacroState.mReloc nba s x).comps i).toPreSlice)
    (σs : MergeStrategy Q) (i : Fin σ.m) :
    RawState.finalComp (RawState.ofMacroState s) p nba x dec σs i =
      RawComp.ofMComponent (MacroState.finalComp nba s x dec σs i) := by
  apply RawComp.ext
  simp [RawState.finalComp, RawState.finalCompOf, RawComp.ofMComponent,
    MacroState.finalComp, MComponent.toPreSlice,
    merged_eq_of_relocComp_eq nba s p x dec hcomp hreloc σs i,
    allRanks_eq_of_relocComp_eq nba s p x dec hcomp hreloc σs]

lemma base_pruneComp_eq [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hbuffer : s.buffer = ∅) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.pruneComp (RawState.ofMacroState s)
        (basePlugin (Q := Q) (Symbol := Symbol)) nba x dec i =
      MacroState.mPruneOf nba s x dec i :=
  pruneComp_eq_of_relocComp_eq nba s basePlugin x dec i (by
    rw [base_relocComp_eq nba s x i hbuffer]
    rfl)

lemma base_green_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.green (RawState.ofMacroState s) basePlugin nba x dec
      = MacroState.mGreen nba s x dec :=
  green_eq_of_relocComp_eq nba s basePlugin x dec rfl (by
    intro i
    rw [base_relocComp_eq nba s x i hbuffer]
    rfl)

lemma base_red_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.red (RawState.ofMacroState s) basePlugin nba x dec
      = MacroState.mRed nba s x dec :=
  red_eq_of_relocComp_eq nba s basePlugin x dec rfl (by
    intro i
    rw [base_relocComp_eq nba s x i hbuffer]
    rfl)

lemma base_events_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.events (RawState.ofMacroState s) basePlugin nba x dec
      = MacroState.mEvents nba s x dec :=
  events_eq_of_relocComp_eq nba s basePlugin x dec rfl
    (fun i => base_relocComp_toPreSlice_eq nba s x i hbuffer)

lemma base_mK_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.mK (RawState.ofMacroState s) basePlugin nba x dec
      = MacroState.mK nba s x dec :=
  mK_eq_of_relocComp_eq nba s basePlugin x dec rfl
    (fun i => base_relocComp_toPreSlice_eq nba s x i hbuffer)

/-- If a plugin's dominating rank and green set agree with the macro state, its
    priority agrees as well. -/
lemma prio_eq_of_data [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmK : RawState.mK (RawState.ofMacroState s) p nba x dec = MacroState.mK nba s x dec)
    (hgreen : RawState.green (RawState.ofMacroState s) p nba x dec
      = MacroState.mGreen nba s x dec) :
    RawState.prio (RawState.ofMacroState s) p nba x dec = MacroState.mPrio nba s x dec := by
  simp only [RawState.prio, MacroState.mPrio]
  rw [hmK, hgreen]

lemma base_prio_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    RawState.prio (RawState.ofMacroState s) basePlugin nba x dec
      = MacroState.mPrio nba s x dec :=
  prio_eq_of_data nba s basePlugin x dec
    (base_mK_eq nba s x hbuffer dec) (base_green_eq nba s x hbuffer dec)

lemma base_merged_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    RawState.merged (RawState.ofMacroState s) basePlugin nba x dec σs i
      = MacroState.mergedSlices nba s x dec σs i :=
  merged_eq_of_relocComp_eq nba s basePlugin x dec rfl
    (fun i => base_relocComp_toPreSlice_eq nba s x i hbuffer) σs i

lemma base_allRanks_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    RawState.allRanks (RawState.ofMacroState s) basePlugin nba x dec σs
      = MacroState.allRanks nba s x dec σs :=
  allRanks_eq_of_relocComp_eq nba s basePlugin x dec rfl
    (fun i => base_relocComp_toPreSlice_eq nba s x i hbuffer) σs

lemma base_finalComp_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    RawState.finalComp (RawState.ofMacroState s) basePlugin nba x dec σs i
      = RawComp.ofMComponent (MacroState.finalComp nba s x dec σs i) :=
  finalComp_eq_of_relocComp_eq nba s basePlugin x dec rfl
    (fun i => base_relocComp_toPreSlice_eq nba s x i hbuffer) σs i

/-- If a plugin's global ranks, final components, and relocated store agree
    with the macro transition, then its raw transition is the macro transition. -/
lemma transition_eq_of_data [Fintype Q] {σ : ModularSetup Q}
    (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (p : Plugin Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hAllRanks : RawState.allRanks (RawState.ofMacroState s) p nba x dec σs
      = MacroState.allRanks nba s x dec σs)
    (hFinalComp : ∀ i, RawState.finalComp (RawState.ofMacroState s) p nba x dec σs i
      = RawComp.ofMComponent (MacroState.finalComp nba s x dec σs i))
    (hStore : (RawState.relocState (RawState.ofMacroState s) p nba x).store
      = (MacroState.mTransition nba s x dec σs).buffer) :
    RawState.transition (RawState.ofMacroState s) p nba x dec σs
      = FinalState.ofMacroState (MacroState.mTransition nba s x dec σs) := by
  apply FinalState.ext
  · simp only [RawState.transition, RawState.transitionOf, FinalState.ofMacroState,
      MacroState.mTransition, MacroState.mPool, hAllRanks]
  · funext i
    simp only [RawState.transition, RawState.transitionOf, FinalState.ofMacroState]
    rw [hFinalComp i]
    rfl
  · simpa only [RawState.transition, RawState.transitionOf, FinalState.ofMacroState,
      MacroState.mTransition] using hStore

lemma base_transition_eq [Fintype Q] {σ : ModularSetup Q} (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (hbuffer : s.buffer = ∅)
    (hU : Relocate.U σ = Set.univ) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    RawState.transition (RawState.ofMacroState s) basePlugin nba x dec σs
      = FinalState.ofMacroState (MacroState.mTransition nba s x dec σs) := by
  refine transition_eq_of_data nba s basePlugin x dec σs
    (base_allRanks_eq nba s x hbuffer dec σs)
    (fun i => base_finalComp_eq nba s x hbuffer dec σs i) ?_
  rw [show (MacroState.mTransition nba s x dec σs).buffer
      = (MacroState.mReloc nba s x).buffer from rfl]
  simp only [RawState.relocState, RawState.relocStoreOf, RawState.stepStore,
    RawState.stepStoreOf, basePlugin, emptyStoreRule, MacroState.mReloc,
    MacroState.relocate, Relocate.Bcircle, Relocate.W0, hU]
  simp only [RawState.relocCompStore, RawState.relocCompStoreOf, standardComponentRule,
    MacroState.mStep, hbuffer, LTS.setImage_empty, Set.sdiff_univ, Set.union_empty,
    Set.inter_univ, Set.sdiff_empty, Set.iUnion_empty]

end LeanNbadet.Determinize
