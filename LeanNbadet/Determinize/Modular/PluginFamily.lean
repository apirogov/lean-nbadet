/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFinal
public import LeanNbadet.Determinize.PruneZero

/-!
# Per-tuple component-rule dispatch for the modular plugin core

`Plugin` assigns one component rule to every managed tuple.  The SCC heuristics
(deterministic tuples, breakpoint tuples) need a rule *per tuple*, dispatched by
the tuple index, while the unmanaged store stays global.

This file is the additive generic layer for that interface.  A
`ComponentRuleFamily` maps `Fin σ.m` to component rules and a `PluginFamily`
pairs such a family with one `StoreRule`.  The executable core is the exact
counterpart of `RawState`/`PluginFinal`, with `p.component.ruleOf i` replacing
the single global `p.component` at tuple `i`.  `PluginFamily.ofPlugin` embeds
every existing `Plugin` as a constant family, and the `*_ofPlugin` lemmas show
that the whole layer projects back to the existing one.

No correctness claim is made here: this module only supplies the interface and
its executable definitions.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-! ## Per-tuple rule families -/

/-- A family of managed-component rules, one for each tuple of the setup.

Tuple `i` uses `ruleOf i` for its local `step`, `signals`, `relocate` and
`relocateStore`.  The global core still owns the shared rank pool, the
`Wi`/`Wall` computation, relocation triggering, merge and normalisation. -/
structure ComponentRuleFamily (Q Symbol : Type*) (σ : ModularSetup Q) where
  /-- The component rule assigned to tuple `i`. -/
  ruleOf : Fin σ.m → ComponentRule Q Symbol

/-- A modular plugin with per-tuple component rules and one global store rule.

This is the per-tuple-dispatch analogue of `Plugin`: only the managed-component
part is indexed, the unmanaged store remains a single rule. -/
structure PluginFamily (Q Symbol : Type*) (σ : ModularSetup Q) where
  /-- Per-tuple managed-component rules. -/
  component : ComponentRuleFamily Q Symbol σ
  /-- The global unmanaged-state rule. -/
  store : StoreRule Q Symbol

namespace PluginFamily

variable {σ : ModularSetup Q}

/-- The constant family induced by a `Plugin`: every tuple uses the plugin's
    single component rule, and the store rule is unchanged. -/
def ofPlugin (p : Plugin Q Symbol) : PluginFamily Q Symbol σ where
  component := { ruleOf := fun _ => p.component }
  store := p.store

@[simp] lemma ofPlugin_ruleOf (p : Plugin Q Symbol) (i : Fin σ.m) :
    (PluginFamily.ofPlugin (σ := σ) p).component.ruleOf i = p.component := rfl

@[simp] lemma ofPlugin_store (p : Plugin Q Symbol) :
    (PluginFamily.ofPlugin (σ := σ) p).store = p.store := rfl

end PluginFamily

/-- The constant deterministic component family: every tuple uses
    `deterministicComponentRule`. -/
noncomputable def deterministicFamily (σ : ModularSetup Q) :
    ComponentRuleFamily Q Symbol σ :=
  ⟨fun _ => deterministicComponentRule⟩

/-- The deterministic per-tuple plugin family with an empty store (interface
    only; no correctness claim). -/
noncomputable def deterministicPluginFamily (σ : ModularSetup Q) :
    PluginFamily Q Symbol σ where
  component := deterministicFamily σ
  store := emptyStoreRule

/-- The breakpoint per-tuple plugin family with an empty store (interface only;
    no correctness claim). -/
noncomputable def breakpointPluginFamily (σ : ModularSetup Q) :
    PluginFamily Q Symbol σ where
  component := ⟨fun _ => breakpointComponentRule⟩
  store := emptyStoreRule

namespace RawState

variable {σ : ModularSetup Q}

/-- The family-generic initial raw state: one singleton set per responsibility
    and the store rule's initial unmanaged store. -/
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

variable (s : RawState Q σ)

/-! ## Step and relocation -/

/-- Per-component post-step tuple, using the rule assigned to tuple `i`. -/
def stepCompFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : MComponent Q s.stepPool :=
  (p.component.ruleOf i).step nba (s.comps i) x (s.offset i) s.stepPool
    (by simpa [offset, RawState.rawOffsetNat] using s.stepPool_bound i)

/-- Post-step unmanaged store (global store rule). -/
def stepStoreFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) : Set Q :=
  p.store.step nba s.store x

/-- Wrong states of component `i` after step. -/
def WiFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : Set Q :=
  (s.stepCompFam p nba x i).Qt \ σ.prt i

/-- Relocation wall. -/
def WallFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) : Set Q :=
  (p.store.carrier (s.stepStoreFam p nba x) ∩ Relocate.U σ)
    ∪ ⋃ i, s.WiFam p nba x i

/-- New rightmost set of component `i`. -/
def SnewFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : Set Q :=
  (s.WallFam p nba x ∩ σ.prt i) \ (s.stepCompFam p nba x i).Qt

/-- Store-aware relocated component of tuple `i`: the component, states
    deferred to the store, and states released from it. -/
noncomputable def relocCompStoreFam (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) :
    MComponent Q (s.stepPool + σ.m) × Set Q × Set Q :=
  (p.component.ruleOf i).relocateStore (s.stepCompFam p nba x i)
    (s.WiFam p nba x i) (s.SnewFam p nba x i) (s.stepStoreFam p nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [SnewFam]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq')

/-- Store-aware relocated component `i`. -/
noncomputable def relocCompFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) : MComponent Q (s.stepPool + σ.m) :=
  (s.relocCompStoreFam p nba x i).1

/-- The step transition preserves global rank-set disjointness. -/
lemma stepCompFam_rank_disjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.comps i).rankSet (s.comps j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompFam p nba x i).rankSet
        (s.stepCompFam p nba x j).rankSet := by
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
  have hi := (p.component.ruleOf i).step_rank_old_or_fresh nba (s.comps i) x
    (s.offset i) s.stepPool bound_i a
  have hj := (p.component.ruleOf j).step_rank_old_or_fresh nba (s.comps j) x
    (s.offset j) s.stepPool bound_j b
  have hi' : ((s.stepCompFam p nba x i).rank a).val ∈
      Set.range (fun k : Fin (s.comps i).arity => ((s.comps i).rank k).val) ∨
        (s.poolSize + s.offset i ≤ ((s.stepCompFam p nba x i).rank a).val ∧
          ((s.stepCompFam p nba x i).rank a).val
            < s.poolSize + s.offset i + (s.comps i).arity) := by
    simpa [RawState.stepCompFam] using hi
  have hj' : ((s.stepCompFam p nba x j).rank b).val ∈
      Set.range (fun k : Fin (s.comps j).arity => ((s.comps j).rank k).val) ∨
        (s.poolSize + s.offset j ≤ ((s.stepCompFam p nba x j).rank b).val ∧
          ((s.stepCompFam p nba x j).rank b).val
            < s.poolSize + s.offset j + (s.comps j).arity) := by
    simpa [RawState.stepCompFam] using hj
  rw [show ((s.stepCompFam p nba x i).rank a).val = (r : ℕ) from congrArg Fin.val ha] at hi'
  rw [show ((s.stepCompFam p nba x j).rank b).val = (r : ℕ) from congrArg Fin.val hb] at hj'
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
lemma relocCompFam_rank_disjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompFam p nba x i).rankSet
        (s.stepCompFam p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompFam p nba x i).rankSet
        (s.relocCompFam p nba x j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hi := (p.component.ruleOf i).relocateStore_rank_old_or_fresh
    (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) a
  have hj := (p.component.ruleOf j).relocateStore_rank_old_or_fresh
    (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
    (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
    (by have := j.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) b
  have hi' : ((s.relocCompFam p nba x i).rank a).val ∈
      Set.range (fun k : Fin (s.stepCompFam p nba x i).arity =>
        ((s.stepCompFam p nba x i).rank k).val) ∨
        ((s.relocCompFam p nba x i).rank a).val = s.stepPool + i.val := by
    simpa [RawState.relocCompFam, RawState.relocCompStoreFam] using hi
  have hj' : ((s.relocCompFam p nba x j).rank b).val ∈
      Set.range (fun k : Fin (s.stepCompFam p nba x j).arity =>
        ((s.stepCompFam p nba x j).rank k).val) ∨
        ((s.relocCompFam p nba x j).rank b).val = s.stepPool + j.val := by
    simpa [RawState.relocCompFam, RawState.relocCompStoreFam] using hj
  rw [show ((s.relocCompFam p nba x i).rank a).val = (r : ℕ) from congrArg Fin.val ha] at hi'
  rw [show ((s.relocCompFam p nba x j).rank b).val = (r : ℕ) from congrArg Fin.val hb] at hj'
  rcases hi' with hi_old | hi_fresh
  · rcases hj' with hj_old | hj_fresh
    · obtain ⟨a', ha'⟩ := hi_old
      obtain ⟨b', hb'⟩ := hj_old
      have heq : (s.stepCompFam p nba x i).rank a' =
          (s.stepCompFam p nba x j).rank b' := Fin.ext (ha'.trans hb'.symm)
      exact (Set.disjoint_left.mp (hdisj i j hij) ⟨a', rfl⟩) ⟨b', heq.symm⟩
    · have hlt : (r : ℕ) < s.stepPool := by
        obtain ⟨a', ha'⟩ := hi_old
        rw [← ha']
        exact (s.stepCompFam p nba x i).rank a' |>.isLt
      omega
  · rcases hj' with hj_old | hj_fresh
    · have hlt : (r : ℕ) < s.stepPool := by
        obtain ⟨b', hb'⟩ := hj_old
        rw [← hb']
        exact (s.stepCompFam p nba x j).rank b' |>.isLt
      omega
    · have hvals : s.stepPool + i.val = s.stepPool + j.val := by omega
      exact hij (Fin.ext (by omega))


/-- Family-generic post-step + relocation state. -/
noncomputable def relocStateFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) : RawState Q σ where
  poolSize := s.stepPool + σ.m
  comps := fun i => s.relocCompFam p nba x i
  store :=
    (p.store.relocate (s.stepStoreFam p nba x)
        (p.store.carrier (s.stepStoreFam p nba x) ∩ Relocate.U σ)
        (⋃ i, s.WiFam p nba x i) (Relocate.U σ)
      \ ⋃ i, (s.relocCompStoreFam p nba x i).2.2)
    ∪ ⋃ i, (s.relocCompStoreFam p nba x i).2.1
  stepPool := (s.stepPool + σ.m)
    + rawOffsetNatOf (fun i => s.relocCompFam p nba x i) σ.m le_rfl
  stepPool_bound := by
    intro i
    have h := rawOffsetNatOf_add_arity_le_total
      (comps := fun i => s.relocCompFam p nba x i) i
    omega
  rank_disjoint := relocCompFam_rank_disjoint p nba s x
    (stepCompFam_rank_disjoint p nba s x (fun i j hij => s.rank_disjoint i j hij))

/-! ## Prune, global signals and merge -/

/-- Per-component prune after family relocation. -/
noncomputable def pruneCompFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) : PruneResult Q :=
  prune ((s.relocCompFam p nba x i).toPreSlice) (dec := dec)

/-- Global green ranks from the per-tuple signal rules. -/
def greenFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  ⋃ i, ((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1

/-- Global red ranks from the per-tuple signal rules. -/
def redFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  ⋃ i, ((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).2

/-- Global event ranks. -/
def eventsFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  s.greenFam p nba x dec ∪ s.redFam p nba x dec

/-- Global dominating rank. -/
noncomputable def mKFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact if h : (s.eventsFam p nba x dec).Nonempty then sInf (s.eventsFam p nba x dec)
    else s.stepPool + σ.m + 1

/-- Generic emitted priority from the per-tuple global signals. -/
noncomputable def prioFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact let k := s.mKFam p nba x dec
    if k ∈ s.greenFam p nba x dec then 2 * k else 2 * max 1 k - 1

/-- Thesis-faithful parity encoding: an internal 0-based rank `k` is thesis
    rank `k + 1`, so green emits `2*(k+1)` and red emits `2*(k+1)-1`.  In
    particular red at rank `0` is priority `1`, below green at rank `0`
    (priority `2`), exactly as in the 1-based thesis formula. -/
noncomputable def prioFamFaithful [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact let k := s.mKFam p nba x dec
    if k ∈ s.greenFam p nba x dec then 2 * (k + 1) else 2 * (k + 1) - 1

/-- The global dominating rank is at most any event rank. -/
lemma mKFam_le_of_mem_events [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : k ∈ s.eventsFam p nba x dec) :
    s.mKFam p nba x dec ≤ k := by
  classical
  unfold mKFam
  rw [dite_eq_left ⟨k, h⟩]
  exact Nat.sInf_le h

/-- Per-component merged slice at the global dominating rank. -/
noncomputable def mergedFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : PreSlice Q :=
  if h : 0 < (s.pruneCompFam p nba x dec i).slice.length then
    mergeSlice (s.pruneCompFam p nba x dec i).slice
      (σs.choose (s.pruneCompFam p nba x dec i).slice (s.mKFam p nba x dec)
        (s.greenFam p nba x dec) h)
  else []

/-- All merged ranks, in tuple order. -/
noncomputable def allRanksFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : List ℕ :=
  (List.ofFn fun i : Fin σ.m => (s.mergedFam p nba x dec σs i).map (·.r)).flatten

/-- The final raw component after global reranking. -/
noncomputable def finalCompFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : RawComp Q where
  entries := List.ofFn fun j : Fin (s.mergedFam p nba x dec σs i).length =>
    (⟨(s.mergedFam p nba x dec σs i).get j |>.s,
      rankShift (s.allRanksFam p nba x dec σs)
        ((s.mergedFam p nba x dec σs i).get j).r⟩ : PreEntry Q)

/-- The family-generic raw transition. -/
noncomputable def transitionFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    FinalState Q σ where
  poolSize := (s.allRanksFam p nba x dec σs).length
  comps := fun i => s.finalCompFam p nba x dec σs i
  store := (s.relocStateFam p nba x).store

/-! ## Merge facts for the proof-carrying family component -/

/-- Family merged slice at a nonempty pruned tuple. -/
lemma mergedPosFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hm : 0 < (s.pruneCompFam p nba x dec i).slice.length) :
    s.mergedFam p nba x dec σs i =
      mergeSlice (s.pruneCompFam p nba x dec i).slice
        (σs.choose (s.pruneCompFam p nba x dec i).slice (s.mKFam p nba x dec)
          (s.greenFam p nba x dec) hm) := by
  unfold RawState.mergedFam
  exact dite_eq_left hm

/-- Family merged slice at an empty pruned tuple. -/
lemma mergedNegFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hm : ¬ 0 < (s.pruneCompFam p nba x dec i).slice.length) :
    s.mergedFam p nba x dec σs i = [] := by
  unfold RawState.mergedFam
  exact dite_eq_right hm

/-- Family merged ranks come from the pruned slice's ranks. -/
lemma mergedRanksSubsetFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    ∀ r ∈ (s.mergedFam p nba x dec σs i).map (·.r),
      r ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r) := by
  intro r hr
  by_cases hm : 0 < (s.pruneCompFam p nba x dec i).slice.length
  · rw [mergedPosFam s p nba x dec σs i hm] at hr
    exact mergeSlice_ranks_subset _ _ hr
  · rw [mergedNegFam s p nba x dec σs i hm] at hr
    exact absurd hr (by simp)

/-- Family merged ranks within a tuple are distinct. -/
lemma mergedRanksNodupFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    ((s.mergedFam p nba x dec σs i).map (·.r)).Nodup := by
  by_cases hm : 0 < (s.pruneCompFam p nba x dec i).slice.length
  · rw [mergedPosFam s p nba x dec σs i hm]
    exact mergeSlice_ranks_nodup _
      (ranks_injective_of_map_nodup
        (prune_ranks_nodup _ (toPreSlice_ranks_nodup _)))
  · rw [mergedNegFam s p nba x dec σs i hm]
    simp

/-- Family merged sets within a tuple are pairwise disjoint. -/
lemma mergedPairwiseDisjointFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (s.mergedFam p nba x dec σs i).Pairwise (fun a b => Disjoint a.s b.s) := by
  by_cases hm : 0 < (s.pruneCompFam p nba x dec i).slice.length
  · rw [mergedPosFam s p nba x dec σs i hm]
    exact mergeSlice_pairwise_disjoint _
      (prune_slice_pairwise_disjoint _ (toPreSlice_pairwise_disjoint _))
  · rw [mergedNegFam s p nba x dec σs i hm]
    simp

/-- Family merged ranks of tuple `i` belong to the global rank pool. -/
lemma memAllRanksGetFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.mergedFam p nba x dec σs i).length) :
    ((s.mergedFam p nba x dec σs i).get j).r ∈ s.allRanksFam p nba x dec σs := by
  rw [RawState.allRanksFam]
  refine List.mem_flatten.mpr ⟨(s.mergedFam p nba x dec σs i).map (·.r), ?_, ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩

/-- Proof-carrying family final component after merge and reranking. -/
noncomputable def finalCompCFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : MComponent Q (s.allRanksFam p nba x dec σs).length where
  arity := (s.mergedFam p nba x dec σs i).length
  sets := fun j => ((s.mergedFam p nba x dec σs i).get j).s
  rank := fun j =>
    ⟨rankShift (s.allRanksFam p nba x dec σs) ((s.mergedFam p nba x dec σs i).get j).r,
      rankShift_lt_length (memAllRanksGetFam s p nba x dec σs i j)⟩
  rank_injective := by
    intro j k h
    have hmemj := memAllRanksGetFam s p nba x dec σs i j
    have hmemk := memAllRanksGetFam s p nba x dec σs i k
    have hraw : ((s.mergedFam p nba x dec σs i).get j).r
        = ((s.mergedFam p nba x dec σs i).get k).r :=
      rankShift_inj_of_mem hmemj hmemk (congrArg Fin.val h)
    have hnod := mergedRanksNodupFam s p nba x dec σs i
    by_contra hjk
    have hraw' : (List.map (·.r) (s.mergedFam p nba x dec σs i))[j.1]'(by simp)
        = (List.map (·.r) (s.mergedFam p nba x dec σs i))[k.1]'(by simp) := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hraw
    exact (pointwise_ne_of_nodup hnod j.1 k.1 (by simp) (by simp)
      (fun hh => hjk (Fin.ext hh))) hraw'
  disjoint := by
    intro j k hjk
    have hpair := mergedPairwiseDisjointFam s p nba x dec σs i
    rcases Nat.lt_or_gt_of_ne (fun hh => hjk (Fin.ext hh)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpair j.1 k.1 j.2 k.2 hlt
    · exact Disjoint.symm (List.pairwise_iff_getElem.mp hpair k.1 j.1 k.2 j.2 hgt)

@[simp] lemma finalCompCFam_toPreSlice [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (s.finalCompCFam p nba x dec σs i).toPreSlice
      = (s.finalCompFam p nba x dec σs i).entries := rfl

/-- A family merged rank comes from the relocated component's rank set. -/
lemma mergedFam_rank_mem_reloc [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.mergedFam p nba x dec σs i).length) :
    ∃ k : Fin ((s.relocCompFam p nba x i).arity),
      ((s.relocCompFam p nba x i).rank k).val
        = ((s.mergedFam p nba x dec σs i).get j).r := by
  have hm1 : ((s.mergedFam p nba x dec σs i).get j).r
      ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r) :=
    RawState.mergedRanksSubsetFam s p nba x dec σs i _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have hm2 : ((s.mergedFam p nba x dec σs i).get j).r
      ∈ ((s.relocCompFam p nba x i).toPreSlice.map (·.r)) :=
    prune_slice_ranks_subset _ (dec := dec) _ hm1
  rw [List.mem_map] at hm2
  obtain ⟨e, he, her⟩ := hm2
  rw [MComponent.toPreSlice, List.mem_ofFn] at he
  obtain ⟨k, rfl⟩ := he
  exact ⟨k, her⟩

/-- Final reranking preserves rank-set disjointness. -/
lemma finalCompCFam_rank_disjoint [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hreloc : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompFam p nba x i).rankSet
        (s.relocCompFam p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.finalCompCFam p nba x dec σs i).rankSet
        (s.finalCompCFam p nba x dec σs j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hma := RawState.memAllRanksGetFam s p nba x dec σs i a
  have hmb := RawState.memAllRanksGetFam s p nba x dec σs j b
  have hval : rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get a).r
      = rankShift (s.allRanksFam p nba x dec σs)
        ((s.mergedFam p nba x dec σs j).get b).r := by
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    exact h1.trans h2.symm
  have hraw := rankShift_inj_of_mem hma hmb hval
  obtain ⟨ka, hka⟩ := mergedFam_rank_mem_reloc p nba s x dec σs i a
  obtain ⟨kb, hkb⟩ := mergedFam_rank_mem_reloc p nba s x dec σs j b
  have heq : (s.relocCompFam p nba x i).rank ka
      = (s.relocCompFam p nba x j).rank kb := Fin.ext (hka.trans (hraw.trans hkb.symm))
  exact (Set.disjoint_left.mp (hreloc i j hij) ⟨ka, rfl⟩) ⟨kb, heq.symm⟩


/-- The global family rank list is duplicate-free. -/
lemma allRanksFam_nodup [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.allRanksFam p nba x dec σs).Nodup := by
  rw [RawState.allRanksFam, List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact mergedRanksNodupFam s p nba x dec σs i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < σ.m := by simpa using hi
    have hj' : j < σ.m := by simpa using hj
    let ii : Fin σ.m := ⟨i, hi'⟩
    let jj : Fin σ.m := ⟨j, hj'⟩
    rw [List.disjoint_left]
    intro r hr hs
    have hri : r ∈ (s.mergedFam p nba x dec σs ii).map (·.r) := by
      simpa [ii] using hr
    have hrj : r ∈ (s.mergedFam p nba x dec σs jj).map (·.r) := by
      simpa [jj] using hs
    obtain ⟨a, ha, har⟩ := List.mem_map.mp hri
    obtain ⟨b, hb, hbr⟩ := List.mem_map.mp hrj
    obtain ⟨ai, hai, haieq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨bj, hbj, hbjeq⟩ := List.mem_iff_getElem.mp hb
    have harg : ((s.mergedFam p nba x dec σs ii).get ⟨ai, by simpa using hai⟩).r = r := by
      rw [List.get_eq_getElem, haieq, har]
    have hbrg : ((s.mergedFam p nba x dec σs jj).get ⟨bj, by simpa using hbj⟩).r = r := by
      rw [List.get_eq_getElem, hbjeq, hbr]
    obtain ⟨ka, hka⟩ := mergedFam_rank_mem_reloc p nba s x dec σs ii ⟨ai, by simpa using hai⟩
    obtain ⟨kb, hkb⟩ := mergedFam_rank_mem_reloc p nba s x dec σs jj ⟨bj, by simpa using hbj⟩
    have heq : (s.relocCompFam p nba x ii).rank ka
        = (s.relocCompFam p nba x jj).rank kb :=
      Fin.ext ((hka.trans harg).trans (hkb.trans hbrg).symm)
    have hne : ii ≠ jj := by
      intro hEq
      have hvals : i = j := by simpa [ii, jj] using congrArg Fin.val hEq
      omega
    have hdisj := relocCompFam_rank_disjoint p nba s x
      (stepCompFam_rank_disjoint p nba s x (fun i j hij => s.rank_disjoint i j hij))
    exact (Set.disjoint_left.mp (hdisj ii jj hne) ⟨ka, rfl⟩) ⟨kb, heq.symm⟩

/-- The family proof-carrying transition: merge, rerank, and keep the
    store-aware relocation result. -/
noncomputable def finalStepFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    RawState Q σ where
  poolSize := (s.allRanksFam p nba x dec σs).length
  comps := fun i => s.finalCompCFam p nba x dec σs i
  store := (s.relocStateFam p nba x).store
  stepPool := (s.allRanksFam p nba x dec σs).length
    + rawOffsetNatOf (fun i => s.finalCompCFam p nba x dec σs i) σ.m le_rfl
  stepPool_bound := by
    intro i
    have h := rawOffsetNatOf_add_arity_le_total
      (comps := fun i => s.finalCompCFam p nba x dec σs i) i
    omega
  rank_disjoint := finalCompCFam_rank_disjoint p nba s x dec σs
    (s.relocStateFam p nba x).rank_disjoint

/-- A family whose rules are standard or deterministic and whose store rule is
    empty has an empty store after every transition. -/
lemma storeEmptyFinalStepFamOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        p.component.ruleOf i = deterministicComponentRule)
    (hstore : p.store = emptyStoreRule) (s : RawState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.finalStepFam p nba x dec σs).store = ∅ := by
  have hdefer : ∀ i : Fin σ.m, (s.relocCompStoreFam p nba x i).2.1 = ∅ := by
    intro i
    rw [RawState.relocCompStoreFam]
    rcases hrule i with h | h
    · simp [h, standardComponentRule]
    · simp [h, deterministicComponentRule]
  have hrel : ∀ i : Fin σ.m, (s.relocCompStoreFam p nba x i).2.2 = ∅ := by
    intro i
    rw [RawState.relocCompStoreFam]
    rcases hrule i with h | h
    · simp [h, standardComponentRule]
    · simp [h, deterministicComponentRule]
  simp only [RawState.finalStepFam, RawState.relocStateFam, hstore, emptyStoreRule]
  simp [hdefer, hrel]

/-- Iterated family transition. -/
noncomputable def runFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) : ℕ → RawState Q σ :=
  Nat.rec s0 fun n s => s.finalStepFam p nba (w n) dec σs

@[simp] lemma runFam_zero [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) :
    runFam p nba dec σs s0 w 0 = s0 := rfl

@[simp] lemma runFam_succ [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) (n : ℕ) :
    runFam p nba dec σs s0 w (n + 1)
      = (runFam p nba dec σs s0 w n).finalStepFam p nba (w n) dec σs := rfl


/-- A standard/deterministic family with an empty store rule has an empty store
    at every step of the run. -/
lemma runFamStoreEmptyOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        p.component.ruleOf i = deterministicComponentRule)
    (hstore : p.store = emptyStoreRule) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∀ n, (runFam p nba dec σs (initFam p.store nba σ) w n).store = ∅ := by
  intro n
  induction n with
  | zero =>
    simp only [runFam_zero, initFam, hstore, emptyStoreRule]
  | succ n ih =>
    rw [runFam_succ]
    exact storeEmptyFinalStepFamOfNoDeferral p nba hrule hstore _ (w n) dec σs

end RawState

/-! ## Family DPA -/

/-- The family-generic plugin DPA: per-tuple component rules, the global store
    rule, the family priority, and the family initial raw state. -/
noncomputable def pluginDPAFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) :
    DPA (RawState Q σ) Symbol where
  tr := fun s x => s.finalStepFam p nba x dec σs
  start := RawState.initFam p.store nba σ
  prio := fun s x => s.prioFam p nba x dec

@[simp] theorem pluginDPAFam_run_apply [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFam p nba dec σs).run w n
      = RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, RawState.runFam_succ, ih]; rfl

@[simp] theorem pluginDPAFam_prioSeq [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFam p nba dec σs).prioSeq w n
      = (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n).prioFam
          p nba (w n) dec := by
  rw [DPA.prioSeq, pluginDPAFam_run_apply]
  rfl

/-! ## Constant-family projection

Every existing `Plugin` is the constant family `PluginFamily.ofPlugin p`.  The
lemmas below identify the family core with the `Plugin` core pointwise, so all
existing plugin results remain available through the constant family. -/

namespace RawState

variable {σ : ModularSetup Q} (s : RawState Q σ)

@[simp] lemma initFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol) :
    RawState.initFam p.store nba σ = RawState.init p nba σ := rfl

@[simp] lemma stepCompFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) :
    s.stepCompFam (PluginFamily.ofPlugin p) nba x i = s.stepComp p nba x i := rfl

@[simp] lemma stepStoreFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) :
    s.stepStoreFam (PluginFamily.ofPlugin p) nba x = s.stepStore p nba x := rfl

@[simp] lemma WiFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) :
    s.WiFam (PluginFamily.ofPlugin p) nba x i = s.Wi p nba x i := rfl

@[simp] lemma WallFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) :
    s.WallFam (PluginFamily.ofPlugin p) nba x = s.Wall p nba x := rfl

@[simp] lemma SnewFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) :
    s.SnewFam (PluginFamily.ofPlugin p) nba x i = s.Snew p nba x i := rfl

@[simp] lemma relocCompStoreFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) :
    s.relocCompStoreFam (PluginFamily.ofPlugin p) nba x i
      = s.relocCompStore p nba x i := rfl

@[simp] lemma relocCompFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) :
    s.relocCompFam (PluginFamily.ofPlugin p) nba x i
      = s.relocComp p nba x i := rfl

@[simp] lemma relocStateFam_ofPlugin (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (x : Symbol) :
    s.relocStateFam (PluginFamily.ofPlugin p) nba x = s.relocState p nba x := rfl

@[simp] lemma pruneCompFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) :
    s.pruneCompFam (PluginFamily.ofPlugin p) nba x dec i
      = s.pruneComp p nba x dec i := rfl

@[simp] lemma greenFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.greenFam (PluginFamily.ofPlugin p) nba x dec
      = s.green p nba x dec := rfl

@[simp] lemma redFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.redFam (PluginFamily.ofPlugin p) nba x dec
      = s.red p nba x dec := rfl

@[simp] lemma eventsFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.eventsFam (PluginFamily.ofPlugin p) nba x dec
      = s.events p nba x dec := rfl

@[simp] lemma mKFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.mKFam (PluginFamily.ofPlugin p) nba x dec
      = s.mK p nba x dec := rfl

@[simp] lemma prioFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.prioFam (PluginFamily.ofPlugin p) nba x dec
      = s.prio p nba x dec := rfl

@[simp] lemma mergedFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    s.mergedFam (PluginFamily.ofPlugin p) nba x dec σs i
      = s.merged p nba x dec σs i := rfl

@[simp] lemma allRanksFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    s.allRanksFam (PluginFamily.ofPlugin p) nba x dec σs
      = s.allRanks p nba x dec σs := rfl

@[simp] lemma finalCompFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    s.finalCompFam (PluginFamily.ofPlugin p) nba x dec σs i
      = s.finalComp p nba x dec σs i := rfl

@[simp] lemma finalCompCFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    s.finalCompCFam (PluginFamily.ofPlugin p) nba x dec σs i
      = s.finalCompC p nba x dec σs i := rfl

@[simp] lemma transitionFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    s.transitionFam (PluginFamily.ofPlugin p) nba x dec σs
      = s.transition p nba x dec σs := rfl

@[simp] lemma finalStepFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    s.finalStepFam (PluginFamily.ofPlugin p) nba x dec σs
      = s.finalStep p nba x dec σs := rfl

lemma runFam_ofPlugin [Fintype Q] (p : Plugin Q Symbol) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) (n : ℕ) :
    runFam (PluginFamily.ofPlugin p) nba dec σs s0 w n
      = run p nba dec σs s0 w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runFam_succ, run_succ, ih, finalStepFam_ofPlugin]

end RawState

/-- For a constant family induced by a `Plugin`, the family DPA's priority
    sequence is exactly the plugin DPA's priority sequence. -/
theorem pluginDPAFam_ofPlugin_prioSeq [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFam (PluginFamily.ofPlugin (σ := σ) p) nba dec σs).prioSeq w n
      = (pluginDPA p nba σ dec σs).prioSeq w n := by
  rw [pluginDPAFam_prioSeq, pluginDPA_prioSeq]
  rw [PluginFamily.ofPlugin_store, RawState.initFam_ofPlugin, RawState.runFam_ofPlugin]
  exact RawState.prioFam_ofPlugin _ p nba (w n) dec


/-- A constant family has exactly the acceptance of the underlying plugin DPA. -/
theorem pluginDPAFam_ofPlugin_accepts_iff [Fintype Q] (p : Plugin Q Symbol)
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ωAcceptor.Accepts (pluginDPAFam (PluginFamily.ofPlugin (σ := σ) p) nba dec σs) w
      ↔ ωAcceptor.Accepts (pluginDPA p nba σ dec σs) w := by
  change (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop,
        (pluginDPAFam (PluginFamily.ofPlugin (σ := σ) p) nba dec σs).prioSeq w n = e) ∧
      ∀ p_1 < e, ¬ ∃ᶠ n in atTop,
        (pluginDPAFam (PluginFamily.ofPlugin (σ := σ) p) nba dec σs).prioSeq w n = p_1)
    ↔ (∃ e : ℕ, Even e ∧
      (∃ᶠ n in atTop, (pluginDPA p nba σ dec σs).prioSeq w n = e) ∧
      ∀ p_1 < e, ¬ ∃ᶠ n in atTop, (pluginDPA p nba σ dec σs).prioSeq w n = p_1)
  have h : (fun n => (pluginDPAFam (PluginFamily.ofPlugin (σ := σ) p)
      nba dec σs).prioSeq w n)
      = fun n => (pluginDPA p nba σ dec σs).prioSeq w n :=
    funext (pluginDPAFam_ofPlugin_prioSeq p nba σ dec σs w)
  simp only [h]


/-- Thesis accepting-SCC breakpoint family: every tuple uses the breakpoint
    rule with background set `A`, and the store keeps all (rejecting and
    background) states.  The intended setup has a single tuple responsible for
    `A`, the union of all accepting SCCs, so this is the combined accepting /
    rejecting heuristic of opt:489–515. -/
noncomputable def acceptingBreakpointFamily (σ : ModularSetup Q) (A : Set Q) :
    PluginFamily Q Symbol σ where
  component := ⟨fun _ => acceptingBreakpointComponentRule A⟩
  store := backgroundStoreRule Set.univ

@[simp] lemma acceptingBreakpointFamily_ruleOf (σ : ModularSetup Q) (A : Set Q)
    (i : Fin σ.m) :
    (acceptingBreakpointFamily (Symbol := Symbol) σ A).component.ruleOf i
      = acceptingBreakpointComponentRule A := rfl

@[simp] lemma acceptingBreakpointFamily_store (σ : ModularSetup Q) (A : Set Q) :
    (acceptingBreakpointFamily (Symbol := Symbol) σ A).store
      = backgroundStoreRule (Set.univ : Set Q) := rfl


/-- Intended per-tuple accepting-SCC breakpoint family: tuple `i0` uses the
    breakpoint rule for `A`; every other tuple uses the standard rule.  The
    store is the all-state background store. -/
noncomputable def breakpointWithStandardFamily (σ : ModularSetup Q) (i0 : Fin σ.m)
    (A : Set Q) : PluginFamily Q Symbol σ where
  component := ⟨fun j =>
    if j = i0 then acceptingBreakpointComponentRule A else standardComponentRule⟩
  store := backgroundStoreRule (Set.univ : Set Q)

@[simp] lemma breakpointWithStandardFamily_ruleOf_self (σ : ModularSetup Q)
    (i0 : Fin σ.m) (A : Set Q) :
    (breakpointWithStandardFamily (Symbol := Symbol) σ i0 A).component.ruleOf i0
      = acceptingBreakpointComponentRule A := by
  simp [breakpointWithStandardFamily]

@[simp] lemma breakpointWithStandardFamily_ruleOf_ne (σ : ModularSetup Q)
    (i0 j : Fin σ.m) (A : Set Q) (h : j ≠ i0) :
    (breakpointWithStandardFamily (Symbol := Symbol) σ i0 A).component.ruleOf j
      = standardComponentRule := by
  simp [breakpointWithStandardFamily, h]

@[simp] lemma breakpointWithStandardFamily_store (σ : ModularSetup Q)
    (i0 : Fin σ.m) (A : Set Q) :
    (breakpointWithStandardFamily (Symbol := Symbol) σ i0 A).store
      = backgroundStoreRule (Set.univ : Set Q) := rfl

end LeanNbadet.Determinize
