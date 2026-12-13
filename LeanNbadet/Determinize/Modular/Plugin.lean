/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.RuleDefs

/-!
# Plug-in interface for modular determinization components

The modular core has two kinds of local state:

* a **managed component rule**, which owns a ranked tuple of sets, its local
  `step`, and its green/red signal interpretation;
* an **unmanaged-state rule**, which owns the states that are not currently
  placed in a managed tuple (the thesis buffer).

The global transition remains responsible for the shared rank pool, the
`Wi`/`Wall` computation, relocation triggering, the global `G`/`R`/`k`
signals, merge and normalisation.  The local rules only describe what happens
inside one component or inside the unmanaged store.

The standard (Muller–Schupp) rule and the empty store are the base instance.
The rejecting-SCC buffer, accepting-SCC breakpoint rule and deterministic-SCC
rule are separate instances of the same interface.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-! ## Managed component rules -/


/-- Standard (base) relocation: remove the wrongly-placed states and append
    the incoming states as one fresh rightmost set. -/
def standardRelocate {poolSize : ℕ} (c : MComponent Q poolSize) (wrong incoming : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) : MComponent Q poolSize' where
  arity := c.arity + 1
  sets := Fin.lastCases incoming (fun j => c.sets j \ wrong)
  rank := Fin.lastCases ⟨freshRank, hfresh⟩ (fun j => Fin.castLE hle (c.rank j))
  rank_injective := by
    intro j k h
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => rfl
      | cast k' =>
        exfalso
        have hv := congrArg Fin.val h
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_castLE] at hv
        have hlt := (c.rank k').isLt
        omega
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        exfalso
        have hv := congrArg Fin.val h
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_castLE] at hv
        have hlt := (c.rank j').isLt
        omega
      | cast k' =>
        have hv := congrArg Fin.val h
        simp only [Fin.lastCases_castSucc, Fin.val_castLE] at hv
        have hjk : j' = k' := c.rank_injective (Fin.ext hv)
        rw [hjk]
  disjoint := by
    intro j k hjk
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact Disjoint.mono (fun _ hq => hq)
          (fun _ hq => Set.mem_iUnion.mpr ⟨k', hq.1⟩) hin
    | cast j' =>
      cases k using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact Disjoint.mono (fun _ hq => Set.mem_iUnion.mpr ⟨j', hq.1⟩)
          (fun _ hq => hq) hin.symm
      | cast k' =>
        simp only [Fin.lastCases_castSucc]
        exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset
          (c.disjoint j' k' (fun heq => hjk (by rw [heq])))

@[simp] lemma standardRelocate_sets_castSucc {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (j : Fin c.arity) :
    (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin).sets
      (Fin.castSucc j) = c.sets j \ wrong := by
  simp only [standardRelocate]
  rw [Fin.lastCases_castSucc]

@[simp] lemma standardRelocate_sets_last {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin).sets
      (Fin.last c.arity) = incoming := by
  simp only [standardRelocate]
  rw [Fin.lastCases_last]

/-- Exact tracked set after standard relocation. -/
lemma standardRelocate_Qt {poolSize : ℕ} (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).Qt = (c.Qt \ wrong) ∪ incoming := by
  ext q
  simp only [MComponent.Qt, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last =>
      right
      simpa only [standardRelocate_sets_last] using hj
    | cast j' =>
      left
      rw [standardRelocate_sets_castSucc] at hj
      exact ⟨⟨j', hj.1⟩, hj.2⟩
  · rintro (⟨⟨j, hq⟩, hnot⟩ | hin)
    · exact ⟨Fin.castSucc j, by
        rw [standardRelocate_sets_castSucc]
        exact ⟨hq, hnot⟩⟩
    · exact ⟨Fin.last c.arity, by rw [standardRelocate_sets_last]; exact hin⟩

/-- Rank of a cast-successor position after standard relocation. -/
lemma standardRelocate_rank_castSucc (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (j : Fin c.arity) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).rank (Fin.castSucc j)
      = Fin.castLE hle (c.rank j) := by
  simp [standardRelocate]

/-- Rank of the fresh last position after standard relocation. -/
lemma standardRelocate_rank_last (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).rank (Fin.last c.arity)
      = ⟨freshRank, hfresh⟩ := by
  simp [standardRelocate]

/-- Step ranks are either an old tuple rank or a fresh rank from the tuple's
    reserved step block. -/
lemma MComponent.step_rank_old_or_fresh (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (j : Fin (c.step nba x off poolSize' h).arity) :
    ((c.step nba x off poolSize' h).rank j).val ∈
        Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
      (poolSize + off ≤ ((c.step nba x off poolSize' h).rank j).val ∧
        ((c.step nba x off poolSize' h).rank j).val < poolSize + off + c.arity) := by
  change (c.stepRank off poolSize' h j).val ∈
      Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
    (poolSize + off ≤ (c.stepRank off poolSize' h j).val ∧
      (c.stepRank off poolSize' h j).val < poolSize + off + c.arity)
  by_cases hj : (c.stepSplit j).2.val = 0
  · right
    rw [MComponent.stepRank_left _ _ _ _ hj]
    change poolSize + off ≤ poolSize + off + ((c.stepSplit j).1 : ℕ) ∧
      poolSize + off + ((c.stepSplit j).1 : ℕ) < poolSize + off + c.arity
    have := (c.stepSplit j).1.isLt
    omega
  · left
    rw [MComponent.stepRank_right _ _ _ _ hj]
    exact ⟨(c.stepSplit j).1, by simp⟩

/-- Standard relocation ranks are either an old tuple rank or the fresh rank. -/
lemma standardRelocate_rank_old_or_fresh (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (j : Fin (c.arity + 1)) :
    ((standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).rank j).val ∈
        Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
      ((standardRelocate c wrong incoming freshRank poolSize'
        hfresh hle hpoolFresh hin).rank j).val = freshRank := by
  cases j using Fin.lastCases with
  | last =>
    right
    rw [standardRelocate_rank_last]
  | cast j' =>
    left
    rw [standardRelocate_rank_castSucc]
    exact ⟨j', by simp⟩

/-- The standard component rule: the original Muller–Schupp `step`, the
    ordinary prune signal sets, and standard relocation. -/
def standardComponentRule : ComponentRule Q Symbol where
  step := fun nba {poolSize} c x off poolSize' h =>
    MComponent.step (poolSize := poolSize) nba c x off poolSize' h
  signals := fun _ pr => (pr.green, pr.red)
  relocate := fun {_poolSize} c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin =>
    standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin
  relocateStore := fun {_poolSize} c wrong incoming _store freshRank poolSize'
      hfresh hle hpoolFresh hin =>
    (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin, ∅, ∅)
  step_rank_old_or_fresh := fun nba {_poolSize} c x off poolSize' h j =>
    MComponent.step_rank_old_or_fresh nba c x off poolSize' h j
  relocateStore_rank_old_or_fresh := fun {_poolSize} c wrong incoming _store freshRank poolSize'
      hfresh hle hpoolFresh hin j =>
    standardRelocate_rank_old_or_fresh c wrong incoming freshRank poolSize' hfresh hle
      hpoolFresh hin j

@[simp] lemma standardComponentRule_step (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (standardComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off poolSize' h
      = MComponent.step (poolSize := poolSize) nba c x off poolSize' h := rfl

@[simp] lemma standardComponentRule_signals (nba : NA.Buchi Q Symbol)
    (pr : PruneResult Q) :
    (standardComponentRule (Q := Q) (Symbol := Symbol)).signals nba pr
      = (pr.green, pr.red) := rfl

/-! ## Unmanaged-state (buffer) rules -/


/-! ## Combined plugins -/

/-- A modular construction plugin: one managed-component rule and one
    unmanaged-store rule.  Relocation and global rank allocation are supplied
    by the core, not by the plugin. -/
structure Plugin (Q Symbol : Type*) where
  /-- The managed-component rule. -/
  component : ComponentRule Q Symbol
  /-- The unmanaged-state rule. -/
  store : StoreRule Q Symbol

/-- The base plugin: standard tuples and no unmanaged states. -/
def basePlugin : Plugin Q Symbol where
  component := standardComponentRule
  store := emptyStoreRule

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The rejecting-SCC store: all reached unmanaged states are kept in the
    buffer, updated by `relocate` exactly as in the thesis buffer. -/
def rejectingStoreRule : StoreRule Q Symbol where
  carrier := id
  init := id
  step := fun nba st x => nba.setImage st x
  absorb := fun st W => st ∪ W
  relocate := fun st W0 Wi U => (st \ W0) ∪ (Wi \ U)

@[simp] lemma rejectingStoreRule_carrier (st : Set Q) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).carrier st = st := rfl

@[simp] lemma rejectingStoreRule_step (nba : NA.Buchi Q Symbol) (st : Set Q)
    (x : Symbol) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).step nba st x
      = nba.setImage st x := rfl

@[simp] lemma rejectingStoreRule_relocate (st W0 Wi U : Set Q) :
    (rejectingStoreRule (Q := Q) (Symbol := Symbol)).relocate st W0 Wi U
      = (st \ W0) ∪ (Wi \ U) := rfl

/-- The rejecting-SCC plugin: standard managed tuples plus the rejecting
    buffer for all unmanaged states. -/
def rejectingPlugin : Plugin Q Symbol where
  component := standardComponentRule
  store := rejectingStoreRule

end LeanNbadet.Determinize

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The deterministic-SCC component rule: no left/right splitting, inherited
    ranks, and green marks sets that contain an accepting state. -/
def deterministicComponentRule : ComponentRule Q Symbol where
  step := fun nba {poolSize} c x _off poolSize' h =>
    { arity := c.arity
      sets := fun i => c.reducedSucc nba i x
      rank := fun i => Fin.castLE (by omega) (c.rank i)
      rank_injective := by
        intro i j hij
        apply c.rank_injective
        apply Fin.ext
        have hv := congrArg Fin.val hij
        simpa using hv
      disjoint := by
        intro i j hij
        exact c.reducedSucc_disjoint nba i j x hij }
  signals := fun nba pr =>
    ({r : ℕ | ∃ e ∈ pr.slice, e.r = r ∧ ∃ q ∈ e.s, q ∈ nba.accept}, pr.red)
  relocate := fun {_poolSize} c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin =>
    standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin
  relocateStore := fun {_poolSize} c wrong incoming _store freshRank poolSize'
      hfresh hle hpoolFresh hin =>
    (standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin, ∅, ∅)
  step_rank_old_or_fresh := fun nba {_poolSize} c x _off poolSize' _h j => by
    left
    exact ⟨j, by simp⟩
  relocateStore_rank_old_or_fresh := fun {_poolSize} c wrong incoming _store freshRank poolSize'
      hfresh hle hpoolFresh hin j =>
    standardRelocate_rank_old_or_fresh c wrong incoming freshRank poolSize' hfresh hle
      hpoolFresh hin j

@[simp] lemma deterministicComponentRule_step_Qt (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
        poolSize' h).Qt = nba.setImage c.Qt x := by
  simp only [MComponent.Qt, deterministicComponentRule,
    MComponent.reducedSucc_union_eq_image]

/-- Cast an executable component to a larger shared rank pool. -/
def MComponent.castLE {poolSize poolSize' : ℕ} (h : poolSize ≤ poolSize')
    (c : MComponent Q poolSize) : MComponent Q poolSize' where
  arity := c.arity
  sets := c.sets
  rank := fun i => Fin.castLE h (c.rank i)
  rank_injective := by
    intro i j hij
    apply c.rank_injective
    apply Fin.ext
    have hv := congrArg Fin.val hij
    simpa using hv
  disjoint := c.disjoint

@[simp] lemma MComponent.castLE_arity {poolSize poolSize' : ℕ} (h : poolSize ≤ poolSize')
    (c : MComponent Q poolSize) : (MComponent.castLE h c).arity = c.arity := rfl

@[simp] lemma MComponent.castLE_sets {poolSize poolSize' : ℕ} (h : poolSize ≤ poolSize')
    (c : MComponent Q poolSize) (i : Fin c.arity) :
    (MComponent.castLE h c).sets i = c.sets i := rfl

@[simp] lemma MComponent.castLE_stepSplit {poolSize poolSize' : ℕ}
    (h : poolSize ≤ poolSize') (c : MComponent Q poolSize)
    (j : Fin (c.arity * 2)) :
    (MComponent.castLE h c).stepSplit j = c.stepSplit j := rfl

@[simp] lemma MComponent.castLE_reducedSucc {poolSize poolSize' : ℕ}
    (h : poolSize ≤ poolSize') (c : MComponent Q poolSize)
    (nba : NA.Buchi Q Symbol) (i : Fin c.arity) (x : Symbol) :
    MComponent.reducedSucc nba (MComponent.castLE h c) i x
      = MComponent.reducedSucc nba c i x := rfl

@[simp] lemma MComponent.castLE_leftChild {poolSize poolSize' : ℕ}
    (h : poolSize ≤ poolSize') (c : MComponent Q poolSize)
    (nba : NA.Buchi Q Symbol) (i : Fin c.arity) (x : Symbol) :
    (MComponent.castLE h c).leftChild nba i x = c.leftChild nba i x := by
  simp [MComponent.leftChild, MComponent.castLE_reducedSucc]

@[simp] lemma MComponent.castLE_rightChild {poolSize poolSize' : ℕ}
    (h : poolSize ≤ poolSize') (c : MComponent Q poolSize)
    (nba : NA.Buchi Q Symbol) (i : Fin c.arity) (x : Symbol) :
    (MComponent.castLE h c).rightChild nba i x = c.rightChild nba i x := by
  simp [MComponent.rightChild, MComponent.castLE_reducedSucc]

/-- Remove a set of wrong states while keeping the tuple shape. -/
def MComponent.removeWrong {poolSize poolSize' : ℕ} (h : poolSize ≤ poolSize')
    (c : MComponent Q poolSize) (wrong : Set Q) : MComponent Q poolSize' where
  arity := c.arity
  sets := fun i => c.sets i \ wrong
  rank := fun i => Fin.castLE h (c.rank i)
  rank_injective := by
    intro i j hij
    apply c.rank_injective
    apply Fin.ext
    have hv := congrArg Fin.val hij
    simpa using hv
  disjoint := by
    intro i j hij
    exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (c.disjoint i j hij)

/-- Removing wrong states keeps old tuple ranks. -/
lemma MComponent.removeWrong_rank_old_or_fresh (c : MComponent Q poolSize)
    (hle : poolSize ≤ poolSize') (wrong : Set Q) :
    ∀ j : Fin (MComponent.removeWrong hle c wrong).arity,
      ((MComponent.removeWrong hle c wrong).rank j).val ∈
        Set.range (fun k : Fin c.arity => (c.rank k).val) := by
  intro j
  exact ⟨j, by simp [MComponent.removeWrong]⟩


/-- Breakpoint relocation: if the track set is empty, release the background
    store into the component; otherwise defer incoming states to the store. -/
noncomputable def breakpointRelocateStore {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (_hin : Disjoint incoming c.Qt) : MComponent Q poolSize' × Set Q × Set Q := by
  classical
  by_cases hQt : c.Qt = ∅
  · have hinU : Disjoint (incoming ∪ store) c.Qt := by
      rw [hQt]
      exact Set.disjoint_empty _
    exact (standardRelocate c wrong (incoming ∪ store) freshRank poolSize'
      hfresh hle hpoolFresh hinU, ∅, store)
  · exact (MComponent.removeWrong hle c wrong, incoming, ∅)

/-- Breakpoint store relocation keeps old tuple ranks or the fresh rank. -/
lemma breakpointRelocateStore_rank_old_or_fresh (c : MComponent Q poolSize)
    (wrong incoming store : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt) :
    ∀ j : Fin (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).1.arity,
      ((breakpointRelocateStore c wrong incoming store freshRank poolSize'
        hfresh hle hpoolFresh hin).1.rank j).val ∈
          Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
        ((breakpointRelocateStore c wrong incoming store freshRank poolSize'
          hfresh hle hpoolFresh hin).1.rank j).val = freshRank := by
  classical
  by_cases hQt : c.Qt = ∅
  · intro j
    revert j
    unfold breakpointRelocateStore
    rw [dite_eq_left hQt]
    intro j
    exact standardRelocate_rank_old_or_fresh c wrong _ freshRank poolSize' hfresh hle
      hpoolFresh (by rw [hQt]; exact Set.disjoint_empty _) j
  · intro j
    revert j
    unfold breakpointRelocateStore
    rw [dite_eq_right hQt]
    intro j
    left
    exact MComponent.removeWrong_rank_old_or_fresh c hle wrong j

/-- The deterministic-SCC plugin: no-split managed tuples and an empty store. -/
def deterministicPlugin : Plugin Q Symbol where
  component := deterministicComponentRule
  store := emptyStoreRule


/-- Corrected accepting-SCC breakpoint rule: acceptance-aware green signal and
    stepped store release (the global core passes the stepped store to
    `relocateStore`). -/
noncomputable def soundBreakpointComponentRule : ComponentRule Q Symbol where
  step := fun nba {poolSize} c x off poolSize' h =>
    MComponent.step (poolSize := poolSize) nba c x off poolSize' h
  signals := deterministicComponentRule.signals
  relocate := fun {_poolSize} c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin =>
    standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin
  relocateStore := breakpointRelocateStore
  step_rank_old_or_fresh := fun nba {_poolSize} c x off poolSize' h j =>
    MComponent.step_rank_old_or_fresh nba c x off poolSize' h j
  relocateStore_rank_old_or_fresh := fun {_poolSize} c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin j =>
    breakpointRelocateStore_rank_old_or_fresh c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin j

/-- Background store for the accepting-SCC breakpoint rule, restricted to the
    union `A` of all accepting SCCs: states deferred by the component are
    stepped with the word and retained until a breakpoint releases them.
    Unlike the rejecting store, they are not removed by the responsibility
    union.  Restricting the store to `A` matches the thesis background set,
    which contains only states from accepting SCCs (opt:490–495). -/
def backgroundStoreRule (A : Set Q) : StoreRule Q Symbol where
  carrier := id
  init := fun st => st ∩ A
  step := fun nba st x => nba.setImage st x ∩ A
  absorb := fun st W => (st ∪ W) ∩ A
  relocate := fun st _ _ _ => st

@[simp] lemma backgroundStoreRule_carrier (A : Set Q) (st : Set Q) :
    (backgroundStoreRule (Symbol := Symbol) A).carrier st = st := rfl

@[simp] lemma backgroundStoreRule_step (A : Set Q) (nba : NA.Buchi Q Symbol)
    (st : Set Q) (x : Symbol) :
    (backgroundStoreRule (Symbol := Symbol) A).step nba st x = nba.setImage st x ∩ A := rfl

@[simp] lemma backgroundStoreRule_init (A : Set Q) (st : Set Q) :
    (backgroundStoreRule (Symbol := Symbol) A).init st = st ∩ A := rfl

@[simp] lemma backgroundStoreRule_relocate (A : Set Q) (st W0 Wi U : Set Q) :
    (backgroundStoreRule (Symbol := Symbol) A).relocate st W0 Wi U = st := rfl

/-- Combined rejecting/accepting breakpoint relocation for the set `A` of all
    accepting-SCC states: at a breakpoint the `A`-part of the stepped
    background store and the incoming `A`-states restart the track set, while
    states outside `A` stay in the store; otherwise incoming states are
    deferred to the store.  This is the thesis relocation for the combined
    rejecting/accepting heuristic (opt:489–515). -/
noncomputable def acceptingBreakpointRelocateStore {Q : Type*} {poolSize : ℕ}
    (A : Set Q) (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (_hin : Disjoint incoming c.Qt) : MComponent Q poolSize' × Set Q × Set Q := by
  classical
  by_cases hQt : c.Qt = ∅
  · have hinU : Disjoint (incoming ∪ (store ∩ A)) c.Qt := by
      rw [hQt]
      exact Set.disjoint_empty _
    exact (standardRelocate c wrong (incoming ∪ (store ∩ A)) freshRank poolSize'
      hfresh hle hpoolFresh hinU, ∅, store ∩ A)
  · exact (MComponent.removeWrong hle c wrong, wrong ∪ incoming, ∅)

/-- Accepting-breakpoint store relocation keeps old tuple ranks or the fresh
    rank. -/
lemma acceptingBreakpointRelocateStore_rank_old_or_fresh (A : Set Q)
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) :
    ∀ j : Fin (acceptingBreakpointRelocateStore A c wrong incoming store freshRank
      poolSize' hfresh hle hpoolFresh hin).1.arity,
      ((acceptingBreakpointRelocateStore A c wrong incoming store freshRank
        poolSize' hfresh hle hpoolFresh hin).1.rank j).val ∈
          Set.range (fun k : Fin c.arity => (c.rank k).val) ∨
        ((acceptingBreakpointRelocateStore A c wrong incoming store freshRank
          poolSize' hfresh hle hpoolFresh hin).1.rank j).val = freshRank := by
  classical
  by_cases hQt : c.Qt = ∅
  · intro j
    revert j
    unfold acceptingBreakpointRelocateStore
    rw [dite_eq_left hQt]
    intro j
    exact standardRelocate_rank_old_or_fresh c wrong _ freshRank poolSize' hfresh hle
      hpoolFresh (by rw [hQt]; exact Set.disjoint_empty _) j
  · intro j
    revert j
    unfold acceptingBreakpointRelocateStore
    rw [dite_eq_right hQt]
    intro j
    left
    exact MComponent.removeWrong_rank_old_or_fresh c hle wrong j


/-- Thesis accepting-SCC breakpoint rule with background set `A`: the standard
    split step, acceptance-aware signals, and the combined
    accepting/rejecting relocation. -/
noncomputable def acceptingBreakpointComponentRule (A : Set Q) : ComponentRule Q Symbol where
  step := fun nba {poolSize} c x off poolSize' h =>
    MComponent.step (poolSize := poolSize) nba c x off poolSize' h
  signals := deterministicComponentRule.signals
  relocate := fun {_poolSize} c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin =>
    standardRelocate c wrong incoming freshRank poolSize' hfresh hle hpoolFresh hin
  relocateStore := acceptingBreakpointRelocateStore A
  step_rank_old_or_fresh := fun nba {_poolSize} c x off poolSize' h j =>
    MComponent.step_rank_old_or_fresh nba c x off poolSize' h j
  relocateStore_rank_old_or_fresh := fun {_poolSize} c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin j =>
    acceptingBreakpointRelocateStore_rank_old_or_fresh A c wrong incoming store
      freshRank poolSize' hfresh hle hpoolFresh hin j


lemma breakpointRelocateStore_snd_of_empty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt = ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (∅, store) := by
  simp [breakpointRelocateStore, hQt]

lemma breakpointRelocateStore_snd_of_nonempty {Q : Type*} {poolSize : ℕ}
    (c : MComponent Q poolSize) (wrong incoming store : Set Q)
    (freshRank poolSize' : ℕ) (hfresh : freshRank < poolSize')
    (hle : poolSize ≤ poolSize') (hpoolFresh : poolSize ≤ freshRank)
    (hin : Disjoint incoming c.Qt) (hQt : c.Qt ≠ ∅) :
    (breakpointRelocateStore c wrong incoming store freshRank poolSize'
      hfresh hle hpoolFresh hin).2 = (incoming, ∅) := by
  simp [breakpointRelocateStore, hQt]



/-- The deterministic rule keeps the arity. -/
@[simp] lemma deterministicComponentRule_step_arity (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize') :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
      off poolSize' h).arity) = c.arity := rfl

/-- The deterministic rule uses reduced successors as its sets. -/
@[simp] lemma deterministicComponentRule_step_sets (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).sets i = c.reducedSucc nba i x := rfl

/-- The deterministic rule inherits the rank value. -/
@[simp] lemma deterministicComponentRule_step_rank (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (i : Fin c.arity) :
    (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x
        off poolSize' h).rank i).val = (c.rank i).val := rfl

end LeanNbadet.Determinize
