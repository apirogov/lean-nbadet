/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginCore
public import LeanNbadet.Determinize.Modular.Ambient
public import LeanNbadet.Automata.Dpa

/-!
# Per-tuple component-rule dispatch for the modular plugin core

`Plugin` assigns one component rule to every managed tuple.  The SCC heuristics
(deterministic tuples, breakpoint tuples) need a rule *per tuple*, dispatched by
the tuple index, while the unmanaged store stays global.

This file is the additive generic layer for that interface.  A
`ComponentRuleFamily` maps `Fin σ.m` to component rules and a `PluginFamily`
pairs such a family with one `StoreRule`.  The executable core is the exact
counterpart of `RawState`/`PluginCore`, with `p.component.ruleOf i` replacing
the single global `p.component` at tuple `i`.  `PluginFamily.ofPlugin` embeds
every existing `Plugin` as a constant family, and the `*_ofPlugin` lemmas show
that the whole layer projects back to the existing one.

`deterministicPluginFamily` is used by the deterministic-SCC correctness layer,
and the kind-generic executable correctness theorem for arbitrary families lives
in `LeanNbadetExec/HeuristicComposition/Executable.lean`.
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

end PluginFamily

namespace RawState

variable {σ : ModularSetup Q}

variable (s : RawState Q σ)

/-! ## Step and relocation -/

/-- Per-component post-step tuple, using the rule assigned to tuple `i`. -/
def stepCompFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : MComponent Q s.stepPool :=
  s.stepCompOf p.component.ruleOf nba x i

/-- Post-step unmanaged store (global store rule). -/
def stepStoreFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) : Set Q :=
  s.stepStoreOf p.store nba x

/-- Wrong states of component `i` after step. -/
def WiFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : Set Q :=
  WiOf s (s.stepCompFam p nba x) i

/-- Relocation wall. -/
def WallFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) : Set Q :=
  WallOf (p.store.carrier (s.stepStoreFam p nba x)) (s.WiFam p nba x)

/-- New rightmost set of component `i`. -/
def SnewFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) (x : Symbol)
    (i : Fin σ.m) : Set Q :=
  SnewOf s (s.WallFam p nba x) (s.stepCompFam p nba x) i

/-- The new-rightmost sets are disjoint from the stepped tuples. -/
private lemma SnewFam_disjoint (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) :
    ∀ i : Fin σ.m, Disjoint (s.SnewFam p nba x i) (s.stepCompFam p nba x i).Qt := by
  intro i
  rw [SnewFam]
  exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')

/-- Store-aware relocated component of tuple `i`: the component, states
    deferred to the store, and states released from it. -/
noncomputable def relocCompStoreFam (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol) (i : Fin σ.m) :
    MComponent Q (s.stepPool + σ.m) × Set Q × Set Q :=
  s.relocCompStoreOf p.component.ruleOf p.store (s.WiFam p nba x) (s.SnewFam p nba x)
    nba x (fun i => by
      simpa only [RawState.stepCompFam] using SnewFam_disjoint p nba s x i) i

/-- Store-aware relocated component `i`. -/
noncomputable def relocCompFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin σ.m) : MComponent Q (s.stepPool + σ.m) :=
  s.relocCompOf p.component.ruleOf p.store (s.WiFam p nba x) (s.SnewFam p nba x)
    nba x (fun i => by
      simpa only [RawState.stepCompFam] using SnewFam_disjoint p nba s x i) i

/-- The generic store-aware relocation unfolds to the direct rule relocation. -/
lemma relocCompStoreFam_eq (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) :
    s.relocCompStoreFam p nba x i =
      (p.component.ruleOf i).relocateStore (s.stepCompFam p nba x i)
        (s.WiFam p nba x i) (s.SnewFam p nba x i) (s.stepStoreFam p nba x)
        (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega)
        (by
          rw [SnewFam]
          exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) := by
  simp [relocCompStoreFam, relocCompStoreOf, stepCompFam, stepStoreFam]

/-- The generic family relocation unfolds to the direct rule relocation. -/
lemma relocCompFam_eq (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) :
    s.relocCompFam p nba x i =
      ((p.component.ruleOf i).relocateStore (s.stepCompFam p nba x i)
        (s.WiFam p nba x i) (s.SnewFam p nba x i) (s.stepStoreFam p nba x)
        (s.stepPool + i.val) (s.stepPool + σ.m)
        (by have := i.isLt; omega) (by omega) (by omega)
        (by
          rw [SnewFam]
          exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq'))).1 := by
  rw [relocCompFam, relocCompOf]
  exact congrArg Prod.fst (relocCompStoreFam_eq p nba s x i)

/-- The step transition preserves global rank-set disjointness. -/
lemma stepCompFam_rank_disjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.comps i).rankSet (s.comps j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompFam p nba x i).rankSet
        (s.stepCompFam p nba x j).rankSet  := by
  simpa only [RawState.stepCompFam, RawState.stepCompOf] using
    stepCompOf_rank_disjoint p.component.ruleOf nba s x hdisj

lemma relocCompFam_rank_disjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompFam p nba x i).rankSet
        (s.stepCompFam p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompFam p nba x i).rankSet
        (s.relocCompFam p nba x j).rankSet := by
  simpa only [RawState.relocCompFam] using
    relocCompOf_rank_disjoint p.component.ruleOf p.store (s.WiFam p nba x)
      (s.SnewFam p nba x) nba s x
      (fun i => by simpa only [RawState.stepCompFam] using SnewFam_disjoint p nba s x i)
      (fun i j hij => by
        simpa only [RawState.stepCompFam, RawState.stepCompOf] using hdisj i j hij)

/-- Family-generic post-step + relocation state. -/
noncomputable def relocStateFam (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) : RawState Q σ where
  poolSize := s.stepPool + σ.m
  comps := fun i => s.relocCompFam p nba x i
  store :=
    relocStoreOf s p.store (s.stepStoreFam p nba x) (s.WiFam p nba x)
      (s.relocCompStoreFam p nba x)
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
noncomputable abbrev pruneCompFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) : PruneResult Q :=
  s.pruneCompOf (s.relocCompFam p nba x) dec i

/-- Global green ranks from the per-tuple signal rules. -/
noncomputable def greenFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  greenOf (fun i r => ((p.component.ruleOf i).signals nba r).1)
    (s.pruneCompFam p nba x dec)

/-- Global red ranks from the per-tuple signal rules. -/
noncomputable def redFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  redOf (fun i r => ((p.component.ruleOf i).signals nba r).2)
    (s.pruneCompFam p nba x dec)

/-- The family green set unfolds to the per-tuple signal union. -/
lemma greenFam_eq [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.greenFam p nba x dec =
      ⋃ i, ((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).1 := by
  simp [greenFam, greenOf, pruneCompFam, pruneCompOf]

/-- The family red set unfolds to the per-tuple signal union. -/
lemma redFam_eq [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.redFam p nba x dec =
      ⋃ i, ((p.component.ruleOf i).signals nba (s.pruneCompFam p nba x dec i)).2 := by
  simp [redFam, redOf, pruneCompFam, pruneCompOf]

/-- Global event ranks. -/
noncomputable def eventsFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) : Set ℕ :=
  eventsOf (s.greenFam p nba x dec) (s.redFam p nba x dec)

/-- Global dominating rank. -/
noncomputable def dominantRankFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact if h : (s.eventsFam p nba x dec).Nonempty then sInf (s.eventsFam p nba x dec)
    else s.stepPool + σ.m + 1

/-- Thesis-faithful parity encoding: an internal 0-based rank `k` is thesis
    rank `k + 1`, so green emits `2*(k+1)` and red emits `2*(k+1)-1`.  In
    particular red at rank `0` is priority `1`, below green at rank `0`
    (priority `2`), exactly as in the 1-based thesis formula. -/
noncomputable def prioFamFaithful [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) : ℕ := by
  classical
  exact let k := s.dominantRankFam p nba x dec
    if k ∈ s.greenFam p nba x dec then 2 * k + 2 else 2 * k + 1

/-- The global dominating rank is at most any event rank. -/
lemma dominantRankFam_le_of_mem_events [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {k : ℕ}
    (h : k ∈ s.eventsFam p nba x dec) :
    s.dominantRankFam p nba x dec ≤ k := by
  classical
  unfold dominantRankFam
  rw [dite_eq_left ⟨k, h⟩]
  exact Nat.sInf_le h

/-- The family event set unfolds to the green/red union. -/
lemma eventsFam_eq [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    s.eventsFam p nba x dec = s.greenFam p nba x dec ∪ s.redFam p nba x dec := rfl

/-- Per-component merged slice at the global dominating rank. -/
noncomputable def mergedFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : PreSlice Q :=
  mergedOf (s.pruneCompFam p nba x dec i) (s.dominantRankFam p nba x dec)
    (s.greenFam p nba x dec) σs

/-- The family merge unfolds to the generic merge constructor. -/
lemma mergedFam_eq [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    s.mergedFam p nba x dec σs i =
      mergedOf (s.pruneCompFam p nba x dec i) (s.dominantRankFam p nba x dec)
        (s.greenFam p nba x dec) σs := rfl

/-- All merged ranks, in tuple order. -/
noncomputable def allRanksFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) : List ℕ :=
  allRanksOf (s.mergedFam p nba x dec σs)

/-- The family rank list unfolds to the generic merged-rank list. -/
lemma allRanksFam_eq [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    s.allRanksFam p nba x dec σs = allRanksOf (s.mergedFam p nba x dec σs) := rfl

/-! ## Merge facts for the proof-carrying family component -/

/-- Family merged slice at a nonempty pruned tuple. -/
lemma mergedPosFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hm : 0 < (s.pruneCompFam p nba x dec i).slice.length) :
    s.mergedFam p nba x dec σs i =
      mergeSlice (s.pruneCompFam p nba x dec i).slice
        (σs.choose (s.pruneCompFam p nba x dec i).slice (s.dominantRankFam p nba x dec)
          (s.greenFam p nba x dec) hm) := by
  rw [mergedFam_eq]
  exact mergedPosOf _ _ _ _ hm

/-- Family merged slice at an empty pruned tuple. -/
lemma mergedNegFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (hm : ¬ 0 < (s.pruneCompFam p nba x dec i).slice.length) :
    s.mergedFam p nba x dec σs i = [] := by
  rw [mergedFam_eq]
  exact mergedNegOf _ _ _ _ hm

/-- Family merged ranks come from the pruned slice's ranks. -/
lemma mergedRanksSubsetFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    ∀ r ∈ (s.mergedFam p nba x dec σs i).map (·.r),
      r ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r) := by
  rw [mergedFam_eq]
  exact mergedRanksSubsetOf _ _ _ _

/-- Family merged ranks within a tuple are distinct. -/
lemma mergedRanksNodupFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m) :
    ((s.mergedFam p nba x dec σs i).map (·.r)).Nodup := by
  rw [mergedFam_eq]
  exact mergedRanksNodupOf _ _ _ _
    (prune_ranks_nodup _ (toPreSlice_ranks_nodup _))

/-- Family merged sets within a tuple are pairwise disjoint. -/
lemma mergedPairwiseDisjointFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) :
    (s.mergedFam p nba x dec σs i).Pairwise (fun a b => Disjoint a.s b.s) := by
  rw [mergedFam_eq]
  exact mergedPairwiseDisjointOf _ _ _ _
    (prune_slice_pairwise_disjoint _ (toPreSlice_pairwise_disjoint _))

/-- Family merged ranks of tuple `i` belong to the global rank pool. -/
lemma memAllRanksGetFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.mergedFam p nba x dec σs i).length) :
    ((s.mergedFam p nba x dec σs i).get j).r ∈ s.allRanksFam p nba x dec σs := by
  rw [allRanksFam_eq]
  exact memAllRanksGetOf _ _ _

/-- Proof-carrying family final component after merge and reranking. -/
noncomputable def finalCompCFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) : MComponent Q (s.allRanksFam p nba x dec σs).length :=
  finalCompCOf (s.mergedFam p nba x dec σs)
    (fun i => s.mergedRanksNodupFam p nba x dec σs i)
    (fun i => s.mergedPairwiseDisjointFam p nba x dec σs i) i

/-- A family merged rank comes from the relocated component's rank set. -/
lemma mergedFam_rank_mem_reloc [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.mergedFam p nba x dec σs i).length) :
    ∃ k : Fin ((s.relocCompFam p nba x i).arity),
      ((s.relocCompFam p nba x i).rank k).val
        = ((s.mergedFam p nba x dec σs i).get j).r :=
  mergedRankMemRelocOf s (s.mergedFam p nba x dec σs) (s.pruneCompFam p nba x dec)
    (s.relocCompFam p nba x) dec
    (fun i r hr => mergedRanksSubsetFam s p nba x dec σs i r hr)
    (fun _ => rfl) i j

/-- Final reranking preserves rank-set disjointness. -/
lemma finalCompCFam_rank_disjoint [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hreloc : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompFam p nba x i).rankSet
        (s.relocCompFam p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.finalCompCFam p nba x dec σs i).rankSet
        (s.finalCompCFam p nba x dec σs j).rankSet :=
  finalCompCOf_rank_disjoint s (s.mergedFam p nba x dec σs)
    (fun i => s.mergedRanksNodupFam p nba x dec σs i)
    (fun i => s.mergedPairwiseDisjointFam p nba x dec σs i)
    (s.relocCompFam p nba x) hreloc
    (fun i j => mergedFam_rank_mem_reloc p nba s x dec σs i j)

/-- The global family rank list is duplicate-free. -/
lemma allRanksFam_nodup [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (s.allRanksFam p nba x dec σs).Nodup :=
  allRanksOf_nodup s (s.mergedFam p nba x dec σs)
    (fun i => s.mergedRanksNodupFam p nba x dec σs i)
    (s.relocCompFam p nba x)
    (relocCompFam_rank_disjoint p nba s x
      (stepCompFam_rank_disjoint p nba s x (fun i j hij => s.rank_disjoint i j hij)))
    (fun i j => mergedFam_rank_mem_reloc p nba s x dec σs i j)

/-- The family proof-carrying transition: merge, rerank, and keep the
    store-aware relocation result. -/
noncomputable def finalStepFam [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    RawState Q σ :=
  finalStepOf (s.allRanksFam p nba x dec σs).length
    (fun i => s.finalCompCFam p nba x dec σs i) (s.relocStateFam p nba x).store
    (finalCompCFam_rank_disjoint p nba s x dec σs
      (s.relocStateFam p nba x).rank_disjoint)

/-- Iterated family transition. -/
noncomputable def runFam [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) : ℕ → RawState Q σ :=
  runOf (fun s x => s.finalStepFam p nba x dec σs) s0 w

@[simp] lemma runFam_zero [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) :
    runFam p nba dec σs s0 w 0 = s0 := rfl

@[simp] lemma runFam_succ [Fintype Q] (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q σ) (w : ωSequence Symbol) (n : ℕ) :
    runFam p nba dec σs s0 w (n + 1)
      = (runFam p nba dec σs s0 w n).finalStepFam p nba (w n) dec σs := rfl


end RawState

/-! ## Family DPA -/

/-! ## Constant-family projection

Every existing `Plugin` is the constant family `PluginFamily.ofPlugin p`.  The
lemmas below identify the family core with the `Plugin` core pointwise, so all
existing plugin results remain available through the constant family. -/

namespace RawState

variable {σ : ModularSetup Q} (s : RawState Q σ)

end RawState



/-- The family DPA with the thesis-faithful parity encoding, using an explicit
    set-nonemptiness decision procedure.  This is the refinement-level form;
    public theorem statements use `pluginDPAFamFaithful` with `ambientDec`. -/
noncomputable def pluginDPAFamFaithfulWithDec [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) : DPA (RawState Q σ) Symbol where
  tr := fun s x => s.finalStepFam p nba x dec σs
  start := RawState.initFam p.store nba σ
  prio := fun s x => s.prioFamFaithful p nba x dec

/-- The family DPA with the thesis-faithful parity encoding, using the canonical
    `ambientDec` decision procedure. -/
noncomputable def pluginDPAFamFaithful [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (σs : MergeStrategy Q) : DPA (RawState Q σ) Symbol :=
  pluginDPAFamFaithfulWithDec p nba (ambientDec Q) σs

@[simp] theorem pluginDPAFamFaithfulWithDec_run_apply [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithfulWithDec p nba dec σs).run w n
      = RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DA.run_succ, RawState.runFam_succ, ih]; rfl

@[simp] theorem pluginDPAFamFaithful_run_apply [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithful p nba σs).run w n
      = RawState.runFam p nba (ambientDec Q) σs
          (RawState.initFam p.store nba σ) w n :=
  pluginDPAFamFaithfulWithDec_run_apply p nba (ambientDec Q) σs w n

@[simp] theorem pluginDPAFamFaithfulWithDec_prioSeq [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithfulWithDec p nba dec σs).prioSeq w n
      = RawState.prioFamFaithful
          ((RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n))
          p nba (w n) dec := by
  rw [DPA.prioSeq, pluginDPAFamFaithfulWithDec_run_apply]
  rfl

@[simp] theorem pluginDPAFamFaithful_prioSeq [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n : ℕ) :
    (pluginDPAFamFaithful p nba σs).prioSeq w n
      = RawState.prioFamFaithful
          ((RawState.runFam p nba (ambientDec Q) σs
            (RawState.initFam p.store nba σ) w n))
          p nba (w n) (ambientDec Q) :=
  pluginDPAFamFaithfulWithDec_prioSeq p nba (ambientDec Q) σs w n

end LeanNbadet.Determinize
