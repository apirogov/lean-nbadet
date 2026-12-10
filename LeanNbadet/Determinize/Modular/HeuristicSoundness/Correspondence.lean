/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicSoundness.Core

/-!
# Executable strategy correspondence

The second half of the heuristic soundness development: the executable step/
run/strategy correspondence and the kind-generic DPA bridge.  The rule kinds,
`FamStateE`, and the executable mirror definitions are in
`HeuristicSoundness/Core.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] {σ : SetupE Q}

namespace FamStateE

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
    simp only [RawState.stepCompFam, RawState.stepCompOf, hrule, standardComponentRule]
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
    simp only [RawState.stepCompFam, RawState.stepCompOf, hrule]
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
    simp only [RawState.stepCompFam, RawState.stepCompOf, hrule, acceptingBreakpointComponentRule]
  rw [hstepEq]
  exact stdStepSlice_corr δ hδ (sAbs.comps i) (s.comps i) (hcorr.comps i) F hF x hle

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
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq]
  unfold FamStateE.allRanksStrategy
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
  simp only [RawState.finalStepFam, RawState.finalStepOf, FamStateE.transitionStrategy,
    FamStateE.stepPool, FamStateE.totalArity, SetupE.toSetup_m]
  have hAlen : (sAbs.allRanksFam p nba x dec σsAbs).length =
      (s.allRanksStrategy kinds (fun q x => δ q x) F σsE x).length := by
    rw [hranks]
  simp only [hAlen]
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
      simp only [RawState.stepCompFam, RawState.stepCompOf, hrule, breakpointComponentRule]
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
  simpa [FamStateE.wi, RawState.WiFam, RawState.WiOf] using h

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
    simp [RawState.stepStoreFam, RawState.stepStoreOf, kindFamily_store, backgroundStoreRule]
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
  simpa [FamStateE.snew, RawState.SnewFam, RawState.SnewOf] using h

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
    simp [RawState.stepStoreFam, RawState.stepStoreOf, kindFamily_store, backgroundStoreRule]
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


end FamStateE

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

end FamStateE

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
  unfold RawState.relocStateFam RawState.relocStoreOf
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
  unfold RawState.relocCompFam RawState.relocCompOf RawState.relocCompStoreOf
  rw [hrule]
  exact breakpointRelocateStoreQtOfEmpty (s.stepCompFam p nba x i)
    (s.WiFam p nba x i) (s.SnewFam p nba x i) (s.stepStoreFam p nba x)
    (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam, RawState.SnewOf]
      refine Set.disjoint_left.mpr ?_
      intro q hq hq'
      exact hq.2 hq')
    hQt

/-! ## Status of the deterministic rule

No counterexample to `deterministicComponentRule` on deterministic SCCs was
found by search (exhaustive for two-state NBAs, random for up to four-state
NBAs; two letters; periodic words of period at most four; rejecting states in
one ranked standard buffer tuple).  The abstract rank-lineage obligation is
resolved by the fixed-tracked-set/König transfer in
`Modular/HeuristicComposition/Generic/DetTransfer.lean`.

The production executable bridge is the kind-generic strategy layer:
`kindFamily`, `transitionStrategy_corr_kindFamily`,
`runStrategy_corr_kindFamily`, and `runStrategyPrio_corr_kindFamily`.  The
legacy empty-store det/std transition and whole-run correspondence
(`detTransition_corr_auto`, `stdTransition_corr_auto`, `detRun_corr`,
`stdRun_corr`, `detRunPrio_corr`, `stdRunPrio_corr`) moved with the regression
DPAs and breakpoint witnesses to `LeanNbadetTests/LegacyBreakpoint.lean`.

The abstract release mechanism is proved unconditionally in this module
(`breakpointRelocateStoreQtOfEmpty`, `relocStateFamStoreOfEmptyStore`); the
sound accepting-breakpoint rule is handled by the kind-generic executable
bridge.
-/

end LeanNbadet.Determinize
