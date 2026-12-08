/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicSoundness

/-!
# Legacy empty-store family transitions and breakpoint witnesses

`Modular/HeuristicSoundness.lean` ships the production
`familyDPAEFaithfulStrategy` bridge built on `FamStateE.transitionStrategy`.
The store-discarding `FamStateE.transition`, `run`, and `prioSeq` machine, its
`legacyFamilyDPAE` wrappers, the det/std empty-store transition, relocation,
prune/priority and run correspondence, and the two breakpoint counterexamples
are regression material; they live here so the shipped library exposes only
the background-store machine.

The witnesses remain kernel-checked.  The first shows that the legacy
breakpoint rule over-approximates on a non-rejecting, not all-accepting SCC.
The second shows that the packaged `emptyStoreRule` releases deferred states
without stepping them.  Neither is a counterexample to the abstract
`pluginDPAFam`/`RawState.finalStepFam`, which uses the stepped background store.
-/

@[expose] public section

namespace LeanNbadet.Determinize.FamStateE

open Set Cslib Automata Filter
open LeanNbadet
open LeanNbadet.Determinize
open LeanNbadet.Determinize.Exec

variable {Q Symbol : Type*} [DecidableEq Q] [Fintype Q] {σ : SetupE Q}

/-- Alias for the faithful executable priority, retained for the legacy
family DPA. -/
abbrev prio (s : FamStateE Q σ) (kinds : Fin σ.m → RuleKind)
    (δ : Q → Symbol → Finset Q) (F : Finset Q) (x : Symbol) : ℕ :=
  s.prioFaithful kinds δ F x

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
  simp only [RawState.relocCompFam, RawState.relocCompOf, RawState.relocCompStoreOf,
    allStdPlugin_ruleOf,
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
      unfold RawState.SnewFam RawState.SnewOf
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
  simp only [RawState.relocCompFam, RawState.relocCompOf, RawState.relocCompStoreOf,
    allDetPlugin_ruleOf,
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
      unfold RawState.SnewFam RawState.SnewOf
      apply Set.disjoint_left.mpr
      intro q hq hq'
      exact hq.2 hq')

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

/-- The executable merged rank pool equals the abstract pooled rank list for a
    plugin family. -/
private lemma allRanks_corr_of_plugin {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (p : PluginFamily Q Symbol σ.toSetup)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmerged : ∀ i : Fin σ.m,
      (s.merged kinds (fun q x => δ q x) F i x).map toPre =
        sAbs.mergedFam p nba x dec (identityMergeStrategy Q) i) :
    s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam p nba x dec (identityMergeStrategy Q) := by
  classical
  rw [RawState.allRanksFam_eq, RawState.allRanksOf_eq]
  unfold FamStateE.allRanks
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  have hm := hmerged i
  have hr := congrArg (List.map PreEntry.r) hm
  have hcomp : (PreEntry.r ∘ toPre) = (fun e : EEntry Q => e.r) := by
    funext e
    rfl
  simpa only [List.map_map, hcomp] using hr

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
        (identityMergeStrategy Q) :=
  allRanks_corr_of_plugin δ (allDetPlugin (Symbol := Symbol) σ) s sAbs F kinds x dec
    (fun i => mergedIdentity_map_eq δ s sAbs F kinds i x dec (hreloc i))

/-- The final reranked executable slice corresponds to the abstract final
    component for a plugin family. -/
private lemma finalComp_corr_of_plugin {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (p : PluginFamily Q Symbol σ.toSetup)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (i : Fin σ.m) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmerged : (s.merged kinds (fun q x => δ q x) F i x).map toPre =
      sAbs.mergedFam p nba x dec (identityMergeStrategy Q) i)
    (hranks : s.allRanks kinds (fun q x => δ q x) F x =
      sAbs.allRanksFam p nba x dec (identityMergeStrategy Q)) :
    SliceCorr (sAbs.finalCompCFam p nba x dec
      (identityMergeStrategy Q) i)
      ((s.merged kinds (fun q x => δ q x) F i x).map fun e =>
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) := by
  classical
  let pm := s.merged kinds (fun q x => δ q x) F i x
  let pa := sAbs.mergedFam (p) nba x dec
    (identityMergeStrategy Q) i
  let pf : ESlice Q := pm.map fun e =>
    (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)
  change SliceCorr (sAbs.finalCompCFam (p) nba x dec
    (identityMergeStrategy Q) i) pf
  have hmerged' : pm.map toPre = pa := by simpa [pm, pa] using hmerged
  have hlenpa : pa.length = pm.length := by
    simpa only [List.length_map] using (congrArg List.length hmerged').symm
  have hlen : (sAbs.finalCompCFam (p) nba x dec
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
        (sAbs.finalCompCFam (p) nba x dec
          (identityMergeStrategy Q) i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hset : (↑(pm.get jp).s : Set Q) = (pa.get jpa).s := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.s hget
    change (↑(pf.get j).s : Set Q) = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change (↑(pm.get jp).s : Set Q) =
      ((sAbs.finalCompCFam (p) nba x dec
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
        (sAbs.finalCompCFam (p) nba x dec
          (identityMergeStrategy Q) i).arity) = jpa := Fin.ext rfl
    have hget := getElem_toPre_of_map_eq hmerged' hjp hjpa
    have hraw : (pm.get jp).r = (pa.get jpa).r := by
      simpa [toPre, pm, pa, jp, jpa] using congrArg PreEntry.r hget
    change (pf.get j).r = _
    rw [hidx]
    simp only [pf, List.get_eq_getElem, List.getElem_map]
    change rankShift (s.allRanks kinds (fun q x => δ q x) F x) (pm.get jp).r =
      ((sAbs.finalCompCFam (p) nba x dec
        (identityMergeStrategy Q) i).rank jpa).val
    change rankShift (s.allRanks kinds (fun q x => δ q x) F x) (pm.get jp).r =
      rankShift (sAbs.allRanksFam (p) nba x dec
        (identityMergeStrategy Q)) (pa.get jpa).r
    rw [hranks, hraw]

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
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) :=
  finalComp_corr_of_plugin δ (allDetPlugin (Symbol := Symbol) σ) s sAbs F kinds i x dec
    hmerged hranks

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
  simp only [RawState.finalStepFam, RawState.finalStepOf, FamStateE.transition,
    FamStateE.stepPool,
    FamStateE.totalArity, SetupE.toSetup_m]
  have hAlen : (sAbs.allRanksFam (allDetPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q)).length =
      (s.allRanks kinds (fun q x => δ q x) F x).length := by
    rw [hranks]
  simp only [hAlen]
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
        (identityMergeStrategy Q) :=
  allRanks_corr_of_plugin δ (allStdPlugin (Symbol := Symbol) σ) s sAbs F kinds x dec
    (fun i => mergedIdentity_map_eq_std δ s sAbs F kinds i x dec (hreloc i))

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
        (⟨e.s, rankShift (s.allRanks kinds (fun q x => δ q x) F x) e.r⟩ : EEntry Q)) :=
  finalComp_corr_of_plugin δ (allStdPlugin (Symbol := Symbol) σ) s sAbs F kinds i x dec
    hmerged hranks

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
  simp only [RawState.finalStepFam, RawState.finalStepOf, FamStateE.transition,
    FamStateE.stepPool,
    FamStateE.totalArity, SetupE.toSetup_m]
  have hAlen : (sAbs.allRanksFam (allStdPlugin (Symbol := Symbol) σ) nba x dec
      (identityMergeStrategy Q)).length =
      (s.allRanks kinds (fun q x => δ q x) F x).length := by
    rw [hranks]
  simp only [hAlen]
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

/-- Executable red ranks agree with the abstract all-deterministic red set. -/
private theorem red_corr_of_plugin {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (p : PluginFamily Q Symbol σ.toSetup)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam p nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x))
    (hsig : ∀ i : Fin σ.m,
      ((p.component.ruleOf i).signals nba
        (sAbs.pruneCompFam p nba x dec i)).2 =
      (LeanNbadet.Determinize.prune
        (sAbs.relocCompFam p nba x i).toPreSlice (dec := dec)).red) :
    {r : ℕ | r ∈ s.red kinds (fun q x => δ q x) F x} =
      sAbs.redFam p nba x dec := by
  classical
  ext r
  simp only [FamStateE.red, List.mem_flatten, List.mem_ofFn, RawState.redFam_eq,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hr⟩
    refine ⟨i, ?_⟩
    have hmap : (s.reloc kinds (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam p nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hred : {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        ((p.component.ruleOf i).signals nba
          (sAbs.pruneCompFam p nba x dec i)).2 := by
      have h := congrArg PruneResult.red (prune_bridge dec
        (s.reloc kinds (fun q x => δ q x) F i x))
      rw [hmap] at h
      exact h.trans (hsig i).symm
    exact hred ▸ hr
  · rintro ⟨i, hr⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    have hmap : (s.reloc kinds (fun q x => δ q x) F i x).map toPre =
        (sAbs.relocCompFam p nba x i).toPreSlice :=
      map_toPre_eq _ _ (hreloc i)
    have hred : {r : ℕ | r ∈ (pruneE
        (s.reloc kinds (fun q x => δ q x) F i x)).red} =
        ((p.component.ruleOf i).signals nba
          (sAbs.pruneCompFam p nba x dec i)).2 := by
      have h := congrArg PruneResult.red (prune_bridge dec
        (s.reloc kinds (fun q x => δ q x) F i x))
      rw [hmap] at h
      exact h.trans (hsig i).symm
    rw [← hred] at hr
    exact hr
/-- Executable red ranks agree with the abstract all-deterministic red set. -/
lemma red_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allDetPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.red kinds (fun q x => δ q x) F x} =
      sAbs.redFam (allDetPlugin (Symbol := Symbol) σ) nba x dec :=
  red_corr_of_plugin δ (allDetPlugin (Symbol := Symbol) σ) s sAbs F kinds x dec hreloc
    (fun _ => rfl)

/-- Executable red ranks agree with the abstract all-standard red set. -/
lemma red_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup)
    (F : Finset Q) (kinds : Fin σ.m → RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc kinds (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.red kinds (fun q x => δ q x) F x} =
      sAbs.redFam (allStdPlugin (Symbol := Symbol) σ) nba x dec :=
  red_corr_of_plugin δ (allStdPlugin (Symbol := Symbol) σ) s sAbs F kinds x dec hreloc
    (fun _ => rfl)

/-- Executable events equal the abstract event set for a constant rule kind. -/
private lemma events_corr_of_plugin {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (p : PluginFamily Q Symbol σ.toSetup)
    (kind : RuleKind) (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x} = sAbs.greenFam p nba x dec)
    (hred : {r : ℕ | r ∈ s.red (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x} = sAbs.redFam p nba x dec) :
    {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x} = sAbs.eventsFam p nba x dec := by
  ext r
  simp only [FamStateE.events, List.mem_append, RawState.eventsFam_eq, Set.mem_union,
    Set.mem_ofPred_eq]
  rw [show (r ∈ s.green (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x) ↔
      r ∈ sAbs.greenFam (p) nba x dec from
    Set.ext_iff.mp hgreen r]
  rw [show (r ∈ s.red (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x) ↔
      r ∈ sAbs.redFam (p) nba x dec from
    Set.ext_iff.mp hred r]

/-- Executable events equal the abstract event set. -/
lemma events_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec)
    (hred : {r : ℕ | r ∈ s.red (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.redFam (allDetPlugin (Symbol := Symbol) σ) nba x dec) :
    {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allDetPlugin (Symbol := Symbol) σ) nba x dec :=
  events_corr_of_plugin δ (allDetPlugin (Symbol := Symbol) σ) RuleKind.deterministicRule
    s sAbs F x dec hgreen hred

/-- Executable and abstract dominating ranks agree for a constant rule kind. -/
private lemma mK_corr_of_plugin {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (p : PluginFamily Q Symbol σ.toSetup)
    (kind : RuleKind) (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstepPool : s.stepPool = sAbs.stepPool)
    (hevents : {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x} = sAbs.eventsFam p nba x dec) :
    s.mK (fun _ : Fin σ.m => kind) (fun q x => δ q x) F x =
      sAbs.mKFam p nba x dec := by
  classical
  unfold FamStateE.mK RawState.mKFam
  by_cases h : s.events (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x = []
  · have hset : ¬ (sAbs.eventsFam (p) nba x dec).Nonempty := by
      intro hc
      obtain ⟨r, hr⟩ := hc
      have : r ∈ s.events (fun _ : Fin σ.m => kind)
          (fun q x => δ q x) F x := (Set.ext_iff.mp hevents r).mpr hr
      rw [h] at this
      simp at this
    rw [dite_eq_right hset, h]
    simp [List.minD, hstepPool, SetupE.toSetup_m]
  · have hset : (sAbs.eventsFam (p) nba x dec).Nonempty := by
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨r, (Set.ext_iff.mp hevents r).mp hr⟩
    rw [dite_eq_left hset, minD_eq_sInf_of_ne_nil h]
    rw [hevents]

/-- Executable and abstract dominating ranks agree for corresponding states. -/
lemma mK_corr {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstepPool : s.stepPool = sAbs.stepPool)
    (hevents : {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.deterministicRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allDetPlugin (Symbol := Symbol) σ) nba x dec) :
    s.mK (fun _ : Fin σ.m => RuleKind.deterministicRule) (fun q x => δ q x) F x =
      sAbs.mKFam (allDetPlugin (Symbol := Symbol) σ) nba x dec :=
  mK_corr_of_plugin δ (allDetPlugin (Symbol := Symbol) σ) RuleKind.deterministicRule
    s sAbs F x dec hstepPool hevents

/-- Executable faithful priority equals the abstract faithful priority for a
    constant rule kind. -/
lemma prioFaithful_corr_of_plugin {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (p : PluginFamily Q Symbol σ.toSetup)
    (kind : RuleKind) (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hmK : s.mK (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x = sAbs.mKFam p nba x dec)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x} = sAbs.greenFam p nba x dec) :
    s.prioFaithful (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x =
      sAbs.prioFamFaithful p nba x dec := by
  unfold FamStateE.prioFaithful RawState.prioFamFaithful
  dsimp only
  rw [hmK]
  let k := sAbs.mKFam (p) nba x dec
  by_cases hg : k ∈ s.green (fun _ : Fin σ.m => kind)
      (fun q x => δ q x) F x
  · have hg' : k ∈ sAbs.greenFam (p) nba x dec :=
      (Set.ext_iff.mp hgreen k).mp hg
    simp [k, hg, hg']
  · have hg' : k ∉ sAbs.greenFam (p) nba x dec := by
      intro h
      exact hg ((Set.ext_iff.mp hgreen k).mpr h)
    simp [k, hg, hg']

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
      sAbs.prioFamFaithful (allStdPlugin (Symbol := Symbol) σ) nba x dec :=
  prioFaithful_corr_of_plugin δ (allStdPlugin (Symbol := Symbol) σ)
    RuleKind.standardRule s sAbs F x dec hmK hgreen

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
      sAbs.prioFamFaithful (allDetPlugin (Symbol := Symbol) σ) nba x dec :=
  prioFaithful_corr_of_plugin δ (allDetPlugin (Symbol := Symbol) σ)
    RuleKind.deterministicRule s sAbs F x dec hmK hgreen

/-- Executable standard events equal the abstract event set. -/
lemma events_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hgreen : {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec)
    (hred : {r : ℕ | r ∈ s.red (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.redFam (allStdPlugin (Symbol := Symbol) σ) nba x dec) :
    {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allStdPlugin (Symbol := Symbol) σ) nba x dec :=
  events_corr_of_plugin δ (allStdPlugin (Symbol := Symbol) σ) RuleKind.standardRule
    s sAbs F x dec hgreen hred

/-- Executable and abstract standard dominating ranks agree for corresponding states. -/
lemma mK_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hstepPool : s.stepPool = sAbs.stepPool)
    (hevents : {r : ℕ | r ∈ s.events (fun _ : Fin σ.m => RuleKind.standardRule)
      (fun q x => δ q x) F x} = sAbs.eventsFam (allStdPlugin (Symbol := Symbol) σ) nba x dec) :
    s.mK (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F x =
      sAbs.mKFam (allStdPlugin (Symbol := Symbol) σ) nba x dec :=
  mK_corr_of_plugin δ (allStdPlugin (Symbol := Symbol) σ) RuleKind.standardRule
    s sAbs F x dec hstepPool hevents

/-- Green-rank correspondence for a constant rule kind and any plugin family
    whose component rules realize that kind. -/
private lemma green_corr_of_const {nba : NA.Buchi Q Symbol}
    (δ : Q → Symbol → Finset Q) (s : FamStateE Q σ)
    (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (p : PluginFamily Q Symbol σ.toSetup) (kind : RuleKind) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i =
        match kind with
        | .standardRule => standardComponentRule
        | .deterministicRule => deterministicComponentRule
        | .legacyBreakpointRule => breakpointComponentRule
        | .acceptingBreakpointRule =>
            acceptingBreakpointComponentRule (σ.toSetup.prt i))
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam p nba x i) (s.reloc (fun _ => kind) δ F i x)) :
    {r : ℕ | r ∈ s.green (fun _ => kind) δ F x} = sAbs.greenFam p nba x dec := by
  classical
  cases kind with
  | standardRule =>
    ext r
    simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam_eq,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hr⟩
      refine ⟨i, ?_⟩
      rw [← greenSet_std_corr δ s sAbs p F (fun _ => RuleKind.standardRule) i x dec
        (hreloc i) (hrule i)]
      exact hr
    · rintro ⟨i, hr⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      rw [← greenSet_std_corr δ s sAbs p F (fun _ => RuleKind.standardRule) i x dec
        (hreloc i) (hrule i)] at hr
      exact hr
  | deterministicRule =>
    ext r
    simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam_eq,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hr⟩
      refine ⟨i, ?_⟩
      rw [← greenSet_det_corr δ s sAbs p F hF (fun _ => RuleKind.deterministicRule) i x dec
        (hreloc i) (hrule i)]
      exact hr
    · rintro ⟨i, hr⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      rw [← greenSet_det_corr δ s sAbs p F hF (fun _ => RuleKind.deterministicRule) i x dec
        (hreloc i) (hrule i)] at hr
      exact hr
  | legacyBreakpointRule =>
    ext r
    simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam_eq,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hr⟩
      refine ⟨i, ?_⟩
      rw [← greenSet_breakpoint_corr δ s sAbs p F (fun _ => RuleKind.legacyBreakpointRule)
        i x dec (hreloc i) (hrule i)]
      exact hr
    · rintro ⟨i, hr⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      rw [← greenSet_breakpoint_corr δ s sAbs p F (fun _ => RuleKind.legacyBreakpointRule)
        i x dec (hreloc i) (hrule i)] at hr
      exact hr
  | acceptingBreakpointRule =>
    ext r
    simp only [FamStateE.green, List.mem_flatten, List.mem_ofFn, RawState.greenFam_eq,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hr⟩
      refine ⟨i, ?_⟩
      rw [← greenSet_acc_corr δ s sAbs p F hF (fun _ => RuleKind.acceptingBreakpointRule)
        i x (σ.toSetup.prt i) dec (hreloc i) (hrule i)]
      exact hr
    · rintro ⟨i, hr⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      rw [← greenSet_acc_corr δ s sAbs p F hF (fun _ => RuleKind.acceptingBreakpointRule)
        i x (σ.toSetup.prt i) dec (hreloc i) (hrule i)] at hr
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
      sAbs.greenFam (allDetPlugin (Symbol := Symbol) σ) nba x dec :=
  green_corr_of_const δ s sAbs F hF (allDetPlugin (Symbol := Symbol) σ)
    RuleKind.deterministicRule x dec (fun _ => rfl) hreloc

/-- Executable standard green ranks agree with the abstract green set. -/
lemma green_corr_std {nba : NA.Buchi Q Symbol} (δ : Q → Symbol → Finset Q)
    (s : FamStateE Q σ) (sAbs : RawState Q σ.toSetup) (F : Finset Q)
    (hF : (↑F : Set Q) = nba.accept)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (hreloc : ∀ i : Fin σ.m,
      SliceCorr (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
        (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule) (fun q x => δ q x) F i x)) :
    {r : ℕ | r ∈ s.green (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F x} =
      sAbs.greenFam (allStdPlugin (Symbol := Symbol) σ) nba x dec :=
  green_corr_of_const δ s sAbs F hF (allStdPlugin (Symbol := Symbol) σ)
    RuleKind.standardRule x dec (fun _ => rfl) hreloc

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
    simpa [FamStateE.wi, RawState.WiFam, RawState.WiOf] using h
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
    simpa [FamStateE.snew, RawState.SnewFam, RawState.SnewOf] using h
  exact detTransition_corr (fun q x => δ q x) s sAbs hcorr F kinds x dec hdet
    hstep hwi hsnew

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
    simpa [FamStateE.wi, RawState.WiFam, RawState.WiOf] using h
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
    simpa [FamStateE.snew, RawState.SnewFam, RawState.SnewOf] using h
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
    simpa [FamStateE.wi, RawState.WiFam, RawState.WiOf] using h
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
    simpa [FamStateE.snew, RawState.SnewFam, RawState.SnewOf] using h
  exact stdTransition_corr (fun q x => δ q x) s sAbs hcorr F kinds x dec hstd
    hstep hwi hsnew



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
    simpa [FamStateE.wi, RawState.WiFam, RawState.WiOf] using h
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
    simpa [FamStateE.snew, RawState.SnewFam, RawState.SnewOf] using h
  have hreloc : ∀ i, SliceCorr
      (sAbs.relocCompFam (allStdPlugin (Symbol := Symbol) σ) nba x i)
      (s.reloc (fun _ : Fin σ.m => RuleKind.standardRule)
        (fun q x => δ q x) F i x) :=
    fun i => stdReloc_corr δ s sAbs hcorr F
      (fun _ : Fin σ.m => RuleKind.standardRule) i x rfl (hstep i) (hwi i) (hsnew i)
  have hgreen := green_corr_std (fun q x => δ q x) s sAbs F hF x dec hreloc
  have hred := red_corr_std (fun q x => δ q x) s sAbs F
    (fun _ : Fin σ.m => RuleKind.standardRule) x dec hreloc
  have hev := events_corr_std (fun q x => δ q x) s sAbs F x dec hgreen hred
  have hmK := mK_corr_std (fun q x => δ q x) s sAbs F x dec
    (by simpa [FamStateE.stepPool, RawState.stepPool] using hcorr.stepPool_eq.symm) hev
  exact prioFaithful_corr_std (fun q x => δ q x) s sAbs F x dec hmK hgreen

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


end LeanNbadet.Determinize.FamStateE

namespace LeanNbadetTests.LegacyBreakpoint

open Set Cslib Automata Filter
open LeanNbadet
open LeanNbadet.Determinize
open LeanNbadet.Determinize.Exec
open FamStateE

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
theorem legacyFamilyDPAEFaithful_prioSeq_eq {Q Symbol : Type*}
    [DecidableEq Q] [Fintype Q] {nba : NA.Buchi Q Symbol}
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
theorem legacyFamilyDPAEFaithful_prioSeq_eq_std {Q Symbol : Type*}
    [DecidableEq Q] [Fintype Q] {nba : NA.Buchi Q Symbol}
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


end LeanNbadetTests.LegacyBreakpoint
