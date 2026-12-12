/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.FamilyBounds
public import LeanNbadet.Determinize.Modular.Admissibility
public import LeanNbadet.Determinize.Modular.DeterministicSCC

/-!
# Generic thesis heuristic family: interface

This file is the setup-generic version of the per-SCC heuristic composition
interface.  It is parameterized by bundled `HeuristicData`: an SCC-preserving
setup and an admissible plugin family.  The local abbreviations `extSetup`,
`heuristicFamily`, `hSCC`, and `hadm` expose that data without repeating the
bundle in every declaration.

The concrete canonical instance (`extSetup nba`, `heuristicFamily nba`) is
provided in `Modular.lean` through `AdmissibleLanguage`.  This file contains the
generic interface only; there is no hidden choice of partition or merge
strategy.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*}


/-- Bundled data for the setup-generic heuristic theorem at a fixed NBA:
an SCC-preserving setup and an admissible plugin family. -/
class HeuristicData (Q Symbol : Type*) (nba : NA.Buchi Q Symbol) where
  /-- The fixed setup. -/
  σ : ModularSetup Q
  /-- The fixed plugin family. -/
  p : PluginFamily Q Symbol σ
  /-- The setup is SCC-preserving. -/
  scc : SCCPreserving nba σ
  /-- The family is admissible. -/
  adm : AdmissibleFamily nba σ p

/-- The fixed setup, with the `nba` argument retained for existing call sites. -/
abbrev extSetup (nba : NA.Buchi Q Symbol) [c : HeuristicData Q Symbol nba] :
    ModularSetup Q := c.σ

/-- The fixed plugin family, with the `nba` argument retained. -/
abbrev heuristicFamily (nba : NA.Buchi Q Symbol) [c : HeuristicData Q Symbol nba] :
    PluginFamily Q Symbol c.σ := c.p

/-- The fixed SCC-preservation proof. -/
abbrev hSCC (nba : NA.Buchi Q Symbol) [c : HeuristicData Q Symbol nba] :
    SCCPreserving nba c.σ := c.scc

/-- The fixed admissibility proof. -/
abbrev hadm (nba : NA.Buchi Q Symbol) [c : HeuristicData Q Symbol nba] :
    AdmissibleFamily nba c.σ c.p := c.adm

variable {Q Symbol : Type*}


/-- Store of an admissible family. -/
@[simp] lemma admissibleStore (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba] :
    (heuristicFamily nba).store = backgroundStoreRule (Set.univ : Set Q) :=
  (hadm nba).store

/-- Rule cases of an admissible family, in the canonical dispatch order. -/
lemma admissibleRuleCases (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba] (i : Fin (extSetup nba).m) :
    (heuristicFamily nba).component.ruleOf i = standardComponentRule ∨
      (heuristicFamily nba).component.ruleOf i = deterministicComponentRule ∨
      ((extSetup nba).prt i ⊆ nba.accept ∧
        (heuristicFamily nba).component.ruleOf i
          = acceptingBreakpointComponentRule ((extSetup nba).prt i)) := by
  rcases (hadm nba).ruleCases i with hstd | ⟨hdet, _hD⟩ | ⟨hbrk, hacc⟩
  · exact Or.inl hstd
  · exact Or.inr (Or.inl hdet)
  · exact Or.inr (Or.inr ⟨hacc, hbrk⟩)

/-- The heuristic family has bounded observable signal ranks. -/
lemma heuristicSignalsBounded [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba] :
    SignalsBounded (heuristicFamily nba) nba :=
  signalsBoundedOfAdmissible nba (hadm nba)

/-- The heuristic family's run has a smallest infinitely-often event with an
explicit finite bound. -/
lemma heuristicExistsMKFamEvent [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∃ k : ℕ, k < 2 * (extSetup nba).m * max 1 (Fintype.card Q)
        + (extSetup nba).m + 2 ∧
      (∀ᶠ n in Filter.atTop,
        k ≤ (RawState.runFam (heuristicFamily nba) nba dec σs
          (RawState.initFam (heuristicFamily nba).store nba
            (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec) ∧
      (∃ᶠ n in Filter.atTop,
        (RawState.runFam (heuristicFamily nba) nba dec σs
          (RawState.initFam (heuristicFamily nba).store nba
            (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec = k) :=
  existsMKFamEventOfAdmissible nba (hadm nba) dec σs w

/-- **Terminal-regime reduction for the heuristic family.** -/
lemma heuristicTailSoundFamOfEventGreen [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N : ℕ)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in Filter.atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps i).Qt)
    (k : ℕ)
    (hdom : ∀ᶠ n in Filter.atTop,
      k ≤ (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec)
    (hhits : ∃ᶠ n in Filter.atTop,
      (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec = k)
    (hgreen : ∀ᶠ n in Filter.atTop,
      (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).mKFam (heuristicFamily nba) nba (w n) dec = k →
      k ∈ (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba
          (extSetup nba)) w n).greenFam (heuristicFamily nba) nba (w n) dec) :
    TailSoundFam (heuristicFamily nba) nba dec σs w i N :=
  tailSoundFamOfEventGreen (heuristicFamily nba) nba dec σs w i N hstart hrun hinf
    htrack k hdom hhits hgreen

lemma heuristicRelocCompQtOfMemCompOfMemPrt (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q')
    (hprt : q' ∈ (extSetup nba).prt i) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).Qt := by
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨hacc, hbrk⟩
  · exact RawState.relocCompFamQtOfMemCompOfMemPrtOfStandard
      (heuristicFamily nba) nba s x i hstd hq htr hprt
  · exact relocCompFamQtOfMemCompOfMemPrtOfDeterministic
      (heuristicFamily nba) nba s x i hdet hq htr hprt
  · exact RawState.relocCompFamQtOfMemCompOfMemPrt
      (heuristicFamily nba) nba s ((extSetup nba).prt i) x i hbrk hq htr hprt


lemma heuristicMemStoreOfDeferred (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q : Q} (h : q ∈ (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.1) :
    q ∈ (s.relocStateFam (heuristicFamily nba) nba x).store := by
  unfold RawState.relocStateFam
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)

lemma heuristicRelocCompOfReleased (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    {q : Q} (h : q ∈ ⋃ i, (s.relocCompStoreFam (heuristicFamily nba) nba x i).2.2) :
    ∃ j : Fin (extSetup nba).m,
      q ∈ (s.relocCompFam (heuristicFamily nba) nba x j).Qt :=
  relocCompOfReleasedOfAdmissible nba (hadm nba) s x h


lemma heuristicStepCompOfMemComp (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    {q q' : Q} (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') :
    q' ∈ (s.stepCompFam (heuristicFamily nba) nba x i).Qt :=
  stepCompFamQtOfMemCompOfAdmissible nba (hadm nba) s x i hq htr


lemma heuristicSnewRelocOrStore (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    {q : Q} (hnew : q ∈ s.SnewFam (heuristicFamily nba) nba x j) :
    q ∈ (s.relocCompFam (heuristicFamily nba) nba x j).Qt ∨
      q ∈ (s.relocStateFam (heuristicFamily nba) nba x).store :=
  snewRelocOrStoreOfAdmissible nba (hadm nba) s x j hnew


lemma heuristicRelocCompOfMemStepOfMemPrt (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    {q' : Q} (hj : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt)
    (hprt : q' ∈ (extSetup nba).prt j) :
    q' ∈ (s.relocCompFam (heuristicFamily nba) nba x j).Qt := by
  rcases admissibleRuleCases nba j with hstd | hdet | ⟨hacc, hbrk⟩
  · rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x j)
      (s.WiFam (heuristicFamily nba) nba x j) (s.SnewFam (heuristicFamily nba) nba x j)
      (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
    exact Or.inl ⟨hj, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam_eq, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam (heuristicFamily nba) nba x j)
      (s.WiFam (heuristicFamily nba) nba x j) (s.SnewFam (heuristicFamily nba) nba x j)
      (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) _ _ _ _]
    exact Or.inl ⟨hj, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
    · exact absurd hj (by simp [hQt])
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty ((extSetup nba).prt j)
        (s.stepCompFam (heuristicFamily nba) nba x j)
        (s.WiFam (heuristicFamily nba) nba x j)
        (s.SnewFam (heuristicFamily nba) nba x j)
        (s.stepStoreFam (heuristicFamily nba) nba x)
        (s.stepPool + j.val) (s.stepPool + (extSetup nba).m) (by have := j.isLt; omega)
        (by omega) (by omega) _ hQt]
      exact ⟨hj, fun hqW => hqW.2 hprt⟩


lemma heuristicTrackedStep [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam (heuristicFamily nba) nba x dec σs).Tracked :=
  trackedStepOfAdmissible nba (hSCC nba) (hadm nba) s x dec σs hq htr


/-- Every run state of the heuristic family is tracked by some component or the
    background store. -/
lemma heuristicRunTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).Tracked :=
  runFamTrackedOfAdmissible nba (hSCC nba) (hadm nba) dec σs w
    hstart hrun


lemma heuristicRelocCompQtSubsetPrt (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m) :
    (s.relocCompFam (heuristicFamily nba) nba x j).Qt ⊆ (extSetup nba).prt j :=
  relocCompFamQtSubsetPrtOfAdmissible nba (hadm nba) s x j


lemma heuristicRunCompsQtSubsetPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (j : Fin (extSetup nba).m) :
    ∀ n, ((RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps j).Qt
      ⊆ (extSetup nba).prt j :=
  runFamCompsQtSubsetPrtOfAdmissible nba (hadm nba) dec σs w j


lemma heuristicRunMemCompOfMemPrtFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q (extSetup nba)) {u : ℕ → Q}
    (i : Fin (extSetup nba).m) (N : ℕ)
    (hN : u N ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w N).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps i).Qt :=
  runFamMemCompOfMemPrtFromOfAdmissible nba (hadm nba) dec σs w s0
    i N hN hprt hrun


/-- A run staying in the terminal responsibility set is, at every late step,
    either in its own ranked tuple or in the background store. -/
lemma heuristicRunMemCompOrStoreOfMemPrt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (i : Fin (extSetup nba).m) (N : ℕ)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∀ n ≥ N,
      u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps i).Qt ∨
      u n ∈ (RawState.runFam (heuristicFamily nba) nba dec σs
        (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).store :=
  runFamMemCompOrStoreOfMemPrtOfAdmissible nba (hSCC nba) (hadm nba)
    dec σs w hstart hrun i N hprt


lemma heuristicRightChildSubsetWi (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (p : Fin (s.comps j).arity) :
    (s.comps j).rightChild nba p x ⊆ s.WiFam (heuristicFamily nba) nba x j := by
  intro q hq
  rw [RawState.WiFam]
  refine ⟨?_, ?_⟩
  · rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
    simp only [acceptingBreakpointComponentRule, MComponent.step_Qt]
    have himg : q ∈ nba.setImage ((s.comps j).sets p) x := hq.1.1
    obtain ⟨r, hr, htr⟩ := LTS.mem_setImage.mp himg
    exact LTS.mem_setImage.mpr ⟨r, (MComponent.mem_Qt (c := s.comps j)).mpr ⟨p, hr⟩, htr⟩
  · exact fun hqprt => hq.2 (hprt_acc hqprt)


lemma heuristicSecondMappedEmpty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (h1 : (s.comps j).arity ≤ 1) :
    ∀ (hlen : 1 < ((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
        PreEntry Q))).length),
      ¬ (((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
        (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
          PreEntry Q)))[1]'hlen).s.Nonempty := by
  intro hlen hne
  have hlenStep : 1 < (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length := by
    simpa using hlen
  have hstepLen : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length
      = (s.comps j).arity * 2 := by
    simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf, hbrk,
      acceptingBreakpointComponentRule, MComponent.step]
  have har : (s.comps j).arity = 1 := by omega
  have harpos : 0 < (s.comps j).arity := by omega
  let p : Fin (s.comps j).arity := ⟨0, harpos⟩
  have hgetStep : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice[1]'hlenStep =
      (⟨(s.comps j).rightChild nba p x, ((s.comps j).rank p).val⟩ : PreEntry Q) := by
    have h := step_entry_odd nba (s.comps j) x (s.offset j) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j) p
    simpa only [RawState.stepCompFam,
      RawState.stepCompOf,
      hbrk,
      acceptingBreakpointComponentRule, p] using h
  have hmapget : ((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
        PreEntry Q)))[1]'hlen
      = (⟨(s.comps j).rightChild nba p x
            \ s.WiFam (heuristicFamily nba) nba x j, ((s.comps j).rank p).val⟩ :
          PreEntry Q) := by
    rw [List.getElem_map, hgetStep]
  rw [hmapget] at hne
  obtain ⟨q, hq⟩ := hne
  exact hq.2 (heuristicRightChildSubsetWi nba s x j hbrk hprt_acc p hq.1)


lemma heuristicBreakpointToPreSliceOfNonempty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt ≠ ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q)) := by
  rw [RawState.relocCompFam_eq, hbrk]
  simp only [acceptingBreakpointComponentRule]
  rw [acceptingBreakpointRelocateStore_fst_of_nonempty (A := (extSetup nba).prt j)
    (c := s.stepCompFam (heuristicFamily nba) nba x j)
    (wrong := s.WiFam (heuristicFamily nba) nba x j)
    (incoming := s.SnewFam (heuristicFamily nba) nba x j)
    (store := s.stepStoreFam (heuristicFamily nba) nba x)
    (freshRank := s.stepPool + j.val) (poolSize' := s.stepPool + (extSetup nba).m)
    (hfresh := by have := j.isLt; omega) (hle := by omega) (hpoolFresh := by omega) _ hQt]
  exact toPreSlice_removeWrong (by omega) _ _


lemma heuristicToPreSliceOfEmpty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅) :
    (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x j
              ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt j),
            s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [RawState.relocCompFam_eq, hbrk]
  simp only [acceptingBreakpointComponentRule]
  rw [acceptingBreakpointRelocateStore_fst_of_empty (A := (extSetup nba).prt j)
    (c := s.stepCompFam (heuristicFamily nba) nba x j)
    (wrong := s.WiFam (heuristicFamily nba) nba x j)
    (incoming := s.SnewFam (heuristicFamily nba) nba x j)
    (store := s.stepStoreFam (heuristicFamily nba) nba x)
    (freshRank := s.stepPool + j.val) (poolSize' := s.stepPool + (extSetup nba).m)
    (hfresh := by have := j.isLt; omega) (hle := by omega) (hpoolFresh := by omega) _ hQt]
  exact toPreSlice_standardRelocate (s.stepCompFam (heuristicFamily nba) nba x j)
    (s.WiFam (heuristicFamily nba) nba x j)
    (s.SnewFam (heuristicFamily nba) nba x j ∪
      (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt j))
    (s.stepPool + j.val) (s.stepPool + (extSetup nba).m)
    (by have := j.isLt; omega) (by omega) (by omega) _


lemma heuristicFilterEmptyOfStepEmpty (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    [dec : ∀ t : Set Q, Decidable t.Nonempty]
    (hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅) :
    (((s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.map
      (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x j, e.r⟩ :
        PreEntry Q))).filter (·.s.Nonempty)) = [] := by
  classical
  rw [List.filter_eq_nil_iff]
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hset0 : e0.s = ∅ := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he0
    have hk' : k < (s.stepCompFam (heuristicFamily nba) nba x j).arity := by
      simpa [MComponent.toPreSlice_length] using hk
    rw [toPreSlice_getElem]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hmem : q ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt :=
      Set.mem_iUnion.mpr ⟨⟨k, hk'⟩, hq⟩
    rw [hQt] at hmem
    exact hmem
  simp [hset0]



/-- A breakpoint tuple of arity at most one has pruned slice length at most
    one, provided its responsibility set is uniformly accepting. -/
lemma heuristicPruneLengthLeOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (h1 : (s.comps j).arity ≤ 1) :
    (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice.length ≤ 1 := by
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt = ∅
  · rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      heuristicToPreSliceOfEmpty nba s x j hbrk hQt, List.filter_append,
      heuristicFilterEmptyOfStepEmpty nba s x j hQt, List.nil_append]
    rw [List.filter_cons, List.filter_nil]
    split <;> simp
  · rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt]
    apply filter_nonempty_length_le_one_of_second_empty
    · have hstepLen : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length
          = (s.comps j).arity * 2 := by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf, hbrk,
          acceptingBreakpointComponentRule, MComponent.step]
      simp only [List.length_map, hstepLen]
      omega
    · intro hlen
      exact heuristicSecondMappedEmpty nba s x j hbrk hprt_acc h1 hlen


/-- One heuristic transition keeps an arity-one breakpoint tuple arity one. -/
lemma heuristicBreakpointFinalStepArityLeOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (h1 : (s.comps j).arity ≤ 1) :
    ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity ≤ 1 := by
  change (s.finalCompCFam (heuristicFamily nba) nba x dec σs j).arity ≤ 1
  exact le_trans
    (finalCompCFam_arity_le_prune (heuristicFamily nba) nba s x dec σs j)
    (heuristicPruneLengthLeOne nba s x j hbrk hprt_acc dec h1)

/-- An arity-one breakpoint tuple keeps arity one along the whole run. -/
lemma heuristicBreakpointRunArityLeOne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (hprt_acc : (extSetup nba).prt i ⊆ nba.accept) :
    ∀ n, ((RawState.runFam (heuristicFamily nba) nba dec σs
      (RawState.initFam (heuristicFamily nba).store nba (extSetup nba)) w n).comps i).arity
        ≤ 1 := by
  intro n
  induction n with
  | zero => simp [RawState.initFam]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact heuristicBreakpointFinalStepArityLeOne nba _ (w n) i hbrk hprt_acc dec σs ih
lemma heuristicBreakpointPruneSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (h1 : (s.comps j).arity = 1)
    {q q' : Q} (hq : q ∈ (s.comps j).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ nba.accept)
    (hqprt : q' ∈ (extSetup nba).prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    ∃ e : PreEntry Q,
      (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice = [e] ∧
      q' ∈ e.s ∧ e.s.Nonempty ∧ e.r = ((s.comps j).rank ⟨0, by omega⟩).val := by
  let j0 : Fin (s.comps j).arity := ⟨0, by omega⟩
  have hqQt : q ∈ (s.comps j).Qt := (MComponent.mem_Qt (c := s.comps j)).mpr ⟨j0, hq⟩
  have hstep : q' ∈ (s.stepCompFam (heuristicFamily nba) nba x j).Qt :=
    heuristicStepCompOfMemComp nba s x j hqQt htr
  have hQt : (s.stepCompFam (heuristicFamily nba) nba x j).Qt ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨q', hstep⟩
  let ps := (s.relocCompFam (heuristicFamily nba) nba x j).toPreSlice
  let e0 : PreEntry Q :=
    ⟨(s.comps j).leftChild nba j0 x \ s.WiFam (heuristicFamily nba) nba x j,
      s.poolSize + (s.offset j) + 0⟩
  let e1 : PreEntry Q :=
    ⟨(s.comps j).rightChild nba j0 x \ s.WiFam (heuristicFamily nba) nba x j,
      ((s.comps j).rank j0).val⟩
  have hpslen : ps.length = 2 := by
    have hpre := heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt
    have hstepLen : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice.length = 2 := by
      simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf, hbrk,
        acceptingBreakpointComponentRule, MComponent.step]
      omega
    rw [show ps = _ from hpre, List.length_map, hstepLen]
  have hlen0 : 0 < ps.length := by omega
  have hlen1 : 1 < ps.length := by omega
  have hsome0 : ps[0]? = some e0 := by
    dsimp only [ps]
    rw [heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt, List.getElem?_map]
    have hsomeStep : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice[0]? =
        some (⟨(s.comps j).leftChild nba j0 x,
          s.poolSize + (s.offset j) + 0⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem (by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf, hbrk,
          acceptingBreakpointComponentRule, MComponent.step]
        omega)]
      exact congrArg some (by
        simpa only [RawState.stepCompFam,
          RawState.stepCompOf,
          hbrk,
          acceptingBreakpointComponentRule, j0,
          Nat.mul_zero] using
          step_entry_even nba (s.comps j) x (s.offset j) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j) j0)
    rw [hsomeStep]
    rfl
  have hsome1 : ps[1]? = some e1 := by
    dsimp only [ps]
    rw [heuristicBreakpointToPreSliceOfNonempty nba s x j hbrk hQt, List.getElem?_map]
    have hsomeStep : (s.stepCompFam (heuristicFamily nba) nba x j).toPreSlice[1]? =
        some (⟨(s.comps j).rightChild nba j0 x,
          ((s.comps j).rank j0).val⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem (by
        simp only [MComponent.toPreSlice_length, RawState.stepCompFam, RawState.stepCompOf, hbrk,
          acceptingBreakpointComponentRule, MComponent.step]
        omega)]
      exact congrArg some (by
        simpa only [RawState.stepCompFam,
          RawState.stepCompOf,
          hbrk,
          acceptingBreakpointComponentRule, j0,
          Nat.mul_zero, Nat.zero_add] using
          step_entry_odd nba (s.comps j) x (s.offset j) s.stepPool
            (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j) j0)
    rw [hsomeStep]
    rfl
  have hentry0 : ps[0]'hlen0 = e0 := by
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hsome0
    simpa using he
  have hentry1 : ps[1]'hlen1 = e1 := by
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hsome1
    simpa using he
  have hq'e0 : q' ∈ e0.s := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hqA⟩
      rw [MComponent.reducedSucc]
      refine ⟨LTS.mem_setImage.mpr ⟨q, hq, htr⟩, ?_⟩
      rw [MComponent.leftUnion_zero _ (by omega), LTS.setImage_empty]
      simp
    · rw [RawState.WiFam]
      exact fun hqW => hqW.2 hqprt
  have h0ne : e0.s.Nonempty := ⟨q', hq'e0⟩
  have h1empty : ¬ e1.s.Nonempty := by
    intro hne
    obtain ⟨q'', hq''⟩ := hne
    exact hq''.2 (heuristicRightChildSubsetWi nba s x j hbrk hprt_acc j0 hq''.1)
  have hrank : e1.r ≤ e0.r := by
    simp only [e0, e1]
    have := j0.isLt
    omega
  have hps_eq : ps = [e0, e1] := by
    apply List.ext_getElem
    · simp [hpslen]
    · intro k _ hk2
      have hk : k = 0 ∨ k = 1 := by
        simp only [List.length_cons, List.length_nil] at hk2
        omega
      rcases hk with rfl | rfl
      · simpa using hentry0
      · simpa using hentry1
  have hslice : (s.pruneCompFam (heuristicFamily nba) nba x dec j).slice
      = [(⟨e0.s, e1.r⟩ : PreEntry Q)] := by
    change (prune ps).slice = [(⟨e0.s, e1.r⟩ : PreEntry Q)]
    rw [hps_eq]
    exact prunePairSlice e0 e1 h0ne h1empty hrank
  exact ⟨⟨e0.s, e1.r⟩, hslice, hq'e0, h0ne, by simp only [e1, j0]⟩


lemma heuristicBreakpointFinalHeadRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    (h1 : (s.comps j).arity = 1)
    {q q' : Q} (hq : q ∈ (s.comps j).sets ⟨0, by omega⟩)
    (htr : nba.Tr q x q') (hqA : q' ∈ nba.accept)
    (hqprt : q' ∈ (extSetup nba).prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    ∃ har : 0 < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps j).rank ⟨0, har⟩).val
        = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
            (((s.comps j).rank ⟨0, by omega⟩).val) := by
  let p := heuristicFamily nba
  obtain ⟨e, hsl, _hqe, hne, hr⟩ :=
    heuristicBreakpointPruneSlice nba s x j hbrk hprt_acc h1 hq htr hqA hqprt dec
  have h0 : 0 < (s.pruneCompFam p nba x dec j).slice.length := by rw [hsl]; simp
  have hms : s.mergedFam p nba x dec σs j = [e] := by
    rw [RawState.mergedPosFam s p nba x dec σs j h0]
    rw [mergeSlice_transport hsl]
    exact mergeSliceSingleton e _
  have hlen : 0 < (s.mergedFam p nba x dec σs j).length := by rw [hms]; simp
  have har : 0 < ((s.finalStepFam p nba x dec σs).comps j).arity := by
    change 0 < (s.mergedFam p nba x dec σs j).length
    exact hlen
  refine ⟨har, ?_⟩
  have hval : (((s.finalStepFam p nba x dec σs).comps j).rank ⟨0, har⟩).val
      = rankShift (s.allRanksFam p nba x dec σs) e.r := by
    change ((s.finalCompCFam p nba x dec σs j).rank ⟨0, har⟩).val
      = rankShift (s.allRanksFam p nba x dec σs) e.r
    simp only [RawState.finalCompCFam, RawState.finalCompCOf, RawState.allRanksFam,
      RawState.allRanksOf]
    simp [hms]
  rw [hval, hr]


/-- The rank profile of the tracked accepting run in an arity-one breakpoint
    tuple, from an arbitrary raw start. -/
noncomputable def heuristicBreakpointProfileFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m) {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).Qt)
    (n : ℕ) : List ℕ :=
  ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).toRankTuple.rankProfileOf
    (u n) (hu n)

/-- On an arity-one breakpoint tuple the profile is the singleton rank list. -/
lemma heuristicBreakpointProfileEqSingleton [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m) {u : ℕ → Q}
    (hu : ∀ n, u n ∈ ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).Qt)
    (h1 : ∀ n, ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).arity = 1)
    (n : ℕ) :
    heuristicBreakpointProfileFrom nba dec σs s0 w j hu n =
      [((((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).comps j).rank
        ⟨0, by have := h1 n; omega⟩ :
          Fin ((RawState.runFam (heuristicFamily nba) nba dec σs s0 w n).poolSize)) : ℕ)] :=
  MComponent.rankProfileOf_arity_one _ (h1 n) (hu n)


/-- **Fresh-restart stabilization for a per-SCC breakpoint tuple.**  From any
    raw state that already tracks the accepting run, the singleton breakpoint
    profile stabilizes in every `k`-cut. -/
lemma heuristicBreakpointProfileLEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps j).Qt) (h0le : (s0.comps j).arity ≤ 1)
    (hA : ∀ n, u n ∈ nba.accept) (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k n : ℕ) :
    Soundness.profileLEk k
      (heuristicBreakpointProfileFrom nba dec σs s0 w j
        (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
          (fun n _ => hprt n) hrun m (Nat.zero_le m)) (n + 1))
      (heuristicBreakpointProfileFrom nba dec σs s0 w j
        (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
          (fun n _ => hprt n) hrun m (Nat.zero_le m)) n) := by
  let S : ℕ → RawState Q (extSetup nba) := fun n =>
    RawState.runFam (heuristicFamily nba) nba dec σs s0 w n
  have hu : ∀ n, u n ∈ ((S n).comps j).Qt := fun n =>
    heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0 (fun m _ => hprt m) hrun n
      (Nat.zero_le n)
  have h1 : ∀ n, ((S n).comps j).arity = 1 := by
    intro n
    have hle : ∀ m, ((S m).comps j).arity ≤ 1 := by
      intro m
      induction m with
      | zero => simpa [S] using h0le
      | succ m ih =>
        rw [show S (m + 1) = (S m).finalStepFam (heuristicFamily nba) nba (w m) dec σs from rfl]
        exact heuristicBreakpointFinalStepArityLeOne nba (S m) (w m) j hbrk hprt_acc dec σs ih
    have hpos : 0 < ((S n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (S n).comps j) ⟨u n, hu n⟩
    exact le_antisymm (hle n) hpos
  rw [heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 (n + 1),
      heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 n]
  apply Soundness.profileLEk_of_pointwise_le (hlen := by simp)
  intro i
  have hmem := hu n
  have hq : u n ∈ ((S n).comps j).sets ⟨0, by have := h1 n; omega⟩ := by
    have := weak_mem_sets_zero_of_arity_one (c := (S n).comps j) (h1 n) hmem
    simpa using this
  obtain ⟨har', hval⟩ :=
    heuristicBreakpointFinalHeadRank nba (S n) (w n) j hbrk hprt_acc (h1 n)
      hq (hrun n) (hA (n + 1)) (hprt (n + 1)) dec σs
  have hnod : ((S n).allRanksFam (heuristicFamily nba) nba (w n) dec σs).Nodup :=
    RawState.allRanksFam_nodup (heuristicFamily nba) nba (S n) (w n) dec σs
  have hle : rankShift ((S n).allRanksFam (heuristicFamily nba) nba (w n) dec σs)
      (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val
      ≤ (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val :=
    rankShift_le_self_of_nodup hnod _
  have hval' : ((((S n).finalStepFam (heuristicFamily nba) nba (w n) dec σs).comps j).rank
      ⟨0, by have := h1 (n + 1); omega⟩).val
      = rankShift ((S n).allRanksFam (heuristicFamily nba) nba (w n) dec σs)
          (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val := by
    simpa using hval
  simp only [List.get_eq_getElem, List.getElem_singleton]
  change ((((S n).finalStepFam (heuristicFamily nba) nba (w n) dec σs).comps j).rank
      ⟨0, _⟩).val ≤ ((((S n).comps j).rank ⟨0, _⟩).val)
  rw [hval']
  exact hle



lemma heuristicBreakpointProfileStabilizes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s0 : RawState Q (extSetup nba)) (w : ωSequence Symbol)
    (j : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf j
      = acceptingBreakpointComponentRule ((extSetup nba).prt j))
    (hprt_acc : (extSetup nba).prt j ⊆ nba.accept)
    {u : ℕ → Q} (h0 : u 0 ∈ (s0.comps j).Qt) (h0le : (s0.comps j).arity ≤ 1)
    (hA : ∀ n, u n ∈ nba.accept) (hprt : ∀ n, u n ∈ (extSetup nba).prt j)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (k : ℕ) :
    ∃ i₀, ∀ n ≥ i₀,
      Soundness.profileEqk k
        (heuristicBreakpointProfileFrom nba dec σs s0 w j
          (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
            (fun n _ => hprt n) hrun m (Nat.zero_le m)) n)
        (heuristicBreakpointProfileFrom nba dec σs s0 w j
          (fun m => heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0
            (fun n _ => hprt n) hrun m (Nat.zero_le m)) (n + 1)) := by
  let S : ℕ → RawState Q (extSetup nba) := fun n =>
    RawState.runFam (heuristicFamily nba) nba dec σs s0 w n
  have hu : ∀ n, u n ∈ ((S n).comps j).Qt := fun n =>
    heuristicRunMemCompOfMemPrtFrom nba dec σs w s0 j 0 h0 (fun m _ => hprt m) hrun n
      (Nat.zero_le n)
  have h1 : ∀ n, ((S n).comps j).arity = 1 := by
    intro n
    have hle : ∀ m, ((S m).comps j).arity ≤ 1 := by
      intro m
      induction m with
      | zero => simpa [S] using h0le
      | succ m ih =>
        rw [show S (m + 1) = (S m).finalStepFam (heuristicFamily nba) nba (w m) dec σs
          from rfl]
        exact heuristicBreakpointFinalStepArityLeOne nba (S m) (w m) j hbrk hprt_acc dec σs ih
    have hpos : 0 < ((S n).comps j).arity :=
      MComponent.arity_pos_of_Qt_nonempty (c := (S n).comps j) ⟨u n, hu n⟩
    exact le_antisymm (hle n) hpos
  let rAt : ℕ → ℕ := fun n =>
    (((S n).comps j).rank ⟨0, by have := h1 n; omega⟩).val
  have hprof : ∀ n, heuristicBreakpointProfileFrom nba dec σs s0 w j hu n = [rAt n] := by
    intro n
    exact heuristicBreakpointProfileEqSingleton nba dec σs s0 w j hu h1 n
  have hstepLE : ∀ n, Soundness.profileLEk k [rAt (n + 1)] [rAt n] := by
    intro n
    have h := heuristicBreakpointProfileLEk nba dec σs s0 w j hbrk hprt_acc h0 h0le
      hA hprt hrun k n
    rwa [hprof (n + 1), hprof n] at h
  have hrankLE : ∀ n, rAt (n + 1) ≤ rAt n := by
    intro n
    have h := hstepLE n
    unfold Soundness.profileLEk at h
    rw [Soundness.kcut_singleton, Soundness.kcut_singleton] at h
    rcases h with hlt | heq
    · exact le_of_lt (Soundness.profileLT_singleton.mp hlt)
    · exact le_of_eq (by simpa using heq)
  have hrle0 : ∀ n, rAt n ≤ rAt 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hrankLE n).trans ih
  have hbounded : ∀ i,
      (Soundness.kcut k [rAt i]).length ≤ max 1 (rAt 0) ∧
      ∀ r ∈ Soundness.kcut k [rAt i], r ≤ max 1 (rAt 0) + k := by
    intro i
    rw [Soundness.kcut_singleton]
    refine ⟨by simp, ?_⟩
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    have := hrle0 i
    omega
  obtain ⟨i₀, hstab⟩ := Soundness.profile_stabilizes
    (fun n => [rAt n]) k (max 1 (rAt 0)) hstepLE hbounded
  refine ⟨i₀, ?_⟩
  intro n hn
  rw [hprof n, hprof (n + 1)]
  exact hstab n hn





lemma detRelocCompFamEqStandardOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) :
    s.relocCompFam p nba x j
      = standardRelocate (s.stepCompFam p nba x j)
          (s.WiFam p nba x j) (s.SnewFam p nba x j)
          (s.stepPool + j.val) (s.stepPool + σ.m)
          (by have := j.isLt; omega) (by omega) (by omega)
          (by
            rw [RawState.SnewFam]
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            exact hq.2 hq') := by
  rw [RawState.relocCompFam_eq, hrule]
  simp only [deterministicComponentRule]

lemma detRelocPreSliceOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) :
    (s.relocCompFam p nba x j).toPreSlice
      = (s.stepCompFam p nba x j).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam p nba x j, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam p nba x j, s.stepPool + j.val⟩ : PreEntry Q)] := by
  rw [detRelocCompFamEqStandardOfRule p nba s x j hrule, toPreSlice_standardRelocate]


lemma detStepRankMonoOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (hmono : (s.comps j).RankMono) :
    (s.stepCompFam p nba x j).RankMono := by
  rw [RawState.stepCompFam, RawState.stepCompOf, hrule]
  intro a b hab
  simp only [deterministicComponentRule, Fin.val_castLE]
  exact hmono a b hab

lemma detRelocPreSliceEntryRankLeOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (k : Fin (s.comps j).arity)
      (hk : k.val < (s.relocCompFam p nba x j).toPreSlice.length),
      q' ∈ ((s.relocCompFam p nba x j).toPreSlice[k.val]'hk).s ∧
      ((s.relocCompFam p nba x j).toPreSlice[k.val]'hk).r
        ≤ ((s.comps j).rank pos).val := by
  obtain ⟨k, hp, hple⟩ := existsReducedSuccLeOfMemSet nba (s.comps j) x pos hq htr
  let hb : s.poolSize + s.offset j + (s.comps j).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j
  let sc : MComponent Q s.stepPool :=
    deterministicComponentRule.step nba (s.comps j) x (s.offset j) s.stepPool hb
  have hstepEq : s.stepCompFam p nba x j = sc := by
    unfold RawState.stepCompFam RawState.stepCompOf
    rw [hrule]
  have hstepEntry : q' ∈ sc.sets k := by
    rw [show sc.sets k = (s.comps j).reducedSucc nba k x from rfl]
    exact hp
  have hstepLen : (s.stepCompFam p nba x j).toPreSlice.length = (s.comps j).arity := by
    rw [MComponent.toPreSlice_length]
    rw [hstepEq]; rfl
  have hscLen : sc.toPreSlice.length = (s.comps j).arity := by
    rw [MComponent.toPreSlice_length]
    rfl
  have hstepEntryPs : q' ∈ (sc.toPreSlice[k.val]'(by rw [hscLen]; exact k.isLt)).s := by
    rw [toPreSlice_getElem]
    change q' ∈ sc.sets k
    exact hstepEntry
  have hstepRank : (sc.toPreSlice[k.val]'(by rw [hscLen]; exact k.isLt)).r
      = ((s.comps j).rank k).val := by
    rw [toPreSlice_getElem]
    rfl
  have hlen : k.val < (s.relocCompFam p nba x j).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    have har : (s.relocCompFam p nba x j).arity = (s.comps j).arity + 1 := by
      rw [detRelocCompFamEqStandardOfRule p nba s x j hrule]
      simp only [standardRelocate]
      rw [show (s.stepCompFam p nba x j).arity = (s.comps j).arity from by
        rw [hstepEq]; rfl]
    rw [har]
    omega
  refine ⟨k, hlen, ?_, ?_⟩
  · simp only [detRelocPreSliceOfRule p nba s x j hrule, hstepEq]
    rw [List.getElem_append_left (by
      rw [List.length_map, MComponent.toPreSlice_length]
      exact k.isLt)]
    rw [List.getElem_map]
    exact ⟨hstepEntryPs, fun hqW => hqW.2 hprt⟩
  · simp only [detRelocPreSliceOfRule p nba s x j hrule, hstepEq]
    rw [List.getElem_append_left (by
      rw [List.length_map, MComponent.toPreSlice_length]
      exact k.isLt)]
    rw [List.getElem_map]
    rw [hstepRank]
    rcases Nat.lt_or_eq_of_le hple with hlt | heq
    · exact le_of_lt (hmono k pos hlt)
    · have hkEq : k = pos := Fin.ext heq
      subst hkEq
      exact le_rfl


lemma detRelocCompFamRankMonoOfRule (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (hmono : (s.comps j).RankMono) :
    (s.relocCompFam p nba x j).RankMono := by
  rw [detRelocCompFamEqStandardOfRule p nba s x j hrule]
  refine standardRelocate_rankMono _ _ _ _ _ _ _ _ _
    (detStepRankMonoOfRule p nba s x j hrule hmono) ?_
  intro k
  have := (s.stepCompFam p nba x j).rank k |>.isLt
  omega



lemma detPruneRankLeOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (l : Fin ((s.pruneCompFam p nba x dec j).slice).length),
      q' ∈ (((s.pruneCompFam p nba x dec j).slice).get l).s ∧
      (((s.pruneCompFam p nba x dec j).slice).get l).r ≤ ((s.comps j).rank pos).val := by
  obtain ⟨k, hk, hq'ps, hrps⟩ :=
    detRelocPreSliceEntryRankLeOfRule p nba s x j hrule pos hmono hq htr hprt
  let ps := (s.relocCompFam p nba x j).toPreSlice
  have hmonoPs : PreSliceRankMono ps :=
    MComponent.rankMono_toPreSlice _ (detRelocCompFamRankMonoOfRule p nba s x j hrule hmono)
  have hne : (ps[k.val]'hk).s.Nonempty := ⟨q', hq'ps⟩
  obtain ⟨e, he, hes, her⟩ := prune_survivor_rank_eq_of_rankMono ps
    (toPreSlice_pairwise_disjoint _) hmonoPs k.val hk hne
  have hq'e : q' ∈ e.s := by rw [hes]; exact hq'ps
  have he_pr : e ∈ (s.pruneCompFam p nba x dec j).slice := by
    simpa [ps, RawState.pruneCompFam] using he
  have her_le : e.r ≤ ((s.comps j).rank pos).val := by rw [her]; exact hrps
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he_pr
  refine ⟨⟨l, hl⟩, ?_, ?_⟩
  · rw [List.get_eq_getElem, hle]; exact hq'e
  · rw [List.get_eq_getElem, hle]; exact her_le


/-- The merged entry containing a pruned survivor's state has rank at most that
    survivor's rank. -/
lemma detMergedLeOfPrunedOfFamily [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {e : PreEntry Q} {q' : Q}
    (he : e ∈ (s.pruneCompFam (p) nba x dec i).slice)
    (hq' : q' ∈ e.s) :
    ∃ (j : Fin (s.mergedFam (p) nba x dec σs i).length),
      q' ∈ ((s.mergedFam (p) nba x dec σs i).get j).s ∧
      ((s.mergedFam (p) nba x dec σs i).get j).r ≤ e.r := by
  let pr := (s.pruneCompFam (p) nba x dec i).slice
  have hm : 0 < pr.length := List.length_pos_of_mem he
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he
  let lf : Fin pr.length := ⟨l, hl⟩
  let σm : MergeSpec pr (s.mKFam (p) nba x dec) :=
    σs.choose pr (s.mKFam (p) nba x dec)
      (s.greenFam (p) nba x dec) hm
  let slot : Fin (σm.grpMax + 1) := ⟨σm.grp lf, mergeSlotOf_lt_grpMax σm lf⟩
  have hmsEq : s.mergedFam (p) nba x dec σs i
      = mergeSlice pr σm := by
    rw [RawState.mergedPosFam s (p) nba x dec σs i hm]
  have hlenM : (s.mergedFam (p) nba x dec σs i).length
      = (mergeSlice pr σm).length := congrArg List.length hmsEq
  let jm : Fin (mergeSlice pr σm).length :=
    ⟨slot.val, by rw [mergeSlice_length]; exact slot.isLt⟩
  have hgetSlice : (mergeSlice pr σm).get jm = mergedEntry pr σm slot := by
    rw [List.get_eq_getElem]
    change (List.ofFn (mergedEntry pr σm))[jm.val] = mergedEntry pr σm slot
    rw [List.getElem_ofFn]
  let j : Fin (s.mergedFam (p) nba x dec σs i).length :=
    ⟨slot.val, by rw [hlenM]; exact jm.isLt⟩
  have hget : (s.mergedFam (p) nba x dec σs i).get j
      = mergedEntry pr σm slot := by
    simpa [hmsEq] using hgetSlice
  refine ⟨j, ?_, ?_⟩
  · rw [hget, mem_mergedEntry_s]
    have hpr : pr[lf] = e := by simpa [lf] using hle
    exact ⟨lf, rfl, by rw [hpr]; exact hq'⟩
  · rw [hget]
    have hle_rank : (mergedEntry pr σm slot).r ≤ pr[lf].r :=
      mergedEntry_rank_le_of_grp' σm lf slot rfl
    have hle_e : pr[lf].r = e.r := by
      simpa [lf] using congrArg PreEntry.r hle
    rw [hle_e] at hle_rank
    exact hle_rank


lemma detPruneMergedRankLeOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (m : Fin (s.mergedFam p nba x dec σs j).length),
      q' ∈ ((s.mergedFam p nba x dec σs j).get m).s ∧
      ((s.mergedFam p nba x dec σs j).get m).r ≤ ((s.comps j).rank pos).val := by
  obtain ⟨l, hq'e, hle⟩ := detPruneRankLeOfRule p nba s x j hrule dec pos hmono hq htr hprt
  have he : ((s.pruneCompFam p nba x dec j).slice).get l
      ∈ (s.pruneCompFam p nba x dec j).slice := List.get_mem _ l
  obtain ⟨m, hmem, hmle⟩ :=
    detMergedLeOfPrunedOfFamily p nba s x j dec σs he hq'e
  exact ⟨m, hmem, hmle.trans hle⟩




lemma detFinalStepTrackedRankLeOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (pos : Fin (s.comps j).arity) (hmono : (s.comps j).RankMono)
    (hq : q ∈ (s.comps j).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt j) :
    ∃ (m : Fin (((s.finalStepFam p nba x dec σs).comps j).arity)),
      q' ∈ ((s.finalStepFam p nba x dec σs).comps j).sets m ∧
      (((s.finalStepFam p nba x dec σs).comps j).rank m).val ≤ ((s.comps j).rank pos).val := by
  obtain ⟨jm, hmem, hrank⟩ :=
    detPruneMergedRankLeOfRule p nba s x j hrule dec σs pos hmono hq htr hprt
  have hnod : (s.allRanksFam p nba x dec σs).Nodup :=
    RawState.allRanksFam_nodup p nba s x dec σs
  let m : Fin (((s.finalStepFam p nba x dec σs).comps j).arity) :=
    ⟨jm.val, by
      change jm.val < (s.mergedFam p nba x dec σs j).length
      exact jm.isLt⟩
  refine ⟨m, ?_, ?_⟩
  · change q' ∈ ((s.mergedFam p nba x dec σs j).get jm).s
    exact hmem
  · change (rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs j).get jm).r) ≤ ((s.comps j).rank pos).val
    exact (rankShift_le_self_of_nodup hnod _).trans hrank



lemma detFinalStepRankMonoOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hmono : (s.comps j).RankMono) :
    ((s.finalStepFam p nba x dec σs).comps j).RankMono := by
  have hreloc := detRelocCompFamRankMonoOfRule p nba s x j hrule hmono
  have hrelocPs : PreSliceRankMono (s.relocCompFam p nba x j).toPreSlice :=
    MComponent.rankMono_toPreSlice _ hreloc
  have hprune : PreSliceRankMono
      (s.pruneCompFam p nba x dec j).slice := by
    rw [RawState.pruneCompFam]
    exact prune_slice_rankMono_of_rankMono _
      (toPreSlice_pairwise_disjoint _) hrelocPs
  have hmerged : PreSliceRankMono (s.mergedFam p nba x dec σs j) := by
    by_cases hm : 0 < (s.pruneCompFam p nba x dec j).slice.length
    · rw [RawState.mergedPosFam s p nba x dec σs j hm]
      exact mergeSlice_rankMono _ hprune
    · rw [RawState.mergedNegFam s p nba x dec σs j hm]
      intro a b ha hb
      simp at ha
  exact finalCompCFam_rankMono p nba s x dec σs j hmerged


lemma detRunRankMonoOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) :
    ∀ n, ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).RankMono := by
  intro n
  induction n with
  | zero =>
    have har : ((RawState.initFam p.store nba σ).comps j).arity ≤ 1 := by
      simp [RawState.initFam]
    exact MComponent.rankMono_of_arity_le_one _ har
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact detFinalStepRankMonoOfRule p nba _ (w n) j hrule dec σs ih


lemma detRunRankNonincreaseOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt j) :
    ∃ r : ℕ → ℕ,
      (∀ n, ∃ k : Fin (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).arity),
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val) ∧
      ∀ n, r (n + 1) ≤ r n := by
  let S : ℕ → RawState Q σ := fun n =>
    RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n
  have hex : ∀ n, ∃ k : Fin ((S n).comps j).arity, u n ∈ ((S n).comps j).sets k :=
    fun n => (MComponent.mem_Qt (c := (S n).comps j)).mp (htrack n)
  let posOf : ∀ n, Fin ((S n).comps j).arity := fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((S n).comps j).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  let r : ℕ → ℕ := fun n => (((S n).comps j).rank (posOf n)).val
  refine ⟨r, fun n => ⟨posOf n, hposOf n, rfl⟩, ?_⟩
  intro n
  have hmono : ((S n).comps j).RankMono := by
    have := detRunRankMonoOfRule p nba dec σs w j hrule n
    simpa [S] using this
  obtain ⟨m, hmem, hrank⟩ := detFinalStepTrackedRankLeOfRule p nba (S n) (w n) j hrule dec σs
    (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1))
  have hmeq : m = posOf (n + 1) := by
    by_contra hne
    have hdisj := ((S (n + 1)).comps j).disjoint m (posOf (n + 1)) hne
    exact (Set.disjoint_left.mp hdisj hmem) (hposOf (n + 1))
  have hrank' : (((S (n + 1)).comps j).rank (posOf (n + 1))).val
      ≤ (((S n).comps j).rank (posOf n)).val := by
    simpa [hmeq, S] using hrank
  exact hrank'



/-- The deterministic-tuple rank attached to the tracked run is eventually
    constant. -/
lemma detRunRankEventuallyConstantOfRule [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = deterministicComponentRule) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt j) :
    ∃ r : ℕ → ℕ, ∃ N : ℕ,
      (∀ n, ∃ k : Fin (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).arity),
        u n ∈ ((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).sets k ∧
        r n = (((RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).comps j).rank k).val) ∧
      ∀ n ≥ N, r (n + 1) = r n := by
  obtain ⟨r, hr, hmono⟩ := detRunRankNonincreaseOfRule p nba dec σs w j hrule htrack hrun hprt
  obtain ⟨N, hN⟩ := eventually_constant_of_nonincreasing r hmono
  exact ⟨r, N, hr, hN⟩

end LeanNbadet.Determinize.GenericHeuristic
