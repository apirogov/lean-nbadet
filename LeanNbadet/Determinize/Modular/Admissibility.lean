/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.DeterministicSCC
public import LeanNbadet.Determinize.Modular.FamilyProfile
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure
public import LeanNbadet.Determinize.Modular.FamilyBounds

/-!
# Admissible per-tuple heuristic families

This module is the abstract counterpart of the executable admissibility
interface.  An admissible family is an SCC-preserving plugin family with the
thesis background store and a per-tuple dispatch that uses only the three sound
rules:

* standard, available on every responsibility;
* deterministic, only on a responsibility that is deterministic on its inside
  successors;
* accepting breakpoint, only on an all-accepting responsibility.

The legacy breakpoint rule is deliberately excluded.

This module is imported by `HeuristicComposition/Executable` and the
top-level aggregator.  It depends on `FamilyProfile` for the profile API, so
it is not a lightweight, dependency-free interface.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

variable {Q Symbol : Type*}

/-- Admissibility of an abstract per-tuple heuristic family. -/
def AdmissibleFamily (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop :=
  p.store = backgroundStoreRule (Set.univ : Set Q) ∧
    ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        (p.component.ruleOf i = deterministicComponentRule ∧
          DeterministicOnIn nba (σ.prt i)) ∨
        (p.component.ruleOf i = acceptingBreakpointComponentRule (σ.prt i) ∧
          σ.prt i ⊆ nba.accept)

/-- Rule-dispatch admissibility, independent of the store implementation. -/
structure AdmissibleRuleCases (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop where
  /-- Per-tuple rule dispatch. -/
  ruleCases : ∀ i : Fin σ.m,
    p.component.ruleOf i = standardComponentRule ∨
      (p.component.ruleOf i = deterministicComponentRule ∧
        DeterministicOnIn nba (σ.prt i)) ∨
      (p.component.ruleOf i = acceptingBreakpointComponentRule (σ.prt i) ∧
        σ.prt i ⊆ nba.accept)

/-- Every store-bearing admissible family has rule-case admissibility. -/
instance : Coe (AdmissibleFamily nba σ p) (AdmissibleRuleCases nba σ p) :=
  ⟨fun h => ⟨h.2⟩⟩

namespace AdmissibleFamily

variable {nba : NA.Buchi Q Symbol} {σ : ModularSetup Q}
  {p : PluginFamily Q Symbol σ}

/-- The admissible family uses the thesis background store. -/
lemma store (h : AdmissibleFamily nba σ p) :
    p.store = backgroundStoreRule (Set.univ : Set Q) := h.1

/-- Per-tuple rule dispatch of an admissible family. -/
lemma ruleCases (h : AdmissibleFamily nba σ p) (i : Fin σ.m) :
    p.component.ruleOf i = standardComponentRule ∨
      (p.component.ruleOf i = deterministicComponentRule ∧
        DeterministicOnIn nba (σ.prt i)) ∨
      (p.component.ruleOf i = acceptingBreakpointComponentRule (σ.prt i) ∧
        σ.prt i ⊆ nba.accept) := h.2 i

end AdmissibleFamily

/-- Store- and rule-specific facts consumed by the generic heuristic analysis.
    Each concrete family (background, rejecting, empty) supplies these. -/
structure FamilyFacts (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (p : PluginFamily Q Symbol σ) : Prop where
  /-- The initial family state tracks exactly the NBA start states. -/
  init_tracked : (RawState.initFam p.store nba σ).Tracked = nba.start
  /-- The final step preserves the tracked set. -/
  tracked_step : ∀ [Fintype Q] (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {q q' : Q},
    q ∈ s.Tracked → nba.Tr q x q' →
      q' ∈ (s.finalStepFam p nba x dec σs).Tracked
  /-- Every tracked run state is reachable from an NBA start state. -/
  reach : ∀ [Fintype Q] (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q},
    q ∈ (RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n).Tracked →
      ∃ u : ℕ → Q, u 0 ∈ nba.start ∧
        (∀ k < n, nba.Tr (u k) (w k) (u (k + 1))) ∧ u n = q
  /-- The store step is the successor image. -/
  step_eq_image : ∀ (s : RawState Q σ) (x : Symbol),
    s.stepStoreFam p nba x = nba.setImage s.store x
  /-- The store carrier is the store itself. -/
  carrier_eq : ∀ st : Set Q, p.store.carrier st = st

/-- The standard and deterministic component rules are distinct. -/
lemma standardComponentRule_ne_deterministic {Q Symbol : Type*}
    (nba : NA.Buchi Q Symbol) (x : Symbol) :
    standardComponentRule (Q := Q) (Symbol := Symbol) ≠
      deterministicComponentRule := by
  intro heq
  let c : MComponent Q 1 :=
    { arity := 1
      sets := fun _ => ∅
      rank := fun _ => ⟨0, by omega⟩
      rank_injective := by intro a b _; exact Subsingleton.elim _ _
      disjoint := by intro a b _; simp }
  have hc : 1 + 0 + c.arity ≤ 2 := by simp [c]
  have ha := congrArg (fun rule : ComponentRule Q Symbol =>
    (rule.step nba c x 0 2 hc).arity) heq
  simp [standardComponentRule, deterministicComponentRule, MComponent.step, c] at ha

/-- The accepting breakpoint and deterministic component rules are distinct. -/
lemma acceptingBreakpointComponentRule_ne_deterministic {Q Symbol : Type*}
    (nba : NA.Buchi Q Symbol) (x : Symbol) (A : Set Q) :
    acceptingBreakpointComponentRule (Q := Q) (Symbol := Symbol) A ≠
      deterministicComponentRule := by
  intro heq
  let c : MComponent Q 1 :=
    { arity := 1
      sets := fun _ => ∅
      rank := fun _ => ⟨0, by omega⟩
      rank_injective := by intro a b _; exact Subsingleton.elim _ _
      disjoint := by intro a b _; simp }
  have hc : 1 + 0 + c.arity ≤ 2 := by simp [c]
  have ha := congrArg (fun rule : ComponentRule Q Symbol =>
    (rule.step nba c x 0 2 hc).arity) heq
  simp [acceptingBreakpointComponentRule, deterministicComponentRule, MComponent.step, c] at ha

/-- A tuple using the deterministic rule in an admissible family is responsible
for a deterministic region. -/
lemma AdmissibleRuleCases.detOnIn {Q Symbol : Type*}
    {nba : NA.Buchi Q Symbol} {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p) (x : Symbol)
    {i : Fin σ.m}
    (hrule : p.component.ruleOf i = deterministicComponentRule) :
    DeterministicOnIn nba (σ.prt i) := by
  rcases h.ruleCases i with hstd | ⟨hdet, hD⟩ | ⟨hbrk, _hacc⟩
  · exact (standardComponentRule_ne_deterministic (Q := Q) (Symbol := Symbol)
      nba x (hstd.symm.trans hrule)).elim
  · exact hD
  · exact (acceptingBreakpointComponentRule_ne_deterministic (Q := Q) (Symbol := Symbol)
      nba x (σ.prt i) (hbrk.symm.trans hrule)).elim

/-- SCC preservation gives full responsibility coverage. -/
lemma exists_mem_prt_of_scc (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (hSCC : SCCPreserving nba σ) (q : Q) :
    ∃ i : Fin σ.m, q ∈ σ.prt i := by
  obtain ⟨i, hi⟩ := hSCC (q : NbaSCC nba)
  exact ⟨i, hi q rfl⟩

/-- Every admissible family has bounded observable signal ranks. -/
lemma signalsBoundedOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleRuleCases nba σ p) :
    SignalsBounded p nba := by
  intro s x dec i r hr
  have hinput : r ∈ (s.relocCompFam p nba x i).toPreSlice.map (·.r) →
      r < s.stepPool + σ.m := by
    intro hr'
    obtain ⟨e, he, her⟩ := List.mem_map.mp hr'
    obtain ⟨k, hk, hek⟩ := List.mem_iff_getElem.mp he
    have hk' : k < (s.relocCompFam p nba x i).arity := by
      have hlen := MComponent.toPreSlice_length (s.relocCompFam p nba x i)
      omega
    have hlt : e.r < s.stepPool + σ.m := by
      rw [← hek, toPreSlice_getElem]
      exact ((s.relocCompFam p nba x i).rank ⟨k, hk'⟩).isLt
    simpa [← her] using hlt
  rcases h.ruleCases i with hstd | ⟨hdet, _hD⟩ | ⟨hbrk, _hacc⟩
  · rw [hstd] at hr
    simp only [standardComponentRule] at hr
    rcases hr with hg | hred
    · exact hinput (prune_green_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hg))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · rw [hdet] at hr
    simp only [deterministicComponentRule] at hr
    rcases hr with hg | hred
    · obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))
  · rw [hbrk] at hr
    simp only [acceptingBreakpointComponentRule, deterministicComponentRule] at hr
    rcases hr with hg | hred
    · obtain ⟨e, he, her, _hacc, _q⟩ := hg
      exact hinput (prune_slice_ranks_subset _ (dec := dec) r
        (List.mem_map.mpr ⟨e, he, her⟩))
    · exact hinput (prune_red_mem_input_ranks (ps :=
        (s.relocCompFam p nba x i).toPreSlice) (by
          simpa [RawState.pruneCompFam] using hred))

/-- Every admissible family has an eventually-minimal event rank with the
standard finite bound. -/
lemma existsMKFamEventOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleRuleCases nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) :
    ∃ k : ℕ, k < 2 * σ.m * max 1 (Fintype.card Q) + σ.m + 2 ∧
      (∀ᶠ n in atTop,
        k ≤ (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec) ∧
      (∃ᶠ n in atTop,
        (RawState.runFam p nba dec σs
          (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k) :=
  runFam_exists_mKFam_event p nba dec σs w (signalsBoundedOfAdmissible nba h)

/-- Generic terminal-regime constructor: a tracked accepting run plus an
eventually minimal green rank yields `TailSoundFam`. -/
lemma tailSoundFamOfEventGreen [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (i : Fin σ.m) (N : ℕ)
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hinf : ∃ᶠ n in atTop, u n ∈ nba.accept)
    (htrack : ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt)
    (k : ℕ)
    (hdom : ∀ᶠ n in atTop,
      k ≤ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec)
    (hhits : ∃ᶠ n in atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k)
    (hgreen : ∀ᶠ n in atTop,
      (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).mKFam p nba (w n) dec = k →
      k ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).greenFam p nba (w n) dec) :
    TailSoundFam p nba dec σs w i N :=
  ⟨⟨u, hstart, hrun, hinf, htrack⟩, k, hdom, hhits, hgreen⟩

/-- An admissible family starts tracking exactly the NBA start states. -/
lemma initFam_tracked_of_admissible (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleFamily nba σ p) :
    (RawState.initFam p.store nba σ).Tracked = nba.start := by
  rw [h.store]
  exact RawState.initFam_tracked nba σ (Set.univ : Set Q)

/-- A relocated tuple of an admissible family stays inside its responsibility
set. -/
lemma relocCompFamQtSubsetPrtOfAdmissible (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleRuleCases nba σ p) (s : RawState Q σ) (x : Symbol)
    (j : Fin σ.m) :
    (s.relocCompFam p nba x j).Qt ⊆ σ.prt j := by
  rcases h.ruleCases j with hstd | ⟨hdet, _⟩ | ⟨hbrk, _hacc⟩
  · exact relocCompFamQtSubsetPrtOfNoDeferral p nba s x j (Or.inl hstd)
  · exact relocCompFamQtSubsetPrtOfNoDeferral p nba s x j (Or.inr hdet)
  · intro q hq
    rw [RawState.relocCompFam_eq, hbrk] at hq
    simp only [acceptingBreakpointComponentRule] at hq
    by_cases hQt : (s.stepCompFam p nba x j).Qt = ∅
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty (σ.prt j)
        (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
        (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
        (by have := j.isLt; omega) (by omega) (by omega) _ hQt] at hq
      rcases hq with hq | hq
      · exact hq.1.2
      · exact hq.2
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty (σ.prt j)
        (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
        (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
        (by have := j.isLt; omega) (by omega) (by omega) _ hQt] at hq
      by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)

/-- Every run tuple of an admissible family stays inside its responsibility
set. -/
lemma runFamCompsQtSubsetPrtOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleRuleCases nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m) :
    ∀ n, ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps j).Qt ⊆ σ.prt j := by
  intro n
  induction n with
  | zero =>
    intro q hq
    simp only [RawState.runFam_zero, RawState.initFam, MComponent.Qt] at hq
    simp only [Set.mem_iUnion] at hq
    obtain ⟨a, ha⟩ := hq
    have ha' : a = ⟨0, by omega⟩ := Fin.ext (by have := a.isLt; omega)
    subst ha'
    simpa using ha.2
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact Set.Subset.trans
      (RawState.finalCompCFam_Qt_subset_relocCompFam p nba _ (w n) dec σs j)
      (relocCompFamQtSubsetPrtOfAdmissible nba h _ (w n) j)

/-- Every state of every NBA run is tracked by a family with the supplied
    store facts. -/
lemma runFamTrackedOfFacts [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (hfacts : FamilyFacts nba σ p)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).Tracked := by
  intro n
  induction n with
  | zero =>
    rw [RawState.runFam_zero, hfacts.init_tracked]
    exact hstart
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact hfacts.tracked_step _ (w n) dec σs ih (hrun n)

/-- An accepting run settling in one responsibility is either tracked by that
    tuple or stored in the background, from the supplied facts. -/
lemma runFamMemCompOrStoreOfFacts [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p)
    (hfacts : FamilyFacts nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (i : Fin σ.m) (N : ℕ) (hprt : ∀ n ≥ N, u n ∈ σ.prt i) :
    ∀ n ≥ N,
      u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps i).Qt ∨
      u n ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).store := by
  intro n hn
  have htr := runFamTrackedOfFacts nba hfacts dec σs w hstart hrun n
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨j, hj⟩
  · exact Or.inr hst
  · left
    have hjprt := runFamCompsQtSubsetPrtOfAdmissible nba h dec σs w j n hj
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (σ.prt_disjoint j i hne) hjprt) (hprt n hn)
    subst hji
    exact hj

/-- A successor of a tracked tuple state stays in the stepped tuple for any
admissible rule. -/
lemma stepCompFamQtOfMemCompOfAdmissible
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') :
    q' ∈ (s.stepCompFam p nba x i).Qt := by
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp only [standardComponentRule, MComponent.step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  · rw [RawState.stepCompFam, RawState.stepCompOf, hdet, deterministicComponentRule_step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  · rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
    simp only [acceptingBreakpointComponentRule, MComponent.step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩

/-- A state released from the background store by an admissible breakpoint
tuple enters that tuple. -/
lemma relocCompOfReleasedOfAdmissible (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleRuleCases nba σ p) (s : RawState Q σ) (x : Symbol) {q : Q}
    (hq : q ∈ ⋃ i, (s.relocCompStoreFam p nba x i).2.2) :
    ∃ j : Fin σ.m, q ∈ (s.relocCompFam p nba x j).Qt := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.relocCompStoreFam_eq, hstd] at hi
    simp [standardComponentRule] at hi
  · rw [RawState.relocCompStoreFam_eq, hdet] at hi
    simp [deterministicComponentRule] at hi
  · exact ⟨i, RawState.relocCompFamQtOfReleased p nba s (σ.prt i) x i hbrk hi⟩

/-- A stepped state already in its responsibility is kept by relocation for
any admissible rule. -/
lemma relocCompOfMemStepOfMemPrtOfAdmissible
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p)
    (s : RawState Q σ) (x : Symbol) (j : Fin σ.m) {q' : Q}
    (hj : q' ∈ (s.stepCompFam p nba x j).Qt) (hprt : q' ∈ σ.prt j) :
    q' ∈ (s.relocCompFam p nba x j).Qt := by
  rcases h.ruleCases j with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inl ⟨hj, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam_eq, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inl ⟨hj, fun hqW => hqW.2 hprt⟩
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam p nba x j).Qt = ∅
    · exact absurd hj (by simp [hQt])
    · rw [acceptingBreakpointRelocateStore_fst_Qt_of_nonempty (σ.prt j)
        (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
        (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
        (by have := j.isLt; omega) (by omega) (by omega) _ hQt]
      exact ⟨hj, fun hqW => hqW.2 hprt⟩

/-- A newly relocated state of an admissible family either enters the tuple or
is deferred to the background store. -/
lemma snewRelocOrStoreOfAdmissible (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (h : AdmissibleRuleCases nba σ p) (s : RawState Q σ) (x : Symbol)
    (j : Fin σ.m) {q : Q} (hnew : q ∈ s.SnewFam p nba x j) :
    q ∈ (s.relocCompFam p nba x j).Qt ∨
      q ∈ (s.relocStateFam p nba x).store := by
  rcases h.ruleCases j with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · left
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inr hnew
  · left
    rw [RawState.relocCompFam_eq, hdet]
    simp only [deterministicComponentRule]
    rw [standardRelocate_Qt (s.stepCompFam p nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
    exact Or.inr hnew
  · rw [RawState.relocCompFam_eq, hbrk]
    simp only [acceptingBreakpointComponentRule]
    by_cases hQt : (s.stepCompFam p nba x j).Qt = ∅
    · left
      rw [acceptingBreakpointRelocateStore_fst_Qt_of_empty (σ.prt j)
        (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
        (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
        (by have := j.isLt; omega) (by omega) (by omega) _ hQt]
      exact Or.inl hnew
    · right
      unfold RawState.relocStateFam
      apply Or.inr
      apply Set.mem_iUnion.mpr
      refine ⟨j, ?_⟩
      rw [RawState.relocCompStoreFam_eq, hbrk]
      simp only [acceptingBreakpointComponentRule]
      rw [acceptingBreakpointRelocateStore_deferred_of_nonempty (σ.prt j)
        (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
        (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
        (by have := j.isLt; omega) (by omega) (by omega) _ hQt]
      exact Or.inr hnew

/-- Every successor of a tracked state remains tracked by an admissible family. -/
lemma trackedStepOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (hSCC : SCCPreserving nba σ) (h : AdmissibleFamily nba σ p)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam p nba x dec σs).Tracked := by
  rw [RawState.mem_tracked] at hq ⊢
  rcases hq with hst | ⟨i, hi⟩
  · have hstepStore : q' ∈ s.stepStoreFam p nba x := by
      rw [RawState.stepStoreFam, RawState.stepStoreOf, h.store]
      simpa [backgroundStoreRule] using LTS.mem_setImage.mpr ⟨q, hst, htr⟩
    by_cases hrel : q' ∈ ⋃ i, (s.relocCompStoreFam p nba x i).2.2
    · obtain ⟨j, hj⟩ := relocCompOfReleasedOfAdmissible nba h s x hrel
      exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs j hj⟩
    · exact Or.inl (by
        unfold RawState.finalStepFam RawState.relocStateFam
        rw [h.store]
        simp only [backgroundStoreRule]
        exact Or.inl ⟨hstepStore, hrel⟩)
  · have hstep : q' ∈ (s.stepCompFam p nba x i).Qt :=
      stepCompFamQtOfMemCompOfAdmissible nba h s x i hi htr
    by_cases hprt : q' ∈ σ.prt i
    · exact Or.inr ⟨i, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs i
        (relocCompOfMemStepOfMemPrtOfAdmissible nba h s x i hstep hprt)⟩
    · have hwall : q' ∈ s.WallFam p nba x := by
        rw [RawState.WallFam]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, by
          rw [RawState.WiFam]
          exact ⟨hstep, hprt⟩⟩)
      obtain ⟨j, hjprt⟩ := exists_mem_prt_of_scc nba hSCC q'
      by_cases hstepj : q' ∈ (s.stepCompFam p nba x j).Qt
      · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs j
          (relocCompOfMemStepOfMemPrtOfAdmissible nba h s x j hstepj hjprt)⟩
      · have hnew : q' ∈ s.SnewFam p nba x j := by
          rw [RawState.SnewFam]
          exact ⟨⟨hwall, hjprt⟩, hstepj⟩
        rcases snewRelocOrStoreOfAdmissible nba h s x j hnew with hcomp | hstore
        · exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam p nba s x dec σs j hcomp⟩
        · exact Or.inl (by simpa [RawState.finalStepFam, RawState.finalStepOf] using hstore)


/-- Every state of every NBA run is tracked by an admissible family. -/
lemma runFamTrackedOfAdmissible [Fintype Q] (nba : NA.Buchi Q Symbol)
    {σ : ModularSetup Q} {p : PluginFamily Q Symbol σ}
    (hSCC : SCCPreserving nba σ) (h : AdmissibleFamily nba σ p)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).Tracked := by
  intro n
  induction n with
  | zero =>
    rw [RawState.runFam_zero, initFam_tracked_of_admissible nba h]
    exact hstart
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact trackedStepOfAdmissible nba hSCC h _ (w n) dec σs ih (hrun n)

/-- An accepting run settling in one responsibility is either tracked by that
tuple or stored in the background. -/
lemma runFamMemCompOrStoreOfMemPrtOfAdmissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (hSCC : SCCPreserving nba σ)
    (h : AdmissibleFamily nba σ p) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {u : ℕ → Q}
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (i : Fin σ.m) (N : ℕ) (hprt : ∀ n ≥ N, u n ∈ σ.prt i) :
    ∀ n ≥ N,
      u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps i).Qt ∨
      u n ∈ (RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).store := by
  intro n hn
  have htr := runFamTrackedOfAdmissible nba hSCC h dec σs w hstart hrun n
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨j, hj⟩
  · exact Or.inr hst
  · left
    have hjprt := runFamCompsQtSubsetPrtOfAdmissible nba h dec σs w j n hj
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (σ.prt_disjoint j i hne) hjprt) (hprt n hn)
    subst hji
    exact hj

/-- A tracked successor that stays in its responsibility survives relocation
for any admissible rule. -/
lemma relocCompFamQtOfMemCompOfMemPrtOfAdmissible
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    q' ∈ (s.relocCompFam p nba x i).Qt := by
  rcases h.ruleCases i with hstd | ⟨hdet, _⟩ | ⟨hbrk, _⟩
  · exact RawState.relocCompFamQtOfMemCompOfMemPrtOfStandard p nba s x i hstd
      hq htr hprt
  · exact relocCompFamQtOfMemCompOfMemPrtOfDeterministic p nba s x i hdet
      hq htr hprt
  · exact RawState.relocCompFamQtOfMemCompOfMemPrt p nba s (σ.prt i) x i hbrk
      hq htr hprt

/-- A tracked run that stays in one responsibility remains in that tuple for
an admissible family. -/
lemma runFamMemCompOfMemPrtFromOfAdmissible [Fintype Q]
    (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    {p : PluginFamily Q Symbol σ} (h : AdmissibleRuleCases nba σ p)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q σ) {u : ℕ → Q}
    (i : Fin σ.m) (N : ℕ)
    (hN : u N ∈ ((RawState.runFam p nba dec σs s0 w N).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs s0 w n).comps i).Qt := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ m hm ih =>
    rw [show RawState.runFam p nba dec σs s0 w (m + 1)
        = (RawState.runFam p nba dec σs s0 w m).finalStepFam
            p nba (w m) dec σs from rfl]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    exact relocCompFamQtOfMemCompOfMemPrtOfAdmissible nba h _ (w m) i ih
      (hrun m) (hprt (m + 1) (by omega))

end LeanNbadet.Determinize
