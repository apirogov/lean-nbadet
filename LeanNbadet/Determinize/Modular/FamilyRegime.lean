/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.WeakBreakpoint
public import LeanNbadet.Determinize.Modular.Scc

/-!
# Common family-settling interface

This file isolates the construction-independent part of the modular
case-split argument:

* an accepting run eventually stays in one responsibility `prt i`
  (`eventually_mem_prt_of_scc`, independent of the chosen component rules);
* if a plugin family tracks the run in its responsible tuple, the run
  eventually stays inside that tuple's tracked set.

The per-tuple terminal-regime correctness arguments can then be applied from
that point on, uniformly for standard, breakpoint, deterministic and ranked
buffer tuples.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- A plugin family tracks an NBA run in tuple `i` from time `N` on, provided
    the run stays in `prt i` from then on. -/
def FamilyTracksFrom [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (N : ℕ) (i : Fin σ.m) (u : ℕ → Q)
    (w : ωSequence Symbol) : Prop :=
  (∀ n ≥ N, u n ∈ σ.prt i) →
    ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt

/-- The construction-independent settling prefix: under SCC preservation an
    infinite run eventually stays in one responsibility set. -/
lemma family_eventually_mem_prt [Finite Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (hSCC : SCCPreserving nba σ)
    {u : ℕ → Q} {w : ωSequence Symbol}
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N, u n ∈ σ.prt i :=
  eventually_mem_prt_of_scc nba σ hSCC u fun n => ⟨w n, hrun n⟩

/-- **Family run settling:** a tracking plugin family eventually contains the
    accepting run in one tuple's tracked set. -/
lemma family_final_tuple [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (p : PluginFamily Q Symbol σ)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hSCC : SCCPreserving nba σ)
    {u : ℕ → Q} {w : ωSequence Symbol}
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (htrack : ∀ (N : ℕ) (i : Fin σ.m), FamilyTracksFrom p nba dec σs N i u w) :
    ∃ N : ℕ, ∃ i : Fin σ.m,
      (∀ n ≥ N, u n ∈ σ.prt i) ∧
      ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps i).Qt := by
  obtain ⟨N, i, hN⟩ := family_eventually_mem_prt nba σ hSCC hrun
  exact ⟨N, i, hN, htrack N i hN⟩

/-- **Family run shift:** after `N` steps, the remaining run is the run from
    the current raw state on the dropped word. -/
lemma runFam_shift [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (s0 : RawState Q σ) (w : ωSequence Symbol) (N : ℕ) :
    ∀ t, RawState.runFam p nba dec σs s0 w (N + t)
      = RawState.runFam p nba dec σs
          (RawState.runFam p nba dec σs s0 w N) (ωSequence.drop N w) t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N + (t + 1) = (N + t) + 1 from by omega, RawState.runFam_succ, ih,
      RawState.runFam_succ, ωSequence.drop]
    congr 1
    exact congrArg w (Nat.add_comm N t)

/-- Global rank disjointness for a raw family state: different tuples reserve
    disjoint rank pools. -/
def RankDisjointFam (s : RawState Q σ) : Prop :=
  ∀ i j : Fin σ.m, i ≠ j → Disjoint (s.comps i).rankSet (s.comps j).rankSet

/-- The initial family state has globally disjoint tuple ranks. -/
lemma initFam_rankDisjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol) :
    RankDisjointFam (RawState.initFam p.store nba σ) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hr hr'
  change r ∈ ((RawState.initFam p.store nba σ).comps i).rankSet at hr
  change r ∈ ((RawState.initFam p.store nba σ).comps j).rankSet at hr'
  simp only [RawState.initFam, MComponent.rankSet] at hr hr'
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hr'
  have hav : (i : ℕ) = r := by simpa using congrArg Fin.val ha
  have hbv : (j : ℕ) = r := by simpa using congrArg Fin.val hb
  exact hij (Fin.ext (by omega))


/-- The mixed breakpoint/standard family tracks a run from time `0` whenever
    the run starts in tuple `i`'s responsibility set and never leaves it. -/
lemma breakpointWithStandardFamily_familyTracksFromZero [Fintype Q]
    (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q) (i0 : Fin σ.m) (A : Set Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q}
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (i : Fin σ.m) :
    FamilyTracksFrom (breakpointWithStandardFamily σ i0 A) nba dec σs 0 i u w := by
  intro hprt
  have h0 : u 0 ∈ ((RawState.initFam (breakpointWithStandardFamily σ i0 A).store
      nba σ).comps i).Qt := by
    simp [RawState.initFam, MComponent.Qt, hstart, hprt 0 (Nat.zero_le 0)]
  intro n _hn
  exact RawState.runFamMemCompOfMemPrt nba i0 A dec σs _ w i h0
    (fun n => hprt n (Nat.zero_le n)) hrun n


/-- **Entry dichotomy for the weak breakpoint tuple.**  A run staying in the
    accepting states either eventually enters tuple `0`'s track set, or tuple
    `0`'s track set is nonempty at every step. -/
lemma weakRunZeroEventuallyCompOrNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q (weakBreakpointSetup nba)) {u : ℕ → Q}
    (h0 : u 0 ∈ (s0.comps 0).Qt ∨ u 0 ∈ s0.store)
    (hA : ∀ n, u n ∈ acceptingStates nba)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    (∃ N, ∀ n ≥ N, u n ∈ ((RawState.runFam (weakBreakpointFamily nba) nba dec σs
        s0 w n).comps 0).Qt) ∨
      (∀ n, Set.Nonempty
        ((RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n).comps 0).Qt) := by
  let S : ℕ → RawState Q (weakBreakpointSetup nba) := fun n =>
    RawState.runFam (weakBreakpointFamily nba) nba dec σs s0 w n
  have hor : ∀ n, u n ∈ ((S n).comps 0).Qt ∨ u n ∈ (S n).store := by
    intro n
    induction n with
    | zero => simpa [S] using h0
    | succ n ih =>
      rcases ih with hcomp | hstore
      · left
        rw [show S (n + 1) = (S n).finalStepFam
          (weakBreakpointFamily nba) nba (w n) dec σs from rfl]
        apply RawState.relocCompFam_Qt_subset_finalCompCFam
        exact weak_step_to_reloc_zero_of_mem_accept nba (S n) (w n) (hA (n + 1)) (by
          rw [weak_step_zero_Qt]
          exact LTS.mem_setImage.mpr ⟨u n, hcomp, hrun n⟩)
      · have hstepStore : u (n + 1) ∈
            (S n).stepStoreFam (weakBreakpointFamily nba) nba (w n) := by
          rw [weak_stepStoreFam]
          exact LTS.mem_setImage.mpr ⟨u n, hstore, hrun n⟩
        rcases weak_mem_store_or_reloc_zero_of_mem_stepStore nba (S n) (w n) hstepStore with
          hst | hco
        · right
          simpa [S, RawState.finalStepFam] using hst
        · left
          rw [show S (n + 1) = (S n).finalStepFam
            (weakBreakpointFamily nba) nba (w n) dec σs from rfl]
          exact RawState.relocCompFam_Qt_subset_finalCompCFam
            (weakBreakpointFamily nba) nba (S n) (w n) dec σs 0 hco
  have hstay : ∀ N, u N ∈ ((S N).comps 0).Qt → ∀ m ≥ N, u m ∈ ((S m).comps 0).Qt := by
    intro N hN m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = N + t := ⟨m - N, by omega⟩
    have hshift := weakRunZeroMemFrom nba dec σs (ωSequence.drop N w) (S N)
      (u := fun t => u (N + t)) (h0 := by simpa [S] using hN)
      (hA := fun t => hA (N + t))
      (hrun := fun t => by
        simpa [ωSequence.drop, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          using hrun (N + t)) t
    have hstate : S (N + t) =
        RawState.runFam (weakBreakpointFamily nba) nba dec σs (S N) (ωSequence.drop N w) t :=
      runFam_shift (weakBreakpointFamily nba) nba dec σs s0 w N t
    rw [hstate]
    exact hshift
  by_cases hev : ∃ N, ∀ n ≥ N, u n ∈ ((S n).comps 0).Qt
  · exact Or.inl hev
  · right
    have hno : ∀ n, u n ∉ ((S n).comps 0).Qt := by
      intro n hcomp
      exact hev ⟨n, hstay n hcomp⟩
    intro n
    have hstore : u n ∈ (S n).store := (hor n).resolve_left (hno n)
    by_contra hQt
    have hempty : ((S n).comps 0).Qt = ∅ := Set.not_nonempty_iff_eq_empty.mp hQt
    have hrel : u (n + 1) ∈ ((S n).relocCompFam (weakBreakpointFamily nba) nba (w n) 0).Qt :=
      weakStoreSuccMemRelocZeroOfBreakpoint nba (S n) (w n) hstore (hrun n) (hA (n + 1)) (by
        simp [RawState.stepCompFam, RawState.stepCompOf, weakBreakpointFamily_rule_zero,
          acceptingBreakpointComponentRule, MComponent.step_Qt, hempty,
          LTS.setImage_empty])
    have hcomp : u (n + 1) ∈ ((S (n + 1)).comps 0).Qt := by
      rw [show S (n + 1) = (S n).finalStepFam
        (weakBreakpointFamily nba) nba (w n) dec σs from rfl]
      exact RawState.relocCompFam_Qt_subset_finalCompCFam
        (weakBreakpointFamily nba) nba (S n) (w n) dec σs 0 hrel
    exact hno (n + 1) hcomp



/-- A deterministic-tuple successor that stays in the tuple's responsibility
    set survives relocation into the same tuple. -/
lemma relocCompFamQtOfMemCompOfMemPrtOfDeterministic (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (i : Fin σ.m)
    (hrule : p.component.ruleOf i = deterministicComponentRule) {q q' : Q}
    (hq : q ∈ (s.comps i).Qt) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    q' ∈ (s.relocCompFam p nba x i).Qt := by
  have hstep : q' ∈ (s.stepCompFam p nba x i).Qt := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hrule, deterministicComponentRule_step_Qt]
    exact LTS.mem_setImage.mpr ⟨q, hq, htr⟩
  rw [RawState.relocCompFam, RawState.relocCompOf, RawState.relocCompStoreOf]
  simp only [hrule, deterministicComponentRule]
  rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x i)
    (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
  exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩


/-- A deterministic-tuple successor that is accepting and stays in the tuple's
    responsibility set makes the global green set nonempty. -/
lemma detGreenNonemptyOfTrackedSucc [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (i : Fin σ.m)
    (hrule : p.component.ruleOf i = deterministicComponentRule)
    {q q' : Q} {pos : Fin (s.comps i).arity}
    (hq : q ∈ (s.comps i).sets pos) (htr : nba.Tr q x q') (hqA : q' ∈ nba.accept)
    (hprt : q' ∈ σ.prt i) (dec : ∀ t : Set Q, Decidable t.Nonempty) :
    (s.greenFam p nba x dec).Nonempty := by
  have hstep : q' ∈ (s.stepCompFam p nba x i).Qt := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hrule, deterministicComponentRule_step_Qt]
    exact LTS.mem_setImage.mpr
      ⟨q, (MComponent.mem_Qt (c := s.comps i)).mpr ⟨pos, hq⟩, htr⟩
  have hrel : q' ∈ (s.relocCompFam p nba x i).Qt :=
    relocCompFamQtOfMemCompOfMemPrtOfDeterministic p nba s x i hrule
      ((MComponent.mem_Qt (c := s.comps i)).mpr ⟨pos, hq⟩) htr hprt
  have hqunion : q' ∈ ⋃ j : Fin (s.relocCompFam p nba x i).toPreSlice.length,
      ((s.relocCompFam p nba x i).toPreSlice.get j).s := by
    rw [MacroState.toPreSlice_Qt]
    exact hrel
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hqunion
  let e : PreEntry Q := (s.relocCompFam p nba x i).toPreSlice.get j
  have he_mem : e ∈ (s.relocCompFam p nba x i).toPreSlice := List.get_mem _ _
  have hne : e.s.Nonempty := ⟨q', hj⟩
  obtain ⟨e', he', hset⟩ := nonempty_entry_survives_prune
    (s.relocCompFam p nba x i).toPreSlice e he_mem hne
  have he'prune : e' ∈ (s.pruneCompFam p nba x dec i).slice := by
    simpa [RawState.pruneCompFam] using he'
  have hgreen : e'.r ∈ ((p.component.ruleOf i).signals nba
      (s.pruneCompFam p nba x dec i)).1 := by
    rw [hrule]
    exact ⟨e', he'prune, rfl, q', by rw [hset]; exact hj, hqA⟩
  rw [RawState.greenFam]
  exact ⟨e'.r, Set.mem_iUnion.mpr ⟨i, hgreen⟩⟩

/-- **No-deferral tracking, one step.**  For a family whose rules are standard
    or deterministic, with an empty store rule and full responsibility
    coverage, every successor of a tracked state is tracked. -/
lemma trackedFinalStepFamOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (x : Symbol)
    (hrule : ∀ i : Fin σ.m, p.component.ruleOf i = standardComponentRule ∨
      p.component.ruleOf i = deterministicComponentRule)
    (hcov : ∀ q : Q, ∃ j : Fin σ.m, q ∈ σ.prt j)
    (s : RawState Q σ) (hs : s.store = ∅) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {q q' : Q} (hq : q ∈ s.Tracked) (htr : nba.Tr q x q') :
    q' ∈ (s.finalStepFam p nba x dec σs).Tracked := by
  rw [RawState.mem_tracked] at hq ⊢
  rcases hq with hst | ⟨i, hi⟩
  · rw [hs] at hst
    exact absurd hst (by simp)
  · have hstep : q' ∈ (s.stepCompFam p nba x i).Qt := by
      rw [RawState.stepCompFam, RawState.stepCompOf]
      rcases hrule i with h | h
      · rw [h]
        simp only [standardComponentRule, MComponent.step_Qt]
        exact LTS.mem_setImage.mpr ⟨q, hi, htr⟩
      · rw [h, deterministicComponentRule_step_Qt]
        exact LTS.mem_setImage.mpr ⟨q, hi, htr⟩
    have hcomp : ∀ j : Fin σ.m, q' ∈ (s.stepCompFam p nba x j).Qt → q' ∈ σ.prt j →
        q' ∈ ((s.finalStepFam p nba x dec σs).comps j).Qt := by
      intro j hj hjprt
      apply RawState.relocCompFam_Qt_subset_finalCompCFam
      rw [RawState.relocCompFam, RawState.relocCompOf, RawState.relocCompStoreOf]
      rcases hrule j with h | h <;> rw [h]
      · simp only [standardComponentRule]
        rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x j) (s.WiFam p nba x j)
          (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
        exact Or.inl ⟨hj, fun hqW => hqW.2 hjprt⟩
      · simp only [deterministicComponentRule]
        rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x j) (s.WiFam p nba x j)
          (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
        exact Or.inl ⟨hj, fun hqW => hqW.2 hjprt⟩
    by_cases hprti : q' ∈ σ.prt i
    · exact Or.inr ⟨i, by simpa using hcomp i hstep hprti⟩
    · obtain ⟨j, hjprt⟩ := hcov q'
      have hwall : q' ∈ s.WallFam p nba x := by
        rw [RawState.WallFam]
        refine Or.inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        rw [RawState.WiFam]
        exact ⟨hstep, hprti⟩
      by_cases hstepj : q' ∈ (s.stepCompFam p nba x j).Qt
      · exact Or.inr ⟨j, by simpa using hcomp j hstepj hjprt⟩
      · have hnew : q' ∈ s.SnewFam p nba x j := by
          rw [RawState.SnewFam]
          exact ⟨⟨hwall, hjprt⟩, hstepj⟩
        have hincomp : q' ∈ (s.relocCompFam p nba x j).Qt := by
          rw [RawState.relocCompFam, RawState.relocCompOf, RawState.relocCompStoreOf]
          rcases hrule j with h | h <;> rw [h]
          · simp only [standardComponentRule]
            rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x j) (s.WiFam p nba x j)
              (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
            exact Or.inr hnew
          · simp only [deterministicComponentRule]
            rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x j) (s.WiFam p nba x j)
              (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _]
            exact Or.inr hnew
        exact Or.inr ⟨j, RawState.relocCompFam_Qt_subset_finalCompCFam
          p nba s x dec σs j hincomp⟩

/-- **No-deferral run tracking.**  Under a valid SCC assignment (full
    coverage), standard/deterministic rules and an empty store rule, every
    state of every NBA run is in a ranked tuple. -/
lemma runFamTrackedOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        p.component.ruleOf i = deterministicComponentRule)
    (hstore : p.store = emptyStoreRule)
    (hcov : ∀ q : Q, ∃ j : Fin σ.m, q ∈ σ.prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).Tracked := by
  intro n
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := hcov (u 0)
    rw [RawState.runFam_zero, RawState.mem_tracked]
    right
    refine ⟨i, ?_⟩
    simp [RawState.initFam, MComponent.Qt, hstart, hi]
  | succ n ih =>
    rw [RawState.runFam_succ]
    exact trackedFinalStepFamOfNoDeferral p nba (w n) hrule hcov _
      (RawState.runFamStoreEmptyOfNoDeferral p nba hrule hstore dec σs w n)
      dec σs ih (hrun n)


/-- For standard/deterministic rules, a relocated tuple is contained in its
    responsibility set. -/
lemma relocCompFamQtSubsetPrtOfNoDeferral (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = standardComponentRule ∨
      p.component.ruleOf j = deterministicComponentRule) :
    (s.relocCompFam p nba x j).Qt ⊆ σ.prt j := by
  intro q hq
  rw [RawState.relocCompFam, RawState.relocCompOf, RawState.relocCompStoreOf] at hq
  rcases hrule with h | h <;> rw [h] at hq
  · simp only [standardComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _] at hq
    rcases hq with hq | hq
    · by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)
    · exact hq.1.2
  · simp only [deterministicComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompOf p.component.ruleOf nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _] at hq
    rcases hq with hq | hq
    · by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)
    · exact hq.1.2

/-- For standard/deterministic rules, every run tuple is contained in its
    responsibility set. -/
lemma runFamCompsQtSubsetPrtOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        p.component.ruleOf i = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (j : Fin σ.m) :
    ∀ n, ((RawState.runFam p nba dec σs (RawState.initFam p.store nba σ) w n).comps j).Qt
      ⊆ σ.prt j := by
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
      (relocCompFamQtSubsetPrtOfNoDeferral p nba _ (w n) j (hrule j))

/-- **SCC-assignment principle, no-deferral form.**  A run staying in its
    responsibility set is tracked by that tuple at every step. -/
lemma runFamMemCompOfMemPrtOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        p.component.ruleOf i = deterministicComponentRule)
    (hstore : p.store = emptyStoreRule)
    (hcov : ∀ q : Q, ∃ j : Fin σ.m, q ∈ σ.prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (i : Fin σ.m)
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ n, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt := by
  intro n
  have htr := runFamTrackedOfNoDeferral p nba hrule hstore hcov dec σs w hstart hrun n
  have hempty := RawState.runFamStoreEmptyOfNoDeferral p nba hrule hstore dec σs w n
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨j, hj⟩
  · rw [hempty] at hst
    exact absurd hst (by simp)
  · have hjprt : u n ∈ σ.prt j :=
      runFamCompsQtSubsetPrtOfNoDeferral p nba hrule dec σs w j n hj
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (σ.prt_disjoint j i hne) hjprt) (hprt n)
    subst hji
    exact hj


/-- Tuple persistence from a time `N`: once a run is in tuple `i` and stays in
    its responsibility set, standard/deterministic relocation keeps it there. -/
lemma runFamMemCompOfMemPrtFromOfNoDeferral [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (hrule : ∀ i : Fin σ.m,
      p.component.ruleOf i = standardComponentRule ∨
        p.component.ruleOf i = deterministicComponentRule)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (s0 : RawState Q σ) {u : ℕ → Q} (i : Fin σ.m) (N : ℕ)
    (hN : u N ∈ ((RawState.runFam p nba dec σs s0 w N).comps i).Qt)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt i)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs s0 w n).comps i).Qt := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ m hm ih =>
    rw [show RawState.runFam p nba dec σs s0 w (m + 1) =
      (RawState.runFam p nba dec σs s0 w m).finalStepFam p nba (w m) dec σs from rfl]
    apply RawState.relocCompFam_Qt_subset_finalCompCFam
    rcases hrule i with h | h
    · exact RawState.relocCompFamQtOfMemCompOfMemPrtOfStandard p nba _ (w m) i h ih
        (hrun m) (hprt (m + 1) (by omega))
    · exact relocCompFamQtOfMemCompOfMemPrtOfDeterministic p nba _ (w m) i h ih
        (hrun m) (hprt (m + 1) (by omega))

/-- **Eventual SCC tracking.**  Under a valid SCC assignment (full coverage),
    standard/deterministic rules and an empty store rule, a run that stays in
    `prt i` from `N` on is tracked by tuple `i` from `N` on. -/
lemma runFamMemCompOfMemPrtEventuallyOfNoDeferral [Fintype Q]
    (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (hrule : ∀ i : Fin σ.m, p.component.ruleOf i = standardComponentRule ∨
      p.component.ruleOf i = deterministicComponentRule)
    (hstore : p.store = emptyStoreRule)
    (hcov : ∀ q : Q, ∃ j : Fin σ.m, q ∈ σ.prt j)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (i : Fin σ.m) (N : ℕ)
    (hprt : ∀ n ≥ N, u n ∈ σ.prt i) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam p nba dec σs
      (RawState.initFam p.store nba σ) w n).comps i).Qt := by
  have htr := runFamTrackedOfNoDeferral p nba hrule hstore hcov dec σs w hstart hrun N
  have hempty := RawState.runFamStoreEmptyOfNoDeferral p nba hrule hstore dec σs w N
  rw [RawState.mem_tracked] at htr
  rcases htr with hst | ⟨j, hj⟩
  · rw [hempty] at hst
    exact absurd hst (by simp)
  · have hjprt : u N ∈ σ.prt j :=
      runFamCompsQtSubsetPrtOfNoDeferral p nba hrule dec σs w j N hj
    have hji : j = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (σ.prt_disjoint j i hne) hjprt) (hprt N le_rfl)
    subst hji
    exact runFamMemCompOfMemPrtFromOfNoDeferral p nba hrule dec σs w
      (RawState.initFam p.store nba σ) j N hj hprt hrun


/-- Deterministic-SCC heuristic family over the extended setup: active SCC
    tuples use the deterministic rule, the rejecting buffer uses the standard
    rule, and the unmanaged store is empty. -/
noncomputable def extDeterministicFamily [Fintype Q] (nba : NA.Buchi Q Symbol) :
    PluginFamily Q Symbol (extSetup nba) := by
  classical
  exact
    { component := ⟨fun j =>
        if j = extBufferIndex nba then standardComponentRule else deterministicComponentRule⟩
      store := emptyStoreRule }

@[simp] lemma extDeterministicFamily_store [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (extDeterministicFamily nba).store = emptyStoreRule := rfl

/-- Every rule of the extended deterministic family is standard or
    deterministic. -/
lemma extDeterministicFamily_ruleOf_cases [Fintype Q] (nba : NA.Buchi Q Symbol)
    (j : Fin (extSetup nba).m) :
    (extDeterministicFamily nba).component.ruleOf j = standardComponentRule ∨
      (extDeterministicFamily nba).component.ruleOf j = deterministicComponentRule := by
  classical
  by_cases hj : j = extBufferIndex nba
  · subst hj
    exact Or.inl (by
      unfold extDeterministicFamily
      dsimp only
      exact ite_eq_left rfl)
  · exact Or.inr (by
      unfold extDeterministicFamily
      dsimp only
      exact ite_eq_right hj)


/-- The active-SCC tuples of the extended deterministic family use the
    deterministic rule. -/
lemma extDeterministicFamily_ruleOf_active [Fintype Q] (nba : NA.Buchi Q Symbol)
    (i : Fin (extSetup nba).m) (hi : i ≠ extBufferIndex nba) :
    (extDeterministicFamily nba).component.ruleOf i = deterministicComponentRule := by
  classical
  unfold extDeterministicFamily
  dsimp only
  exact ite_eq_right hi

/-- The extended setup covers every state. -/
lemma extSetup_prt_union [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (⋃ j, (extSetup nba).prt j) = (Set.univ : Set Q) := by
  have hU := sccPreserving_U_eq_univ nba (extSetup nba) (extSetup_sccPreserving nba)
  simpa [Relocate.U] using hU

/-- The extended setup covers every state, pointwise. -/
lemma extSetup_prt_covers [Fintype Q] (nba : NA.Buchi Q Symbol) (q : Q) :
    ∃ j : Fin (extSetup nba).m, q ∈ (extSetup nba).prt j := by
  have hunion := extSetup_prt_union nba
  have hq : q ∈ ⋃ j, (extSetup nba).prt j := by
    rw [hunion]
    exact Set.mem_univ q
  exact Set.mem_iUnion.mp hq


/-- **Valid extended SCC assignment.**  Every state of every NBA run is in a
    ranked tuple of the extended deterministic family. -/
lemma extDeterministicFamily_runTracked [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ (RawState.runFam (extDeterministicFamily nba) nba dec σs
      (RawState.initFam (extDeterministicFamily nba).store nba
        (extSetup nba)) w n).Tracked :=
  runFamTrackedOfNoDeferral (extDeterministicFamily nba) nba
    (extDeterministicFamily_ruleOf_cases nba) (extDeterministicFamily_store nba)
    (extSetup_prt_covers nba) dec σs w hstart hrun

/-- **Accepting run in its ranked tuple.**  A run that settles in `prt i` from
    `N` is tracked by tuple `i` of the extended deterministic family from `N`
    on. -/
lemma extDeterministicFamily_tracksEventually [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) (i : Fin (extSetup nba).m) (N : ℕ)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∀ n ≥ N, u n ∈ ((RawState.runFam (extDeterministicFamily nba) nba dec σs
      (RawState.initFam (extDeterministicFamily nba).store nba
        (extSetup nba)) w n).comps i).Qt :=
  runFamMemCompOfMemPrtEventuallyOfNoDeferral (extDeterministicFamily nba) nba
    (extDeterministicFamily_ruleOf_cases nba) (extDeterministicFamily_store nba)
    (extSetup_prt_covers nba) dec σs w hstart hrun i N hprt


/-- **Eventual green activity.**  For an accepting run settling in the active
    tuple `i` of the extended deterministic family, the global green set is
    nonempty at every sufficiently late step. -/
lemma extDeterministicFamily_greenNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (i : Fin (extSetup nba).m) (hi : i ≠ extBufferIndex nba) (N : ℕ)
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hA : ∀ n, u n ∈ acceptingStates nba) (n : ℕ) (hn : N ≤ n) :
    (RawState.runFam (extDeterministicFamily nba) nba dec σs
      (RawState.initFam (extDeterministicFamily nba).store nba (extSetup nba)) w n).greenFam
      (extDeterministicFamily nba) nba (w n) dec |>.Nonempty := by
  have htrack := extDeterministicFamily_tracksEventually nba dec σs w hstart hrun i N hprt n hn
  rw [MComponent.mem_Qt] at htrack
  obtain ⟨pos, hpos⟩ := htrack
  exact detGreenNonemptyOfTrackedSucc (extDeterministicFamily nba) nba _ (w n) i
    (extDeterministicFamily_ruleOf_active nba i hi) hpos (hrun n)
    (acceptingStates_subset_accept nba (hA (n + 1)))
    (hprt (n + 1) (by omega)) dec

end LeanNbadet.Determinize
