/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.SccSetup
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness
public import LeanNbadet.Determinize.Modular.HeuristicFamily
public import LeanNbadet.Determinize.Modular.Scc
public import LeanNbadet.Determinize.Modular.PluginFamily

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

/-- Global rank disjointness for a raw family state: different tuples reserve
    disjoint rank pools. -/
def RankDisjointFam (s : RawState Q σ) : Prop :=
  ∀ i j : Fin σ.m, i ≠ j → Disjoint (s.comps i).rankSet (s.comps j).rankSet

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
  rw [RawState.relocCompFam_eq]
  simp only [hrule, deterministicComponentRule]
  rw [standardRelocate_Qt (s.stepCompFam p nba x i)
    (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepPool + i.val) (s.stepPool + σ.m) _ _ _ _]
  exact Or.inl ⟨hstep, fun hqW => hqW.2 hprt⟩


/-- For standard/deterministic rules, a relocated tuple is contained in its
    responsibility set. -/
lemma relocCompFamQtSubsetPrtOfNoDeferral (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol) (j : Fin σ.m)
    (hrule : p.component.ruleOf j = standardComponentRule ∨
      p.component.ruleOf j = deterministicComponentRule) :
    (s.relocCompFam p nba x j).Qt ⊆ σ.prt j := by
  intro q hq
  rw [RawState.relocCompFam_eq] at hq
  rcases hrule with h | h <;> rw [h] at hq
  · simp only [standardComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompFam p nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _] at hq
    rcases hq with hq | hq
    · by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)
    · exact hq.1.2
  · simp only [deterministicComponentRule] at hq
    rw [standardRelocate_Qt (s.stepCompFam p nba x j) (s.WiFam p nba x j)
      (s.SnewFam p nba x j) (s.stepPool + j.val) (s.stepPool + σ.m) _ _ _ _] at hq
    rcases hq with hq | hq
    · by_contra hprt
      exact hq.2 (by rw [RawState.WiFam]; exact ⟨hq.1, hprt⟩)
    · exact hq.1.2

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

/-- The extended setup covers every state. -/
lemma extSetup_prt_union [Fintype Q] (nba : NA.Buchi Q Symbol) :
    (⋃ j, (extSetup nba).prt j) = (Set.univ : Set Q) := by
  have hU := sccPreserving_U_eq_univ nba (extSetup nba) (extSetup_sccPreserving nba)
  simpa [Relocate.U] using hU

end LeanNbadet.Determinize
