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

end LeanNbadet.Determinize
