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

/-- A plugin family tracks every NBA run through the tuple responsible for the
    run's current state. -/
def FamilyTracksRun [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) : Prop :=
  ∀ {u : ℕ → Q} {w : ωSequence Symbol},
    u 0 ∈ nba.start →
    (∀ n, nba.Tr (u n) (w n) (u (n + 1))) →
    ∀ n (i : Fin σ.m), u n ∈ σ.prt i →
      u n ∈ ((RawState.runFam p nba dec σs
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
    (hSCC : SCCPreserving nba σ) (htrack : FamilyTracksRun p nba dec σs)
    {u : ℕ → Q} {w : ωSequence Symbol}
    (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∃ N : ℕ, ∃ i : Fin σ.m, ∀ n ≥ N,
      u n ∈ ((RawState.runFam p nba dec σs
        (RawState.initFam p.store nba σ) w n).comps i).Qt := by
  obtain ⟨N, i, hN⟩ := family_eventually_mem_prt nba σ hSCC hrun
  exact ⟨N, i, fun n hn => htrack hstart hrun n i (hN n hn)⟩

end LeanNbadet.Determinize
