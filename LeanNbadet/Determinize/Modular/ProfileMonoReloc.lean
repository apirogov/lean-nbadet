/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RightNoEntry

/-!
# Relocate-aware profile monotonicity (global ranks, no tuple closure)

Building blocks for the faithful modular step analysis: the modular
construction is handled directly on `finalComp` / `mPruneOf` at the global rank
scale (`rankShift (allRanks)`), with no `settledSpec` / `hsub` / `hSnew`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

/-- **Survivor → `finalComp` group.**  A survivor `e'` of tuple `i`'s modular
    prune lies inside a single `finalComp` group (the group of its position
    under the merge strategy `σs.choose`).  Relocate-aware, no `hsub`. -/
lemma finalComp_group_of_survivor (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (e' : PreEntry Q) (he' : e' ∈ (mPruneOf nba s x dec i).slice) :
    ∃ g : Fin (finalComp nba s x dec σs i).arity,
      e'.s ⊆ (finalComp nba s x dec σs i).sets g := by
  obtain ⟨a, ha_len, ha⟩ := List.mem_iff_getElem.mp he'
  have hm : 0 < (mPruneOf nba s x dec i).slice.length := List.length_pos_of_mem he'
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  set g0 : Fin (σm.grpMax + 1) :=
    ⟨σm.grp ⟨a, ha_len⟩, by have := σm.grp_le_grpMax ⟨a, ha_len⟩; omega⟩ with hg0
  let g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(g0 : ℕ), by
      have hms := mergedSlices_pos nba s x dec σs i hm
      rw [show (finalComp nba s x dec σs i).arity
          = (mergedSlices nba s x dec σs i).length from rfl, hms, mergeSlice_length]
      exact g0.isLt⟩
  refine ⟨g, fun q hq => ?_⟩
  have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice σm g0).s := by
    rw [mem_mergedEntry_s]
    exact ⟨⟨a, ha_len⟩, rfl, ha.symm ▸ hq⟩
  exact finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me

end LeanNbadet.Determinize
