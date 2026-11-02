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


/-- **Rank bridge:** the rank of `mergedSlices`'s `g0`-th entry is the merged
    group rank `mergedEntry … g0` (via `mergeSlice = List.ofFn`). -/
lemma mergedSlices_rank_eq_mergedEntry (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1)) :
    ((mergedSlices nba s x dec σs i).get
        ⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]; exact g0.isLt⟩).r
      = (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) g0).r := by
  have hms := mergedSlices_pos nba s x dec σs i hm
  have hjo : (g0 : ℕ) < (mergeSlice (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    rw [mergeSlice_length]; exact g0.isLt
  rw [List.get_eq_getElem, getElem_congr_coll (i := (g0 : ℕ)) hms]
  exact congrArg PreEntry.r (mergeSlice_getElem
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm) g0 hjo)

/-- **Survivor → `finalComp` group with rank bound.**  A survivor `e'` of tuple
    `i`'s modular prune lies in a single `finalComp` group whose global rank is
    `≤ e'.r`.  Relocate-aware, no `hsub`/cut hypothesis. -/
lemma finalComp_group_rank_of_survivor (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (e' : PreEntry Q) (he' : e' ∈ (mPruneOf nba s x dec i).slice) :
    ∃ g : Fin (finalComp nba s x dec σs i).arity,
      e'.s ⊆ (finalComp nba s x dec σs i).sets g ∧
      ((finalComp nba s x dec σs i).rank g).val ≤ e'.r := by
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
  have hms := mergedSlices_pos nba s x dec σs i hm
  refine ⟨g, ?_, ?_⟩
  · intro q hq
    have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice σm g0).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨a, ha_len⟩, rfl, ha.symm ▸ hq⟩
    exact finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  · rw [finalComp_rank_val]
    rw [show ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm g0).r
        from mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0]
    have hle : (mergedEntry (mPruneOf nba s x dec i).slice σm g0).r ≤ e'.r := by
      have hij : σm.grp ⟨a, ha_len⟩ = (g0 : ℕ) := rfl
      have h := mergedEntry_rank_le_of_grp' σm
        (⟨a, ha_len⟩ : Fin (mPruneOf nba s x dec i).slice.length) g0 hij
      exact le_trans h (le_of_eq (congrArg PreEntry.r ha))
    exact le_trans (rankShift_allRanks_le nba s x dec σs _) hle

/-- **Run successor's `finalComp` rank bound.**  Combining survival and the
    group/rank bound: for an accepting reduced successor the `finalComp` group
    rank is `≤ poolSize + offset i + p` (fresh child), and for a non-accepting
    one `≤ (s.comps i).rank p` (inherited right child).  Fully relocate-aware. -/
lemma reducedSucc_finalComp_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity) (q : Q)
    (hmem : q ∈ MComponent.reducedSucc nba (s.comps i) p x)
    (hq_prt : q ∈ σ.prt i) :
    (q ∈ nba.accept →
        ∃ g : Fin (finalComp nba s x dec σs i).arity,
          q ∈ (finalComp nba s x dec σs i).sets g ∧
          ((finalComp nba s x dec σs i).rank g).val
            ≤ s.poolSize + s.offset i + (p : ℕ))
      ∧ (q ∉ nba.accept →
        ∃ g : Fin (finalComp nba s x dec σs i).arity,
          q ∈ (finalComp nba s x dec σs i).sets g ∧
          ((finalComp nba s x dec σs i).rank g).val ≤ ((s.comps i).rank p : ℕ)) := by
  obtain ⟨hL, hR⟩ := reducedSucc_survivor nba s x dec i p q hmem hq_prt
  constructor
  · intro hacc
    obtain ⟨e', he', hq', hle⟩ := hL hacc
    obtain ⟨g, hgset, hgr⟩ := finalComp_group_rank_of_survivor nba s x dec σs i e' he'
    exact ⟨g, hgset hq', le_trans hgr hle⟩
  · intro hnacc
    obtain ⟨e', he', hq', hle⟩ := hR hnacc
    obtain ⟨g, hgset, hgr⟩ := finalComp_group_rank_of_survivor nba s x dec σs i e' he'
    exact ⟨g, hgset hq', le_trans hgr hle⟩

end LeanNbadet.Determinize
