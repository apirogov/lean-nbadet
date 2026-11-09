/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RightNoEntry
public import LeanNbadet.Determinize.Modular.TerminalRegime

/-!
# Relocate-aware profile monotonicity (global ranks, no tuple closure)

Building blocks for the faithful modular step analysis: the modular
construction is handled directly on `finalComp` / `mPruneOf` at the global rank
scale (`rankShift (allRanks)`), with no `settledSpec` / `hsub` / `hSnew`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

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

/-- **Weakened-step survivor position.**  A nonempty entry `e` of tuple `i`'s
    `Wᵢ`-weakened step pre-slice survives in `mPruneOf.slice` at some position
    `a`, with the same set and rank `≤ e.r`.  This is the modular (relocate-
    aware) analogue of `prune_slice_getElem_of_nonempty` with the rank bound,
    used to build the merge-position ψ. -/
lemma mPruneOf_survivor_pos (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)))
    (hne : e.s.Nonempty) :
    ∃ (a : ℕ) (ha : a < (mPruneOf nba s x dec i).slice.length),
      ((mPruneOf nba s x dec i).slice[a]'ha).s = e.s ∧
      ((mPruneOf nba s x dec i).slice[a]'ha).r ≤ e.r := by
  have hmem : e ∈ (((mStep nba s x).comps i).toPreSlice.map
      (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
      ++ [(⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩ : PreEntry Q)]) :=
    List.mem_append_left _ he
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    nonempty_entry_survives_prune_rank_le _ e hmem hne
  rw [← mPruneOf_slice_eq] at he'mem
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp he'mem
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hae]; exact he's
  · rw [hae]; exact he'r

/-- **Weakened right-child group (ψ-rank core).**  If the `Wᵢ`-weakened right
    child of position `p` is nonempty, it lies inside a single `finalComp` group
    whose global rank is `≤ (s.comps i).rank p` (the inherited right-child rank).
    This is the relocate-aware `hpsi`-rank fact, built from
    `mPruneOf_survivor_pos` + `finalComp_group_rank_of_survivor`. -/
lemma rightChild_weakened_group (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ g : Fin (finalComp nba s x dec σs i).arity,
      (MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i) ⊆
        (finalComp nba s x dec σs i).sets g ∧
      ((finalComp nba s x dec σs i).rank g).val ≤ ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  set jR : Fin ((s.comps i).arity * 2) :=
    ⟨1 + 2 * (p : ℕ), by have := p.isLt; omega⟩ with hjR
  have hsplit : (s.comps i).stepSplit jR = (p, ⟨1, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) p p.isLt ⟨1, by omega⟩
  have hvalR : ¬ ((s.comps i).stepSplit jR).2.val = 0 := by rw [hsplit]; simp
  have hsetR : (s.comps i).stepSet nba x jR = MComponent.rightChild nba (s.comps i) p x := by
    rw [MComponent.stepSet_right (nba := nba) (c := s.comps i) (x := x) (j := jR) hvalR, hsplit]
  have hrankR : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jR).val
      = ((s.comps i).rank p : ℕ) := by
    have hp1 : ((s.comps i).stepSplit jR).1 = p := by rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_right hvalR]
    dsimp only
    rw [hp1]
  set e0 : PreEntry Q :=
    ⟨(s.comps i).stepSet nba x jR,
      ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jR).val⟩ with he0
  have he0_mem : e0 ∈ ((mStep nba s x).comps i).toPreSlice := by
    change e0 ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨jR, rfl⟩
  have heW_mem : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q)
      ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)) :=
    List.mem_map.mpr ⟨e0, he0_mem, rfl⟩
  have hne' : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s.Nonempty := by
    have hset : e0.s = MComponent.rightChild nba (s.comps i) p x := hsetR
    change (e0.s \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
    rw [hset]; exact hne
  obtain ⟨a, ha, hsa, hsr⟩ :=
    mPruneOf_survivor_pos nba s x dec i _ heW_mem hne'
  obtain ⟨g, hgset, hgr⟩ := finalComp_group_rank_of_survivor nba s x dec σs i
    ((mPruneOf nba s x dec i).slice[a]'ha) (List.getElem_mem ha)
  refine ⟨g, ?_, ?_⟩
  · intro q hq
    apply hgset
    rw [hsa]
    have he0s : e0.s = MComponent.rightChild nba (s.comps i) p x := hsetR
    change q ∈ (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s
    rw [he0s]; exact hq
  · refine le_trans hgr ?_
    change ((mPruneOf nba s x dec i).slice[a]'ha).r ≤ ((s.comps i).rank p : ℕ)
    exact le_trans hsr (le_of_eq hrankR)

/-- **Weakened left-child group.**  The `Wᵢ`-weakened left child of position `p`
    (accepting reduced successors) lies inside a single `finalComp` group whose
    global rank is `≤` the fresh child rank `s.poolSize + s.offset i + p`. -/
lemma leftChild_weakened_group (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ g : Fin (finalComp nba s x dec σs i).arity,
      (MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i) ⊆
        (finalComp nba s x dec σs i).sets g ∧
      ((finalComp nba s x dec σs i).rank g).val ≤ s.poolSize + s.offset i + (p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  set jL : Fin ((s.comps i).arity * 2) :=
    ⟨0 + 2 * (p : ℕ), by have := p.isLt; omega⟩ with hjL
  have hsplit : (s.comps i).stepSplit jL = (p, ⟨0, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) p p.isLt ⟨0, by omega⟩
  have hvalL : ((s.comps i).stepSplit jL).2.val = 0 := by rw [hsplit]
  have hsetL : (s.comps i).stepSet nba x jL = MComponent.leftChild nba (s.comps i) p x := by
    rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x) (j := jL) hvalL, hsplit]
  have hrankL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val
      = s.poolSize + s.offset i + (p : ℕ) := by
    have hp1 : ((s.comps i).stepSplit jL).1.val = (p : ℕ) := by rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_left hvalL]
    dsimp only
    rw [hp1]
  set e0 : PreEntry Q :=
    ⟨(s.comps i).stepSet nba x jL,
      ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val⟩ with he0
  have he0_mem : e0 ∈ ((mStep nba s x).comps i).toPreSlice := by
    change e0 ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨jL, rfl⟩
  have heW_mem : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q)
      ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)) :=
    List.mem_map.mpr ⟨e0, he0_mem, rfl⟩
  have hne' : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s.Nonempty := by
    have hset : e0.s = MComponent.leftChild nba (s.comps i) p x := hsetL
    change (e0.s \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
    rw [hset]; exact hne
  obtain ⟨a, ha, hsa, hsr⟩ :=
    mPruneOf_survivor_pos nba s x dec i _ heW_mem hne'
  obtain ⟨g, hgset, hgr⟩ := finalComp_group_rank_of_survivor nba s x dec σs i
    ((mPruneOf nba s x dec i).slice[a]'ha) (List.getElem_mem ha)
  refine ⟨g, ?_, ?_⟩
  · intro q hq
    apply hgset
    rw [hsa]
    have he0s : e0.s = MComponent.leftChild nba (s.comps i) p x := hsetL
    change q ∈ (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s
    rw [he0s]; exact hq
  · refine le_trans hgr ?_
    change ((mPruneOf nba s x dec i).slice[a]'ha).r ≤ s.poolSize + s.offset i + (p : ℕ)
    exact le_trans hsr (le_of_eq hrankL)

/-- **Modular ψ (successor group).**  For a nonempty `Wᵢ`-weakened right child,
    the canonical `finalComp` group of position `p` (chosen from
    `rightChild_weakened_group`).  This is the relocate-aware, globally-ranked
    analogue of `Correctness.Hpsi.hpsi` at a `< k` position. -/
noncomputable def mhpsi (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin (finalComp nba s x dec σs i).arity :=
  (rightChild_weakened_group nba s x dec σs i p hne).choose

/-- The modular ψ group contains the whole weakened right child. -/
lemma mhpsi_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i) ⊆
      (finalComp nba s x dec σs i).sets (mhpsi nba s x dec σs i p hne) :=
  (rightChild_weakened_group nba s x dec σs i p hne).choose_spec.1

/-- The modular ψ group's global rank is `≤ (s.comps i).rank p`. -/
lemma mhpsi_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mhpsi nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) :=
  (rightChild_weakened_group nba s x dec σs i p hne).choose_spec.2


/-! ## Global-dense `hmono_step` (faithful scale: `toRankTuple`, thesis global ranks) -/

namespace MacroState

theorem hmono_step_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k : ℕ) (n : ℕ)
    (hstep_mono : ∀ p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
        u (n + 1) ∈ MComponent.reducedSucc nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) →
        profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile
            ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple p)) :
    profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
  let c := (mRun nba σs dec (mInit nba σ) w n).comps i
  have h_rc_i : u n ∈ c.Qt := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  have h_tr := hrun n
  obtain ⟨pos_n, hidx_n, h_at_n⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have h_pos_i : u n ∈ c.sets pos_n := by
    rw [MComponent.mem_Qt] at h_rc_i
    obtain ⟨j, hj⟩ := h_rc_i
    have h1 := RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hj
    have h2 : j = pos_n := Option.some.inj (h1.symm.trans hidx_n)
    rwa [h2] at hj
  have h_img_pos : u (n + 1) ∈ nba.setImage (c.sets pos_n) (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, h_pos_i, h_tr⟩
  have h_img_qt : u (n + 1) ∈ nba.setImage c.Qt (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n), h_tr⟩
  have h_eq_union : (⋃ j : Fin c.arity, MComponent.reducedSucc nba c j (w n))
      = nba.setImage c.Qt (w n) := MComponent.reducedSucc_union_eq_image nba c (w n)
  rw [← h_eq_union] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos_n : ℕ) := by
    by_contra h_not_le
    have hp_gt : (pos_n : ℕ) < p := by omega
    have h_subset : c.sets pos_n ⊆ c.leftUnion p := by
      intro q hq
      simp only [MComponent.leftUnion, Set.mem_iUnion]
      exact ⟨⟨pos_n, hp_gt⟩, hq⟩
    have h_img_subset : nba.setImage (c.sets pos_n) (w n)
        ⊆ nba.setImage (c.leftUnion p) (w n) := by
      intro q' hq'
      rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'
      exact ⟨s, h_subset hs, htr⟩
    rw [MComponent.reducedSucc] at hp_reduced
    exact absurd (h_img_subset h_img_pos) hp_reduced.2
  have h_step_mono := hstep_mono p hp_reduced
  have hq_p_mem : (c.sets p).Nonempty := by
    rw [MComponent.reducedSucc] at hp_reduced
    obtain ⟨h1, _⟩ := hp_reduced
    rw [LTS.mem_setImage] at h1
    obtain ⟨s, hs, _⟩ := h1
    exact ⟨s, hs⟩
  obtain ⟨q_p, hq_p_mem⟩ := hq_p_mem
  have hq_p_qt : q_p ∈ c.Qt := by
    rw [MComponent.mem_Qt]; exact ⟨p, hq_p_mem⟩
  have h_rc_i' : u n ∈ c.toRankTuple.Qt := h_rc_i
  have hq_p_qt' : q_p ∈ c.toRankTuple.Qt := hq_p_qt
  have h_at_q_p : RankTuple.rankProfileOf c.toRankTuple q_p hq_p_qt'
      = RankTuple.rankProfile c.toRankTuple p :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) q_p hq_p_qt' p hq_p_mem
  have h_at_rho : RankTuple.rankProfileOf c.toRankTuple (u n) h_rc_i'
      = RankTuple.rankProfile c.toRankTuple pos_n :=
    RankTuple.rankProfileOf_eq_of_mem (c := c.toRankTuple) (u n) h_rc_i' pos_n h_pos_i
  have h_pos_mono : profileLEk k (RankTuple.rankProfile c.toRankTuple p)
      (RankTuple.rankProfile c.toRankTuple pos_n) := by
    have h_mono := RankTuple.profile_monotone c.toRankTuple k h_rc_i' hq_p_qt'
      pos_n h_pos_i p hq_p_mem hp_le
    rwa [h_at_rho, h_at_q_p] at h_mono
  rw [← h_at_n] at h_pos_mono
  exact profileLEk_trans k h_step_mono h_pos_mono


/-- **Global-dense `hmono`:** iterating `hmono_step_global`, the run's global
    rank-profile at any later time is `profileLEk k`-dominated by its profile at
    time `N`. -/
theorem hmono_global (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k N : ℕ)
    (hstep_mono : ∀ n p, u (n + 1) ∈ MComponent.reducedSucc nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) →
        profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
          (RankTuple.rankProfile
            ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple p)) :
    ∀ m, profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (N + m))
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt N) := by
  intro m
  induction m with
  | zero => exact Or.inr rfl
  | succ m ih =>
    exact profileLEk_trans k
      (hmono_step_global nba σ σs dec w u i hstart hrun hprt k (N + m)
        (hstep_mono (N + m))) ih

end MacroState

/-- **Weakened right-child survivor position** (with rank bound): the
    `Wᵢ`-weakened right child of `p`, when nonempty, survives at a concrete
    `mPruneOf` position `a` with the same set and rank `≤ (s.comps i).rank p`.
    This exposes the survivor position (needed to build the merge-position ψ and
    its parent correspondence). -/
lemma rightChild_survivor_pos (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (mPruneOf nba s x dec i).slice.length),
      ((mPruneOf nba s x dec i).slice[a]'ha).s
        = (MComponent.rightChild nba (s.comps i) p x
            \ Relocate.Wi σ (mStep nba s x).comps i) ∧
      ((mPruneOf nba s x dec i).slice[a]'ha).r ≤ ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  set jR : Fin ((s.comps i).arity * 2) :=
    ⟨1 + 2 * (p : ℕ), by have := p.isLt; omega⟩ with hjR
  have hsplit : (s.comps i).stepSplit jR = (p, ⟨1, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) p p.isLt ⟨1, by omega⟩
  have hvalR : ¬ ((s.comps i).stepSplit jR).2.val = 0 := by rw [hsplit]; simp
  have hsetR : (s.comps i).stepSet nba x jR = MComponent.rightChild nba (s.comps i) p x := by
    rw [MComponent.stepSet_right (nba := nba) (c := s.comps i) (x := x) (j := jR) hvalR, hsplit]
  have hrankR : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jR).val
      = ((s.comps i).rank p : ℕ) := by
    have hp1 : ((s.comps i).stepSplit jR).1 = p := by rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_right hvalR]
    dsimp only
    rw [hp1]
  set e0 : PreEntry Q :=
    ⟨(s.comps i).stepSet nba x jR,
      ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jR).val⟩ with he0
  have he0_mem : e0 ∈ ((mStep nba s x).comps i).toPreSlice := by
    change e0 ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨jR, rfl⟩
  have heW_mem : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q)
      ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)) :=
    List.mem_map.mpr ⟨e0, he0_mem, rfl⟩
  have hne' : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s.Nonempty := by
    have hset : e0.s = MComponent.rightChild nba (s.comps i) p x := hsetR
    change (e0.s \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
    rw [hset]; exact hne
  obtain ⟨a, ha, hsa, hsr⟩ :=
    mPruneOf_survivor_pos nba s x dec i _ heW_mem hne'
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hsa]
    have he0s : e0.s = MComponent.rightChild nba (s.comps i) p x := hsetR
    change (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s
      = (MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i)
    rw [he0s]
  · exact le_trans hsr (le_of_eq hrankR)

/-- **Modular ψ over an explicit survivor position.**  The `finalComp` group of
    position `p`'s weakened right child, as the merge spec's group of the
    canonical survivor position. -/
noncomputable def mhpsiR (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grpMax + 1) :=
  ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
    ⟨(rightChild_survivor_pos nba s x dec i p hne).choose,
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp_le_grpMax _)⟩

/-- The merge-spec group value of `mhpsiR`. -/
lemma mhpsiR_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mhpsiR nba s x dec σs i p hne : ℕ)
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
        ⟨(rightChild_survivor_pos nba s x dec i p hne).choose,
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩ := rfl

/-- **`mergedEntry` at `mhpsiR` is the canonical survivor** (below the cut). -/
lemma mhpsiR_mergedEntry (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    mergedEntry (mPruneOf nba s x dec i).slice
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose))
        (mhpsiR nba s x dec σs i p hne)
      = (mPruneOf nba s x dec i).slice[(rightChild_survivor_pos nba s x dec i p hne).choose]'
        (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose := by
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have hle := (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.2
  have hlt : ((mPruneOf nba s x dec i).slice[(rightChild_survivor_pos nba s x dec i p hne).choose]'
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r < k :=
    lt_of_le_of_lt hle hjk
  rw [mhpsiR]
  exact mergedEntry_of_lt_k
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm)
    hk ⟨(rightChild_survivor_pos nba s x dec i p hne).choose,
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩ hlt


omit [Fintype Q] in
/-- **Relocated right-child set at `2j+1`:** the relocated component's set at the
    right-child position `2j+1` is `rightChild(j) \ Wᵢ` (via `Fin.castSucc`). -/
lemma relocated_sets_rightChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 1 + 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).sets ⟨1 + 2 * (j : ℕ), hpos⟩
      = MComponent.rightChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨1, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) j j.isLt ⟨1, by omega⟩
  have hvalR : ¬ ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]; simp
  have hsetR : (s.comps i).stepSet nba x ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩
      = MComponent.rightChild nba (s.comps i) j x := by
    rw [MComponent.stepSet_right (nba := nba) (c := s.comps i) (x := x)
      (j := ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩) hvalR, hsplit]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 1 + 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hcast : (⟨1 + 2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
      = Fin.castSucc ⟨1 + 2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
  change ((mReloc nba s x).comps i).sets ⟨1 + 2 * (j : ℕ), hpos⟩ = _
  rw [show ((mReloc nba s x).comps i).sets ⟨1 + 2 * (j : ℕ), hpos⟩
      = StepState.relocatedSets (mStep nba s x) i ⟨1 + 2 * (j : ℕ), hpos⟩ from rfl]
  rw [hcast, StepState.relocatedSets_castSucc, Relocate.Scircle]
  rw [show ((mStep nba s x).comps i).sets ⟨1 + 2 * (j : ℕ), hpos'⟩
      = MComponent.rightChild nba (s.comps i) j x from hsetR]

/-- **`MergeStrategy.choose` is proof-irrelevant in the nonempty bound:** the
    merge spec returned by a strategy does not depend on the particular proof of
    `0 < ps.length`. -/
lemma choose_irrel {Q : Type*} (σs : MergeStrategy Q) (ps : PreSlice Q) (k : ℕ) (G : Set ℕ)
    (h₁ h₂ : 0 < ps.length) :
    σs.choose ps k G h₁ = σs.choose ps k G h₂ := rfl

omit [Fintype Q] in
/-- **Relocated pre-slice right-child set:** the relocated pre-slice's entry at
    the right-child position `1+2j` has set `rightChild(j) \ Wᵢ`. -/
lemma relocated_preSlice_sets_rightChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hj : 1 + 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hj)).s
      = MComponent.rightChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  rw [toPreSlice_getElem]
  exact relocated_sets_rightChild nba s x i j hj

/-- **Slot-map monotonicity (`mhpsi_pos_lt`):** for `< k` positions `j₁ < j₂`,
    the modular ψ-group of `j₁`'s weakened right child is to the left of `j₂`'s. -/
lemma mpsi_pos_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hr₁ : ((s.comps i).rank j₁ : ℕ) < k) (hr₂ : ((s.comps i).rank j₂ : ℕ) < k) :
    (mhpsiR nba s x dec σs i j₁ hne₁).val
      < (mhpsiR nba s x dec σs i j₂ hne₂).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  set a₁ := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose with ha₁eq
  set a₂ := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose with ha₂eq
  have ha₁ := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose_spec.choose
  have hs₁ := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose_spec.choose_spec.1
  have hr₁' := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose_spec.choose_spec.2
  have ha₂ := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose_spec.choose
  have hs₂ := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose_spec.choose_spec.1
  have hr₂' := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose_spec.choose_spec.2
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have h₁len : 1 + 2 * (j₁ : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have h₂len : 1 + 2 * (j₂ : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hpos₁ : 1 + 2 * (j₁ : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hpos₂ : 1 + 2 * (j₂ : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hgi₁ : (ps[1 + 2 * (j₁ : ℕ)]'h₁len).s
      = MComponent.rightChild nba (s.comps i) j₁ x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i j₁ hpos₁
  have hgi₂ : (ps[1 + 2 * (j₂ : ℕ)]'h₂len).s
      = MComponent.rightChild nba (s.comps i) j₂ x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i j₂ hpos₂
  have hne₁' : (ps[1 + 2 * (j₁ : ℕ)]'h₁len).s.Nonempty := by rw [hgi₁]; exact hne₁
  have hne₂' : (ps[1 + 2 * (j₂ : ℕ)]'h₂len).s.Nonempty := by rw [hgi₂]; exact hne₂
  obtain ⟨b₁, b₂, hb₁, hb₂, hb₁_s, hb₂_s, hab⟩ :=
    prune_slice_s_order ps (1 + 2 * (j₁ : ℕ)) (1 + 2 * (j₂ : ℕ)) h₁len h₂len (by omega) hne₁' hne₂'
  have hpw : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hs₁' : ((prune ps).slice[a₁]'ha₁).s
      = MComponent.rightChild nba (s.comps i) j₁ x \ Relocate.Wi σ (mStep nba s x).comps i := hs₁
  have hs₂' : ((prune ps).slice[a₂]'ha₂).s
      = MComponent.rightChild nba (s.comps i) j₂ x \ Relocate.Wi σ (mStep nba s x).comps i := hs₂
  have h₁eq : ((prune ps).slice[b₁]'hb₁).s = ((prune ps).slice[a₁]'ha₁).s := by
    rw [hb₁_s, hs₁', hgi₁]
  have h₂eq' : ((prune ps).slice[b₂]'hb₂).s = ((prune ps).slice[a₂]'ha₂).s := by
    rw [hb₂_s, hs₂', hgi₂]
  have hb₁a₁ := prune_slice_set_injective ps hpw b₁ a₁ hb₁ ha₁ h₁eq
  have hb₂a₂ := prune_slice_set_injective ps hpw b₂ a₂ hb₂ ha₂ h₂eq'
  have hlt : a₁ < a₂ := by rw [← hb₁a₁, ← hb₂a₂]; exact hab
  let hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have hle : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨a₁, ha₁⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨a₂, ha₂⟩ :=
    mergeSlotOf_le _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (Nat.le_of_lt hlt)
  have hne_slot : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨a₁, ha₁⟩
      ≠ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨a₂, ha₂⟩ := by
    intro heq
    have hpw' : ((mPruneOf nba s x dec i).slice).Pairwise (fun a b => Disjoint a.s b.s) := by
      rw [show (mPruneOf nba s x dec i).slice = (prune ps).slice from rfl]
      exact prune_slice_pairwise_disjoint ps hpw
    have hne_all : ∀ e ∈ (mPruneOf nba s x dec i).slice, e.s.Nonempty :=
      prune_keeps_nonempty ps
    have hr₁'' : ((mPruneOf nba s x dec i).slice[a₁]'ha₁).r < k :=
      lt_of_le_of_lt hr₁' hr₁
    have hr₂'' : ((mPruneOf nba s x dec i).slice[a₂]'ha₂).r < k :=
      lt_of_le_of_lt hr₂' hr₂
    have hinj := mergeSlotOf_inj_of_lt_k _ hpw' hne_all ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      (lt_of_lt_of_le hr₁'' hk) (lt_of_lt_of_le hr₂'' hk) heq
    have h2 : a₁ = a₂ := hinj
    omega
  have hv₁ : (mhpsiR nba s x dec σs i j₁ hne₁).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)).grp ⟨a₁, ha₁⟩ :=
    mhpsiR_val nba s x dec σs i j₁ hne₁
  have h₂eq : σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le a₂) ha₂)
      = σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁) :=
    choose_irrel σs (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le a₂) ha₂) (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)
  have hv₂ : (mhpsiR nba s x dec σs i j₂ hne₂).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)).grp ⟨a₂, ha₂⟩ :=
    (mhpsiR_val nba s x dec σs i j₂ hne₂).trans
      (congrArg (fun S => S.grp ⟨a₂, ha₂⟩) h₂eq)
  rw [hv₁, hv₂]
  omega


omit [Fintype Q] in
/-- **Relocated right-child rank (castSucc):** the relocated component's rank at
    the right-child position is the inherited `(s.comps i).rank j`. -/
lemma relocated_rank_rightChild_cs (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 1 + 2 * (j : ℕ) < ((mStep nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨1 + 2 * (j : ℕ), hpos⟩)).val
      = ((s.comps i).rank j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨1, by omega⟩) :=
    MComponent.stepSplit_eq_prod (s.comps i) j j.isLt ⟨1, by omega⟩
  have hvalR : ¬ ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]; simp
  have hrankR : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
      ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).val = ((s.comps i).rank j : ℕ) := by
    have hp1 : ((s.comps i).stepSplit ⟨1 + 2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
      rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_right hvalR]
    dsimp only
    rw [hp1]
  rw [show ((mReloc nba s x).comps i).rank (Fin.castSucc ⟨1 + 2 * (j : ℕ), hpos⟩)
      = StepState.relocatedRank (mStep nba s x) i (Fin.castSucc ⟨1 + 2 * (j : ℕ), hpos⟩) from rfl]
  rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
  exact hrankR


omit [Fintype Q] in
/-- **Relocated right-child entry at `1+2j`:** the relocated pre-slice's entry at
    the right-child position `1+2j` is `⟨rightChild(j) \ Wᵢ, (s.comps i).rank j⟩`. -/
lemma relocated_entry_rightChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 1 + 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).toPreSlice[1 + 2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.rightChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hset : ((mReloc nba s x).comps i).sets
      ⟨1 + 2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩
      = MComponent.rightChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_sets_rightChild nba s x i j hpos
  rw [hset]
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 1 + 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hr : (((mReloc nba s x).comps i).rank
      ⟨1 + 2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩).val
      = ((s.comps i).rank j : ℕ) :=
    relocated_rank_rightChild_cs nba s x i j hpos'
  rw [hr]

/-- **Exact survivor rank of the weakened right child (modular `rc_survivor_rank`).**
    If `(s.comps i).rank p < k ≤ domRank` and the weakened right child of `p` is
    nonempty, its survivor has set `rightChild(p) \ Wᵢ` and EXACT rank
    `(s.comps i).rank p` (rank uniqueness of that set prevents lowering). -/
lemma mPruneOf_rc_survivor_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (hdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity) (hjk : ((s.comps i).rank p : ℕ) < k)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ e' ∈ (mPruneOf nba s x dec i).slice, e'.s
      = (MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i)
      ∧ e'.r = ((s.comps i).rank p : ℕ) := by
  have hpos : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]; omega
  have hentry := relocated_entry_rightChild nba s x i p hpos
  have he_mem : (⟨MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i,
      ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) ∈ ((mReloc nba s x).comps i).toPreSlice := by
    rw [← hentry]; exact List.getElem_mem _
  have hunique : ∀ e' ∈ ((mReloc nba s x).comps i).toPreSlice,
      e'.s = (MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i) →
      e'.r = ((s.comps i).rank p : ℕ) := by
    intro e' he' hs'
    have heq := pairwise_set_entry_eq ((mReloc nba s x).comps i).toPreSlice
      (toPreSlice_pairwise_disjoint _)
      ⟨MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i,
        ((s.comps i).rank p : ℕ)⟩
      e' he_mem he' hne hs'.symm
    rw [← heq]
  have hr_lt : ((s.comps i).rank p : ℕ) < (prune ((mReloc nba s x).comps i).toPreSlice).domRank :=
    lt_of_lt_of_le hjk hdom
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_preserves_low_rank_nonempty _
      ⟨MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i,
        ((s.comps i).rank p : ℕ)⟩ he_mem hne hunique hr_lt
  exact ⟨e', he'mem, he's, he'r⟩

/-- **The merged rank at `mhpsiR p` is EXACTLY `(s.comps i).rank p`** (the modular
    `hmerged_at`): for `(s.comps i).rank p < k ≤ domRank` and nonempty weakened
    right child, `mergedEntry (mhpsiR p)` is the survivor entry, whose rank is
    exactly `(s.comps i).rank p`. -/
lemma mhpsiR_mergedEntry_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose))
      (mhpsiR nba s x dec σs i p hne)).r = ((s.comps i).rank p : ℕ) := by
  classical
  have hme := mhpsiR_mergedEntry nba s x dec σs i hk p hne hjk
  obtain ⟨e', he'mem, he's, he'r⟩ := mPruneOf_rc_survivor_rank nba s x dec i k kdom p hjk hne
  have hsp := rightChild_survivor_pos nba s x dec i p hne
  have ha_set : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i) :=
    hsp.choose_spec.choose_spec.1
  have hslice_eq : (mPruneOf nba s x dec i).slice
      = (prune ((mReloc nba s x).comps i).toPreSlice).slice := rfl
  have hpw : ((mReloc nba s x).comps i).toPreSlice.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have ha_eq : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose) = e' := by
    obtain ⟨b, hb_len, hb_eq⟩ := List.mem_iff_getElem.mp he'mem
    have hleft : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
        = e'.s := ha_set.trans he's.symm
    have hright : ((mPruneOf nba s x dec i).slice[b]'hb_len).s = e'.s := congrArg PreEntry.s hb_eq
    have h : ((prune ((mReloc nba s x).comps i).toPreSlice).slice[hsp.choose]'
        hsp.choose_spec.choose).s
        = ((prune ((mReloc nba s x).comps i).toPreSlice).slice[b]'hb_len).s :=
      hleft.trans hright.symm
    have hinj := prune_slice_set_injective ((mReloc nba s x).comps i).toPreSlice hpw hsp.choose b
      hsp.choose_spec.choose hb_len h
    subst hinj; exact hb_eq
  rw [hme, ha_eq]
  exact he'r

/-- **Inverse of `mpsi_pos_lt`:** `mhpsiR j < mhpsiR m` implies `j < m`
    (for `< k` positions), by trichotomy. -/
lemma mpsi_lt_of_psi_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (j m : Fin (s.comps i).arity) (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (h : (mhpsiR nba s x dec σs i j hne_j).val
      < (mhpsiR nba s x dec σs i m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  by_contra hne_jm
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
  · have := mpsi_pos_lt nba s x dec σs i hk m j hmlt hne_m hne_j hmk hjk
    omega
  · have hmj : m = j := Fin.ext hmeq
    subst hmj
    omega

omit [Fintype Q] in
/-- **Shape of a modular step pre-slice rank:** any entry of tuple `i`'s
    `mStep` pre-slice has rank either fresh (`≥ s.poolSize`, left child) or an
    inherited old rank `(s.comps i).rank p` (right child). -/
lemma mStep_preSlice_rank_shape (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice) :
    s.poolSize ≤ e.r
    ∨ ∃ p : Fin (s.comps i).arity, e.r = ((s.comps i).rank p : ℕ) := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he
  rw [toPreSlice_getElem]
  simp only [mStep, MComponent.step]
  let p : Fin ((s.comps i).arity * 2) := ⟨n, by
    have h' := hn
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl] at h'
    exact h'⟩
  change s.poolSize ≤ ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val
    ∨ ∃ q : Fin (s.comps i).arity,
        ((s.comps i).stepRank (s.offset i) s.stepPool _ p).val = ((s.comps i).rank q : ℕ)
  by_cases hb : ((s.comps i).stepSplit p).2.val = 0
  · left
    rw [MComponent.stepRank_left (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := _) hb]
    change s.poolSize ≤ s.poolSize + s.offset i + ↑((s.comps i).stepSplit p).1
    omega
  · right
    rw [MComponent.stepRank_right (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := _) hb]
    exact ⟨((s.comps i).stepSplit p).1, rfl⟩

/-- **Origin of a low modular pruned rank:** a rank `r < k` in tuple `i`'s
    modular pruned slice (with `k ≤ domRank`) is either an old component rank
    `(s.comps i).rank m` or fresh (`s.poolSize ≤ r`).  Modular analogue of
    `pruned_lt_domRank_origin`, relocate-aware. -/
lemma mPruneOf_pruned_lt_domRank_origin (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ) (hdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (r : ℕ) (hr_mem : r ∈ (mPruneOf nba s x dec i).slice.map (·.r)) (hrk : r < k) :
    (∃ m : Fin (s.comps i).arity, r = ((s.comps i).rank m : ℕ)) ∨ s.poolSize ≤ r := by
  set ps : PreSlice Q :=
    (((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
      ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩]) with hps
  have hprune : mPruneOf nba s x dec i = prune ps (dec := dec) := by
    unfold mPruneOf MComponent.mPrune
    rw [hps, mReloc_toPreSlice]
  rw [hprune] at hdom hr_mem
  have hr_dom : r < (prune ps (dec := dec)).domRank := hrk.trans_le hdom
  obtain ⟨e, he_mem, _he_ne, he_r⟩ :=
    surviving_rank_below_domRank_from_nonempty ps r hr_mem hr_dom
  rw [hps] at he_mem
  rcases List.mem_append.mp he_mem with hmap | hsingle
  · obtain ⟨e0, he0_mem, he0_eq⟩ := List.mem_map.mp hmap
    have he0_r : e0.r = r := (congrArg PreEntry.r he0_eq).trans he_r
    rcases mStep_preSlice_rank_shape nba s x i e0 he0_mem with hfresh | hold
    · right; rw [he0_r] at hfresh; exact hfresh
    · left; obtain ⟨m, hm⟩ := hold; exact ⟨m, he0_r ▸ hm⟩
  · rw [List.mem_singleton] at hsingle
    right
    rw [← he_r, hsingle]
    simp only [mStep, stepPool]
    omega

/-- **`finalComp` arity vs `grpMax`:** for a nonempty pruned tuple, the
    `finalComp` arity equals the merge spec's `grpMax + 1` (no `hsub`). -/
lemma finalComp_arity_eq_grpMax (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length) :
    (finalComp nba s x dec σs i).arity
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grpMax + 1 := by
  change (mergedSlices nba s x dec σs i).length = _
  rw [mergedSlices_pos nba s x dec σs i hm, mergeSlice_length]

/-- **`mhpsiR` re-typed into `finalComp` arity** (via `finalComp_arity_eq_grpMax`). -/
noncomputable def mhpsiF (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin (finalComp nba s x dec σs i).arity :=
  Fin.cast (finalComp_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).symm
    (mhpsiR nba s x dec σs i p hne)

/-- The value of `mhpsiF` is the merge-spec group value of `mhpsiR`. -/
@[simp] lemma mhpsiF_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mhpsiF nba s x dec σs i p hne).val = (mhpsiR nba s x dec σs i p hne).val := rfl

/-- **The merged rank at `mhpsiF p` is EXACTLY `(s.comps i).rank p`** (the
    `finalComp`-typed `hmerged_at`). -/
lemma mhpsiF_mergedEntry_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((mergedSlices nba s x dec σs i).get (mhpsiF nba s x dec σs i p hne)).r
      = ((s.comps i).rank p : ℕ) := by
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mhpsiR nba s x dec σs i p hne with hg0
  have hgetidx : (mhpsiF nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length)
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mhpsiF_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  exact mhpsiR_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk

/-- **`mhpsiF` rank `≤` old rank:** the `finalComp` global rank at `mhpsiF p` is
    `≤ (s.comps i).rank p` (the `h_rank_le` input for the chain lemma). -/
lemma mhpsiF_rank_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  rw [finalComp_rank_val,
    mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk]
  exact rankShift_allRanks_le nba s x dec σs _

/-- **`mhpsiF` slot monotonicity** (`j < q` ⟹ `mhpsiF j < mhpsiF q`). -/
lemma mhpsiF_pos_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (j q : Fin (s.comps i).arity) (hjq : (j : ℕ) < (q : ℕ))
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne_q : (MComponent.rightChild nba (s.comps i) q x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank j : ℕ) < k) (hqk : ((s.comps i).rank q : ℕ) < k) :
    (mhpsiF nba s x dec σs i j hne_j).val
      < (mhpsiF nba s x dec σs i q hne_q).val := by
  rw [mhpsiF_val, mhpsiF_val]
  exact mpsi_pos_lt nba s x dec σs i hk j q hjq hne_j hne_q hjk hqk

/-- **Inverse `mhpsiF` monotonicity:** `mhpsiF j < mhpsiF m` implies `j < m`. -/
lemma mhpsiF_lt_of_psiF_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (j m : Fin (s.comps i).arity) (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (h : (mhpsiF nba s x dec σs i j hne_j).val
      < (mhpsiF nba s x dec σs i m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  rw [mhpsiF_val, mhpsiF_val] at h
  exact mpsi_lt_of_psi_lt nba s x dec σs i hk j m hjk hmk hne_j hne_m h

/-- **Merged position injectivity by rank:** two `finalComp` positions with the
    same merged rank are equal (merged ranks are distinct). -/
lemma mergedSlices_get_inj (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    {g₁ g₂ : Fin (finalComp nba s x dec σs i).arity}
    (h : ((mergedSlices nba s x dec σs i).get g₁).r
      = ((mergedSlices nba s x dec σs i).get g₂).r) : g₁ = g₂ := by
  by_contra hne
  have hnod := mergedSlices_ranks_nodup nba s x dec σs i
  have hvm : g₁.val ≠ g₂.val := fun hh => hne (Fin.ext hh)
  have hb₁ : g₁.val < ((mergedSlices nba s x dec σs i).map (·.r)).length := by
    rw [List.length_map]; exact g₁.isLt
  have hb₂ : g₂.val < ((mergedSlices nba s x dec σs i).map (·.r)).length := by
    rw [List.length_map]; exact g₂.isLt
  have := pointwise_ne_of_nodup hnod g₁.val g₂.val hb₁ hb₂ hvm
  apply this
  simp only [List.getElem_map]
  exact h

/-- **Parent of `mhpsiF`** (modular `hpsi_parent`, relocate-aware): for a `< k`
    position `j`, the `finalComp` rank-tree parent of `mhpsiF j` is the
    `mhpsiF`-image of the original parent.  Requires every weakened right child
    nonempty (`hne`; the non-relocated/generic case).  This is the `h_parent`
    input for `cross_component_profileLEk_chain`. -/
lemma mhpsiF_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hne : ∀ p : Fin (s.comps i).arity,
      (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    {j : Fin (s.comps i).arity} (hjk : ((s.comps i).rank j : ℕ) < k) :
    (finalComp nba s x dec σs i).parent (mhpsiF nba s x dec σs i j (hne j))
      = Option.map (fun q : Fin (s.comps i).arity =>
          mhpsiF nba s x dec σs i q (hne q)) ((s.comps i).parent j) := by
  classical
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i j (hne j)).choose_spec.choose
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hmergedj : ((mergedSlices nba s x dec σs i).get
        (mhpsiF nba s x dec σs i j (hne j))).r = ((s.comps i).rank j : ℕ) :=
    mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom j (hne j) hjk
  have hlej : ((finalComp nba s x dec σs i).rank
        (mhpsiF nba s x dec σs i j (hne j))).val ≤ ((s.comps i).rank j : ℕ) :=
    mhpsiF_rank_le nba s x dec σs i hk kdom j (hne j) hjk
  by_cases hpar : (s.comps i).parent j = none
  · rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (finalComp nba s x dec σs i).parent
        (mhpsiF nba s x dec σs i j (hne j)) = some z' := hz'.symm
    have h_psi_lt_z : (mhpsiF nba s x dec σs i j (hne j)).val < (z' : ℕ) :=
      RankTuple.parent_right_of (c := (finalComp nba s x dec σs i).toRankTuple) hz'_eq
    have h_rk_z_lt : (finalComp nba s x dec σs i).rank z'
        < (finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i j (hne j)) :=
      RankTuple.parent_rank_lt (c := (finalComp nba s x dec σs i).toRankTuple) hz'_eq
    have hmerged_z_lt : ((mergedSlices nba s x dec σs i).get z').r
        < ((s.comps i).rank j : ℕ) := by
      have h := (finalComp_rank_lt_iff nba s x dec σs i).mp h_rk_z_lt
      rwa [hmergedj] at h
    have hme_z_lt : (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(z' : ℕ), hgtop z'⟩).r < mK nba s x dec := by
      rw [← hget_me z']; omega
    obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(z' : ℕ), hgtop z'⟩
    have ha_lt_k : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r < k := by
      rw [← ha_eq, ← hget_me z']
      omega
    rcases mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom
        ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
        (List.mem_map.mpr ⟨(mPruneOf nba s x dec i).slice[a]'a.isLt,
          List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
      have hz_rank : ((mergedSlices nba s x dec σs i).get z').r
          = ((s.comps i).rank m : ℕ) := by
        rw [hget_me z', ha_eq, hm_rk]
      have hz_eq_m : z' = mhpsiF nba s x dec σs i m (hne m) :=
        mergedSlices_get_inj nba s x dec σs i
          (hz_rank.trans (mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom m (hne m) hm_lt_k).symm)
      have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
        have hlt : (mhpsiF nba s x dec σs i j (hne j)).val
            < (mhpsiF nba s x dec σs i m (hne m)).val := by
          rw [← hz_eq_m]; exact h_psi_lt_z
        exact mhpsiF_lt_of_psiF_lt nba s x dec σs i hk j m hjk hm_lt_k (hne j) (hne m) hlt
      have hle := RankTuple.parent_none_no_smaller (c := (s.comps i).toRankTuple) hpar h_j_lt_m
      have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
        rw [← hm_rk, ← ha_eq, ← hget_me z']
        exact hmerged_z_lt
      rw [Fin.le_def] at hle
      omega
    · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
      have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
        have h1 : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
            < ((s.comps i).rank j : ℕ) := by
          rw [← ha_eq, ← hget_me z']; exact hmerged_z_lt
        omega
      exact absurd hlt (lt_irrefl _)
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    have hpar_eq : (s.comps i).parent j = some q := hq.symm
    rw [hpar_eq, Option.map_some]
    have hj_lt_q : (j : ℕ) < (q : ℕ) :=
      RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar_eq
    have hq_rk_lt : (s.comps i).rank q < (s.comps i).rank j :=
      RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar_eq
    have hq_lt_k : ((s.comps i).rank q : ℕ) < k := by
      rw [Fin.lt_def] at hq_rk_lt; omega
    have h_psi_lt : (mhpsiF nba s x dec σs i j (hne j)).val
        < (mhpsiF nba s x dec σs i q (hne q)).val :=
      mhpsiF_pos_lt nba s x dec σs i hk j q hj_lt_q (hne j) (hne q) hjk hq_lt_k
    have h_rk_q_lt_j : (finalComp nba s x dec σs i).rank
        (mhpsiF nba s x dec σs i q (hne q))
        < (finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i j (hne j)) := by
      rw [finalComp_rank_lt_iff,
        mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom q (hne q) hq_lt_k,
        mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom j (hne j) hjk]
      exact hq_rk_lt
    have hmin : ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
        (mhpsiF nba s x dec σs i j (hne j)).val < (k' : ℕ) →
        (k' : ℕ) < (mhpsiF nba s x dec σs i q (hne q)).val →
        ((finalComp nba s x dec σs i).rank
          (mhpsiF nba s x dec σs i j (hne j))).val
          ≤ ((finalComp nba s x dec σs i).rank k').val := by
      intro k' hkj' hkq'
      by_contra hcon
      have hrk' : ((finalComp nba s x dec σs i).rank k').val
          < ((finalComp nba s x dec σs i).rank
            (mhpsiF nba s x dec σs i j (hne j))).val := by omega
      have hlt_dense : ((mergedSlices nba s x dec σs i).get k').r
          < ((mergedSlices nba s x dec σs i).get
            (mhpsiF nba s x dec σs i j (hne j))).r :=
        (finalComp_rank_lt_iff nba s x dec σs i).mp (Fin.lt_def.mpr hrk')
      rw [hmergedj] at hlt_dense
      have hme_k_lt : (mergedEntry (mPruneOf nba s x dec i).slice σm
          ⟨(k' : ℕ), hgtop k'⟩).r < mK nba s x dec := by
        rw [← hget_me k']; omega
      obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(k' : ℕ), hgtop k'⟩
      have ha_lt_k : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r < k := by
        rw [← ha_eq, ← hget_me k']; omega
      rcases mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom
          ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
          (List.mem_map.mpr ⟨(mPruneOf nba s x dec i).slice[a]'a.isLt,
            List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
      · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
        have hk'_rank : ((mergedSlices nba s x dec σs i).get k').r
            = ((s.comps i).rank m : ℕ) := by
          rw [hget_me k', ha_eq, hm_rk]
        have hk'_eq_m : k' = mhpsiF nba s x dec σs i m (hne m) :=
          mergedSlices_get_inj nba s x dec σs i
            (hk'_rank.trans (mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom m
              (hne m) hm_lt_k).symm)
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          have hlt : (mhpsiF nba s x dec σs i j (hne j)).val
              < (mhpsiF nba s x dec σs i m (hne m)).val := by
            rw [← hk'_eq_m]; exact hkj'
          exact mhpsiF_lt_of_psiF_lt nba s x dec σs i hk j m hjk hm_lt_k (hne j) (hne m) hlt
        have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
          have hlt : (mhpsiF nba s x dec σs i m (hne m)).val
              < (mhpsiF nba s x dec σs i q (hne q)).val := by
            rw [← hk'_eq_m]; exact hkq'
          exact mhpsiF_lt_of_psiF_lt nba s x dec σs i hk m q hm_lt_k hq_lt_k (hne m) (hne q) hlt
        have hle := RankTuple.parent_interval (c := (s.comps i).toRankTuple) hpar_eq
          h_j_lt_m h_m_lt_q
        have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
          rw [← hm_rk, ← ha_eq, ← hget_me k']
          exact hlt_dense
        rw [Fin.le_def] at hle
        omega
      · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
        have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
          have h1 : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
              < ((s.comps i).rank j : ℕ) := by
            rw [← ha_eq, ← hget_me k']; exact hlt_dense
          omega
        exact absurd hlt (lt_irrefl _)
    exact RankTuple.parent_eq_some (c := (finalComp nba s x dec σs i).toRankTuple)
      h_psi_lt h_rk_q_lt_j hmin

/-- **One-step profile non-worsening via `mhpsiF`** (the faithful, no-`hsub`
    `step_profile_mono`): the `finalComp` successsor's rank profile at the
    `mhpsiF`-image of a `< k` position is `profileLEk`-dominated by the original
    position's rank profile.  Directly from `cross_component_profileLEk_chain`. -/
lemma step_profile_mono_mhpsiF (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hne : ∀ p : Fin (s.comps i).arity,
      (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p (hne p)))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple
    (fun q => mhpsiF nba s x dec σs i q (hne q))
    (fun q => ((s.comps i).rank q : ℕ) < k)
    (fun q hq => mhpsiF_rank_le nba s x dec σs i hk kdom q (hne q) hq)
    (fun q hq => mhpsiF_parent nba s x dec σs i hk kdom hne hq)
    (fun q hq q' hq' => by
      have hlt := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
      rw [Fin.lt_def] at hlt; omega)
    k p hp

/-- **Successor `profileAtGlobal` in terms of `finalComp`:** at time `n+1` the
    run component is exactly `finalComp` of the time-`n` macro-state. -/
lemma profileAtGlobal_succ_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ (h : u (n + 1) ∈ (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).Qt),
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)
        = RankTuple.rankProfileOf
            (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
            (u (n + 1)) h := by
  refine ⟨?_, ?_⟩
  · have h := (mRun_tracks nba σ σs dec hstart hrun).2 (n + 1) i (hprt (n + 1))
    simpa only [mRun_succ, mTransition] using h
  · unfold profileAtGlobal
    simp only [mRun_succ, mTransition]

/-- **`mhpsiF` group contains the whole weakened right child** (finalComp-typed
    `mhpsi_subset`): analogous to `mhpsi_subset`, via `mhpsiR_mergedEntry`. -/
lemma mhpsiF_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ⊆ (finalComp nba s x dec σs i).sets (mhpsiF nba s x dec σs i p hne) := by
  intro q hq
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mhpsiR nba s x dec σs i p hne with hg0
  have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (mhpsiR_val nba s x dec σs i p hne).symm
  have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [mhpsiF_val, hg0]

/-- **Successor profile: right-child case.**  If `u (n+1)` lies in the weakened
    right child of `p` (hence is tracked by tuple `i`, so not relocated), then
    the successor's global profile is exactly the `finalComp` rank profile at
    `mhpsiF p`. -/
lemma profileAtGlobal_succ_eq_rightChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hne : (MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Nonempty)
    (hu : u (n + 1) ∈ MComponent.rightChild nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) :
    profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)
      = RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
          (mhpsiF nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne) := by
  obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
  rw [heq]
  have hmem : u (n + 1) ∈
      (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).sets
        (mhpsiF nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne) :=
    mhpsiF_subset nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne ⟨hu, huW⟩
  exact RankTuple.rankProfileOf_eq_of_mem
    (c := (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple)
    (u (n + 1)) h
    (mhpsiF nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i p hne) hmem

/-- **Total `mhpsiF` with a default.**  Unlike `mhpsiF` (which needs a proof
    that the weakened right child is nonempty), this is defined for *every*
    position by falling back to `dflt` when the weakened right child is empty.
    On nonempty positions it agrees with `mhpsiF` (`mhpsiFOr_of_nonempty`), so
    it can serve as a total `ψ` for `cross_component_profileLEk_chain` while the
    rank-`<k` nonemptiness is discharged via `nonempty_of_rank_lt_domRank`. -/
noncomputable def mhpsiFOr (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) : Fin (finalComp nba s x dec σs i).arity :=
  if h : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
  then mhpsiF nba s x dec σs i p h else dflt

/-- `mhpsiFOr` agrees with `mhpsiF` on nonempty weakened right children. -/
lemma mhpsiFOr_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (h : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    mhpsiFOr nba s x dec σs i dflt p = mhpsiF nba s x dec σs i p h := by
  unfold mhpsiFOr
  rw [dite_eq_left h]

/-- **Weakened right child nonempty for rank-`< k` positions.**  Any position of
    rank `< k` (with `k ≤ domRank`) has a nonempty `Wᵢ`-weakened right child: its
    entry has rank `< domRank`, so `nonempty_of_rank_lt_domRank` forbids it from
    being empty.  This discharges the `hne` hypothesis of the ψ machinery on all
    positions that matter for the `k`-cut profile. -/
lemma rc_weakened_nonempty_of_rank_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty := by
  have hpos : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
    omega
  have hentry := relocated_entry_rightChild nba s x i p hpos
  have he_mem : (⟨MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) ∈ ((mReloc nba s x).comps i).toPreSlice := by
    rw [← hentry]; exact List.getElem_mem _
  have hr_dom : ((s.comps i).rank p : ℕ)
      < (prune ((mReloc nba s x).comps i).toPreSlice).domRank := hp.trans_le kdom
  exact nonempty_of_rank_lt_domRank _ _ he_mem hr_dom


/-- **Parent of the total `mhpsiFOr`** (total form of `mhpsiF_parent`): for a
    `< k` position `j`, the parent of `mhpsiFOr j` is the `mhpsiFOr`-image of
    the original parent.  No global nonemptiness hypothesis. -/
lemma mhpsiFOr_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    {j : Fin (s.comps i).arity} (hjk : ((s.comps i).rank j : ℕ) < k) :
    (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dflt j)
      = Option.map (mhpsiFOr nba s x dec σs i dflt) ((s.comps i).parent j) := by
  classical
  have hne_j := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hjk
  have hpsiOr_j : mhpsiFOr nba s x dec σs i dflt j = mhpsiF nba s x dec σs i j hne_j :=
    mhpsiFOr_of_nonempty nba s x dec σs i dflt j hne_j
  rw [hpsiOr_j]
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i j hne_j).choose_spec.choose
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hmergedj : ((mergedSlices nba s x dec σs i).get
        (mhpsiF nba s x dec σs i j hne_j)).r = ((s.comps i).rank j : ℕ) :=
    mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom j hne_j hjk
  have hlej : ((finalComp nba s x dec σs i).rank
        (mhpsiF nba s x dec σs i j hne_j)).val ≤ ((s.comps i).rank j : ℕ) :=
    mhpsiF_rank_le nba s x dec σs i hk kdom j hne_j hjk
  by_cases hpar : (s.comps i).parent j = none
  · rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (finalComp nba s x dec σs i).parent
        (mhpsiF nba s x dec σs i j hne_j) = some z' := hz'.symm
    have h_psi_lt_z : (mhpsiF nba s x dec σs i j hne_j).val < (z' : ℕ) :=
      RankTuple.parent_right_of (c := (finalComp nba s x dec σs i).toRankTuple) hz'_eq
    have h_rk_z_lt : (finalComp nba s x dec σs i).rank z'
        < (finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i j hne_j) :=
      RankTuple.parent_rank_lt (c := (finalComp nba s x dec σs i).toRankTuple) hz'_eq
    have hmerged_z_lt : ((mergedSlices nba s x dec σs i).get z').r
        < ((s.comps i).rank j : ℕ) := by
      have h := (finalComp_rank_lt_iff nba s x dec σs i).mp h_rk_z_lt
      rwa [hmergedj] at h
    have hme_z_lt : (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(z' : ℕ), hgtop z'⟩).r < mK nba s x dec := by
      rw [← hget_me z']; omega
    obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(z' : ℕ), hgtop z'⟩
    have ha_lt_k : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r < k := by
      rw [← ha_eq, ← hget_me z']
      omega
    rcases mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom
        ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
        (List.mem_map.mpr ⟨(mPruneOf nba s x dec i).slice[a]'a.isLt,
          List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
      have hne_m := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom m hm_lt_k
      have hz_rank : ((mergedSlices nba s x dec σs i).get z').r
          = ((s.comps i).rank m : ℕ) := by
        rw [hget_me z', ha_eq, hm_rk]
      have hz_eq_m : z' = mhpsiF nba s x dec σs i m hne_m :=
        mergedSlices_get_inj nba s x dec σs i
          (hz_rank.trans (mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom m hne_m hm_lt_k).symm)
      have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
        have hlt : (mhpsiF nba s x dec σs i j hne_j).val
            < (mhpsiF nba s x dec σs i m hne_m).val := by
          rw [← hz_eq_m]; exact h_psi_lt_z
        exact mhpsiF_lt_of_psiF_lt nba s x dec σs i hk j m hjk hm_lt_k hne_j hne_m hlt
      have hle := RankTuple.parent_none_no_smaller (c := (s.comps i).toRankTuple) hpar h_j_lt_m
      have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
        rw [← hm_rk, ← ha_eq, ← hget_me z']
        exact hmerged_z_lt
      rw [Fin.le_def] at hle
      omega
    · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
      have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
        have h1 : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
            < ((s.comps i).rank j : ℕ) := by
          rw [← ha_eq, ← hget_me z']; exact hmerged_z_lt
        omega
      exact absurd hlt (lt_irrefl _)
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    have hpar_eq : (s.comps i).parent j = some q := hq.symm
    rw [hpar_eq, Option.map_some]
    have hj_lt_q : (j : ℕ) < (q : ℕ) :=
      RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar_eq
    have hq_rk_lt : (s.comps i).rank q < (s.comps i).rank j :=
      RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar_eq
    have hq_lt_k : ((s.comps i).rank q : ℕ) < k := by
      rw [Fin.lt_def] at hq_rk_lt; omega
    have hne_q := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hq_lt_k
    have hpsiOr_q : mhpsiFOr nba s x dec σs i dflt q = mhpsiF nba s x dec σs i q hne_q :=
      mhpsiFOr_of_nonempty nba s x dec σs i dflt q hne_q
    have h_psi_lt : (mhpsiF nba s x dec σs i j hne_j).val
        < (mhpsiF nba s x dec σs i q hne_q).val :=
      mhpsiF_pos_lt nba s x dec σs i hk j q hj_lt_q hne_j hne_q hjk hq_lt_k
    have h_rk_q_lt_j : (finalComp nba s x dec σs i).rank
        (mhpsiF nba s x dec σs i q hne_q)
        < (finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i j hne_j) := by
      rw [finalComp_rank_lt_iff,
        mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom q hne_q hq_lt_k,
        mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom j hne_j hjk]
      exact hq_rk_lt
    have hmin : ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
        (mhpsiF nba s x dec σs i j hne_j).val < (k' : ℕ) →
        (k' : ℕ) < (mhpsiF nba s x dec σs i q hne_q).val →
        ((finalComp nba s x dec σs i).rank
          (mhpsiF nba s x dec σs i j hne_j)).val
          ≤ ((finalComp nba s x dec σs i).rank k').val := by
      intro k' hkj' hkq'
      by_contra hcon
      have hrk' : ((finalComp nba s x dec σs i).rank k').val
          < ((finalComp nba s x dec σs i).rank
            (mhpsiF nba s x dec σs i j hne_j)).val := by omega
      have hlt_dense : ((mergedSlices nba s x dec σs i).get k').r
          < ((mergedSlices nba s x dec σs i).get
            (mhpsiF nba s x dec σs i j hne_j)).r :=
        (finalComp_rank_lt_iff nba s x dec σs i).mp (Fin.lt_def.mpr hrk')
      rw [hmergedj] at hlt_dense
      have hme_k_lt : (mergedEntry (mPruneOf nba s x dec i).slice σm
          ⟨(k' : ℕ), hgtop k'⟩).r < mK nba s x dec := by
        rw [← hget_me k']; omega
      obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(k' : ℕ), hgtop k'⟩
      have ha_lt_k : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r < k := by
        rw [← ha_eq, ← hget_me k']; omega
      rcases mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom
          ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
          (List.mem_map.mpr ⟨(mPruneOf nba s x dec i).slice[a]'a.isLt,
            List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
      · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
        have hne_m := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom m hm_lt_k
        have hk'_rank : ((mergedSlices nba s x dec σs i).get k').r
            = ((s.comps i).rank m : ℕ) := by
          rw [hget_me k', ha_eq, hm_rk]
        have hk'_eq_m : k' = mhpsiF nba s x dec σs i m hne_m :=
          mergedSlices_get_inj nba s x dec σs i
            (hk'_rank.trans (mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom m
              hne_m hm_lt_k).symm)
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          have hlt : (mhpsiF nba s x dec σs i j hne_j).val
              < (mhpsiF nba s x dec σs i m hne_m).val := by
            rw [← hk'_eq_m]; exact hkj'
          exact mhpsiF_lt_of_psiF_lt nba s x dec σs i hk j m hjk hm_lt_k hne_j hne_m hlt
        have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
          have hlt : (mhpsiF nba s x dec σs i m hne_m).val
              < (mhpsiF nba s x dec σs i q hne_q).val := by
            rw [← hk'_eq_m]; exact hkq'
          exact mhpsiF_lt_of_psiF_lt nba s x dec σs i hk m q hm_lt_k hq_lt_k hne_m hne_q hlt
        have hle := RankTuple.parent_interval (c := (s.comps i).toRankTuple) hpar_eq
          h_j_lt_m h_m_lt_q
        have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
          rw [← hm_rk, ← ha_eq, ← hget_me k']
          exact hlt_dense
        rw [Fin.le_def] at hle
        omega
      · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
        have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
          have h1 : ((mPruneOf nba s x dec i).slice[a]'a.isLt).r
              < ((s.comps i).rank j : ℕ) := by
            rw [← ha_eq, ← hget_me k']; exact hlt_dense
          omega
        exact absurd hlt (lt_irrefl _)
    rw [RankTuple.parent_eq_some (c := (finalComp nba s x dec σs i).toRankTuple)
      h_psi_lt h_rk_q_lt_j hmin]
    simp only [hpsiOr_q]

/-- **One-step profile non-worsening via the total `mhpsiFOr`** (no global
    nonemptiness hypothesis): the `finalComp` successsor's rank profile at the
    `mhpsiFOr`-image of a `< k` position is `profileLEk`-dominated by the original
    position's rank profile.  `hne` is derived from rank via
    `rc_weakened_nonempty_of_rank_lt`. -/
lemma step_profile_mono_mhpsiFOr (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dflt p))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple
    (fun q => mhpsiFOr nba s x dec σs i dflt q)
    (fun q => ((s.comps i).rank q : ℕ) < k)
    (fun q hq => by
      have hne_q := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hq
      rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hne_q]
      exact mhpsiF_rank_le nba s x dec σs i hk kdom q hne_q hq)
    (fun q hq => mhpsiFOr_parent nba s x dec σs i hk kdom dflt hq)
    (fun q hq q' hq' => by
      have hlt := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
      rw [Fin.lt_def] at hlt; omega)
    k p hp

omit [Fintype Q] in
/-- **Relocated component left-child set at `2j`:** `leftChild(j) \ Wᵢ`. -/
lemma relocated_sets_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) :=
    MComponent.stepSplit_eq_of_val (s.comps i) ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      (j : ℕ) j.isLt ⟨0, by omega⟩ (by simp)
  have hvalL : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]
  have hsetL : (s.comps i).stepSet nba x ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = MComponent.leftChild nba (s.comps i) j x := by
    rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x)
      (j := ⟨2 * (j : ℕ), by have := j.isLt; omega⟩) hvalL, hsplit]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hcast : (⟨2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
      = Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
  change ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩ = _
  rw [show ((mReloc nba s x).comps i).sets ⟨2 * (j : ℕ), hpos⟩
      = StepState.relocatedSets (mStep nba s x) i ⟨2 * (j : ℕ), hpos⟩ from rfl]
  rw [hcast, StepState.relocatedSets_castSucc, Relocate.Scircle]
  rw [show ((mStep nba s x).comps i).sets ⟨2 * (j : ℕ), hpos'⟩
      = MComponent.leftChild nba (s.comps i) j x from hsetL]

omit [Fintype Q] in
/-- **Relocated pre-slice left-child set at `2j`:** `leftChild(j) \ Wᵢ`. -/
lemma relocated_preSlice_sets_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hj : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hj)).s
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  rw [toPreSlice_getElem]
  exact relocated_sets_leftChild nba s x i j hj

/-- **Left-child group is left of the `mhpsiF` group.** -/
lemma leftChild_group_le_mhpsiF (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    ∃ (g : Fin (finalComp nba s x dec σs i).arity),
      q ∈ (finalComp nba s x dec σs i).sets g ∧
      (g : ℕ) ≤ (mhpsiF nba s x dec σs i p
        (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp) : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length]; rfl
  have hlen' : ps.length = ((mReloc nba s x).comps i).arity := by
    rw [hps, MComponent.toPreSlice_length]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hp21 : 1 + 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hsetL : ((ps[2 * (p : ℕ)]'hp2)).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [← hlen']; exact hp2)
  have hsetR : ((ps[1 + 2 * (p : ℕ)]'hp21)).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [← hlen']; exact hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp
  have hne_rc' : (ps[1 + 2 * (p : ℕ)]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ)) hp2 hp21 (by omega)
      hne_lc hne_rc'
  have hsL' : ((mPruneOf nba s x dec i).slice[aL]'haL).s = (ps[2 * (p:ℕ)]'hp2).s := hsL
  have hsR' : ((mPruneOf nba s x dec i).slice[aR]'haR).s = (ps[1 + 2 * (p:ℕ)]'hp21).s := hsR
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := rightChild_survivor_pos nba s x dec i p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hsetRsp : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (ps[1 + 2 * (p:ℕ)]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := finalComp_sets_mergedEntry nba σ σs dec s x i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (mhpsiF nba s x dec σs i p hne_rc : ℕ) = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (mhpsiF nba s x dec σs i p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [mhpsiF_val]
        exact mhpsiR_val nba s x dec σs i p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (mPruneOf nba s x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (mhpsiF nba s x dec σs i p hne_rc : ℕ)
    omega

/-- **Left-child profile bridge (abstract state).**  For a tracked accepting
    successor `q` of position `p`'s weakened left child, `profileLEk k` holds of
    (`rankProfileOf q`) vs (`rankProfile (mhpsiFOr p)`) at the global scale. -/
lemma leftChild_profile_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) (hp : ((s.comps i).rank p : ℕ) < k)
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dflt p)) := by
  obtain ⟨elem, helem⟩ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hp
  obtain ⟨g, hmem_g, hgle⟩ :=
    leftChild_group_le_mhpsiF nba s x dec σs i kdom p hp q hq hqW
  have hsub := mhpsiF_subset nba s x dec σs i p ⟨elem, helem⟩
  have helem_set : elem ∈ (finalComp nba s x dec σs i).sets
      (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) := hsub helem
  have helem_qt : elem ∈ (finalComp nba s x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone
    (finalComp nba s x dec σs i).toRankTuple k helem_qt hqt
    (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) helem_set g hmem_g hgle
  have helem_prof : RankTuple.rankProfileOf
      (finalComp nba s x dec σs i).toRankTuple elem helem_qt
      = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) :=
    RankTuple.rankProfileOf_eq_of_mem
      (c := (finalComp nba s x dec σs i).toRankTuple) elem helem_qt
      (mhpsiF nba s x dec σs i p ⟨elem, helem⟩) helem_set
  have hor : mhpsiFOr nba s x dec σs i dflt p
      = mhpsiF nba s x dec σs i p ⟨elem, helem⟩ :=
    mhpsiFOr_of_nonempty nba s x dec σs i dflt p ⟨elem, helem⟩
  rw [hor, ← helem_prof]
  exact hmono

set_option maxHeartbeats 1000000 in
-- The explicit `mRun` terms are large; their elaboration needs more heartbeats.
/-- **Successor profile after an accepting (left-child) run step.** -/
lemma profileAtGlobal_succ_le_leftChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (dflt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hp : (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ) < k)
    (hu : u (n + 1) ∈ MComponent.leftChild nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).toRankTuple
        (mhpsiFOr nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i dflt p)) := by
  obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
  rw [heq]
  exact leftChild_profile_le nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i
    kdom dflt p hp (u (n + 1)) h hu huW

set_option maxHeartbeats 1000000 in
-- The explicit `mRun` terms are large; their elaboration needs more heartbeats.
/-- **One-step successor profile monotonicity, `< k` case** (both accepting and
    non-accepting successors), via the left- and right-child bridges. -/
lemma step_profile_mono_succ_of_rank_lt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (dflt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hp : (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ) < k)
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile (((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) p) := by
  have huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (n + 1))
  have hne : (MComponent.rightChild nba ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Nonempty :=
    rc_weakened_nonempty_of_rank_lt nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i kdom p hp
  have hstep := step_profile_mono_mhpsiFOr nba (mRun nba σs dec (mInit nba σ) w n)
    (w n) dec σs i hk kdom dflt p hp
  by_cases hacc : u (n + 1) ∈ nba.accept
  · have hl : u (n + 1) ∈ MComponent.leftChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    exact profileLEk_trans k
      (profileAtGlobal_succ_le_leftChild nba σ σs dec w u i hstart hrun hprt n k kdom
        dflt p hp hl huW)
      hstep
  · have hr : u (n + 1) ∈ MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    rw [profileAtGlobal_succ_eq_rightChild nba σ σs dec w u i hstart hrun hprt n p hne hr huW]
    rw [mhpsiFOr_of_nonempty nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i dflt p hne]
      at hstep
    exact hstep

/-- **`mhpsiF` rank `≤` old rank, unconditionally** (no `< k` hypothesis):
    the merged rank at `mhpsiF p` is at most the (surviving) old rank
    `(s.comps i).rank p`.  Needed for the `≥ k` seam. -/
lemma mhpsiF_rank_le' (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  rw [finalComp_rank_val]
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mhpsiR nba s x dec σs i p hne with hg0
  have hgetidx : ((mhpsiF nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length))
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mhpsiF_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  calc rankShift (allRanks nba s x dec σs)
        (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mhpsiR nba s x dec σs i p hne)).r
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mhpsiR nba s x dec σs i p hne)).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm)
          ⟨hsp.choose, hsp.choose_spec.choose⟩ (mhpsiR nba s x dec σs i p hne)
          (mhpsiR_val nba s x dec σs i p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hsp.choose_spec.choose_spec.2

/-- **Rank identity stability below `k`:** if `allRanks` is dense below `k` (the
    consequence of "no event below `k`", `allRanks_dense_below_of_no_events`) and
    a `finalComp` entry's merged rank is `< k`, then its global rank equals the
    merged rank — the surviving set keeps its rank identity across the step. -/
lemma finalComp_rank_eq_merged_of_lt_k (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : ((mergedSlices nba s x dec σs i).get g).r < k) :
    ((finalComp nba s x dec σs i).rank g).val
      = ((mergedSlices nba s x dec σs i).get g).r := by
  rw [finalComp_rank_val]
  exact rankShift_allRanks_eq_of_density nba s x dec σs
    (fun v hv => hdense v (lt_trans hv hg))

/-- **ψ preserves rank identity below `k`:** for a `< k` position `p`, the
    `finalComp` global rank of `mhpsiF p` is *exactly* `(s.comps i).rank p`
    (given global density below `k`).  This is the "surviving set keeps its rank
    across the step" identity used to link global rank pools. -/
lemma mhpsiF_finalComp_rank_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i p hne)).val
      = ((s.comps i).rank p : ℕ) := by
  have hme := mhpsiF_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk
  rw [finalComp_rank_eq_merged_of_lt_k nba s x dec σs i hdense
    (mhpsiF nba s x dec σs i p hne) (by rw [hme]; exact hjk)]
  exact hme

/-- **`finalComp` rank reflection `≥ k` (global):** if `allRanks` is dense below
    `k` and an entry's merged rank is `≥ k`, then its `finalComp` global rank is
    also `≥ k`.  Global replacement for the base's per-tuple
    `merged_normalize_rank_ge_k_of_group_ge`, using `rankShift` monotonicity and
    the stable `k` boundary. -/
lemma finalComp_rank_ge_k_of_merged_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : k ≤ ((mergedSlices nba s x dec σs i).get g).r) :
    k ≤ ((finalComp nba s x dec σs i).rank g).val := by
  rw [finalComp_rank_val]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hg

/-- **Root seam (RankTuple form, faithful reuse):** if `p` is a rank-tree root,
    `k ≤ c.rank p`, and `c₁.rank u ≤ c.rank p`, then `profileLEk k (rp c₁ u)
    (rp c p)`.  RankTuple-level port of the generic `Component` lemma so it
    applies directly to `finalComp`/`(s.comps i)` (which coerce to `RankTuple`). -/
lemma profileLEk_root_of_rank_le_rt {poolSizeO poolSizeN : ℕ} {Q : Type*}
    (c : RankTuple Q poolSizeO) (c₁ : RankTuple Q poolSizeN) (k : ℕ)
    (p : Fin c.arity) (u : Fin c₁.arity)
    (hpar_p : c.parent p = none)
    (hge : k ≤ (c.rank p : ℕ))
    (hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ)) :
    profileLEk k (RankTuple.rankProfile c₁ u) (RankTuple.rankProfile c p) := by
  rw [RankTuple.rankProfile_root c hpar_p]
  have h_elems : ∀ x ∈ RankTuple.rankProfile c₁ u, x ≤ (c₁.rank u : ℕ) := by
    have hpair := RankTuple.rankProfile_strictly_increasing c₁ u
    have hlast := RankTuple.rankProfile_last c₁ u
    intro x hx
    have hxl := pairwise_lt_le_getLast hpair x hx
    rw [hlast] at hxl
    simpa using hxl
  have h_A_ne : RankTuple.rankProfile c₁ u ≠ [] := by
    have h1 := RankTuple.rankProfile_nonempty c₁ u
    intro h0
    rw [h0] at h1
    simp at h1
  obtain ⟨a_head, A_rest, hA_cons⟩ := List.exists_cons_of_ne_nil h_A_ne
  have h_head_le : a_head ≤ (c₁.rank u : ℕ) := h_elems a_head (by rw [hA_cons]; simp)
  have h_head_le_p : a_head ≤ (c.rank p : ℕ) := h_head_le.trans hle₁
  rw [hA_cons]
  by_cases h_head_k : a_head < k
  · have h_kc_head : (kcut k (a_head :: A_rest)).head? = some a_head := by
      rw [kcut_head (A := a_head :: A_rest) (by simp)]
      simp
    have h_kc_ne : (kcut k (a_head :: A_rest)) ≠ [] :=
      kcut_ne_nil_of_ne_nil (A := a_head :: A_rest) (by simp)
    obtain ⟨t, hkc_eq⟩ : ∃ t, kcut k (a_head :: A_rest) = a_head :: t := by
      cases hkc : kcut k (a_head :: A_rest) with
      | nil => exact absurd hkc h_kc_ne
      | cons h t' =>
        refine ⟨t', ?_⟩
        have h_h : h = a_head := by
          have : (h :: t').head? = some a_head := by
            rw [← hkc]; exact h_kc_head
          simpa only [List.head?_cons, Option.some.injEq] using this
        rw [h_h]
    change profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c.rank p)]) ∨
         kcut k (a_head :: A_rest) = kcut k [↑(c.rank p)]
    rw [kcut_singleton, hkc_eq]
    exact Or.inl (profileLT_cons_singleton t (by omega))
  · have h_kc : kcut k (a_head :: A_rest) = [a_head] := by
      unfold kcut
      have hd : decide (a_head < k) = false := by simp; omega
      simp only [List.takeWhile_cons, List.dropWhile_cons, hd]
      simp
    change profileLT (kcut k (a_head :: A_rest)) (kcut k [↑(c.rank p)]) ∨
         kcut k (a_head :: A_rest) = kcut k [↑(c.rank p)]
    rw [h_kc, kcut_singleton]
    by_cases h_eq : a_head = (c.rank p : ℕ)
    · exact Or.inr (by rw [h_eq])
    · exact Or.inl (profileLT_cons_singleton [] (by omega))

/-- **Boundary-parent seam (RankTuple form, faithful reuse):** if `parent_p` has
    rank `< k`, `k ≤ c₁.rank u ≤ c.rank p`, and `u` sits left of `ψ parent_p`
    with the window minimality, then `profileLEk k (rp c₁ u) (rp c parent_p ++
    [c.rank p])`.  RankTuple port of the generic `Component` seam lemma. -/
lemma profileLEk_boundary_of_parent_lt_k_rt {poolSizeO poolSizeN : ℕ} {Q : Type*}
    (c : RankTuple Q poolSizeO) (c₁ : RankTuple Q poolSizeN) (k : ℕ)
    (p parent_p : Fin c.arity) (u : Fin c₁.arity)
    (ψ : Fin c.arity → Fin c₁.arity)
    (hψ_rank : ∀ j, (c.rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ (c.rank j : ℕ))
    (hψ_parent : ∀ j, (c.rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ (c.parent j))
    (h_parent_stays : ∀ j : Fin c.arity, (c.rank j : ℕ) < k →
      ∀ q : Fin c.arity, c.parent j = some q → (c.rank q : ℕ) < k)
    (hq_k : (c.rank parent_p : ℕ) < k)
    (hge : k ≤ (c.rank p : ℕ)) (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hle₁ : (c₁.rank u : ℕ) ≤ (c.rank p : ℕ))
    (hu_lt : u.val < (ψ parent_p).val)
    (hmin_window : ∀ k' : Fin c₁.arity, (u : ℕ) < (k':ℕ) → (k':ℕ) < (ψ parent_p).val →
      (c₁.rank u : ℕ) ≤ (c₁.rank k' : ℕ)) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile c parent_p ++ [(c.rank p : ℕ)]) := by
  have hpar_u : c₁.parent u = some (ψ parent_p) :=
    RankTuple.parent_eq_some c₁ hu_lt
      (by
        have h1 : (c₁.rank (ψ parent_p) : ℕ) ≤ (c.rank parent_p : ℕ) :=
          hψ_rank parent_p hq_k
        have h2 : (c.rank parent_p : ℕ) < k := hq_k
        have h3 : k ≤ (c₁.rank u : ℕ) := hge₁
        rw [Fin.lt_def]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)) hmin_window
  have h_chain_q : profileLEk k (RankTuple.rankProfile c₁ (ψ parent_p))
      (RankTuple.rankProfile c parent_p) :=
    RankTuple.cross_component_profileLEk_chain c c₁ ψ
      (fun j => (c.rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k parent_p hq_k
  have hψq_lt_k : (c₁.rank (ψ parent_p) : ℕ) < k := by
    have := hψ_rank parent_p hq_k
    omega
  have hX_all_lt : ∀ x ∈ RankTuple.rankProfile c₁ (ψ parent_p), x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c₁ (ψ parent_p) x hx
    omega
  have hY_all_lt : ∀ x ∈ RankTuple.rankProfile c parent_p, x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c parent_p x hx
    have h2 : (c.rank parent_p : ℕ) < k := hq_k
    omega
  have hkcX : kcut k (RankTuple.rankProfile c₁ (ψ parent_p))
      = RankTuple.rankProfile c₁ (ψ parent_p) := kcut_of_all_lt hX_all_lt
  have hkcY : kcut k (RankTuple.rankProfile c parent_p)
      = RankTuple.rankProfile c parent_p := kcut_of_all_lt hY_all_lt
  have hkc_chain : profileLT (RankTuple.rankProfile c₁ (ψ parent_p))
      (RankTuple.rankProfile c parent_p) ∨
      RankTuple.rankProfile c₁ (ψ parent_p) = RankTuple.rankProfile c parent_p := by
    have h2' := h_chain_q
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  simp only [profileLEk]
  rw [RankTuple.rankProfile_cons_parent c₁ hpar_u,
    kcut_append_boundary hX_all_lt hge₁, kcut_append_boundary hY_all_lt hge]
  exact profileLT_append_boundaries hX_all_lt hY_all_lt hge₁ hge hkc_chain hle₁

/-- **Unconditional slot ordering `≤`:** for positions `j₁ < j₂`, the `mhpsiF`
    group of `j₁`'s weakened right child is at most that of `j₂` (`mergeSlotOf_le`
    needs no `< k` hypothesis).  Building block for the `≥k` seam's boundary
    facts. -/
lemma mhpsiF_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mhpsiF nba s x dec σs i j₁ hne₁).val
      ≤ (mhpsiF nba s x dec σs i j₂ hne₂).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  set a₁ := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose with ha₁eq
  set a₂ := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose with ha₂eq
  have ha₁ := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose_spec.choose
  have hs₁ := (rightChild_survivor_pos nba s x dec i j₁ hne₁).choose_spec.choose_spec.1
  have ha₂ := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose_spec.choose
  have hs₂ := (rightChild_survivor_pos nba s x dec i j₂ hne₂).choose_spec.choose_spec.1
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have h₁len : 1 + 2 * (j₁ : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have h₂len : 1 + 2 * (j₂ : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hpos₁ : 1 + 2 * (j₁ : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hpos₂ : 1 + 2 * (j₂ : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hgi₁ : (ps[1 + 2 * (j₁ : ℕ)]'h₁len).s
      = MComponent.rightChild nba (s.comps i) j₁ x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i j₁ hpos₁
  have hgi₂ : (ps[1 + 2 * (j₂ : ℕ)]'h₂len).s
      = MComponent.rightChild nba (s.comps i) j₂ x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i j₂ hpos₂
  have hne₁' : (ps[1 + 2 * (j₁ : ℕ)]'h₁len).s.Nonempty := by rw [hgi₁]; exact hne₁
  have hne₂' : (ps[1 + 2 * (j₂ : ℕ)]'h₂len).s.Nonempty := by rw [hgi₂]; exact hne₂
  obtain ⟨b₁, b₂, hb₁, hb₂, hb₁_s, hb₂_s, hab⟩ :=
    prune_slice_s_order ps (1 + 2 * (j₁ : ℕ)) (1 + 2 * (j₂ : ℕ)) h₁len h₂len (by omega) hne₁' hne₂'
  have hpw : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    rw [hps]; exact toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hs₁' : ((prune ps).slice[a₁]'ha₁).s
      = MComponent.rightChild nba (s.comps i) j₁ x \ Relocate.Wi σ (mStep nba s x).comps i := hs₁
  have hs₂' : ((prune ps).slice[a₂]'ha₂).s
      = MComponent.rightChild nba (s.comps i) j₂ x \ Relocate.Wi σ (mStep nba s x).comps i := hs₂
  have h₁eq : ((prune ps).slice[b₁]'hb₁).s = ((prune ps).slice[a₁]'ha₁).s := by
    rw [hb₁_s, hs₁', hgi₁]
  have h₂eq' : ((prune ps).slice[b₂]'hb₂).s = ((prune ps).slice[a₂]'ha₂).s := by
    rw [hb₂_s, hs₂', hgi₂]
  have hb₁a₁ := prune_slice_set_injective ps hpw b₁ a₁ hb₁ ha₁ h₁eq
  have hb₂a₂ := prune_slice_set_injective ps hpw b₂ a₂ hb₂ ha₂ h₂eq'
  have hlt : a₁ < a₂ := by rw [← hb₁a₁, ← hb₂a₂]; exact hab
  let hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have hle : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨a₁, ha₁⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨a₂, ha₂⟩ :=
    mergeSlotOf_le _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (Nat.le_of_lt hlt)
  have hv₁ : (mhpsiF nba s x dec σs i j₁ hne₁).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)).grp ⟨a₁, ha₁⟩ := by
    exact (mhpsiF_val nba s x dec σs i j₁ hne₁).trans
      (mhpsiR_val nba s x dec σs i j₁ hne₁)
  have hv₂ : (mhpsiF nba s x dec σs i j₂ hne₂).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₂) ha₂)).grp ⟨a₂, ha₂⟩ := by
    exact (mhpsiF_val nba s x dec σs i j₂ hne₂).trans
      (mhpsiR_val nba s x dec σs i j₂ hne₂)
  rw [hv₁, hv₂]
  exact hle

/-- **δ-phase strictness (modular):** for `p` with parent `q` of rank `< k`, the
    `mhpsiF` group of `p`'s weakened right child is strictly left of that of `q`.
    Mirrors the base `boundary_facts` δ-phase: `lt_k_single` at the `< k` anchor
    `q` forces strictness (no `≥ k` slot injectivity needed). -/
lemma mhpsiF_lt_mhpsiFOr_of_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mhpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 1 + 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (rightChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (rightChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((mPruneOf nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < mK nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((rightChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((rightChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mhpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mhpsiF_val nba s x dec σs i p hneP).trans
      (mhpsiR_val nba s x dec σs i p hneP)
  have hvalQ : (mhpsiF nba s x dec σs i q hneQ).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mhpsiF_val nba s x dec σs i q hneQ).trans
      (mhpsiR_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot

omit [Fintype Q] in
/-- **Rank preservation under relocation:** a step entry (position `< mStep`
    arity) keeps its rank in the relocated pre-slice. -/
lemma mReloc_preSlice_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (m : ℕ)
    (hm : m < ((mStep nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).toPreSlice[m]'
        (by
          rw [MComponent.toPreSlice_length]
          rw [show ((mReloc nba s x).comps i).arity
              = ((mStep nba s x).comps i).arity + 1 from rfl]
          omega)).r
      = (((mStep nba s x).comps i).toPreSlice[m]'
        (by rw [MComponent.toPreSlice_length]; exact hm)).r := by
  rw [toPreSlice_getElem, toPreSlice_getElem]
  exact congrArg Fin.val (StepState.relocatedRank_castSucc (mStep nba s x) i ⟨m, hm⟩)

omit [Fintype Q] in
/-- **ζ-phase window rank bound:** every relocated-pre-slice entry strictly
    between `2p+1` and `2q+1` has rank `≥ c.rank p`. -/
lemma mReloc_window_rank_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 1 + 2 * (p : ℕ) < m) (hm2 : m < 1 + 2 * (q : ℕ))
    (hmlen : m < ((mReloc nba s x).comps i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ) ≤ (((mReloc nba s x).comps i).toPreSlice[m]'hmlen).r := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hmstep : m < ((mStep nba s x).comps i).arity := by
    rw [show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    have h2 := q.isLt
    omega
  rw [mReloc_preSlice_rank nba s x i m hmstep, toPreSlice_getElem]
  change ((s.comps i).rank p : ℕ)
    ≤ (((s.comps i).stepRank (s.offset i) s.stepPool hstepb ⟨m, hmstep⟩)).val
  by_cases hb : ((s.comps i).stepSplit ⟨m, hmstep⟩).2.val = 0
  · rw [MComponent.stepRank_left (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := hstepb) hb]
    change ((s.comps i).rank p : ℕ)
      ≤ s.poolSize + s.offset i + (((s.comps i).stepSplit ⟨m, hmstep⟩).1 : ℕ)
    have h1 : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
    omega
  · rw [MComponent.stepRank_right (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := hstepb) hb]
    set j := ((s.comps i).stepSplit ⟨m, hmstep⟩).1 with hj
    set b := ((s.comps i).stepSplit ⟨m, hmstep⟩).2 with hbdef
    have hb1 : b.val = 1 := by
      have h2 := b.isLt; omega
    have hval : m = b.val + 2 * (j : ℕ) := by
      have hsplit : (s.comps i).stepSplit ⟨m, hmstep⟩ = (j, b) := rfl
      have h1 : (s.comps i).stepSplit
          ⟨b.val + 2 * (j : ℕ), by have := b.isLt; have := j.isLt; omega⟩ = (j, b) :=
        MComponent.stepSplit_eq_prod (s.comps i) (j : ℕ) j.isLt b
      have heq : (⟨b.val + 2 * (j : ℕ),
          by have := b.isLt; have := j.isLt; omega⟩ : Fin ((s.comps i).arity * 2))
          = ⟨m, hmstep⟩ :=
        MComponent.stepSplit_injective (s.comps i) (h1.trans hsplit.symm)
      exact (congrArg Fin.val heq).symm
    have hpl : (p : ℕ) < (j : ℕ) := by omega
    have hpr : (j : ℕ) < (q : ℕ) := by omega
    have hle := RankTuple.parent_interval (c := (s.comps i).toRankTuple) hpar hpl hpr
    change ((s.comps i).rank p : ℕ) ≤ ((s.comps i).rank j : ℕ)
    exact hle

/-- **ζ-phase window minimality:** for `k'` strictly between the `mhpsiF` group of
    `p` and that of its parent `q` (rank `< k`), `c₁.rank u ≤ c₁.rank k'`. -/
lemma mhpsiF_min_window (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
      (mhpsiF nba s x dec σs i p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (mhpsiFOr nba s x dec σs i dflt q).val →
      ((finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i p hneP)).val
        ≤ ((finalComp nba s x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ] at h2
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 1 + 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q (by rw [harity]; omega)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- p's survivor count
  have haP := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [harity]; omega)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (rightChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (rightChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- merge spec
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  -- u.val = grp aP = grp (count Jp)
  have hu_val : (mhpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mhpsiF_val nba s x dec σs i p hneP).trans
      (mhpsiR_val nba s x dec σs i p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (mhpsiF nba s x dec σs i p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (mhpsiF nba s x dec σs i q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (mhpsiF nba s x dec σs i q hneQ).val
        = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ :=
      (mhpsiF_val nba s x dec σs i q hneQ).trans
        (mhpsiR_val nba s x dec σs i q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
  -- k' as a group
  have hk'bound : (k' : ℕ) < σm.grpMax + 1 := hgtop k'
  obtain ⟨m', hm'⟩ := σm.grp_surj (k' : ℕ) (by omega)
  have hcnt_gt : ((ps.take Jp).filter (·.s.Nonempty)).length < (m' : ℕ) := by
    by_contra hle
    have hmono := σm.mono m' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle)
    rw [hm'] at hmono
    rw [hu_cnt] at h1
    omega
  have hcnt_lt' : (m' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
    by_contra hle
    have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ m'
      (Nat.le_of_not_lt hle)
    rw [hq_val] at h2
    omega
  have hB_win : ∀ (j : ℕ), Jp < j → j < Jq → ∀ hj : j < ps.length,
      ((s.comps i).rank p : ℕ) ≤ (ps[j]'hj).r :=
    fun j hj1 hj2 hj => mReloc_window_rank_ge nba s x i p q hpar j hj1 hj2 hj
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    have hi1 : ((ps.take Jp).filter (·.s.Nonempty)).length < (i' : ℕ) := by
      by_contra hle
      have hmono := σm.mono i' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hu_cnt] at h1
      omega
    have hi2 : (i' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
      by_contra hle
      have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ i'
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hq_val] at h2
      omega
    exact prune_slice_rank_ge_between_slots ps hdisj ((s.comps i).rank p : ℕ) Jp Jq
      hlenP hlenQ (by omega) hneQ' hB_win i'.val i'.isLt hi1 hi2
  have hM1 : ((s.comps i).rank p : ℕ)
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mhpsiF nba s x dec σs i p hneP).val, hgtop (mhpsiF nba s x dec σs i p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (mPruneOf nba s x dec i).slice σm
          ⟨(mhpsiF nba s x dec σs i p hneP).val, hgtop _⟩).r
        ≤ ((mPruneOf nba s x dec i).slice[(rightChild_survivor_pos nba s x dec i p hneP).choose]'
            haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
            ⟨(mhpsiF nba s x dec σs i p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.2
  rw [finalComp_rank_val, finalComp_rank_val]
  apply rankShift_mono
  rw [hget_me (mhpsiF nba s x dec σs i p hneP), hget_me k']
  exact le_trans hvu hM1

/-- **Rank floor (`≥k`):** for `c.rank p ≥ k`, the `finalComp` rank of the
    `mhpsiF` group of `p` is `≥ k` (given global density below `k`).  Survivor
    floor via `consolidated_green_floor`; multi-entry groups have all members
    `≥ mK ≥ k` by `lt_k_single`; then `rankShift_allRanks_ge_of_ge`. -/
lemma mhpsiF_rank_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((finalComp nba s x dec σs i).rank (mhpsiF nba s x dec σs i p hneP)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hpos : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
    omega
  have hentry := relocated_entry_rightChild nba s x i p hpos
  have he_mem : (⟨MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [hps, ← hentry]; exact List.getElem_mem _
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have huniq : ∀ e' ∈ ps, e'.s = (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = ((s.comps i).rank p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      e' he_mem he' hneP hs'.symm
    exact (congrArg PreEntry.r this).symm
  have haP := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have hpr_ge_k : k ≤ ((mPruneOf nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP).r := by
    by_cases hcons : ((mPruneOf nba s x dec i).slice[
        (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP).r
        = ((s.comps i).rank p : ℕ)
    · rw [hcons]; exact hge
    · have hdom := consolidated_green_floor ps
        ⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
        he_mem hneP huniq
        ((mPruneOf nba s x dec i).slice[
          (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP)
        (List.getElem_mem haP) haP_s hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mhpsiF nba s x dec σs i p hneP).val
      = σm.grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mhpsiF_val nba s x dec σs i p hneP).trans
      (mhpsiR_val nba s x dec σs i p hneP)
  -- every member of u's group has rank ≥ k
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (mhpsiF nba s x dec σs i p hneP).val →
      k ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r < mK nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
          : Fin (mPruneOf nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r
          = ((mPruneOf nba s x dec i).slice[
            (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mhpsiF nba s x dec σs i p hneP).val, hgtop (mhpsiF nba s x dec σs i p hneP)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mhpsiF nba s x dec σs i p hneP).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mhpsiF nba s x dec σs i p hneP)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1

/-- **Right-child `≥k` seam, `parent < k` branch:** for `c.rank p ≥ k` with parent
    `q` of rank `< k`, `profileLEk k (rankProfile finalComp (mhpsiF p))
    (rankProfile c p)`.  Assembles the generic seam lemma with `hu_lt`
    (`mhpsiF_lt_mhpsiFOr_of_parent`), `hmin_window` (`mhpsiF_min_window`), the
    floor `hge₁` (`mhpsiF_rank_ge`), `hψ_rank` (`mhpsiF_rank_le'`), and
    `hψ_parent` (`mhpsiFOr_parent`). -/
theorem mhpsiF_profileLEk_ge_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((finalComp nba s x dec σs i).rank (mhpsiFOr nba s x dec σs i dflt j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
    exact mhpsiF_rank_le' nba s x dec σs i j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dflt j)
        = Option.map (mhpsiFOr nba s x dec σs i dflt) ((s.comps i).parent j) :=
    fun j hj => mhpsiFOr_parent nba s x dec σs i hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this
    omega
  have hu_lt : (mhpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val :=
    mhpsiF_lt_mhpsiFOr_of_parent nba s x dec σs i hk kdom dflt p q hpar hqk hneP
  have hmin := mhpsiF_min_window nba s x dec σs i kdom dflt p q hpar hqk hneP
  have hge₁ : k ≤ ((finalComp nba s x dec σs i).rank
      (mhpsiF nba s x dec σs i p hneP)).val :=
    mhpsiF_rank_ge nba s x dec σs i hk kdom hdense p hneP hge
  have hle₁ : ((finalComp nba s x dec σs i).rank
      (mhpsiF nba s x dec σs i p hneP)).val ≤ ((s.comps i).rank p : ℕ) :=
    mhpsiF_rank_le' nba s x dec σs i p hneP
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p q
    (mhpsiF nba s x dec σs i p hneP) (mhpsiFOr nba s x dec σs i dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **Right-child `≥k` seam, root branch:** if `p` is a rank-tree root and
    `c.rank p ≥ k`, then `profileLEk k (rankProfile finalComp (mhpsiF p))
    (rankProfile c p)`. -/
theorem mhpsiF_profileLEk_ge_root (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p (mhpsiF nba s x dec σs i p hneP)
    hpar hge (mhpsiF_rank_le' nba s x dec σs i p hneP)

/-- **Survivor slot witness (generic `PreSlice` port):** a nonempty entry `e'`
    in the pruned slice carrying `ps[i]`'s set yields a display slot `z ≥ u`, at
    the slot-map image of `i`, with `c₁.rank z ≤ e'.r`.  Abstract-`ps` form of
    the base `survivor_slot_witness_ω` (no `step`/`prune`-specific input except
    the pairwise-disjointness supplied by `hdisj`). -/
lemma survivor_slot_witness_ps {Q : Type*} [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (ps : PreSlice Q) (k : ℕ) {poolSizeN : ℕ} (c₁ : RankTuple Q poolSizeN)
    (u : Fin c₁.arity) (i : ℕ)
    (ωs : SlotMap (prune ps).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ps).slice.length → ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ps).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ps).slice[m]'hm).r)
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hi : i < ps.length) (hne_i : (ps[i]'hi).s.Nonempty)
    (hu_le : u.val ≤ ωs.ω ((ps.take i).filter (·.s.Nonempty)).length)
    (e' : PreEntry Q)
    (he'mem : e' ∈ (prune ps).slice)
    (he's : e'.s = (ps[i]'hi).s) :
    ∃ z : Fin c₁.arity, u.val ≤ z.val ∧
      z.val = ωs.ω ((ps.take i).filter (·.s.Nonempty)).length ∧
      (c₁.rank z : ℕ) ≤ e'.r := by
  obtain ⟨a, ha, ha_s, ha_count⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨m, hm, hme'⟩ := List.mem_iff_getElem.mp he'mem
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hme', he's, ha_s]
  have hma : m = a := prune_slice_set_injective ps hdisj m a hm ha hsame
  subst hma
  have hz_len : ωs.ω m < c₁.arity := hω_lt m ha
  refine ⟨⟨ωs.ω m, hz_len⟩, ?_, ?_, ?_⟩
  · change u.val ≤ ωs.ω m
    rw [ha_count]
    exact hu_le
  · exact congrArg ωs.ω ha_count
  · have hzr : (c₁.rank (⟨ωs.ω m, hz_len⟩ : Fin c₁.arity) : ℕ)
        = (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hz_len)⟩).r := hrk _
    have hD := hD_le m ha
    have hme'2 : ((prune ps).slice[m]'ha) = e' := hme'
    calc (c₁.rank (⟨ωs.ω m, hz_len⟩ : Fin c₁.arity) : ℕ)
        = (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hz_len)⟩).r := hzr
      _ ≤ ((prune ps).slice[m]'ha).r := hD
      _ = e'.r := by rw [hme'2]

/-- **Regime-(ii) seam (`parent` profile all `≥ k`), modular port.**  If every rank
    in `rankProfile c parent_p` is `≥ k` and `c.rank p ≥ k`, then
    `profileLEk k (RankTuple.rankProfile c₁ u) (rankProfile c parent_p ++ [c.rank p])`.
    Adapts the base `gek_regime_all_ge` to the relocate-aware pre-slice. -/
lemma gek_regime_all_ge_mod {poolSizeN : ℕ}
    (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p : Fin (s.comps i).arity) (u : Fin c₁.arity) (J : ℕ)
    (ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[m]'hm).r)
    (hpar_p : ((s.comps i).parent p = some parent_p))
    (hall_ge : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple parent_p, k ≤ x)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hslot_ω : u.val = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter
      (·.s.Nonempty)).length)
    (hJ : J < ((mReloc nba s x).comps i).toPreSlice.length)
    (hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J) (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  classical
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  have hdisj_ps : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have harity : ps.length = (s.comps i).arity * 2 + 1 := by
    change ((mReloc nba s x).comps i).toPreSlice.length = (s.comps i).arity * 2 + 1
    rw [MComponent.toPreSlice_length]; rfl
  have hp_lt_q : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar_p
  obtain ⟨r₀, tR, j₀, hrp_old, hj₀_ge, hr₀_eq, hbound_old⟩ :=
    RankTuple.rankProfile_head_le (s.comps i).toRankTuple parent_p
  obtain ⟨h₁, tN, j₁N, hrp_new, hj₁N, hj₁N_eq, hbound_new⟩ :=
    RankTuple.rankProfile_head_le c₁ u
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono ps
  have hj021 : 1 + 2 * (j₀ : ℕ) < ps.length := by rw [harity]; omega
  have hpos0 : 1 + 2 * (j₀ : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]; omega
  have hrc_j0 : (ps[1 + 2 * (j₀ : ℕ)]'hj021)
      = ⟨MComponent.rightChild nba (s.comps i) j₀ x
          \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank j₀ : ℕ)⟩ :=
    relocated_entry_rightChild nba s x i j₀ hpos0
  have hRC_mem : (⟨MComponent.rightChild nba (s.comps i) j₀ x
      \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank j₀ : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hrc_j0]; exact List.getElem_mem _
  have h₁_le : h₁ ≤ r₀ := by
    by_cases hne_j0 : (ps[1 + 2 * (j₀ : ℕ)]'hj021).s.Nonempty
    · obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps (ps[1 + 2 * (j₀ : ℕ)]'hj021)
          (List.getElem_mem _) hne_j0
      have he's' : e'.s = (ps[1 + 2 * (j₀ : ℕ)]'hj021).s := he's
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u (1 + 2 * (j₀ : ℕ))
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hj021 hne_j0
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J (1 + 2 * (j₀ : ℕ)) (by omega) hj021))
        e' he'mem he's'
      have hb := hbound_new z hzu
      have hrj0 : (ps[1 + 2 * (j₀ : ℕ)]'hj021).r = ((s.comps i).rank j₀ : ℕ) := by
        rw [hrc_j0]
      omega
    · obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (1 + 2 * (j₀ : ℕ)) (by omega) hj021 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (1 + 2 * (j₀ : ℕ))
          (ps[iM]'hiM_len : PreEntry Q) (ps[1 + 2 * (j₀ : ℕ)]'hj021)
          (List.getElem?_eq_getElem hiM_len) (List.getElem?_eq_getElem hj021)
          (by omega) hwin_empty hxs_get hne_j0
      obtain ⟨z, hzu, _, hzle⟩ := survivor_slot_witness_ps ps k c₁ u iM
        ωs hω_lt D hD_len hrk hD_le hdisj_ps hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hb := hbound_new z hzu
      have hrj0 : (ps[1 + 2 * (j₀ : ℕ)]'hj021).r = ((s.comps i).rank j₀ : ℕ) := by
        rw [hrc_j0]
      omega
  have hall_p : ∀ x ∈ (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]), k ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hall_ge x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact hge
  have hL_old : (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]) = r₀ :: (tR ++ [((s.comps i).rank p : ℕ)]) := by
    rw [hrp_old, List.cons_append]
  have hcut_old : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)]) = [r₀] := by
    rw [hL_old]
    exact kcut_cons_ge _ (hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self))
  obtain ⟨t₁, hcut_new⟩ := kcut_cons_head (k := k) (h := h₁) tN
  simp only [profileLEk]
  rcases Nat.lt_or_eq_of_le h₁_le with hlt | heq
  · refine Or.inl ?_
    rw [hrp_new, hcut_new, hcut_old]
    exact profileLT_cons_singleton t₁ hlt
  · refine Or.inr ?_
    rw [hcut_old, hrp_new]
    rw [kcut_cons_ge tN (by
      have hk0 : k ≤ r₀ := hall_p r₀ (by rw [hL_old]; exact List.mem_cons_self)
      omega)]
    rw [heq]

/-- **RC survivor exact rank at its filter-count (modular):** for a `< k`
    position `m`, the pruned entry at `#(nonempty in take (2m+1))` carries
    exactly the rank `(s.comps i).rank m`. -/
lemma mhpsiF_rc_survivor_rank_at_count (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (m : Fin (s.comps i).arity) (hmk : ((s.comps i).rank m : ℕ) < k) :
    ∃ (hm : (List.filter (fun e => e.s.Nonempty)
        (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length
        < (mPruneOf nba s x dec i).slice.length),
      ((mPruneOf nba s x dec i).slice.get
        ⟨(List.filter (fun e => e.s.Nonempty)
          (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length, hm⟩).r
        = ((s.comps i).rank m : ℕ) := by
  classical
  have hne := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom m hmk
  obtain ⟨e', he'mem, he's, he'r⟩ := mPruneOf_rc_survivor_rank nba s x dec i k kdom m hmk hne
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp he'mem
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hpos : 1 + 2 * (m : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]; omega
  have hlen : 1 + 2 * (m : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[1 + 2 * (m : ℕ)]'hlen).s
      = MComponent.rightChild nba (s.comps i) m x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i m hpos
  have hne' : (ps[1 + 2 * (m : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s : ((mPruneOf nba s x dec i).slice[a]'ha).s = (ps[1 + 2 * (m : ℕ)]'hlen).s := by
    rw [hae, he's, hset]
  have hcnt : a = ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (1 + 2 * (m : ℕ)) hlen hne' a ha ha_s
  have hcnt' : a = (List.filter (fun e => e.s.Nonempty)
      (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length := hcnt
  refine ⟨hcnt' ▸ ha, ?_⟩
  have hFin : (⟨(List.filter (fun e => e.s.Nonempty)
        (List.take (1 + 2 * (m : ℕ)) (((mReloc nba s x).comps i).toPreSlice))).length,
        hcnt' ▸ ha⟩ : Fin (mPruneOf nba s x dec i).slice.length) = ⟨a, ha⟩ := Fin.ext hcnt'.symm
  rw [hFin, List.get_eq_getElem, hae]
  exact he'r
/-- **Regime-(i) seam (`parent` chain descends below `k`), modular port.**  Adapts
    the base `gek_regime_gap` to the relocate-aware pre-slice (uses
    `relocated_entry_rightChild`, `survivor_slot_witness_ps`,
    `mhpsiF_rc_survivor_rank_at_count`; the chain/kcut core is generic). -/
lemma gek_regime_gap_mod {poolSizeN : ℕ}
    (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (c₁ : RankTuple Q poolSizeN)
    (p parent_p t₀ child : Fin (s.comps i).arity)
    (u : Fin c₁.arity) (J : ℕ)
    (kdom : k ≤ (prune (((mReloc nba s x).comps i).toPreSlice)).domRank)
    (h_inj : ∀ (a b : ℕ) (ha : a < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length)
      (hb : b < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length), a ≠ b →
      ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[a]'ha).r
        ≠ ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[b]'hb).r)
    (ωs : SlotMap (prune (((mReloc nba s x).comps i).toPreSlice)).slice k)
    (hω_lt : ∀ m : ℕ, m < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length →
      ωs.ω m < c₁.arity)
    (D : PreSlice Q) (hD_len : c₁.arity = D.length)
    (hrk : ∀ i' : Fin c₁.arity, (c₁.rank i' : ℕ) =
      (D.get ⟨i'.val, (by rw [← hD_len]; exact i'.isLt)⟩).r)
    (hD_le : ∀ (m : ℕ) (hm : m < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length),
      (D.get ⟨ωs.ω m, (by rw [← hD_len]; exact hω_lt m hm)⟩).r
        ≤ ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[m]'hm).r)
    (ψ : Fin (s.comps i).arity → Fin c₁.arity)
    (hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k → (c₁.rank (ψ j) : ℕ) ≤ ((s.comps i).rank j : ℕ))
    (hψ_parent : ∀ j, ((s.comps i).rank j : ℕ) < k →
      c₁.parent (ψ j) = Option.map ψ ((s.comps i).parent j))
    (h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q : Fin (s.comps i).arity, (s.comps i).parent j = some q → ((s.comps i).rank q : ℕ) < k)
    (hclassify : ∀ (z : ℕ) (hz : z < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length),
      ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[z]'hz).r < k →
      (∃ m : Fin (s.comps i).arity,
        ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[z]'hz).r = ((s.comps i).rank m : ℕ))
        ∨ s.poolSize ≤ ((prune (((mReloc nba s x).comps i).toPreSlice)).slice[z]'hz).r)
    (hpar_p : (s.comps i).parent p = some parent_p)
    (hq_ge : k ≤ ((s.comps i).rank parent_p : ℕ))
    (ht₀_ge : (parent_p : ℕ) ≤ (t₀ : ℕ))
    (ht₀_k : ((s.comps i).rank t₀ : ℕ) < k)
    (hexcl_t₀ : ∀ m : Fin (s.comps i).arity, (parent_p : ℕ) < (m : ℕ) → (m : ℕ) < (t₀ : ℕ) →
      k ≤ ((s.comps i).rank m : ℕ))
    (hchild_ge : (parent_p : ℕ) ≤ (child : ℕ))
    (hchild_lt : (child : ℕ) < (t₀ : ℕ))
    (hchild_par : (s.comps i).parent child = some t₀)
    (hchild_k : k ≤ ((s.comps i).rank child : ℕ))
    (hchild_chain : ∃ rest : List ℕ,
      RankTuple.rankProfile (s.comps i).toRankTuple parent_p
        = RankTuple.rankProfile (s.comps i).toRankTuple child ++ rest)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (hge₁ : k ≤ (c₁.rank u : ℕ))
    (hpre_lt_k : ∀ j' : Fin c₁.arity, (c₁.rank j' : ℕ) < k →
      ∃ (l : ℕ) (hl : l < (prune (((mReloc nba s x).comps i).toPreSlice)).slice.length),
        ωs.ω l = (j' : ℕ) ∧
        ((prune (((mReloc nba s x).comps i).toPreSlice)).slice.get ⟨l, hl⟩).r < k)
    (hslot_ω : u.val = ωs.ω
      ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length)
    (hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
      (ψ j').val = ωs.ω
        ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (j':ℕ))).filter
          (·.s.Nonempty)).length)
    (hJ : J < ((mReloc nba s x).comps i).toPreSlice.length)
    (hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty)
    (hJp₁ : 2 * (p : ℕ) ≤ J)
    (hJp₂ : J ≤ 2 * (p : ℕ) + 1) :
    profileLEk k (RankTuple.rankProfile c₁ u)
      (RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]) := by
  have harity : (((mReloc nba s x).comps i).toPreSlice.length) = (s.comps i).arity * 2 + 1 := by
    rw [MComponent.toPreSlice_length]
    rw [show ((mReloc nba s x).comps i).arity = ((mStep nba s x).comps i).arity + 1 from rfl]
    rw [show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
  have hdisj_ps : ((mReloc nba s x).comps i).toPreSlice.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hpos_child : 1 + 2 * (child : ℕ) < ((mReloc nba s x).comps i).arity := by
    rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
    omega
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  let pr := prune ps
  have hcount_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < ps.length →
      ((ps.take j₁).filter (·.s.Nonempty)).length ≤
        ((ps.take j₂).filter (·.s.Nonempty)).length :=
    filter_count_mono ps
  -- (α) the RC(t₀) survivor anchor: the pruned entry at σ(2t₀ + 1) has rank t₀
  have hq21 : 1 + 2 * (t₀ : ℕ) < ps.length := by
    rw [harity]; omega
  have hψt0_sigma : (ψ t₀).val =
      ωs.ω ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length :=
    hψ_img t₀ ht₀_k
  obtain ⟨hct₀, ht₀rank⟩ :=
    mhpsiF_rc_survivor_rank_at_count nba s x dec i kdom t₀ ht₀_k
  -- (γ) position order: u < ψ t₀ (right-anchored strictness at the anchor)
  have h_p_lt_t0 : (p : ℕ) < (t₀ : ℕ) :=
    Nat.lt_of_lt_of_le (RankTuple.parent_right_of (s.comps i).toRankTuple hpar_p) ht₀_ge
  obtain ⟨haJ, haJ_len, -, haJ_count⟩ :=
    prune_slice_getElem_of_nonempty ps J hJ hJne
  have huJ_len : ((ps.take J).filter (·.s.Nonempty)).length
      < (prune ps).slice.length := haJ_count ▸ haJ_len
  have hu_lt_ψt0 : u.val < (ψ t₀).val := by
    rw [hslot_ω, hψt0_sigma]
    exact ωs.noskip_at ⟨_, huJ_len⟩ ⟨_, hct₀⟩
      (filter_nonempty_position_lt ps J (1 + 2 * (t₀ : ℕ)) hJ hq21 (by omega) hJne)
      (lt_of_eq_of_lt ht₀rank ht₀_k)
  have hu_lt_ψt0' : (u : ℕ) < (ψ t₀ : ℕ) := hu_lt_ψt0
  -- (δ)+(ζ) c₁-side exclusion: every slot in (u, ψ t₀) has rank ≥ k —
  -- via the pipeline prelude (a <k slot has a <k pruned position in the
  -- slot map's image) and the shared classify/pinning core
  have hexcl_c1 : ∀ j' : Fin c₁.arity, (u : ℕ) < (j':ℕ) →
      (j':ℕ) < (ψ t₀ : ℕ) → k ≤ (c₁.rank j' : ℕ) := by
    intro j' huj' hj't₀
    by_contra hlt_k
    obtain ⟨l, hl_len, hl_img, hl_r⟩ := hpre_lt_k j' (by omega)
    -- place l in the pruned window [σ(J), σ(2t₀ + 1))
    have hJl : ((ps.take J).filter (·.s.Nonempty)).length ≤ l := by
      by_contra hgt
      have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
        (Nat.le_of_lt (by omega))
      rw [hl_img, ← hslot_ω] at h1
      omega
    have hlt₀ : l < ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length := by
      by_contra hge'
      have h1 := ωs.mono ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length l
        (Nat.le_of_not_lt hge')
      rw [← hψt0_sigma, hl_img] at h1
      omega
    -- classify l: its pruned rank < k is some component m's rank, or fresh
    rcases hclassify l hl_len hl_r with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact hl_r
      -- the survivor of RC(m) sits at σ(2m + 1) with exactly rank m
      have hm21 : 1 + 2 * (m : ℕ) < ps.length := by
        rw [harity]; omega
      obtain ⟨hmm, hmrank⟩ :=
        mhpsiF_rc_survivor_rank_at_count nba s x dec i kdom m hm_lt_k
      have hlm : l = ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length := by
        by_contra hne
        exact h_inj l ((ps.take (1 + 2 * (m : ℕ))).filter (·.s.Nonempty)).length
          hl_len hmm hne (by rw [hm_rk]; exact hmrank.symm)
      -- the ψ-order pinnings
      have hψm_img := hψ_img m hm_lt_k
      have hu_lt_ψm : u.val < (ψ m).val := by
        rw [hψm_img, ← hlm, hl_img]; exact huj'
      have hψm_lt_ψt0 : (ψ m : ℕ) < (ψ t₀ : ℕ) := by
        rw [hψm_img, ← hlm, hl_img]; exact hj't₀
      -- m < t₀: else σ(2t₀ + 1) ≤ l and monotonicity flips the order
      have h_m_lt_t0 : (m : ℕ) < (t₀ : ℕ) := by
        by_contra hge2
        have h1 := ωs.mono ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length l
          (by rw [hlm]; exact hcount_mono (1 + 2 * (t₀ : ℕ)) (1 + 2 * (m : ℕ)) (by omega) hm21)
        rw [← hψt0_sigma, hl_img] at h1
        omega
      -- m > p: else l ≤ σ(J) and monotonicity flips the order
      have h_m_gt_p : (p : ℕ) < (m : ℕ) := by
        by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
        · exfalso
          have h1 := ωs.mono l ((ps.take J).filter (·.s.Nonempty)).length
            (by rw [hlm]; exact hcount_mono (1 + 2 * (m : ℕ)) J (by omega) hJ)
          rw [hl_img, ← hslot_ω] at h1
          omega
        · exfalso
          have hmp : m = p := Fin.eq_of_val_eq heq
          rw [hmp] at hm_lt_k
          omega
      -- m ∈ (p, t₀): excluded (m = parent_p, parent_interval, hexcl_t₀)
      by_cases hmp2 : (m : ℕ) = (parent_p : ℕ)
      · have hme : m = parent_p := Fin.eq_of_val_eq hmp2
        rw [hme] at hm_lt_k
        have hq := hq_ge
        omega
      rcases Nat.lt_or_ge (m : ℕ) (parent_p : ℕ) with hmlt | hmge
      · have hrk_p_le_m := RankTuple.parent_interval (s.comps i).toRankTuple hpar_p
          (k := m) (by omega) (by omega)
        omega
      · have hexcl' := hexcl_t₀ m (by omega) (by omega)
        omega
    · -- fresh: the slot's pruned rank ≥ s.poolSize > rank p ≥ k — contra
      have hfresh' : s.poolSize ≤ ((prune ps).slice.get ⟨l, hl_len⟩).r :=
        hfresh
      have h1 : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      have hthis : s.poolSize < ((s.comps i).rank p : ℕ) :=
        lt_of_le_of_lt hfresh' (lt_of_lt_of_le hl_r hge)
      exact absurd hthis (not_lt.mpr (le_of_lt h1))
  -- (η) old side: parent_p's chain down to t₀; child lies on the chain
  obtain ⟨tail₀, hsplit₀, htail₀_k⟩ :=
    RankTuple.chain_split_of_bounded_candidate (s.comps i).toRankTuple k parent_p t₀
      hq_ge ht₀_k ht₀_ge
      hexcl_t₀
  obtain ⟨rest₀, hchain_child⟩ := hchild_chain
  have hrp_child : RankTuple.rankProfile (s.comps i).toRankTuple child
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++ [((s.comps i).rank child : ℕ)] :=
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hchild_par
  have hA0_lt : ∀ x ∈ RankTuple.rankProfile (s.comps i).toRankTuple t₀, x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le (s.comps i).toRankTuple t₀ x hx
    omega
  have hcut_old : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple parent_p
      ++ [((s.comps i).rank p : ℕ)])
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++ [((s.comps i).rank child : ℕ)] := by
    have h1 : RankTuple.rankProfile (s.comps i).toRankTuple parent_p ++ [((s.comps i).rank p : ℕ)]
        = RankTuple.rankProfile (s.comps i).toRankTuple t₀ ++
            (((s.comps i).rank child : ℕ) :: (rest₀ ++ [((s.comps i).rank p : ℕ)])) := by
      rw [hchain_child, hrp_child]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [h1]
    exact kcut_append_ge_cons (rest₀ ++ [((s.comps i).rank p : ℕ)]) hA0_lt hchild_k
  -- (θ) new side: chain split of rp c₁ u at ψ t₀ (with the head bound)
  have hc1_t0_lt : (c₁.rank (ψ t₀) : ℕ) < k := by
    have h1 := hψ_rank t₀ ht₀_k
    omega
  obtain ⟨b, tailN, hsplitN, hb_k, htailN_k, hhead_bound⟩ :=
    RankTuple.chain_split_head_le c₁ k u (ψ t₀) hge₁ hc1_t0_lt hu_lt_ψt0'
      hexcl_c1
  have hA1_lt : ∀ x ∈ RankTuple.rankProfile c₁ (ψ t₀), x < k := by
    intro x hx
    have h1 := RankTuple.rankProfile_elems_le c₁ (ψ t₀) x hx
    omega
  have hcut_new : kcut k (RankTuple.rankProfile c₁ u)
      = RankTuple.rankProfile c₁ (ψ t₀) ++ [b] := by
    rw [hsplitN]
    exact kcut_append_ge_cons tailN hA1_lt hb_k
  -- (ι) the <k prefixes correspond (cross-component chain at t₀)
  have h_chain_t0 : profileLEk k (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile (s.comps i).toRankTuple t₀) :=
    RankTuple.cross_component_profileLEk_chain (s.comps i).toRankTuple c₁ ψ
      (fun j => ((s.comps i).rank j : ℕ) < k) hψ_rank hψ_parent h_parent_stays
      k t₀ ht₀_k
  have hkcX : kcut k (RankTuple.rankProfile c₁ (ψ t₀))
      = RankTuple.rankProfile c₁ (ψ t₀) := kcut_of_all_lt hA1_lt
  have hkcY : kcut k (RankTuple.rankProfile (s.comps i).toRankTuple t₀)
      = RankTuple.rankProfile (s.comps i).toRankTuple t₀ :=
    kcut_of_all_lt hA0_lt
  have hkc_chain : profileLT (RankTuple.rankProfile c₁ (ψ t₀))
      (RankTuple.rankProfile (s.comps i).toRankTuple t₀) ∨
      RankTuple.rankProfile c₁ (ψ t₀) = RankTuple.rankProfile (s.comps i).toRankTuple t₀ := by
    have h2' := h_chain_t0
    simp only [profileLEk, hkcX, hkcY] at h2'
    exact h2'
  -- (κ) the boundary crux: b ≤ rank child, via the survivor slot of
  -- the RC(child) step entry (its own survivor if nonempty, else the
  -- nearest absorber to its left, per prune_absorb_empty_rank_le)
  have hp_lt_pp : (p : ℕ) < (parent_p : ℕ) :=
    RankTuple.parent_right_of (s.comps i).toRankTuple hpar_p
  have hp_lt_child : (p : ℕ) < (child : ℕ) := by omega
  have hc21 : 1 + 2 * (child : ℕ) < ps.length := by
    rw [harity]; omega
  have hrc_child_s : (ps[1 + 2 * (child : ℕ)]'hc21).s
      = MComponent.rightChild nba (s.comps i) child x \ Relocate.Wi σ (mStep nba s x).comps i :=
    congrArg PreEntry.s (relocated_entry_rightChild nba s x i child hpos_child)
  have hrj_child : (ps[1 + 2 * (child : ℕ)]'hc21).r = ((s.comps i).rank child : ℕ) :=
    congrArg PreEntry.r (relocated_entry_rightChild nba s x i child hpos_child)
  have hmem_child : (ps[1 + 2 * (child : ℕ)]'hc21) ∈ ps := List.getElem_mem hc21
  have hcrux : b ≤ ((s.comps i).rank child : ℕ) := by
    by_cases hne_rcc : (ps[1 + 2 * (child : ℕ)]'hc21).s.Nonempty
    · -- RC(child) survives on its own
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps
          (ps[1 + 2 * (child : ℕ)]'hc21) hmem_child hne_rcc
      have hσlt : ωs.ω ((ps.take (1 + 2 * (child : ℕ))).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps (1 + 2 * (child : ℕ)) hc21 hne_rcc
        have hcc : ((ps.take (1 + 2 * (child : ℕ))).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩
          (filter_nonempty_position_lt ps (1 + 2 * (child : ℕ)) (1 + 2 * (t₀ : ℕ))
            hc21 hq21 (by omega) hne_rcc)
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
        u (1 + 2 * (child : ℕ)) ωs hω_lt D hD_len hrk hD_le hdisj_ps
        hc21 hne_rcc
        (by rw [hslot_ω]
            exact ωs.mono _ _
              (hcount_mono J (1 + 2 * (child : ℕ)) (by omega) hc21))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσlt
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · -- z = u: b ≤ c₁.rank u = c₁.rank z ≤ e'.r ≤ rank child
        have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := RankTuple.rankProfile_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
    · -- RC(child) is empty: the nearest survivor absorbs it
      -- (packaged `last_nonempty_before` idiom)
      obtain ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, hwin_empty⟩ :=
        last_nonempty_before ps J (1 + 2 * (child : ℕ))
          (by omega) hc21 hJ hJne
      obtain ⟨e', he'mem, he's, he'r⟩ :=
        prune_absorb_empty_rank_le ps iM (1 + 2 * (child : ℕ))
          (ps[iM]'hiM_len : PreEntry Q)
          (ps[1 + 2 * (child : ℕ)]'hc21)
          (List.getElem?_eq_getElem hiM_len)
          (List.getElem?_eq_getElem hc21)
          (by omega)
          hwin_empty
          hxs_get hne_rcc
      -- σ(iM) bounds: u.val ≤ σ(iM) < ψ t₀ (strict step at iM)
      have hσltM : ωs.ω ((ps.take iM).filter (·.s.Nonempty)).length
          < (ψ t₀ : ℕ) := by
        rw [hψt0_sigma]
        obtain ⟨ha, haa, -, hacnt⟩ :=
          prune_slice_getElem_of_nonempty ps iM hiM_len hxs_get
        have hcc : ((ps.take iM).filter (·.s.Nonempty)).length
            < (prune ps).slice.length := hacnt ▸ haa
        have hstep : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (iM + 1)).filter (·.s.Nonempty)).length :=
          filter_nonempty_position_lt ps iM (iM + 1) hiM_len
            (by omega) (by omega) hxs_get
        have hmono2 := hcount_mono (iM + 1) (1 + 2 * (t₀ : ℕ)) (by omega) hq21
        have hbcM : ((ps.take iM).filter (·.s.Nonempty)).length
            < ((ps.take (1 + 2 * (t₀ : ℕ))).filter (·.s.Nonempty)).length := by omega
        exact ωs.noskip_at ⟨_, hcc⟩ ⟨_, hct₀⟩ hbcM
          (lt_of_eq_of_lt ht₀rank ht₀_k)
      obtain ⟨z, hzu, hzcnt, hzle⟩ := survivor_slot_witness_ps ps k c₁
        u iM ωs hω_lt D hD_len hrk hD_le hdisj_ps
        hiM_len hxs_get
        (by rw [hslot_ω]
            exact ωs.mono _ _ (hcount_mono J iM (by omega) hiM_len))
        e' he'mem he's
      have hzlt : (z : ℕ) < (ψ t₀ : ℕ) := by rw [hzcnt]; exact hσltM
      rcases Nat.lt_or_eq_of_le hzu with hzltu | hzeq
      · have hbz := hhead_bound z hzu hzlt (hexcl_c1 z hzltu hzlt)
        omega
      · have hzeq' : z = u := Fin.ext hzeq.symm
        rw [hzeq'] at hzle
        have hb_u : b ≤ (c₁.rank u : ℕ) := by
          have h1 := RankTuple.rankProfile_elems_le c₁ u b (by rw [hsplitN]; simp)
          exact h1
        omega
  -- (λ) finish: compare the decomposed k-cuts
  simp only [profileLEk]
  rw [hcut_new, hcut_old]
  exact profileLT_append_boundaries hA1_lt hA0_lt hb_k hchild_k hkc_chain
    hcrux

/-- **`<k` slot prelude (modular):** a `< k` `finalComp` rank has a pruned-slice
    position in its merge group whose rank is `< k`.  RankShift-scale port of
    the generic `merged_prelude_of_lt_k`. -/
lemma mhpsiF_slot_prelude (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (j' : Fin (finalComp nba s x dec σs i).arity)
    (hj'k : ((finalComp nba s x dec σs i).rank j').val < k) :
    ∃ (l : ℕ) (hl : l < (mPruneOf nba s x dec i).slice.length),
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm).grp
          ⟨l, hl⟩ = (j' : ℕ)
      ∧ ((mPruneOf nba s x dec i).slice[l]'hl).r < k := by
  classical
  let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g; rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]; exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]; exact hgtop g⟩
          : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hj'le : (j' : ℕ) ≤ σm.grpMax := by
    have h1 : (j' : ℕ) < σm.grpMax + 1 := by
      rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact j'.isLt
    exact Nat.le_of_lt_succ h1
  obtain ⟨l, hl⟩ := σm.grp_surj (j' : ℕ) hj'le
  refine ⟨l, l.isLt, hl, ?_⟩
  by_contra hge'
  have hge'k : k ≤ ((mPruneOf nba s x dec i).slice[l]'l.isLt).r := Nat.le_of_not_lt hge'
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = σm.grp ⟨l.val, l.isLt⟩ → k ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_contra hlt
    have hlt' : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r < k := Nat.lt_of_not_le hlt
    have hsingle := σm.lt_k_single i' (Nat.lt_of_lt_of_le hlt' hk)
      ⟨l.val, l.isLt⟩ (hi'.symm)
    have hEq : (⟨l.val, l.isLt⟩ : Fin (mPruneOf nba s x dec i).slice.length) = i' := Fin.ext hsingle
    subst hEq
    exact absurd hge'k hlt
  have hM1 := mergedEntry_ge_of_members_ge σm
    ⟨σm.grp l, by have := σm.grp_le_grpMax l; omega⟩ k hmem
  have hfin : k ≤ ((finalComp nba s x dec σs i).rank j').val := by
    rw [finalComp_rank_val, hget_me j']
    have hme_eq : (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(j' : ℕ), hgtop j'⟩).r = (mergedEntry (mPruneOf nba s x dec i).slice σm
          ⟨σm.grp l, by have := σm.grp_le_grpMax l; omega⟩).r := by
      exact congrArg (fun f : Fin (σm.grpMax + 1) =>
        (mergedEntry (mPruneOf nba s x dec i).slice σm f).r) (Fin.ext hl.symm)
    rw [hme_eq]
    exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1
  omega

/-- **Survivor slot identification (`hslot_ω`/`hψ_img` bundle field):** the
    `mhpsiF` group of position `p` equals the merge-slot-map image of the
    filter-count of its RC position `2p+1`. -/
lemma mhpsiF_slot_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mhpsiF nba s x dec σs i p hneP).val
      = mergeSlotMapω
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm)
          ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (p : ℕ))).filter
            (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  let a := (rightChild_survivor_pos nba s x dec i p hneP).choose
  let ha := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have ha_s := (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[1 + 2 * (p : ℕ)]'hlen).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hpos
  have hneP' : (ps[1 + 2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hneP
  have ha_s' : ((prune ps).slice[a]'ha).s = (ps[1 + 2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (1 + 2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (1 + 2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (1 + 2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [mhpsiF_val]
  rw [mhpsiR_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt

/-- **`hω_lt` bundle field:** the merge-slot-map image of a pruned-slice position
    lands in `finalComp`'s arity. -/
lemma mhpsiF_mergeSlotMapω_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (m : ℕ) (hm_len : m < (mPruneOf nba s x dec i).slice.length) :
    mergeSlotMapω
        (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm) m
      < (finalComp nba s x dec σs i).arity := by
  unfold mergeSlotMapω
  rw [dite_eq_left hm_len]
  have h1 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm).grp_le_grpMax ⟨m, hm_len⟩
  have h2 := finalComp_arity_eq_grpMax nba s x dec σs i hm
  omega

/-- **`finalComp.toPreSlice.get` rank bridge.** -/
lemma finalComp_toPreSlice_get_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hb : (g : ℕ) < (finalComp nba s x dec σs i).toPreSlice.length) :
    ((finalComp nba s x dec σs i).toPreSlice.get ⟨(g : ℕ), hb⟩).r
      = ((finalComp nba s x dec σs i).rank g).val := by
  rw [List.get_eq_getElem, toPreSlice_getElem]

/-- **`hD_le` bundle field:** display slice at slot-map image `≤` pruned rank. -/
lemma mhpsiF_bundle_D_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (m : ℕ) (hm_len : m < (mPruneOf nba s x dec i).slice.length) :
    ((finalComp nba s x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω
            (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm)
            m,
          (by
            rw [MComponent.toPreSlice_length]
            exact mhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len)⟩).r
      ≤ ((mPruneOf nba s x dec i).slice[m]'hm_len).r := by
  let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
  have hωgrp : mergeSlotMapω σm m = σm.grp ⟨m, hm_len⟩ := by
    unfold mergeSlotMapω; rw [dite_eq_left hm_len]
  have hωlt : mergeSlotMapω σm m < (finalComp nba s x dec σs i).arity :=
    mhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
  have hgrp_lt : σm.grp ⟨m, hm_len⟩ < (finalComp nba s x dec σs i).arity := by
    rw [hωgrp] at hωlt; exact hωlt
  let g : Fin (finalComp nba s x dec σs i).arity := ⟨mergeSlotMapω σm m, hωlt⟩
  let g' : Fin (finalComp nba s x dec σs i).arity := ⟨σm.grp ⟨m, hm_len⟩, hgrp_lt⟩
  have hgg : g = g' := Fin.ext hωgrp
  have hgtop : ∀ (f : Fin (finalComp nba s x dec σs i).arity), (f : ℕ) < σm.grpMax + 1 := by
    intro f; rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]; exact f.isLt
  have hget_me : ∀ (f : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get f).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(f : ℕ), hgtop f⟩).r := by
    intro f
    have hg_eq : (f : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(f : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]; exact hgtop f⟩
          : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(f : ℕ), hgtop f⟩
  have heqfin : (⟨(g : ℕ), hgtop g⟩ : Fin (σm.grpMax + 1)) = ⟨(g' : ℕ), hgtop g'⟩ := by
    apply Fin.ext
    exact hωgrp
  change ((finalComp nba s x dec σs i).toPreSlice.get
        ⟨mergeSlotMapω σm m, by rw [MComponent.toPreSlice_length]; exact hωlt⟩).r
      ≤ ((mPruneOf nba s x dec i).slice[m]'hm_len).r
  calc ((finalComp nba s x dec σs i).toPreSlice.get
          ⟨mergeSlotMapω σm m, by rw [MComponent.toPreSlice_length]; exact hωlt⟩).r
      = ((finalComp nba s x dec σs i).rank g).val :=
        finalComp_toPreSlice_get_rank nba s x dec σs i g _
    _ = rankShift (allRanks nba s x dec σs) ((mergedSlices nba s x dec σs i).get g).r :=
        finalComp_rank_val nba s x dec σs i g
    _ = rankShift (allRanks nba s x dec σs)
          ((mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r) := by
        rw [hget_me g]
    _ = rankShift (allRanks nba s x dec σs)
          ((mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g' : ℕ), hgtop g'⟩).r) := by
        rw [show (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r
            = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g' : ℕ), hgtop g'⟩).r from
          congrArg (fun f : Fin (σm.grpMax + 1) =>
            (mergedEntry (mPruneOf nba s x dec i).slice σm f).r) heqfin]
    _ ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g' : ℕ), hgtop g'⟩).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((mPruneOf nba s x dec i).slice[m]'hm_len).r := by
        apply mergedEntry_rank_le_of_grp' σm ⟨m, hm_len⟩ ⟨(g' : ℕ), hgtop g'⟩
        rfl

set_option maxHeartbeats 4000000 in
-- The seam bundle and `mergeSlotMap` terms are large; elaboration needs more heartbeats.
/-- **Full right-child `≥k` seam:** for `c.rank p ≥ k`,
    `profileLEk k (rankProfile finalComp (mhpsiF p)) (rankProfile c p)`.  Dispatches
    root / `parent<k` / regime-i / regime-ii with the constructed slot-map bundle. -/
theorem mhpsiF_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  obtain ⟨a0, ha0, _, _⟩ := rightChild_survivor_pos nba s x dec i p hneP
  have hm : 0 < (mPruneOf nba s x dec i).slice.length := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · exact mhpsiF_profileLEk_ge_root nba s x dec σs i p hneP hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact mhpsiF_profileLEk_ge_parent nba s x dec σs i hk kdom hdense dlt p q hq.symm hqk hneP hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
        σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
      let ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k :=
        mergeSlotMap σm hk
      let J := 1 + 2 * (p : ℕ)
      have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
      have hJ : J < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
      have hJset : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s
          = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
        relocated_preSlice_sets_rightChild nba s x i p hposJ
      have hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hneP
      have hJp₁ : 2 * (p : ℕ) ≤ J := by omega
      have hJp₂ : J ≤ 2 * (p : ℕ) + 1 := by omega
      have hωlt : ∀ m : ℕ, m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length →
          ωs.ω m < (finalComp nba s x dec σs i).arity := by
        intro m hm_len
        change mergeSlotMapω σm m < _
        exact mhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
      have hDlen : (finalComp nba s x dec σs i).arity
          = (finalComp nba s x dec σs i).toPreSlice.length :=
        (MComponent.toPreSlice_length _).symm
      have hrk : ∀ i' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank i' : ℕ)
            = ((finalComp nba s x dec σs i).toPreSlice.get
                ⟨i'.val, (by rw [← hDlen]; exact i'.isLt)⟩).r := by
        intro i'
        exact (finalComp_toPreSlice_get_rank nba s x dec σs i i'
          (by rw [MComponent.toPreSlice_length]; exact i'.isLt)).symm
      have hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k →
          ((finalComp nba s x dec σs i).rank (mhpsiFOr nba s x dec σs i dlt j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [mhpsiFOr_of_nonempty nba s x dec σs i dlt j
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
        exact mhpsiF_rank_le' nba s x dec σs i j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dlt j)
            = Option.map (mhpsiFOr nba s x dec σs i dlt) ((s.comps i).parent j) :=
        fun j hj => mhpsiFOr_parent nba s x dec σs i hk kdom dlt hj
      have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
          ((s.comps i).rank q' : ℕ) < k := by
        intro j hj q' hq'
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
        rw [Fin.lt_def] at this; omega
      have hclassify : ∀ (z : ℕ)
          (hz : z < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r < k →
          (∃ m : Fin (s.comps i).arity,
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r
              = ((s.comps i).rank m : ℕ))
          ∨ s.poolSize ≤ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r := by
        intro z hz hlt
        exact mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom _
          (List.mem_map.mpr ⟨_, List.getElem_mem hz, rfl⟩) hlt
      have hpre_lt_k : ∀ j' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank j').val < k →
          ∃ (l : ℕ) (hl : l < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
            ωs.ω l = (j' : ℕ) ∧
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice.get ⟨l, hl⟩).r < k := by
        intro j' hj'
        obtain ⟨l, hl, hgrp, hr⟩ := mhpsiF_slot_prelude nba s x dec σs i hk hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (mhpsiF nba s x dec σs i p hneP).val
          = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length :=
        mhpsiF_slot_eq nba s x dec σs i hm p hneP
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (mhpsiFOr nba s x dec σs i dlt j').val
            = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (j':ℕ))).filter
                (·.s.Nonempty)).length := by
        intro j' hj'
        rw [mhpsiFOr_of_nonempty nba s x dec σs i dlt j'
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j' hj')]
        exact mhpsiF_slot_eq nba s x dec σs i hm j' _
      have h_inj : ∀ (a b : ℕ)
          (ha : a < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length)
          (hb : b < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length), a ≠ b →
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[a]'ha).r
            ≠ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[b]'hb).r :=
        ranks_injective_of_map_nodup (prune_ranks_nodup _
          (toPreSlice_ranks_nodup ((mReloc nba s x).comps i)))
      rcases RankTuple.chain_descent_lt_split (s.comps i).toRankTuple k q hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par, hchild_k,
            hchild_chain⟩ | hall_ge
      · exact gek_regime_gap_mod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q t₀ child (mhpsiF nba s x dec σs i p hneP) J kdom h_inj ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mhpsiF_bundle_D_le nba s x dec σs i hm)
          (mhpsiFOr nba s x dec σs i dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (mhpsiF_rank_ge nba s x dec σs i hk kdom hdense p hneP hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact gek_regime_all_ge_mod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q (mhpsiF nba s x dec σs i p hneP) J ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mhpsiF_bundle_D_le nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω hJ hJne hJp₁ hJp₂
lemma leftChild_group_le_mhpsiF_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (q : Q) (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    ∃ (g : Fin (finalComp nba s x dec σs i).arity),
      q ∈ (finalComp nba s x dec σs i).sets g ∧
      (g : ℕ) ≤ (mhpsiF nba s x dec σs i p
        hneP : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hlen : ps.length = (s.comps i).arity * 2 + 1 := by
    rw [hps, MComponent.toPreSlice_length]; rfl
  have hlen' : ps.length = ((mReloc nba s x).comps i).arity := by
    rw [hps, MComponent.toPreSlice_length]
  have hp2 : 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hp21 : 1 + 2 * (p : ℕ) < ps.length := by rw [hlen]; omega
  have hsetL : ((ps[2 * (p : ℕ)]'hp2)).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [← hlen']; exact hp2)
  have hsetR : ((ps[1 + 2 * (p : ℕ)]'hp21)).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p (by rw [← hlen']; exact hp21)
  have hne_lc : (ps[2 * (p : ℕ)]'hp2).s.Nonempty := by
    rw [hsetL]; exact ⟨q, hq, hqW⟩
  have hne_rc := hneP
  have hne_rc' : (ps[1 + 2 * (p : ℕ)]'hp21).s.Nonempty := by rw [hsetR]; exact hne_rc
  obtain ⟨aL, aR, haL, haR, hsL, hsR, haLR⟩ :=
    prune_slice_s_order ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ)) hp2 hp21 (by omega)
      hne_lc hne_rc'
  have hsL' : ((mPruneOf nba s x dec i).slice[aL]'haL).s = (ps[2 * (p:ℕ)]'hp2).s := hsL
  have hsR' : ((mPruneOf nba s x dec i).slice[aR]'haR).s = (ps[1 + 2 * (p:ℕ)]'hp21).s := hsR
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hsp := rightChild_survivor_pos nba s x dec i p hne_rc
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hsetRsp : ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (ps[1 + 2 * (p:ℕ)]'hp21).s :=
    hsp.choose_spec.choose_spec.1.trans hsetR.symm
  have haR_eq : aR = hsp.choose :=
    prune_slice_set_injective ps hdisj aR hsp.choose haR hsp.choose_spec.choose
      (hsR'.trans hsetRsp.symm)
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨(σm.grp ⟨aL, haL⟩), by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨aL, haL⟩)⟩ with hg
  refine ⟨g, ?_, ?_⟩
  · have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[aL]'haL).s := by
      rw [hsL']; rw [hsetL]; exact ⟨hq, hqW⟩
    have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice σm
        ⟨(g : ℕ), hgtop g⟩).s := by
      rw [mem_mergedEntry_s]
      exact ⟨⟨aL, haL⟩, by rw [hg], hq_slice⟩
    have hfin := finalComp_sets_mergedEntry nba σ σs dec s x i hm ⟨(g : ℕ), hgtop g⟩ hq_me
    simpa only [hg] using hfin
  · have hmval : (mhpsiF nba s x dec σs i p hne_rc : ℕ) = (σm.grp ⟨aR, haR⟩ : ℕ) := by
      have h1 : (mhpsiF nba s x dec σs i p hne_rc : ℕ)
          = (σm.grp ⟨hsp.choose, hsp.choose_spec.choose⟩ : ℕ) := by
        rw [mhpsiF_val]
        exact mhpsiR_val nba s x dec σs i p hne_rc
      rw [h1]
      exact congrArg (fun f : Fin (mPruneOf nba s x dec i).slice.length =>
        (σm.grp f : ℕ)) (Fin.ext haR_eq).symm
    have hm2 : (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (σm.grp ⟨aR, haR⟩ : ℕ) :=
      σm.mono ⟨aL, haL⟩ ⟨aR, haR⟩ (le_of_lt haLR)
    change (σm.grp ⟨aL, haL⟩ : ℕ) ≤ (mhpsiF nba s x dec σs i p hne_rc : ℕ)
    omega

set_option maxHeartbeats 4000000 in
-- The seam terms are large; elaboration needs more heartbeats.
/-- **Left-child `≥k` seam:** for an accepting successor `q ∈ leftChild p` (with
    weakened right child nonempty) and `c.rank p ≥ k`,
    `profileLEk k (rankProfileOf finalComp q) (rankProfile c p)` — via
    `leftChild_group_le_mhpsiF_of_nonempty` + `profile_monotone`, then the
    right-child `≥k` seam `mhpsiF_profileLEk_ge`. -/
theorem mhpsiF_profileLEk_ge_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  obtain ⟨g, hqmem, hgle⟩ :=
    leftChild_group_le_mhpsiF_of_nonempty nba s x dec σs i p hneP q hq hqW
  have hsub := mhpsiF_subset nba s x dec σs i p hneP
  have hneP' := hneP
  obtain ⟨elem, helem⟩ := hneP'
  have helem_set : elem ∈ (finalComp nba s x dec σs i).sets
      (mhpsiF nba s x dec σs i p hneP) := hsub helem
  have helem_qt : elem ∈ (finalComp nba s x dec σs i).Qt := by
    rw [MComponent.mem_Qt]; exact ⟨_, helem_set⟩
  have hmono := RankTuple.profile_monotone (finalComp nba s x dec σs i).toRankTuple k
    helem_qt hqt (mhpsiF nba s x dec σs i p hneP) helem_set g hqmem hgle
  have helem_prof : RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple
        elem helem_qt
      = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiF nba s x dec σs i p hneP) :=
    RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba s x dec σs i).toRankTuple)
      elem helem_qt (mhpsiF nba s x dec σs i p hneP) helem_set
  rw [helem_prof] at hmono
  exact profileLEk_trans k hmono
    (mhpsiF_profileLEk_ge nba s x dec σs i hk kdom hdense dlt p hneP hge)



/-! ### Generalized child-slot ψ machinery (left child)

The `mhpsiR`/`mhpsiF` right-child ψ-group machinery is built from a *survivor
witness* in the right-child slot `1 + 2p`.  The left-child `≥k` seam needs the
analogous group over the **left** slot `2p` (which may be nonempty even when the
right child is empty).  We port the witness/rank/subset facts to the left slot. -/

/-- **Survivor position of the weakened left child.**  Modular analogue of
    `rightChild_survivor_pos` for the left-child slot `2p`. -/
lemma leftChild_survivor_pos (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (mPruneOf nba s x dec i).slice.length),
      ((mPruneOf nba s x dec i).slice[a]'ha).s
        = (MComponent.leftChild nba (s.comps i) p x
            \ Relocate.Wi σ (mStep nba s x).comps i) ∧
      ((mPruneOf nba s x dec i).slice[a]'ha).r
        ≤ s.poolSize + s.offset i + (p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have h2p : 2 * (p : ℕ) < (s.comps i).arity * 2 := by have := p.isLt; omega
  set jL : Fin ((s.comps i).arity * 2) := ⟨2 * (p : ℕ), h2p⟩ with hjL
  have hsplit : (s.comps i).stepSplit jL = (p, ⟨0, by omega⟩) := by
    have hprod := MComponent.stepSplit_eq_prod (s.comps i) (p : ℕ) p.isLt ⟨0, by omega⟩
    have hfin : (⟨(⟨0, by omega⟩ : Fin 2).val + 2 * (p : ℕ),
        by have := p.isLt; omega⟩ : Fin ((s.comps i).arity * 2)) = jL := by
      apply Fin.ext; simp [hjL]
    rwa [hfin] at hprod
  have hvalL : ((s.comps i).stepSplit jL).2.val = 0 := by rw [hsplit]
  have hsetL : (s.comps i).stepSet nba x jL = MComponent.leftChild nba (s.comps i) p x := by
    rw [MComponent.stepSet_left (nba := nba) (c := s.comps i) (x := x) (j := jL) hvalL, hsplit]
  have hrankL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val
      = s.poolSize + s.offset i + (p : ℕ) := by
    have h1 : ((s.comps i).stepSplit jL).1 = p := congrArg Prod.fst hsplit
    have hr := MComponent.stepRank_left (c := (s.comps i)) (off := s.offset i)
      (poolSize' := s.stepPool) (h := hstepb) (j := jL) hvalL
    have hval : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val
        = s.poolSize + s.offset i + (((s.comps i).stepSplit jL).1 : ℕ) :=
      congrArg Fin.val hr
    rw [hval, h1]
  set e0 : PreEntry Q :=
    ⟨(s.comps i).stepSet nba x jL,
      ((s.comps i).stepRank (s.offset i) s.stepPool hstepb jL).val⟩ with he0
  have he0_mem : e0 ∈ ((mStep nba s x).comps i).toPreSlice := by
    change e0 ∈ (MComponent.step nba (s.comps i) x (s.offset i) s.stepPool hstepb).toPreSlice
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨jL, rfl⟩
  have heW_mem : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q)
      ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)) :=
    List.mem_map.mpr ⟨e0, he0_mem, rfl⟩
  have hne' : (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s.Nonempty := by
    have hset : e0.s = MComponent.leftChild nba (s.comps i) p x := hsetL
    change (e0.s \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
    rw [hset]; exact hne
  obtain ⟨a, ha, hsa, hsr⟩ :=
    mPruneOf_survivor_pos nba s x dec i _ heW_mem hne'
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hsa]
    have he0s : e0.s = MComponent.leftChild nba (s.comps i) p x := hsetL
    change (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s
      = (MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i)
    rw [he0s]
  · exact le_trans hsr (le_of_eq hrankL)

/-- **Modular ψ over the left-child survivor position.** -/
noncomputable def mlpsiR (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grpMax + 1) :=
  ⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
    ⟨(leftChild_survivor_pos nba s x dec i p hne).choose,
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp_le_grpMax _)⟩

/-- The merge-spec group value of `mlpsiR`. -/
lemma mlpsiR_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiR nba s x dec σs i p hne : ℕ)
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose,
          (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩ := rfl

/-- **The `finalComp`-typed left-child ψ-group.** -/
noncomputable def mlpsiF (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin (finalComp nba s x dec σs i).arity :=
  Fin.cast (finalComp_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).symm
    (mlpsiR nba s x dec σs i p hne)

/-- The value of `mlpsiF` is the merge-spec group value of `mlpsiR`. -/
@[simp] lemma mlpsiF_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hne).val = (mlpsiR nba s x dec σs i p hne).val := rfl


/-- **The weakened left child lies in the `mlpsiF` group.** -/
lemma mlpsiF_subset (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i)
      ⊆ (finalComp nba s x dec σs i).sets (mlpsiF nba s x dec σs i p hne) := by
  intro q hq
  set hsp := leftChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mlpsiR nba s x dec σs i p hne with hg0
  have hq_slice : q ∈ ((mPruneOf nba s x dec i).slice[hsp.choose]'
      hsp.choose_spec.choose).s := by
    rw [hsp.choose_spec.choose_spec.1]
    exact hq
  have hgrp : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grp
        ⟨hsp.choose, hsp.choose_spec.choose⟩ = (g0 : ℕ) := by
    rw [hg0]
    exact (mlpsiR_val nba s x dec σs i p hne).symm
  have hq_me : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm) g0).s :=
    (mem_mergedEntry_s _ g0 q).mpr
      ⟨⟨hsp.choose, hsp.choose_spec.choose⟩, hgrp, hq_slice⟩
  have := finalComp_sets_mergedEntry nba σ σs dec s x i hm g0 hq_me
  convert this using 2
  apply Fin.ext
  rw [mlpsiF_val, hg0]

/-- **The merged rank at `mlpsiF p` is `≤` the left-child fresh rank
    `poolSize + offset + p`.** -/
lemma mlpsiF_rank_le' (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val
      ≤ s.poolSize + s.offset i + (p : ℕ) := by
  rw [finalComp_rank_val]
  set hsp := leftChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mlpsiR nba s x dec σs i p hne with hg0
  have hgetidx : ((mlpsiF nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length))
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mlpsiF_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  calc rankShift (allRanks nba s x dec σs)
        (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mlpsiR nba s x dec σs i p hne)).r
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mlpsiR nba s x dec σs i p hne)).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((mPruneOf nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm)
          ⟨hsp.choose, hsp.choose_spec.choose⟩ (mlpsiR nba s x dec σs i p hne)
          (mlpsiR_val nba s x dec σs i p hne).symm
    _ ≤ s.poolSize + s.offset i + (p : ℕ) := hsp.choose_spec.choose_spec.2



omit [Fintype Q] in
/-- **Relocated left-child rank at `2j`:** the relocated pre-slice's rank at the
    left-child position `2j` is the fresh rank `poolSize + offset + j`. -/
lemma relocated_rank_leftChild_cs (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity) :
    (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩)).val
      = s.poolSize + s.offset i + (j : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hsplit : (s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      = (j, ⟨0, by omega⟩) :=
    MComponent.stepSplit_eq_of_val (s.comps i) ⟨2 * (j : ℕ), by have := j.isLt; omega⟩
      (j : ℕ) j.isLt ⟨0, by omega⟩ (by simp)
  have hvalL : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).2.val = 0 := by
    rw [hsplit]
  have hrankL : ((s.comps i).stepRank (s.offset i) s.stepPool hstepb
      ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).val
      = s.poolSize + s.offset i + (j : ℕ) := by
    have hp1 : ((s.comps i).stepSplit ⟨2 * (j : ℕ), by have := j.isLt; omega⟩).1 = j := by
      rw [hsplit]
    unfold MComponent.stepRank
    rw [ite_eq_left hvalL]
    dsimp only
    rw [hp1]
  rw [show ((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩)
      = StepState.relocatedRank (mStep nba s x) i (Fin.castSucc ⟨2 * (j : ℕ), hpos⟩) from rfl]
  rw [StepState.relocatedRank_castSucc, Fin.val_castLE]
  exact hrankL

omit [Fintype Q] in
/-- **Relocated left-child entry at `2j`:** the relocated pre-slice's entry at
    the left-child position `2j` is `⟨leftChild(j) \ Wᵢ, poolSize + offset + j⟩`. -/
lemma relocated_entry_leftChild (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    (hpos : 2 * (j : ℕ) < ((mReloc nba s x).comps i).arity) :
    ((mReloc nba s x).comps i).toPreSlice[2 * (j : ℕ)]'(
        by rw [MComponent.toPreSlice_length]; exact hpos)
      = (⟨MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  have hset : ((mReloc nba s x).comps i).sets
      ⟨2 * (j : ℕ), by simpa [MComponent.toPreSlice] using hpos⟩
      = MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_sets_leftChild nba s x i j hpos
  rw [hset]
  have hstep : (mStep nba s x).comps i
      = MComponent.step nba (s.comps i) x (s.offset i) s.stepPool
        (by
          have h1 := s.offset_add_arity_le_total i
          change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
          omega) := rfl
  have harity : ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 := by rw [hstep]; rfl
  have hpos' : 2 * (j : ℕ) < ((mStep nba s x).comps i).arity := by rw [harity]; omega
  have hr : (((mReloc nba s x).comps i).rank
      ⟨2 * (j : ℕ), hpos⟩).val
      = s.poolSize + s.offset i + (j : ℕ) := by
    have hcast : (⟨2 * (j : ℕ), hpos⟩ : Fin (((mStep nba s x).comps i).arity + 1))
        = Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩ := Fin.ext rfl
    have hr1 : (((mReloc nba s x).comps i).rank ⟨2 * (j : ℕ), hpos⟩).val
        = (((mReloc nba s x).comps i).rank (Fin.castSucc ⟨2 * (j : ℕ), hpos'⟩)).val :=
      congrArg (fun z => (((mReloc nba s x).comps i).rank z).val) hcast
    rw [hr1]
    exact relocated_rank_leftChild_cs nba s x i j hpos'
  rw [hr]


/-- **Rank floor (`≥k`) for the left-child group:** for `c.rank p ≥ k`, the
    `finalComp` rank of `mlpsiF p` is `≥ k` (given global density below `k`),
    using the fresh-rank / green-floor dichotomy at the left slot. -/
lemma mlpsiF_rank_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · have hlt : ((s.comps i).rank p : ℕ) < s.poolSize := ((s.comps i).rank p).isLt
      rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((mPruneOf nba s x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mlpsiF nba s x dec σs i p hne).val
      = σm.grp ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩ :=
    (mlpsiF_val nba s x dec σs i p hne).trans
      (mlpsiR_val nba s x dec σs i p hne)
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (mlpsiF nba s x dec σs i p hne).val →
      k ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r < mK nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
          : Fin (mPruneOf nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r
          = ((mPruneOf nba s x dec i).slice[
            (leftChild_survivor_pos nba s x dec i p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop (mlpsiF nba s x dec σs i p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mlpsiF nba s x dec σs i p hne)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1


/-- **The left-child group's slot form:** `mlpsiF p` equals the merge-slot-map
    image of the survivor count at the left-child position `2p`. -/
lemma mlpsiF_slot_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hne).val
      = mergeSlotMapω
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm)
          ((((mReloc nba s x).comps i).toPreSlice.take (2 * (p : ℕ))).filter
            (·.s.Nonempty)).length := by
  classical
  let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  let a := (leftChild_survivor_pos nba s x dec i p hne).choose
  let ha := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have ha_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length]; exact hpos
  have hset : (ps[2 * (p : ℕ)]'hlen).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hneP' : (ps[2 * (p : ℕ)]'hlen).s.Nonempty := by rw [hset]; exact hne
  have ha_s' : ((prune ps).slice[a]'ha).s = (ps[2 * (p : ℕ)]'hlen).s :=
    ha_s.trans hset.symm
  have hcnt : a = ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps (toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i))
      (2 * (p : ℕ)) hlen hneP' a ha ha_s'
  have hcnt_len : ((ps.take (2 * (p : ℕ))).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := by
    rw [← hcnt]; exact ha
  rw [mlpsiF_val]
  rw [mlpsiR_val]
  unfold mergeSlotMapω
  rw [dite_eq_left hcnt_len]
  apply congrArg σm.grp
  apply Fin.ext
  exact hcnt


/-- **Dense-rank bound for the left-child group:** `finalComp.rank (mlpsiF p)
    ≤ c.rank p`.  When the right child is empty, `prune_absorb_empty_rank_le`
    lets the left survivor inherit rank `≤ c.rank p`; when nonempty, the left
    survivor's pruned rank is the fresh rank `≥ poolSize`, which together with
    `c.rank p < poolSize ≤ domRank` forces the `<k`-merge singleton, and the
    merged/dense rank is bounded by `c.rank p` via the green-floor dichotomy. -/
lemma mlpsiF_rank_le_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have hentryR : (ps[1 + 2 * (p : ℕ)]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_rightChild nba s x i p hposR
  have hsetR : (ps[1 + 2 * (p : ℕ)]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposR
  have he_empty : ¬ (ps[1 + 2 * (p : ℕ)]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [relocated_preSlice_sets_leftChild nba s x i p hpos]; exact hne
  -- the absorbing survivor
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ))
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  -- identify the absorbing survivor with the canonical left survivor
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    hset_L
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hpr_le : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
      ≤ ((s.comps i).rank p : ℕ) := by
    have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
      have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
      rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
        ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
    have h1 : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := rfl
    calc ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = ((prune ps).slice[aL]'haL_ps).r := h1
      _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
      _ = e'.r := congrArg PreEntry.r hw_eq
      _ ≤ ((s.comps i).rank p : ℕ) := he'r
  -- now bound the finalComp rank via rankShift ≤ mergedEntry ≤ pruned rank
  rw [finalComp_rank_val]
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set g0 : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mlpsiR nba s x dec σs i p hne with hg0
  have hgetidx : ((mlpsiF nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length))
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mlpsiF_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  calc rankShift (allRanks nba s x dec σs)
        (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mlpsiR nba s x dec σs i p hne)).r
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm) (mlpsiR nba s x dec σs i p hne)).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm)
          ⟨aL, haL_lt⟩ (mlpsiR nba s x dec σs i p hne)
          (mlpsiR_val nba s x dec σs i p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hpr_le

/-- **Left-child `≥k` seam, root branch:** if `p` is a rank-tree root, `c.rank p
    ≥ k`, and the right child is empty, then
    `profileLEk k (rankProfile finalComp (mlpsiF p)) (rankProfile c p)`. -/
theorem mlpsiF_profileLEk_ge_root (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mlpsiF nba s x dec σs i p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p (mlpsiF nba s x dec σs i p hne)
    hpar hge (mlpsiF_rank_le_rank nba s x dec σs i p hne hrc_empty)


/-- **`mlpsiF p` lies left of `mhpsiFOr q`** for `p`'s parent `q` of rank `< k`:
    the left-child slot `2p` precedes the right-child slot `1 + 2q` (as `p < q`),
    and the `<k`-anchor at `q`'s survivor forces strict separation. -/
lemma mlpsiF_lt_mhpsiFOr_of_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((mPruneOf nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < mK nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mlpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mlpsiF_val nba s x dec σs i p hneP).trans
      (mlpsiR_val nba s x dec σs i p hneP)
  have hvalQ : (mhpsiF nba s x dec σs i q hneQ).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mhpsiF_val nba s x dec σs i q hneQ).trans
      (mhpsiR_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot


/-- **Left survivor's pruned rank `≤ c.rank p` when the right child is empty:**
    `prune_absorb_empty_rank_le` lets the left survivor inherit the empty right
    child's rank `≤ c.rank p`. -/
lemma mlpsiF_survivor_pruned_rank_le_empty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((mPruneOf nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hne).choose]'
      (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r
      ≤ ((s.comps i).rank p : ℕ) := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlen2p1 : 1 + 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have hentryR : (ps[1 + 2 * (p : ℕ)]'hlen2p1)
      = (⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          ((s.comps i).rank p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_rightChild nba s x i p hposR
  have hsetR : (ps[1 + 2 * (p : ℕ)]'hlen2p1).s
      = MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i p hposR
  have he_empty : ¬ (ps[1 + 2 * (p : ℕ)]'hlen2p1).s.Nonempty := by
    rw [hsetR]; exact hrc_empty
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by
    rw [relocated_preSlice_sets_leftChild nba s x i p hpos]; exact hne
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    prune_absorb_empty_rank_le ps (2 * (p : ℕ)) (1 + 2 * (p : ℕ))
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      ⟨MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
      (hentryL ▸ List.getElem?_eq_getElem hlen2p)
      (hentryR ▸ List.getElem?_eq_getElem hlen2p1)
      (by omega)
      (fun i' hi1 hi2 _ hx => absurd hi2 (by omega))
      (by rw [← hentryL]; exact hneL)
      (by rw [← hentryR]; exact he_empty)
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨w', hw, hw_eq⟩ := List.mem_iff_getElem.mp he'mem
  have hws : ((prune ps).slice[w']'hw).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i := by
    rw [hw_eq, he's]
  have haL_ps : aL < (prune ps).slice.length := haL_lt
  have hset_L' : ((prune ps).slice[aL]'haL_ps).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have hww : w' = aL := prune_slice_set_injective ps hdisj w' aL hw haL_ps
    (hws.trans hset_L'.symm)
  have hEntry : ((prune ps).slice[aL]'haL_ps) = ((prune ps).slice[w']'hw) := by
    have hFin : (⟨aL, haL_ps⟩ : Fin (prune ps).slice.length) = ⟨w', hw⟩ := Fin.ext hww.symm
    rw [← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨aL, haL_ps⟩),
      ← List.get_eq_getElem (l := (prune ps).slice) (i := ⟨w', hw⟩), hFin]
  have h1 : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
      = ((prune ps).slice[aL]'haL_ps).r := rfl
  calc ((mPruneOf nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hne).choose]'
        (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r
      = ((prune ps).slice[aL]'haL_ps).r := h1
    _ = ((prune ps).slice[w']'hw).r := congrArg PreEntry.r hEntry
    _ = e'.r := congrArg PreEntry.r hw_eq
    _ ≤ ((s.comps i).rank p : ℕ) := he'r


omit [Fintype Q] in
/-- **Window rank bound from the left slot:** every relocated-pre-slice entry
    strictly between `2p` and `2q+1` has rank `≥ c.rank p`.  (The left entry at
    `2p` itself is excluded; positions in `(2p, 2q+1)` are the right child of `p`
    or children of `j ∈ (p, q)`, all of rank `≥ c.rank p`.) -/
lemma mReloc_window_rank_ge_left (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (m : ℕ) (hm1 : 2 * (p : ℕ) < m) (hm2 : m < 1 + 2 * (q : ℕ))
    (hmlen : m < ((mReloc nba s x).comps i).toPreSlice.length) :
    ((s.comps i).rank p : ℕ) ≤ (((mReloc nba s x).comps i).toPreSlice[m]'hmlen).r := by
  rcases Nat.lt_or_ge m (1 + 2 * (p : ℕ)) with hlt | hge
  · -- m = 2p + 1 is impossible (m > 2p and m < 2p+1); so m ∈ (2p, 2p+1) empty
    omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · -- m = 1 + 2p: the right-child entry of p, rank = c.rank p
      have hm : m = 1 + 2 * (p : ℕ) := heq.symm
      subst hm
      have hposR : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by
        rw [show ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 from rfl]
        have h2 := q.isLt
        have hpq : (p : ℕ) < (q : ℕ) :=
          RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
        omega
      have hentry := relocated_entry_rightChild nba s x i p hposR
      have hlen : 1 + 2 * (p : ℕ) < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length]; exact hposR
      have hget : (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hmlen)
          = (((mReloc nba s x).comps i).toPreSlice[1 + 2 * (p : ℕ)]'hlen) := rfl
      rw [hget, hentry]
    · -- m > 1 + 2p: defer to the right-child window lemma
      exact mReloc_window_rank_ge nba s x i p q hpar m hgt hm2 hmlen

/-- **`mlpsiF`-window minimality:** for `k'` strictly between `mlpsiF p` and
    `mhpsiFOr q` (`q` = parent of `p`, rank `< k`), the `finalComp` rank at
    `mlpsiF p` is `≤` that at `k'`. -/
lemma mlpsiF_min_window (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
      (mlpsiF nba s x dec σs i p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (mhpsiFOr nba s x dec σs i dflt q).val →
      ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hneP)).val
        ≤ ((finalComp nba s x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ] at h2
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpq : (p : ℕ) < (q : ℕ) :=
    RankTuple.parent_right_of (c := (s.comps i).toRankTuple) hpar
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q (by rw [harity]; omega)
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- p's survivor count
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p (by rw [harity]; omega)
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- merge spec
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mlpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mlpsiF_val nba s x dec σs i p hneP).trans
      (mlpsiR_val nba s x dec σs i p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (mPruneOf nba s x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (mlpsiF nba s x dec σs i p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (mhpsiF nba s x dec σs i q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (mhpsiF nba s x dec σs i q hneQ).val
        = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
          hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ :=
      (mhpsiF_val nba s x dec σs i q hneQ).trans
        (mhpsiR_val nba s x dec σs i q hneQ)
    rw [hv]
    congr 1
    apply Fin.ext
    exact hcntQ
  have hk'bound : (k' : ℕ) < σm.grpMax + 1 := hgtop k'
  obtain ⟨m', hm'⟩ := σm.grp_surj (k' : ℕ) (by omega)
  have hcnt_gt : ((ps.take Jp).filter (·.s.Nonempty)).length < (m' : ℕ) := by
    by_contra hle
    have hmono := σm.mono m' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
      (Nat.le_of_not_lt hle)
    rw [hm'] at hmono
    rw [hu_cnt] at h1
    omega
  have hcnt_lt' : (m' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
    by_contra hle
    have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ m'
      (Nat.le_of_not_lt hle)
    rw [hq_val] at h2
    omega
  have hB_win : ∀ (j : ℕ), Jp < j → j < Jq → ∀ hj : j < ps.length,
      ((s.comps i).rank p : ℕ) ≤ (ps[j]'hj).r :=
    fun j hj1 hj2 hj => mReloc_window_rank_ge_left nba s x i p q hpar j hj1 hj2 hj
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    have hi1 : ((ps.take Jp).filter (·.s.Nonempty)).length < (i' : ℕ) := by
      by_contra hle
      have hmono := σm.mono i' ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hu_cnt] at h1
      omega
    have hi2 : (i' : ℕ) < ((ps.take Jq).filter (·.s.Nonempty)).length := by
      by_contra hle
      have hmono := σm.mono ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ i'
        (Nat.le_of_not_lt hle)
      rw [hi'] at hmono
      rw [hq_val] at h2
      omega
    exact prune_slice_rank_ge_between_slots ps hdisj ((s.comps i).rank p : ℕ) Jp Jq
      hlenP hlenQ (by omega) hneQ' hB_win i'.val i'.isLt hi1 hi2
  have hM1 : ((s.comps i).rank p : ℕ)
      ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mlpsiF nba s x dec σs i p hneP).val, hgtop (mlpsiF nba s x dec σs i p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (mPruneOf nba s x dec i).slice σm
          ⟨(mlpsiF nba s x dec σs i p hneP).val, hgtop _⟩).r
        ≤ ((mPruneOf nba s x dec i).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
            haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
            ⟨(mlpsiF nba s x dec σs i p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          mlpsiF_survivor_pruned_rank_le_empty nba s x dec i p hneP hrc_empty
  rw [finalComp_rank_val, finalComp_rank_val]
  apply rankShift_mono
  rw [hget_me (mlpsiF nba s x dec σs i p hneP), hget_me k']
  exact le_trans hvu hM1


/-- **Left-child `≥k` seam, `parent < k` branch (RC-empty):** for `c.rank p ≥ k`
    with parent `q` of rank `< k` and empty right child,
    `profileLEk k (rankProfile finalComp (mlpsiF p)) (rankProfile c p)`. -/
theorem mlpsiF_profileLEk_ge_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mlpsiF nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((finalComp nba s x dec σs i).rank (mhpsiFOr nba s x dec σs i dflt j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
    exact mhpsiF_rank_le' nba s x dec σs i j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dflt j)
        = Option.map (mhpsiFOr nba s x dec σs i dflt) ((s.comps i).parent j) :=
    fun j hj => mhpsiFOr_parent nba s x dec σs i hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this; omega
  have hu_lt : (mlpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val :=
    mlpsiF_lt_mhpsiFOr_of_parent nba s x dec σs i hk kdom dflt p q hpar hqk hneP
  have hmin := mlpsiF_min_window nba s x dec σs i kdom dflt p q hpar hqk hneP hrc_empty
  have hge₁ : k ≤ ((finalComp nba s x dec σs i).rank
      (mlpsiF nba s x dec σs i p hneP)).val :=
    mlpsiF_rank_ge nba s x dec σs i hk kdom hdense p hneP hge
  have hle₁ : ((finalComp nba s x dec σs i).rank
      (mlpsiF nba s x dec σs i p hneP)).val ≤ ((s.comps i).rank p : ℕ) :=
    mlpsiF_rank_le_rank nba s x dec σs i p hneP hrc_empty
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p q
    (mlpsiF nba s x dec σs i p hneP) (mhpsiFOr nba s x dec σs i dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin


/-- **Left-child `≥k` seam (all branches, `hneP`-free):** for `c.rank p ≥ k`
    with a nonempty weakened left child,
    `profileLEk k (rankProfile finalComp (mlpsiF p)) (rankProfile c p)`.
    Root case uses the dense-rank bound from `prune_absorb_empty_rank_le`;
    parent branches reuse the generic regime lemmas at the left slot `J = 2p`. -/
theorem mlpsiF_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hrc_empty : ¬ (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mlpsiF nba s x dec σs i p hne))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  classical
  obtain ⟨a0, ha0, _, _⟩ := leftChild_survivor_pos nba s x dec i p hne
  have hm : 0 < (mPruneOf nba s x dec i).slice.length := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  by_cases hpar : (s.comps i).parent p = none
  · -- root branch: dense-rank bound from the absorb/green-floor dichotomy
    exact mlpsiF_profileLEk_ge_root nba s x dec σs i p hne hrc_empty hpar hge
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists.mp hpar
    by_cases hqk : ((s.comps i).rank q : ℕ) < k
    · exact mlpsiF_profileLEk_ge_parent nba s x dec σs i hk kdom hdense dlt p q hq.symm hqk
        hne hrc_empty hge
    · rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
          = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hq.symm]
      have hq_ge : k ≤ ((s.comps i).rank q : ℕ) := Nat.le_of_not_lt hqk
      let σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
        σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
      let ωs : SlotMap (prune ((mReloc nba s x).comps i).toPreSlice).slice k :=
        mergeSlotMap σm hk
      let J := 2 * (p : ℕ)
      have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
      have hJ : J < ((mReloc nba s x).comps i).toPreSlice.length := by
        rw [MComponent.toPreSlice_length, harity]; omega
      have hposJ : J < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
      have hJset : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s
          = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
        relocated_preSlice_sets_leftChild nba s x i p hposJ
      have hJne : (((mReloc nba s x).comps i).toPreSlice[J]'hJ).s.Nonempty := by
        rw [hJset]; exact hne
      have hJp₁ : 2 * (p : ℕ) ≤ J := by omega
      have hJp₂ : J ≤ 2 * (p : ℕ) + 1 := by omega
      have hωlt : ∀ m : ℕ, m < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length →
          ωs.ω m < (finalComp nba s x dec σs i).arity := by
        intro m hm_len
        change mergeSlotMapω σm m < _
        exact mhpsiF_mergeSlotMapω_lt nba s x dec σs i hm m hm_len
      have hDlen : (finalComp nba s x dec σs i).arity
          = (finalComp nba s x dec σs i).toPreSlice.length :=
        (MComponent.toPreSlice_length _).symm
      have hrk : ∀ i' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank i' : ℕ)
            = ((finalComp nba s x dec σs i).toPreSlice.get
                ⟨i'.val, (by rw [← hDlen]; exact i'.isLt)⟩).r := by
        intro i'
        exact (finalComp_toPreSlice_get_rank nba s x dec σs i i'
          (by rw [MComponent.toPreSlice_length]; exact i'.isLt)).symm
      have hψ_rank : ∀ j, ((s.comps i).rank j : ℕ) < k →
          ((finalComp nba s x dec σs i).rank (mhpsiFOr nba s x dec σs i dlt j)).val
            ≤ ((s.comps i).rank j : ℕ) := by
        intro j hj
        rw [mhpsiFOr_of_nonempty nba s x dec σs i dlt j
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
        exact mhpsiF_rank_le' nba s x dec σs i j _
      have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          (finalComp nba s x dec σs i).parent (mhpsiFOr nba s x dec σs i dlt j)
            = Option.map (mhpsiFOr nba s x dec σs i dlt) ((s.comps i).parent j) :=
        fun j hj => mhpsiFOr_parent nba s x dec σs i hk kdom dlt hj
      have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
          ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
          ((s.comps i).rank q' : ℕ) < k := by
        intro j hj q' hq'
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
        rw [Fin.lt_def] at this; omega
      have hclassify : ∀ (z : ℕ)
          (hz : z < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r < k →
          (∃ m : Fin (s.comps i).arity,
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r
              = ((s.comps i).rank m : ℕ))
          ∨ s.poolSize ≤ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[z]'hz).r := by
        intro z hz hlt
        exact mPruneOf_pruned_lt_domRank_origin nba s x dec i k kdom _
          (List.mem_map.mpr ⟨_, List.getElem_mem hz, rfl⟩) hlt
      have hpre_lt_k : ∀ j' : Fin (finalComp nba s x dec σs i).arity,
          ((finalComp nba s x dec σs i).rank j').val < k →
          ∃ (l : ℕ) (hl : l < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length),
            ωs.ω l = (j' : ℕ) ∧
            ((prune ((mReloc nba s x).comps i).toPreSlice).slice.get ⟨l, hl⟩).r < k := by
        intro j' hj'
        obtain ⟨l, hl, hgrp, hr⟩ := mhpsiF_slot_prelude nba s x dec σs i hk hdense hm j' hj'
        refine ⟨l, hl, ?_, hr⟩
        change mergeSlotMapω σm l = _
        rw [show mergeSlotMapω σm l = σm.grp ⟨l, hl⟩ from by
          unfold mergeSlotMapω; rw [dite_eq_left hl]]
        exact hgrp
      have hslot_ω : (mlpsiF nba s x dec σs i p hne).val
          = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take J).filter (·.s.Nonempty)).length :=
        mlpsiF_slot_eq nba s x dec σs i hm p hne
      have hψ_img : ∀ j' (_hjk' : ((s.comps i).rank j' : ℕ) < k),
          (mhpsiFOr nba s x dec σs i dlt j').val
            = ωs.ω ((((mReloc nba s x).comps i).toPreSlice.take (1 + 2 * (j':ℕ))).filter
                (·.s.Nonempty)).length := by
        intro j' hj'
        rw [mhpsiFOr_of_nonempty nba s x dec σs i dlt j'
          (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j' hj')]
        exact mhpsiF_slot_eq nba s x dec σs i hm j' _
      have h_inj : ∀ (a b : ℕ)
          (ha : a < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length)
          (hb : b < (prune ((mReloc nba s x).comps i).toPreSlice).slice.length), a ≠ b →
          ((prune ((mReloc nba s x).comps i).toPreSlice).slice[a]'ha).r
            ≠ ((prune ((mReloc nba s x).comps i).toPreSlice).slice[b]'hb).r :=
        ranks_injective_of_map_nodup (prune_ranks_nodup _
          (toPreSlice_ranks_nodup ((mReloc nba s x).comps i)))
      rcases RankTuple.chain_descent_lt_split (s.comps i).toRankTuple k q hq_ge with
          ⟨t₀, child, ht₀_ge, ht₀_k, hexcl_t₀, hchild_ge, hchild_lt, hchild_par, hchild_k,
            hchild_chain⟩ | hall_ge
      · exact gek_regime_gap_mod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q t₀ child (mlpsiF nba s x dec σs i p hne) J kdom h_inj ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mhpsiF_bundle_D_le nba s x dec σs i hm)
          (mhpsiFOr nba s x dec σs i dlt) hψ_rank hψ_parent h_parent_stays hclassify
          hq.symm hq_ge ht₀_ge ht₀_k hexcl_t₀ hchild_ge hchild_lt hchild_par hchild_k hchild_chain
          hge (mlpsiF_rank_ge nba s x dec σs i hk kdom hdense p hne hge) hpre_lt_k
          hslot_ω hψ_img hJ hJne hJp₁ hJp₂
      · exact gek_regime_all_ge_mod nba s x dec i k (finalComp nba s x dec σs i).toRankTuple
          p q (mlpsiF nba s x dec σs i p hne) J ωs hωlt
          (finalComp nba s x dec σs i).toPreSlice hDlen hrk
          (mhpsiF_bundle_D_le nba s x dec σs i hm) hq.symm hall_ge hge hslot_ω hJ hJne hJp₁ hJp₂


/-- **Left-child `≥k` seam, `hneP`-free (both RC cases).**  For an accepting
    successor `q ∈ leftChild p \ Wᵢ` and `c.rank p ≥ k`,
    `profileLEk k (rankProfileOf finalComp q) (rankProfile c p)`:
    if the right child is nonempty, route through `mhpsiF p`; if empty, the left
    survivor absorbs the empty right-child entry (`mlpsiF_profileLEk_ge`). -/
theorem leftChild_profileLEk_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (hge : k ≤ ((s.comps i).rank p : ℕ))
    (q : Q) (hqt : q ∈ (finalComp nba s x dec σs i).Qt)
    (hq : q ∈ MComponent.leftChild nba (s.comps i) p x)
    (hqW : q ∉ Relocate.Wi σ (mStep nba s x).comps i) :
    profileLEk k
      (RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt)
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty := ⟨q, hq, hqW⟩
  by_cases hrc : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
  · exact mhpsiF_profileLEk_ge_leftChild nba s x dec σs i hk kdom hdense dlt p hrc hge q hqt hq hqW
  · -- RC empty: q lies in the mlpsiF group; rewrite to the group profile.
    have hqset : q ∈ (finalComp nba s x dec σs i).sets (mlpsiF nba s x dec σs i p hne) :=
      mlpsiF_subset nba s x dec σs i p hne ⟨hq, hqW⟩
    have hprof : RankTuple.rankProfileOf (finalComp nba s x dec σs i).toRankTuple q hqt
        = RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
          (mlpsiF nba s x dec σs i p hne) :=
      RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba s x dec σs i).toRankTuple)
        q hqt (mlpsiF nba s x dec σs i p hne) hqset
    rw [hprof]
    exact mlpsiF_profileLEk_ge nba s x dec σs i hk kdom hdense dlt p hne hrc hge


set_option maxHeartbeats 4000000 in
-- The seam terms are large; elaboration needs more heartbeats.
/-- **One-step successor monotonicity, `≥k` case** (right child derives `hneP`
    from `u(n+1)`; left child given `hneP`). -/
lemma step_profile_mono_succ_of_rank_ge (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hge : k ≤ (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ))
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile (((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) p) := by
  have huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (n + 1))
  by_cases hacc : u (n + 1) ∈ nba.accept
  · have hl : u (n + 1) ∈ MComponent.leftChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
    rw [heq]
    exact leftChild_profileLEk_ge nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i
      hk kdom hdense dlt p hge (u (n + 1)) h hl huW
  · have hr : u (n + 1) ∈ MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n) := ⟨hu, hacc⟩
    have hneP : (MComponent.rightChild nba
        ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
        \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i).Nonempty :=
      ⟨u (n + 1), hr, huW⟩
    rw [profileAtGlobal_succ_eq_rightChild nba σ σs dec w u i hstart hrun hprt n p hneP hr huW]
    exact mhpsiF_profileLEk_ge nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i
      hk kdom hdense dlt p hneP hge

set_option maxHeartbeats 4000000 in
-- The seam terms are large; elaboration needs more heartbeats.
/-- **Full one-step successor monotonicity** (`<k` + `≥k`), `hneP`-free: the
    right-child case derives nonemptiness from the tracked successor; the
    accepting case uses the `hneP`-free left-child seam `leftChild_profileLEk_ge`. -/
lemma step_profile_mono_succ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity)
    (hu : u (n + 1) ∈ MComponent.reducedSucc nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) :
    profileLEk k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
      (RankTuple.rankProfile (((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) p) := by
  by_cases hpk : (((mRun nba σs dec (mInit nba σ) w n).comps i).rank p : ℕ) < k
  · exact step_profile_mono_succ_of_rank_lt nba σ σs dec w u i hstart hrun hprt n k
      hk kdom dlt p hpk hu
  · exact step_profile_mono_succ_of_rank_ge nba σ σs dec w u i hstart hrun hprt n k
      hk kdom hdense dlt p (Nat.le_of_not_lt hpk) hu


/-- **Unconditional global-dense `hmono`:** the per-step successor monotonicity
    `hstep_mono` is discharged by `step_profile_mono_succ`, so the run's global
    rank-profile is `profileLEk k`-monotone from time `N` onward, given the
    per-step domination/density data. -/
theorem hmono_global_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (k N : ℕ)
    (hk : ∀ n, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n v, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity) :
    ∀ m, profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (N + m))
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt N) := by
  apply hmono_global nba σ σs dec w u i hstart hrun hprt k N
  intro n p hp
  exact step_profile_mono_succ nba σ σs dec w u i hstart hrun hprt n k
    (hk n) (kdom n) (hdense n) (dlt n) p hp


/-- **Modular Step 2 (profile stabilization) from eventual dense data:** given the
    per-step domination/domain/density data from threshold `M` on, the global
    profile's `k`-cut is eventually constant.  Consumes `step_profile_mono_succ`
    (Step 1) + the generic `profile_stabilizes`. -/
theorem profileAtGlobal_stabilizes_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  apply profileAtGlobal_stabilizes nba σ σs dec w u i hstart hrun hprt k M
  intro n hn
  exact hmono_step_global nba σ σs dec w u i hstart hrun hprt k n
    (fun p hp => step_profile_mono_succ nba σ σs dec w u i hstart hrun hprt n k
      (hk n hn) (kdom n hn) (hdense n hn) (dlt n) p hp)


/-- **Modular C1:** along a run that visits tuple `i` (`hprt`) and is accepting
    infinitely often, the run visits a left child of tuple `i` infinitely often.
    Modular analogue of `accepting_run_visits_leftChild_inf_treeσ`, using the
    relocate-aware `MComponent` directly (no `toComponent`). -/
lemma mRun_visits_leftChild_inf (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ᶠ n in Filter.atTop,
      ∃ j : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
        u (n + 1) ∈ MComponent.leftChild nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) j (w n) := by
  refine hinf.mono ?_
  intro n hn
  have htrack := (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  have himg : u (n + 1) ∈ nba.setImage
      ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt (w n) := by
    rw [LTS.mem_setImage]
    exact ⟨u n, htrack, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((mRun nba σs dec (mInit nba σ) w n).comps i) (w n)] at himg
  simp only [Set.mem_iUnion] at himg
  obtain ⟨j, hj⟩ := himg
  exact ⟨j, ⟨hj, hn⟩⟩

/-- **Rank floor (`≥k`) for the left-child group from a pool bound:** if
    `k ≤ poolSize` then the `finalComp` rank of `mlpsiF p` is `≥ k` (the left
    fresh rank is `poolSize + offset + p ≥ k`, or the green floor applies). -/
lemma mlpsiF_rank_ge_of_pool (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpool : k ≤ s.poolSize) :
    k ≤ ((finalComp nba s x dec σs i).rank (mlpsiF nba s x dec σs i p hne)).val := by
  classical
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpos : 2 * (p : ℕ) < ((mReloc nba s x).comps i).arity := by rw [harity]; omega
  have hlen2p : 2 * (p : ℕ) < ps.length := by
    rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hsetL : (ps[2 * (p : ℕ)]'hlen2p).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hpos
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have hentryL : (ps[2 * (p : ℕ)]'hlen2p)
      = (⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i,
          s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) :=
    relocated_entry_leftChild nba s x i p hpos
  have he_mem_L : (⟨MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i,
      s.poolSize + s.offset i + (p : ℕ)⟩ : PreEntry Q) ∈ ps := by
    rw [← hentryL]; exact List.getElem_mem _
  have hneL : (ps[2 * (p : ℕ)]'hlen2p).s.Nonempty := by rw [hsetL]; exact hne
  -- the survivor of the left slot and its pruned-rank ≥ k
  set aL := (leftChild_survivor_pos nba s x dec i p hne).choose with haL
  have haL_lt := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have haL_s := (leftChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.1
  have hset_L : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    haL_s
  have huniq_L : ∀ e' ∈ ps, e'.s = (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → e'.r = s.poolSize + s.offset i + (p : ℕ) := by
    intro e' he' hs'
    have := pairwise_set_entry_eq ps hdisj
      ⟨MComponent.leftChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
      e' he_mem_L he' hne hs'.symm
    exact (congrArg PreEntry.r this).symm
  have hpr_ge_k : k ≤ ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r := by
    by_cases hcons : ((mPruneOf nba s x dec i).slice[aL]'haL_lt).r
        = s.poolSize + s.offset i + (p : ℕ)
    · rw [hcons]; omega
    · have hdomc := consolidated_green_floor ps
        ⟨MComponent.leftChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, s.poolSize + s.offset i + (p : ℕ)⟩
        he_mem_L hne huniq_L
        ((mPruneOf nba s x dec i).slice[aL]'haL_lt)
        (List.getElem_mem haL_lt) hset_L hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haL_lt with hhm
  set σm : MergeSpec (mPruneOf nba s x dec i).slice (mK nba s x dec) :=
    σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mlpsiF nba s x dec σs i p hne).val
      = σm.grp ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩ :=
    (mlpsiF_val nba s x dec σs i p hne).trans
      (mlpsiR_val nba s x dec σs i p hne)
  have hmem : ∀ i' : Fin (mPruneOf nba s x dec i).slice.length,
      σm.grp i' = (mlpsiF nba s x dec σs i p hne).val →
      k ≤ ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r < mK nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(leftChild_survivor_pos nba s x dec i p hne).choose, haL_lt⟩
          : Fin (mPruneOf nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((mPruneOf nba s x dec i).slice[i']'i'.isLt).r
          = ((mPruneOf nba s x dec i).slice[
            (leftChild_survivor_pos nba s x dec i p hne).choose]'haL_lt).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (mPruneOf nba s x dec i).slice σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop (mlpsiF nba s x dec σs i p hne)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mlpsiF nba s x dec σs i p hne).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mlpsiF nba s x dec σs i p hne)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1


/-- **Step 3/4 key rank fact:** at a tracked accepting-left visit (the run
    successor `u (n+1)` lies in a left child of tuple `i`), the global profile's
    `k`-cut last rank at `n+1` is `≥ k`, provided `k ≤ poolSize`.  The successor
    sits in the `mlpsiF` group (fresh rank `poolSize+offset+p ≥ k`, or green
    floor `≥ domRank ≥ k`), whose `finalComp` rank is the last profile element. -/
lemma mRun_left_visit_kcutLast_ge (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {k : ℕ}
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (hpool : k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    {p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity}
    (hl : u (n + 1) ∈ MComponent.leftChild nba
      ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n))
    (huW : u (n + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w n) (w n)).comps i) :
    k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  let S := mRun nba σs dec (mInit nba σ) w n
  have hne : (MComponent.leftChild nba (S.comps i) p (w n)
      \ Relocate.Wi σ (mStep nba S (w n)).comps i).Nonempty := ⟨u (n + 1), hl, huW⟩
  -- the successor's profile is the mlpsiF group profile
  obtain ⟨h, heq⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt n
  have hqset : u (n + 1) ∈ (finalComp nba S (w n) dec σs i).sets
      (mlpsiF nba S (w n) dec σs i p hne) :=
    mlpsiF_subset nba S (w n) dec σs i p hne ⟨hl, huW⟩
  have hprof : RankTuple.rankProfileOf (finalComp nba S (w n) dec σs i).toRankTuple
        (u (n + 1)) h
      = RankTuple.rankProfile (finalComp nba S (w n) dec σs i).toRankTuple
        (mlpsiF nba S (w n) dec σs i p hne) :=
    RankTuple.rankProfileOf_eq_of_mem (c := (finalComp nba S (w n) dec σs i).toRankTuple)
      (u (n + 1)) h (mlpsiF nba S (w n) dec σs i p hne) hqset
  -- the last element is the group's rank, ≥ k
  have hlast : ((RankTuple.rankProfile (finalComp nba S (w n) dec σs i).toRankTuple
        (mlpsiF nba S (w n) dec σs i p hne)).getLast?).getD 0
      = ((finalComp nba S (w n) dec σs i).rank (mlpsiF nba S (w n) dec σs i p hne)).val := by
    rw [RankTuple.rankProfile_last]
    simp
  have hge : k ≤ ((finalComp nba S (w n) dec σs i).rank
      (mlpsiF nba S (w n) dec σs i p hne)).val :=
    mlpsiF_rank_ge_of_pool nba S (w n) dec σs i hk kdom hdense p hne hpool
  -- some element ≥ k, hence kcutLast ≥ k
  rw [heq, hprof]
  apply kcutLast_ge_of_exists_ge
  refine ⟨((finalComp nba S (w n) dec σs i).rank
      (mlpsiF nba S (w n) dec σs i p hne)).val, ?_, hge⟩
  have hl2 := RankTuple.rankProfile_last (finalComp nba S (w n) dec σs i).toRankTuple
    (mlpsiF nba S (w n) dec σs i p hne)
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl2
  rw [hys]
  exact List.mem_append_right _ (List.mem_singleton_self _)


/-- **Modular Step 3/4:** after the global profile's `k`-cut stabilizes (from
    `i₀`), the last rank of the cut is `≥ k` at every `n ≥ i₀`, given the
    eventual domination/domain/density/pool data and C1 (the accepting run visits
    left children i.o.).  Assembles `mRun_left_visit_kcutLast_ge` with the
    generic `profile_eq_of_profileEqk_of_kcutLast_lt`. -/
theorem mRun_step3_4 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hstable : ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (hk : ∀ n ≥ i₀, k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n ≥ i₀,
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (hpool : ∀ n ≥ i₀, k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∀ n ≥ i₀, k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
  intro n hn
  by_contra hcontra
  have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) < k := by
    omega
  -- constancy of the whole profile from `n` on
  have hconst : ∀ j ≥ n,
      profileAtGlobal nba σ σs dec w u i hstart hrun hprt j
        = profileAtGlobal nba σ σs dec w u i hstart hrun hprt n := by
    intro j hj
    induction hj with
    | refl => rfl
    | @step j' hj' ih =>
      have hj'_i₀ : i₀ ≤ j' := Nat.le_trans hn hj'
      have hstab := hstable j' hj'_i₀
      have hlt_j' : kcutLast k
          (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j') < k := by
        rw [ih]; exact hlt
      have hthis := profile_eq_of_profileEqk_of_kcutLast_lt hstab hlt_j'
      rw [← hthis, ih]
  -- C1: an accepting (left) visit at some j ≥ n
  have h_visits : ∃ j ≥ n, ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w j).comps i).arity,
      u (j + 1) ∈ MComponent.leftChild nba
        ((mRun nba σs dec (mInit nba σ) w j).comps i) p (w j) := by
    have hfreq := mRun_visits_leftChild_inf nba σ σs dec w u i hstart hrun hprt hinf
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨j, hj_ge, hj_visit⟩ := hfreq n
    exact ⟨j, hj_ge, hj_visit⟩
  obtain ⟨j, hj_ge_n, p, hj_lc⟩ := h_visits
  have hj_i₀ : i₀ ≤ j := Nat.le_trans hn hj_ge_n
  have huW : u (j + 1) ∉ Relocate.Wi σ
      (mStep nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i := by
    rw [Relocate.Wi_eq]
    exact fun h => h.2 (hprt (j + 1))
  have hge_j1 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1)) :=
    mRun_left_visit_kcutLast_ge nba σ σs dec w u i hstart hrun hprt (hk j hj_i₀)
      (kdom j hj_i₀) (hdense j hj_i₀) (hpool j hj_i₀) hj_lc huW
  rw [hconst (j + 1) (by omega)] at hge_j1
  omega


/-- **Modular Steps 2+3+4 from eventual dense data:** there is an `i₀` past which
    the global profile's `k`-cut is stable AND its last rank is `≥ k`.  Composes
    `profileAtGlobal_stabilizes_of_dense` (Step 2) with `mRun_step3_4`. -/
theorem mRun_step3_4_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (hpool : ∀ n, M ≤ n → k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ i₀, ∀ n ≥ i₀,
      k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) := by
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs dec w u i
    hstart hrun hprt k M hk kdom hdense dlt
  refine ⟨max i₁ M, fun n hn =>
    mRun_step3_4 nba σ σs dec w u i hstart hrun hprt k (max i₁ M)
      (fun m hm => hstab m (by omega)) (fun m hm => hk m (by omega))
      (fun m hm => kdom m (by omega)) (fun m hm => hdense m (by omega))
      (fun m hm => hpool m (by omega)) hinf n hn⟩


/-- **Density of `allRanks` below `k` from `k ≤ mK`:** if `k ≤ mK` then no rank
    `< k` is an event, so every `v < k` is present (`allRanks_dense_below_of_no_events`).
    This discharges the Step-1 `hdense` input from the event bound `hk`. -/
lemma allRanks_dense_below_of_mK (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n k : ℕ}
    (hn : 0 < n) (hrB : k < (mState nba σ σs w n).stepPool + σ.m)
    (hk : k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < k, v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs := by
  apply allRanks_dense_below_of_no_events nba σ σs w hn hrB hk
  intro v hv hmem
  have := mK_le_of_mem_events nba (mState nba σ σs w n) (w n) (ambientDec Q) hmem
  omega


/-- **Modular Steps 2+3+4 from an event bound `k ≤ mK`:** as
    `mRun_step3_4_of_dense` but the density input `hdense` is derived from the
    event bound `hk` (`allRanks_dense_below_of_mK`), so only the eventual
    `hk`/`kdom`/`hpool`/`hinf` remain. -/
theorem mRun_step3_4_of_mK (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ) (hM : 1 ≤ M)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hrB : ∀ n, M ≤ n → k < (mState nba σ σs w n).stepPool + σ.m)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mState nba σ σs w n) (w n) (ambientDec Q) i).domRank)
    (dlt : ∀ n, Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity)
    (hpool : ∀ n, M ≤ n → k ≤ (mState nba σ σs w n).poolSize)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ i₀, ∀ n ≥ i₀,
      k ≤ kcutLast k (profileAtGlobal nba σ σs (ambientDec Q) w u i hstart hrun hprt n) := by
  apply mRun_step3_4_of_dense nba σ σs (ambientDec Q) w u i hstart hrun hprt k M
    hk kdom _ dlt hpool hinf
  intro n hn v hv
  exact allRanks_dense_below_of_mK nba σ σs w (by omega) (hrB n hn) (hk n hn) v hv


omit [Fintype Q] in
/-- **`hinf` for the accepting run:** the accepting run visits accepting states
    infinitely often at the successor index.  Discharges the `hinf` input of
    `mRun_step3_4_of_mK` when `u = acceptingRun`. -/
lemma acceptingRun_inf_accept_succ (nba : NA.Buchi Q Symbol) (w : ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w) :
    ∃ᶠ n in Filter.atTop, acceptingRun nba w haccept (n + 1) ∈ nba.accept := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k, hk_ge, hk_acc⟩ :=
    (Filter.frequently_atTop.mp (acceptingRun_inf_accept nba w haccept)) (N + 1)
  refine ⟨k - 1, ?_, ?_⟩
  · omega
  · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    rw [hk1]; exact hk_acc


/-- **`kdom` from the event bound:** if `k ≤ mK` and `k` is below the `A = ∅`
    sentinel `2|Q|+1`, then `k ≤ tuple i`'s dominating rank (either `pruneA ≠ []`
    and `mK ≤ domRank`, or `pruneA = []` and `domRank` is the sentinel). -/
lemma mK_domRank_ge (nba : NA.Buchi Q Symbol) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec) (hkbound : k < 2 * Fintype.card Q + 1) :
    k ≤ (mPruneOf nba s x dec i).domRank := by
  by_cases hA : pruneA ((mReloc nba s x).comps i).toPreSlice = []
  · have hdr : (mPruneOf nba s x dec i).domRank = 2 * Fintype.card Q + 1 := by
      change (prune ((mReloc nba s x).comps i).toPreSlice).domRank = _
      rw [prune_domRank', hA]
      rfl
    rw [hdr]; omega
  · exact le_trans hk (mK_le_mPruneOf_domRank nba s x dec i hA)


set_option maxHeartbeats 1000000 in
-- Large global profile terms; elaboration needs more heartbeats.
/-- **Modular regime-kill core (`regkill_m_lt_k` port):** if the `k`-cut has
    stabilized from `i₀` and the pool is `< k` at some late `j₀ ≥ i₀ ≥ 1`, then
    the `k`-cut last rank is `< k` at *every* late step.  The run's position rank
    at `j₀` is `< (mRun j₀).poolSize < k` (`finalComp_rank_lt_pool`), so the whole
    old profile is `< k`; constancy carries this everywhere. -/
lemma mRun_regkill_kcutLast_lt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k i₀ : ℕ)
    (hstable : ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)))
    (j₀ : ℕ) (hj₀ : i₀ ≤ j₀)
    (hj₀pool : (mRun nba σs dec (mInit nba σ) w j₀).poolSize < k) :
    ∀ n ≥ i₀, kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) < k := by
  have hstep : ∀ n, i₀ ≤ n → kcut k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) :=
    fun n hn => hstable n hn
  have hconst : ∀ (d n : ℕ), i₀ ≤ n → kcut k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + d)) := by
    intro d
    induction d with
    | zero => intro n _; rfl
    | succ d ih =>
      intro n hn
      rw [Nat.add_succ, hstep n hn, ih (n + 1) (by omega)]
      rw [show (n + 1) + d = n + d + 1 from by omega]
  have hto : ∀ n ≥ i₀, kcut k
      (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
      = kcut k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j₀) := by
    intro n hn
    rcases Nat.lt_or_ge n j₀ with hlt | hge
    · have h1 : n + (j₀ - n) = j₀ := by omega
      rw [hconst (j₀ - n) n hn, h1]
    · have h1 : j₀ + (n - j₀) = n := by omega
      rw [hconst (n - j₀) j₀ hj₀, h1]
  obtain ⟨pos, _hidx, hprof⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt j₀
  have hrank_lt : (((mRun nba σs dec (mInit nba σ) w j₀).comps i).rank pos).val < k := by
    have hlt := (((mRun nba σs dec (mInit nba σ) w j₀).comps i).rank pos).isLt
    omega
  have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j₀) < k := by
    rw [hprof]
    exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt pos hrank_lt
  intro n hn
  rw [kcutLast_eq_of_profileEqk (hto n hn)]
  exact hlt



/-- **Profile transport of the RC `mhpsiFOr` group below `k`** (faithful
    `hpsiσ_rankProfile_eq` analogue): if `c.rank p < k`, the global-rank profile
    of `mhpsiFOr dlt p` in `finalComp` equals the old profile of `p`.  Proven by
    strong induction on `c.rank p`, using `mhpsiFOr_parent` (parent transport) and
    `mhpsiF_finalComp_rank_eq` (rank value transport). -/
lemma mhpsiFOr_rankProfile_eq (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (dlt : Fin (finalComp nba s x dec σs i).arity) :
    ∀ (p : Fin (s.comps i).arity), ((s.comps i).rank p : ℕ) < k →
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dlt p)
      = RankTuple.rankProfile (s.comps i).toRankTuple p := by
  intro p
  suffices H : ∀ (n : ℕ) (p : Fin (s.comps i).arity), ((s.comps i).rank p : ℕ) = n →
      ((s.comps i).rank p : ℕ) < k →
      RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mhpsiFOr nba s x dec σs i dlt p)
      = RankTuple.rankProfile (s.comps i).toRankTuple p from
    H _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hjk
    have hne_p := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom p hjk
    have hpsi_p : mhpsiFOr nba s x dec σs i dlt p = mhpsiF nba s x dec σs i p hne_p :=
      mhpsiFOr_of_nonempty nba s x dec σs i dlt p hne_p
    have hrank_p : ((finalComp nba s x dec σs i).rank
        (mhpsiFOr nba s x dec σs i dlt p)).val = ((s.comps i).rank p : ℕ) := by
      rw [hpsi_p]
      exact mhpsiF_finalComp_rank_eq nba s x dec σs i hk kdom hdense p hne_p hjk
    cases hpar : (s.comps i).parent p with
    | none =>
      rw [RankTuple.rankProfile_root (s.comps i).toRankTuple hpar,
        RankTuple.rankProfile_root (finalComp nba s x dec σs i).toRankTuple
          (by rw [mhpsiFOr_parent nba s x dec σs i hk kdom dlt hjk, hpar]; rfl)]
      rw [hrank_p]
    | some q =>
      have hqk : ((s.comps i).rank q : ℕ) < k := by
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar
        rw [Fin.lt_def] at this; omega
      have hqlt : ((s.comps i).rank q : ℕ) < n := by
        have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hpar
        rw [Fin.lt_def] at this; omega
      have hparent : (finalComp nba s x dec σs i).parent
          (mhpsiFOr nba s x dec σs i dlt p) = some (mhpsiFOr nba s x dec σs i dlt q) := by
        rw [mhpsiFOr_parent nba s x dec σs i hk kdom dlt hjk, hpar]; rfl
      rw [RankTuple.rankProfile_cons_parent (finalComp nba s x dec σs i).toRankTuple hparent,
        RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar,
        ih ((s.comps i).rank q : ℕ) hqlt q rfl hqk, hrank_p]

/-- **`mlpsiF p` lies left of `mhpsiFOr q`** for `p ≤ q` of rank `< k`:
    the left-child slot `2p` precedes the right-child slot `1 + 2q` (as `p ≤ q`),
    and the `<k`-anchor at `q`'s survivor forces strict separation. -/
lemma mlpsiF_lt_mhpsiFOr_of_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpq : p ≤ q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.leftChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mlpsiF nba s x dec σs i p hneP).val
      < (mhpsiFOr nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mhpsiFOr_of_nonempty nba s x dec σs i dflt q hneQ]
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have harity : ((mReloc nba s x).comps i).arity = (s.comps i).arity * 2 + 1 := rfl
  have hpqn : (p : ℕ) ≤ (q : ℕ) := hpq
  set Jp := 2 * (p : ℕ) with hJp
  set Jq := 1 + 2 * (q : ℕ) with hJq
  have hlenP : Jp < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hlenQ : Jq < ps.length := by rw [hps, MComponent.toPreSlice_length, harity]; omega
  have hposP : Jp < ((mReloc nba s x).comps i).arity := by rw [harity, hJp]; omega
  have hposQ : Jq < ((mReloc nba s x).comps i).arity := by rw [harity, hJq]; omega
  have hsetP : (ps[Jp]'hlenP).s
      = MComponent.leftChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_leftChild nba s x i p hposP
  have hsetQ : (ps[Jq]'hlenQ).s
      = MComponent.rightChild nba (s.comps i) q x \ Relocate.Wi σ (mStep nba s x).comps i :=
    relocated_preSlice_sets_rightChild nba s x i q hposQ
  have hneP' : (ps[Jp]'hlenP).s.Nonempty := by rw [hsetP]; exact hneP
  have hneQ' : (ps[Jq]'hlenQ).s.Nonempty := by rw [hsetQ]; exact hneQ
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  -- survivors and their count identifications
  have haP := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose
  have haP_s := (leftChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.1
  have haP_s' : ((prune ps).slice[(leftChild_survivor_pos nba s x dec i p hneP).choose]'
      haP).s = (ps[Jp]'hlenP).s := haP_s.trans hsetP.symm
  have hcntP : (leftChild_survivor_pos nba s x dec i p hneP).choose
      = ((ps.take Jp).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jp hlenP hneP'
      (leftChild_survivor_pos nba s x dec i p hneP).choose haP haP_s'
  have haQ := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose
  have haQ_s := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.1
  have haQ_s' : ((prune ps).slice[(rightChild_survivor_pos nba s x dec i q hneQ).choose]'
      haQ).s = (ps[Jq]'hlenQ).s := haQ_s.trans hsetQ.symm
  have hcntQ : (rightChild_survivor_pos nba s x dec i q hneQ).choose
      = ((ps.take Jq).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj Jq hlenQ hneQ'
      (rightChild_survivor_pos nba s x dec i q hneQ).choose haQ haQ_s'
  -- the anchor rank `< k`
  have hanchor : ((mPruneOf nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < mK nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((leftChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mlpsiF nba s x dec σs i p hneP).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(leftChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mlpsiF_val nba s x dec σs i p hneP).trans
      (mlpsiR_val nba s x dec σs i p hneP)
  have hvalQ : (mhpsiF nba s x dec σs i q hneQ).val
      = (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mhpsiF_val nba s x dec σs i q hneQ).trans
      (mhpsiR_val nba s x dec σs i q hneQ)
  rw [hval, hvalQ]
  exact lt_of_le_of_ne hmono hne_slot


set_option maxHeartbeats 2000000 in
-- Large `finalComp` terms; elaboration needs more heartbeats.
/-- **Left-visit strict profile decrease (core of regime-kill Case B):** at a
    state `S`/symbol `x`, for claimer `p ≤ q` with `(S.comps i).rank q < k`, the
    `mlpsiF p` profile is strictly `profileLT`-smaller than the `mhpsiFOr q`
    profile in `finalComp S x`.  From the strict slot order + `rp_idx`. -/
lemma mRun_left_visit_profileLT (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (S : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba S x dec)
    (kdom : k ≤ (mPruneOf nba S x dec i).domRank)
    (dlt : Fin (finalComp nba S x dec σs i).arity)
    (p q : Fin (S.comps i).arity) (hpq : p ≤ q)
    (hqk : ((S.comps i).rank q : ℕ) < k)
    (hne_p : (MComponent.leftChild nba (S.comps i) p x
      \ Relocate.Wi σ (mStep nba S x).comps i).Nonempty) :
    profileLT
      (RankTuple.rankProfile (finalComp nba S x dec σs i).toRankTuple
        (mlpsiF nba S x dec σs i p hne_p))
      (RankTuple.rankProfile (finalComp nba S x dec σs i).toRankTuple
        (mhpsiFOr nba S x dec σs i dlt q)) :=
  (RankTuple.rp_idx ((finalComp nba S x dec σs i).toRankTuple)).mp
    (mlpsiF_lt_mhpsiFOr_of_le nba S x dec σs i hk kdom dlt p q hpq hqk hne_p)


set_option maxHeartbeats 4000000 in
-- Large global profile/component terms; elaboration needs more heartbeats.
/-- **Regime kill (`poolSize_ge_k_eventually`, faithful):** given the eventual
    event/domain/density data and C1, the pool is eventually `≥ k`.  By
    contradiction: if `pool < k` late, the regkill core gives `kcutLast < k`
    everywhere late; at a late accepting left visit the new `mlpsiF` group sits
    strictly left of the transported `mhpsiF` position, so `rp_idx` gives
    `profileLT (profileAtGlobal (j+1)) (profileAtGlobal j)`, contradicting the
    stability forced by `kcutLast < k`. -/
theorem mRun_poolSize_ge_k_eventually (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hk : ∀ n, M ≤ n → k ≤ mK nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec)
    (kdom : ∀ n, M ≤ n →
      k ≤ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec i).domRank)
    (hdense : ∀ n, M ≤ n → ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs)
    (dlt : ∀ n, Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w n) (w n) dec σs i).arity)
    (hinf : ∃ᶠ n in Filter.atTop, u (n + 1) ∈ nba.accept) :
    ∃ N, ∀ n ≥ N, k ≤ (mRun nba σs dec (mInit nba σ) w n).poolSize := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hstab⟩ := profileAtGlobal_stabilizes_of_dense nba σ σs dec w u i
    hstart hrun hprt k M hk kdom hdense dlt
  obtain ⟨j₀, hj₀B, hj₀pool⟩ := hcon (max i₁ (max M 1))
  have hj₀_i₁ : i₁ ≤ j₀ := le_trans (le_max_left _ _) hj₀B
  have hreg := mRun_regkill_kcutLast_lt nba σ σs dec w u i hstart hrun hprt k i₁
    hstab j₀ hj₀_i₁ hj₀pool
  have hvis := mRun_visits_leftChild_inf nba σ σs dec w u i hstart hrun hprt hinf
  rw [Filter.frequently_atTop] at hvis
  obtain ⟨j, hjB, p, hj_lc⟩ := hvis (max i₁ (max M 1))
  have hj_i₁ : i₁ ≤ j := le_trans (le_max_left _ _) hjB
  have hjM : M ≤ j :=
    le_trans (le_trans (le_max_left M 1) (le_max_right i₁ (max M 1))) hjB
  have hlt_j : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt j) < k :=
    hreg j hj_i₁
  have hall_j : ∀ v ∈ profileAtGlobal nba σ σs dec w u i hstart hrun hprt j, v < k := by
    intro v hv
    by_contra hvk
    exact absurd (kcutLast_ge_of_exists_ge ⟨v, hv, not_lt.mp hvk⟩)
      (Nat.not_le.mpr hlt_j)
  obtain ⟨pos_j, _hidx, hprof_j⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt j
  have hrank_mem : ((((mRun nba σs dec (mInit nba σ) w j).comps i).rank pos_j).val)
      ∈ profileAtGlobal nba σ σs dec w u i hstart hrun hprt j := by
    rw [hprof_j]
    have hl := RankTuple.rankProfile_last
      ((mRun nba σs dec (mInit nba σ) w j).comps i).toRankTuple pos_j
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hys]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrank_pos_lt : ((((mRun nba σs dec (mInit nba σ) w j).comps i).rank pos_j).val) < k :=
    hall_j _ hrank_mem
  have hneP : (MComponent.rightChild nba ((mRun nba σs dec (mInit nba σ) w j).comps i) pos_j (w j)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i).Nonempty :=
    rc_weakened_nonempty_of_rank_lt nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec i
      (kdom j hjM) pos_j hrank_pos_lt
  have h_qj : u j ∈ ((mRun nba σs dec (mInit nba σ) w j).comps i).Qt :=
    (mRun_tracks nba σ σs dec hstart hrun).2 j i (hprt j)
  have h_pos_j : u j ∈ ((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j := by
    rw [MComponent.mem_Qt] at h_qj
    obtain ⟨j', hj'⟩ := h_qj
    have h1 := RankTuple.idxOf_eq_some_of_mem
      (c := ((mRun nba σs dec (mInit nba σ) w j).comps i).toRankTuple) hj'
    have h2 : j' = pos_j := Option.some.inj (h1.symm.trans _hidx)
    rwa [h2] at hj'
  have h_img_pos : u (j + 1)
      ∈ nba.setImage (((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j) (w j) := by
    rw [LTS.mem_setImage]; exact ⟨u j, h_pos_j, hrun j⟩
  have hp_le : (p : ℕ) ≤ (pos_j : ℕ) := by
    by_contra hnot
    have hp_gt : (pos_j : ℕ) < (p : ℕ) := by omega
    have h_subset : ((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j
        ⊆ ((mRun nba σs dec (mInit nba σ) w j).comps i).leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos_j, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage (((mRun nba σs dec (mInit nba σ) w j).comps i).sets pos_j) (w j)
        ⊆ nba.setImage (((mRun nba σs dec (mInit nba σ) w j).comps i).leftUnion p) (w j) := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hp_red := hj_lc.1
    rw [MComponent.reducedSucc] at hp_red
    exact absurd (h_img_sub h_img_pos) hp_red.2
  have hne_p : (MComponent.leftChild nba ((mRun nba σs dec (mInit nba σ) w j).comps i) p (w j)
      \ Relocate.Wi σ (mStep nba (mRun nba σs dec (mInit nba σ) w j) (w j)).comps i).Nonempty :=
    ⟨u (j + 1), hj_lc, by rw [Relocate.Wi_eq]; exact fun h => h.2 (hprt (j + 1))⟩
  obtain ⟨h', heq'⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt j
  have hqset : u (j + 1)
      ∈ (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).sets
        (mlpsiF nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p) :=
    mlpsiF_subset nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p
      ⟨hj_lc, by rw [Relocate.Wi_eq]; exact fun h => h.2 (hprt (j + 1))⟩
  have hprof_j1 : profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1)
      = RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).toRankTuple
        (mlpsiF nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p) :=
    heq'.trans
      (RankTuple.rankProfileOf_eq_of_mem
        (c := (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).toRankTuple)
        (u (j + 1)) h'
        (mlpsiF nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i p hne_p) hqset)
  have htransport : RankTuple.rankProfile
        (finalComp nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i).toRankTuple
        (mhpsiFOr nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i (dlt j) pos_j)
      = profileAtGlobal nba σ σs dec w u i hstart hrun hprt j :=
    (mhpsiFOr_rankProfile_eq nba (mRun nba σs dec (mInit nba σ) w j) (w j) dec σs i
      (hk j hjM) (kdom j hjM) (hdense j hjM) (dlt j) pos_j hrank_pos_lt).trans hprof_j.symm
  have hplt := mRun_left_visit_profileLT nba σ σs dec
    (mRun nba σs dec (mInit nba σ) w j) (w j) i (hk j hjM) (kdom j hjM) (dlt j)
    p pos_j hp_le hrank_pos_lt hne_p
  rw [← hprof_j1, htransport] at hplt
  have heq : profileAtGlobal nba σ σs dec w u i hstart hrun hprt j
      = profileAtGlobal nba σ σs dec w u i hstart hrun hprt (j + 1) :=
    profile_eq_of_profileEqk_of_kcutLast_lt (hstab j hj_i₁) hlt_j
  rw [heq] at hplt
  exact profileLT_irrefl _ hplt


set_option maxHeartbeats 2000000 in
-- Large global profile terms; elaboration needs more heartbeats.
/-- **k-never-red, height case (`k = poolSize`):** if `k` equals the run's pool
    size, then `kcutLast k (profileAtGlobal n) < k` (every profile rank is
    `< poolSize = k`), contradicting the Step-3/4 lower bound `k ≤ kcutLast`.
    Faithful `k = poolSize` branch of `k_never_redσ`. -/
lemma mRun_pool_ne_k_of_step3_4 (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) {k n : ℕ}
    (h34 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n))
    (hpool_eq : k = (mRun nba σs dec (mInit nba σ) w n).poolSize) :
    False := by
  obtain ⟨pos, _hidx, hprof⟩ :=
    profileAtGlobal_eq_rankProfile nba σ σs dec w u i hstart hrun hprt n
  have hlt : kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) < k := by
    rw [hprof]
    apply RankTuple.rankProfile_kcutLast_lt_of_rank_lt pos
    have h := (((mRun nba σs dec (mInit nba σ) w n).comps i).rank pos).isLt
    omega
  omega


omit [Fintype Q] in
/-- **`mStep` entry shape:** every entry of the modular step pre-slice is either a
    left-child entry (fresh rank `poolSize + offset + p`) or a right-child entry
    (inherited rank `(s.comps i).rank p`).  Mirror of base `step_entry_shape`. -/
lemma mStep_entry_shape (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice) :
    (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.leftChild nba (s.comps i) p x,
          s.poolSize + s.offset i + (p : ℕ)⟩)
    ∨ (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.rightChild nba (s.comps i) p x, ((s.comps i).rank p : ℕ)⟩) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  have hpf : ((mStep nba s x).comps i).toPreSlice
      = List.ofFn (fun (j : Fin ((s.comps i).arity * 2)) =>
          (⟨(s.comps i).stepSet nba x j,
            ((s.comps i).stepRank (s.offset i) s.stepPool hstepb j).val⟩ : PreEntry Q)) := by
    simp only [MComponent.toPreSlice, mStep, MComponent.step]
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj]
  by_cases hb : ((s.comps i).stepSplit j).2.val = 0
  · left
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_left nba (s.comps i) x hb,
      MComponent.stepRank_left (s.comps i) (s.offset i) s.stepPool hstepb hb]
  · right
    refine ⟨((s.comps i).stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_right nba (s.comps i) x hb,
      MComponent.stepRank_right (s.comps i) (s.offset i) s.stepPool hstepb hb]


omit [Fintype Q] in
/-- **`mStep` rank `< poolSize` entries are right-child entries:** an entry of the
    modular step pre-slice with rank `< s.poolSize` is `⟨rightChild p, (c.rank p)⟩`.
    Left-child entries have fresh rank `≥ poolSize`, so cannot meet the bound. -/
lemma mStep_rank_lt_pool_is_rightChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice) (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = MComponent.rightChild nba (s.comps i) p x ∧ e.r = ((s.comps i).rank p : ℕ) := by
  rcases mStep_entry_shape nba σ s x i e he with ⟨p, hpe⟩ | ⟨p, hpe⟩
  · exfalso
    rw [hpe] at hr
    change s.poolSize + s.offset i + (p : ℕ) < s.poolSize at hr
    omega
  · refine ⟨p, ?_, ?_⟩
    · rw [hpe]
    · rw [hpe]


omit [Fintype Q] in
/-- **Relocated-pre-slice rank `< poolSize` entries are right-child entries:**
    an entry of `(mReloc …).toPreSlice` with rank `< s.poolSize` is
    `⟨rightChild p \ Wᵢ, (c.rank p)⟩`.  Via `mReloc_toPreSlice` (mapped step
    entries inherit `mStep_rank_lt_pool_is_rightChild`; the `S_new` entry has
    fresh rank `stepPool + i ≥ poolSize`). -/
lemma mReloc_rank_lt_pool_is_rightChild (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mReloc nba s x).comps i).toPreSlice) (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = (MComponent.rightChild nba (s.comps i) p x
        \ Relocate.Wi σ (mStep nba s x).comps i) ∧ e.r = ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    have h1 := s.offset_add_arity_le_total i
    change s.poolSize + s.offset i + (s.comps i).arity ≤ s.poolSize + s.totalArity
    omega
  rw [mReloc_toPreSlice] at he
  rcases List.mem_append.mp he with he' | he'
  · obtain ⟨e0, he0, heeq⟩ := List.mem_map.mp he'
    rw [← heeq] at hr ⊢
    have hr0 : e0.r < s.poolSize := hr
    obtain ⟨p, hsp, hrp⟩ := mStep_rank_lt_pool_is_rightChild nba σ s x i e0 he0 hr0
    refine ⟨p, ?_, ?_⟩
    · simpa only [PreEntry.s] using congrArg (fun st => st \ Relocate.Wi σ
        (mStep nba s x).comps i) hsp
    · simpa only [PreEntry.r] using hrp
  · rw [List.mem_singleton] at he'
    subst he'
    exfalso
    change s.stepPool + (i : ℕ) < s.poolSize at hr
    omega


/-- **Rank-`k` relocated entries are empty when `domRank = k` and `k` is red**
    (modular `rank_k_step_entry_empty`): a nonempty rank-`k` entry would survive
    with rank `≤ k`; rank `= k` contradicts `k ∈ red`, rank `< k` is green and
    forces `domRank < k`. -/
lemma mReloc_rank_k_entry_empty (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (hdom_eq : (mPruneOf nba s x dec i).domRank = k)
    (hk_red : k ∈ (mPruneOf nba s x dec i).red) :
    ∀ e ∈ ((mReloc nba s x).comps i).toPreSlice, e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  have hdisj : ((mReloc nba s x).comps i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  change (prune ((mReloc nba s x).comps i).toPreSlice).domRank = k at hdom_eq
  change k ∈ (prune ((mReloc nba s x).comps i).toPreSlice).red at hk_red
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le ((mReloc nba s x).comps i).toPreSlice e he hne
  have hle : e'.r ≤ k := by rw [hrk] at he'r_le; exact he'r_le
  have h_r_map : e'.r ∈ (prune ((mReloc nba s x).comps i).toPreSlice).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ := (red_iff ((mReloc nba s x).comps i).toPreSlice k).mp hk_red
    exact h2 h_r_map
  · have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ ((mReloc nba s x).comps i).toPreSlice, e''.s = e.s → e''.r = e.r := by
      intro e'' he'' hs''
      have heq := pairwise_set_entry_eq _ hdisj e e'' he he'' hne (hs''.symm)
      exact congrArg PreEntry.r heq.symm
    have h_rae : e'.r ∈ (pruneWalk ((mReloc nba s x).comps i).toPreSlice none []
        ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice e he hne
        h_uniq e'.r ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune ((mReloc nba s x).comps i).toPreSlice).green :=
      (green_iff_in_slice_and_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice e'.r).mpr
        ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green ((mReloc nba s x).comps i).toPreSlice e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega


set_option maxHeartbeats 2000000 in
-- Explicit `mRun` terms; elaboration needs more heartbeats.
/-- **Run successor lies in a step entry (modular `run_succ_in_step_entryσ`):**
    the run's position `pos` has index `idxOf (u n)`, and the successor
    `u (n+1)` lies in `leftChild` or `rightChild` of a claimer `p ≤ pos`. -/
lemma mRun_succ_in_step_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    ∃ pos p : Fin ((mRun nba σs dec (mInit nba σ) w n).comps i).arity,
      ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos ∧
      u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos ∧
      (p : ℕ) ≤ (pos : ℕ) ∧
      (u (n + 1) ∈ MComponent.leftChild nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)
        ∨ u (n + 1) ∈ MComponent.rightChild nba
          ((mRun nba σs dec (mInit nba σ) w n).comps i) p (w n)) := by
  have h_rc_qt : u n ∈ ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt :=
    (mRun_tracks nba σ σs dec hstart hrun).2 n i (hprt n)
  have h_rc_i := h_rc_qt
  rw [MComponent.mem_Qt] at h_rc_i
  obtain ⟨pos, hpos⟩ := h_rc_i
  have hidx : ((mRun nba σs dec (mInit nba σ) w n).comps i).idxOf (u n) = some pos :=
    RankTuple.idxOf_eq_some_of_mem
      (c := ((mRun nba σs dec (mInit nba σ) w n).comps i).toRankTuple) hpos
  have h_img_pos : u (n + 1) ∈ nba.setImage
      (((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos) (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, hpos, hrun n⟩
  have h_img_qt : u (n + 1) ∈ nba.setImage
      ((mRun nba σs dec (mInit nba σ) w n).comps i).Qt (w n) := by
    rw [LTS.mem_setImage]; exact ⟨u n, h_rc_qt, hrun n⟩
  rw [← MComponent.reducedSucc_union_eq_image nba
    ((mRun nba σs dec (mInit nba σ) w n).comps i) (w n)] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos : ℕ) := by
    by_contra hnot
    have hp_gt : (pos : ℕ) < (p : ℕ) := by omega
    have h_subset : ((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos
        ⊆ ((mRun nba σs dec (mInit nba σ) w n).comps i).leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage
        (((mRun nba σs dec (mInit nba σ) w n).comps i).sets pos) (w n)
        ⊆ nba.setImage (((mRun nba σs dec (mInit nba σ) w n).comps i).leftUnion p) (w n) := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hpd := hp_reduced
    rw [MComponent.reducedSucc] at hpd
    exact absurd (h_img_sub h_img_pos) hpd.2
  refine ⟨pos, p, hidx, hpos, hp_le, ?_⟩
  by_cases hacc : u (n + 1) ∈ nba.accept
  · exact Or.inl ⟨hp_reduced, hacc⟩
  · exact Or.inr ⟨hp_reduced, hacc⟩


set_option maxHeartbeats 2000000 in
-- Large `mPruneOf`/`finalComp` terms; elaboration needs more heartbeats.
/-- **Death lemma (modular `kcutLast_lt_of_merged_survivor_rank_lt`):** if a
    pruned survivor slot `n` has rank `< k` (with `k ≤ mK`) and ranks are dense
    below `k`, then the `finalComp` profile at `n`'s merged group has `k`-cut
    last `< k`. -/
lemma mRun_death_survivor (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ mK nba s x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (n : ℕ) (hn : n < (mPruneOf nba s x dec i).slice.length)
    (hrk : ((mPruneOf nba s x dec i).slice[n]'hn).r < k) :
    kcutLast k (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
      (⟨(σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
            (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩)) < k := by
  classical
  set σm := σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm with hσm
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨σm.grp ⟨n, hn⟩, by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)⟩ with hg
  have hgtop : (g : ℕ) < σm.grpMax + 1 := by
    rw [hg]; exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)
  have hmerged : (mergedEntry (mPruneOf nba s x dec i).slice σm ⟨(g : ℕ), hgtop⟩).r
      = ((mPruneOf nba s x dec i).slice[n]'hn).r := by
    have h := mergedEntry_rank_of_lt_k σm (sl := ⟨n, hn⟩)
      (v := ((mPruneOf nba s x dec i).slice[n]'hn).r) rfl (hrk.trans_le hk)
    simpa only [hg, Fin.val_mk] using h
  have hget : (mergedSlices nba s x dec σs i).get g
      = (mergedSlices nba s x dec σs i).get ⟨(g : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]; exact hgtop⟩ := by
    congr 1
  have hrankval : ((finalComp nba s x dec σs i).rank g).val
      = ((mPruneOf nba s x dec i).slice[n]'hn).r := by
    rw [finalComp_rank_val, hget,
      mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop⟩, hmerged]
    exact rankShift_allRanks_eq_of_density nba s x dec σs (fun v hv => hdense v (lt_trans hv hrk))
  exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt g (by rw [hrankval]; exact hrk)


set_option maxHeartbeats 3000000 in
-- Large `mRun`/`finalComp` terms; elaboration needs more heartbeats.
/-- **k-never-red survivor floor (modular `k_never_red_survivor_gt`):** for a
    step entry `e_star` containing the run successor `u (i+1)`, every pruned
    survivor of `e_star`'s set has rank `> k` (given Step-3/4 at `i+1`, `k ≤ mK`,
    density below `k`, and `k` absent from the slice). -/
lemma mRun_k_never_red_survivor_gt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k : ℕ)
    (hk : k ≤ mK nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec σs)
    (h34 : k ≤ kcutLast k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (i + 1)))
    (h_not_mem : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice.map
      (·.r))
    (e_star : PreEntry Q) (h_rho_star : u (i + 1) ∈ e_star.s) :
    ∀ e' ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice,
      e'.s = e_star.s → k < e'.r := by
  intro e' he' hs'
  have hne : e'.r ≠ k := fun hr => h_not_mem (List.mem_map.mpr ⟨e', he', hr⟩)
  rcases Nat.lt_or_ge e'.r k with hlt | hge
  · exfalso
    obtain ⟨n, hn, hn_eq⟩ := List.mem_iff_getElem.mp he'
    have hm : 0 < (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e', he'⟩
    have h_rho_n : u (i + 1)
        ∈ ((mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice[n]'hn).s := by
      rw [hn_eq, hs']; exact h_rho_star
    have hrk : (((mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice[n]'hn).r)
        < k := by
      rw [hn_eq]; exact hlt
    have hdeath := mRun_death_survivor nba σ σs dec
      (mRun nba σs dec (mInit nba σ) w i) (w i) i hk hdense hm n hn hrk
    set gfin : Fin (finalComp nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec σs i).arity :=
      ⟨(σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice
          (mK nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec)
          (mGreen nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice
            (mK nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec)
            (mGreen nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalComp_arity_eq_grpMax nba _ _ dec σs i hm]; omega⟩ with hgfin
    have hdeath' : kcutLast k
        (RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec σs i).toRankTuple
          gfin) < k := hdeath
    -- profileAtGlobal (i+1) = the profile at g(n)
    set σm := σs.choose (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice
      (mK nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec)
      (mGreen nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec) hm with hσm
    have hgtop : (σm.grp ⟨n, hn⟩) < σm.grpMax + 1 := Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)
    have hq_me : u (i + 1) ∈ (mergedEntry
        (mPruneOf nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec i).slice σm
        ⟨σm.grp ⟨n, hn⟩, hgtop⟩).s := by
      rw [mem_mergedEntry_s]; exact ⟨⟨n, hn⟩, rfl, h_rho_n⟩
    have hq_fin : u (i + 1) ∈
        (finalComp nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec σs i).sets
        ⟨σm.grp ⟨n, hn⟩, by rw [finalComp_arity_eq_grpMax nba _ _ dec σs i hm]; exact hgtop⟩ :=
      finalComp_sets_mergedEntry nba σ σs dec (mRun nba σs dec (mInit nba σ) w i) (w i) i hm
        ⟨σm.grp ⟨n, hn⟩, hgtop⟩ hq_me
    obtain ⟨h', heq'⟩ := profileAtGlobal_succ_eq nba σ σs dec w u i hstart hrun hprt i
    have hprof : profileAtGlobal nba σ σs dec w u i hstart hrun hprt (i + 1)
        = RankTuple.rankProfile
          (finalComp nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec σs i).toRankTuple
          gfin := by
      rw [heq']
      exact RankTuple.rankProfileOf_eq_of_mem
        (c := (finalComp nba (mRun nba σs dec (mInit nba σ) w i) (w i) dec σs i).toRankTuple)
        (u (i + 1)) h' gfin (by rw [hgfin]; exact hq_fin)
    rw [hprof] at h34
    omega
  · omega


/-- **RC-case rank constraint (modular `k_never_red_rc_rank`):** if the run's
    successor entry `e_star` equals `rightChild p \ Wᵢ` and every pruned survivor
    of `e_star`'s set has rank `> k`, then `k < (s.comps i).rank p`. -/
lemma mRun_k_never_red_rc_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (_σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (h_gt : ∀ e' ∈ (mPruneOf nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (e_k : PreEntry Q) (_h_empty : ¬ e_k.s.Nonempty)
    (j₀ : Fin (s.comps i).arity)
    (hj₀s : e_k.s = (MComponent.rightChild nba (s.comps i) j₀ x
      \ Relocate.Wi σ (mStep nba s x).comps i))
    (hj₀r : e_k.r = ((s.comps i).rank j₀ : ℕ))
    (hr_k : e_k.r = k) (p : Fin (s.comps i).arity) :
    e_star.s = (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i) → k < ((s.comps i).rank p : ℕ) := by
  intro hq
  have hne_RC : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty := by rw [← hq]; exact hne_star
  by_contra hge
  rcases Nat.lt_or_ge ((s.comps i).rank p : ℕ) k with hlt | hge2
  · obtain ⟨e', he'mem, he's, he'r⟩ :=
      mPruneOf_rc_survivor_rank nba s x dec i k kdom p hlt hne_RC
    have hgt := h_gt e' he'mem (he's.trans hq.symm)
    rw [he'r] at hgt
    omega
  · have hrp : ((s.comps i).rank p : ℕ) = k :=
      le_antisymm (Nat.le_of_not_lt hge) hge2
    have hp_j0 : p = j₀ := (s.comps i).rank_injective
      (Fin.ext (by rw [hrp]; exact (hj₀r.symm.trans hr_k).symm))
    rw [hp_j0] at hq
    rw [hq, ← hj₀s] at hne_star
    exact _h_empty hne_star


/-- **Absorber contradiction (generic `PreSlice` port of `k_never_red_absorb`):**
    if `e_star` (slot `nE`, nonempty) precedes the empty entry `e_k` (slot `nK`,
    rank `k`) and all entries strictly between are empty, then a `prune`
    survivor of `e_star`'s set has rank `≤ k`, contradicting the floor `h_gt`. -/
lemma k_never_red_absorb_ps
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (ps : PreSlice Q) (k : ℕ) (e_star e_k : PreEntry Q)
    (hne_star : e_star.s.Nonempty) (h_empty : ¬ e_k.s.Nonempty) (hr_k : e_k.r = k)
    (h_gt : ∀ e' ∈ (prune ps).slice, e'.s = e_star.s → k < e'.r)
    (nE nK : ℕ) (hnE : nE < ps.length) (hnK : nK < ps.length) (hlt : nE < nK)
    (hgetE : ps[nE]'hnE = e_star) (hgetK : ps[nK]'hnK = e_k)
    (hbetween : ∀ m, nE < m → m < nK → ∀ hm : m < ps.length,
      ¬ (ps[m]'hm).s.Nonempty) :
    False := by
  obtain ⟨s', hs_mem, hs_set, hs_r⟩ :=
    prune_survivor_le_of_empty_between ps nE nK hnE hnK hlt
      (by rw [hgetE]; exact hne_star) (by rw [hgetK]; exact h_empty) hbetween
  have h_slice : (prune ps).slice
      = (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse := by
    simp only [prune]
  have hs_prune : s' ∈ (prune ps).slice := by
    rw [h_slice]; exact List.mem_reverse.mpr hs_mem
  have hgt := h_gt s' hs_prune (by rw [hs_set, hgetE])
  have hrk : s'.r ≤ k := by rw [hgetK, hr_k] at hs_r; exact hs_r
  omega

end LeanNbadet.Determinize
