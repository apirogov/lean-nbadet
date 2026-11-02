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

end LeanNbadet.Determinize
