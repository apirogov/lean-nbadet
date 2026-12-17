/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.RightNoEntry

/-!
# Relocate-aware right-child profile monotonicity

Survivor positions, the merged-slot map of a weakened right child
(`mergedRightChildFinalCompSlot`/`mergedRightChildSlotOrDefault`), and the parent/root rank-profile
monotonicity seams
for
the modular construction at the global rank scale (`rankShift (allRanks)`).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

/-- **Rank bridge:** the rank of `mergedSlices`'s `g0`-th entry is the merged
    group rank `mergedEntry … g0` (via `mergeSlice = List.ofFn`). -/
lemma mergedSlices_rank_eq_mergedEntry (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (g0 : Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1)) :
    ((mergedSlices nba s x dec σs i).get
        ⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]; exact g0.isLt⟩).r
      = (mergedEntry (pruneTuple nba s x dec i).slice
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm) g0).r := by
  have hms := mergedSlices_pos nba s x dec σs i hm
  have hjo : (g0 : ℕ) < (mergeSlice (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    rw [mergeSlice_length]; exact g0.isLt
  rw [List.get_eq_getElem, getElem_congr_coll (i := (g0 : ℕ)) hms]
  exact congrArg PreEntry.r (mergeSlice_getElem
    (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm) g0 hjo)

/-- **Weakened-step survivor position.**  A nonempty entry `e` of tuple `i`'s
    `Wᵢ`-weakened step pre-slice survives in `pruneTuple.slice` at some position
    `a`, with the same set and rank `≤ e.r`.  This is the modular (relocate-
    aware) analogue of `prune_slice_getElem_of_nonempty` with the rank bound,
    used to build the merge-position ψ. -/
lemma pruneTuple_survivor_pos (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (e : PreEntry Q)
    (he : e ∈ ((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)))
    (hne : e.s.Nonempty) :
    ∃ (a : ℕ) (ha : a < (pruneTuple nba s x dec i).slice.length),
      ((pruneTuple nba s x dec i).slice[a]'ha).s = e.s ∧
      ((pruneTuple nba s x dec i).slice[a]'ha).r ≤ e.r := by
  have hmem : e ∈ (((mStep nba s x).comps i).toPreSlice.map
      (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
      ++ [(⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩ : PreEntry Q)]) :=
    List.mem_append_left _ he
  obtain ⟨e', he'mem, he's, he'r⟩ :=
    nonempty_entry_survives_prune_rank_le _ e hmem hne
  rw [← pruneTuple_slice_eq] at he'mem
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp he'mem
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hae]; exact he's
  · rw [hae]; exact he'r

/-! ## Global-dense `hmono_step` (faithful scale: `toRankTuple`, thesis global ranks) -/

namespace MacroState

end MacroState

/-- **Weakened right-child survivor position** (with rank bound): the
    `Wᵢ`-weakened right child of `p`, when nonempty, survives at a concrete
    `pruneTuple` position `a` with the same set and rank `≤ (s.comps i).rank p`.
    This exposes the survivor position (needed to build the merge-position ψ and
    its parent correspondence). -/
lemma rightChild_survivor_pos (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ (a : ℕ) (ha : a < (pruneTuple nba s x dec i).slice.length),
      ((pruneTuple nba s x dec i).slice[a]'ha).s
        = (MComponent.rightChild nba (s.comps i) p x
            \ Relocate.Wi σ (mStep nba s x).comps i) ∧
      ((pruneTuple nba s x dec i).slice[a]'ha).r ≤ ((s.comps i).rank p : ℕ) := by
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
    pruneTuple_survivor_pos nba s x dec i _ heW_mem hne'
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hsa]
    have he0s : e0.s = MComponent.rightChild nba (s.comps i) p x := hsetR
    change (⟨e0.s \ Relocate.Wi σ (mStep nba s x).comps i, e0.r⟩ : PreEntry Q).s
      = (MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i)
    rw [he0s]
  · exact le_trans hsr (le_of_eq hrankR)

/-- **Merged slot of a weakened right child.**  For a source position `p`
    whose `Wᵢ`-weakened right child is nonempty, `mergedRightChildSlot p` is the merge-spec
    group index of the canonical surviving entry of that child, re-typed at the
    merged-group arity.  The object is the merge group containing the surviving
    weakened right-child entry. -/
noncomputable def mergedRightChildSlot (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grpMax + 1) :=
  ⟨(σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
    ⟨(rightChild_survivor_pos nba s x dec i p hne).choose,
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩,
    Nat.lt_succ_of_le
      ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp_le_grpMax _)⟩

/-- The merge-spec group value of `mergedRightChildSlot`. -/
lemma mergedRightChildSlot_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedRightChildSlot nba s x dec σs i p hne : ℕ)
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).grp
        ⟨(rightChild_survivor_pos nba s x dec i p hne).choose,
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose⟩ := rfl

/-- **`mergedEntry` at `mergedRightChildSlot` is the canonical survivor** (below the cut). -/
lemma mergedRightChildSlot_mergedEntry (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    mergedEntry (pruneTuple nba s x dec i).slice
        (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
          (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose))
        (mergedRightChildSlot nba s x dec σs i p hne)
      = (pruneTuple nba s x dec i).slice[(rightChild_survivor_pos nba s x dec i p hne).choose]'
        (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose := by
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose
  have hle := (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose_spec.2
  have hlt : ((pruneTuple nba s x dec i).slice[(rightChild_survivor_pos nba s x dec i p
      hne).choose]'
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose).r < k :=
    lt_of_le_of_lt hle hjk
  rw [mergedRightChildSlot]
  exact mergedEntry_of_lt_k
    (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm)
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

/-- **Slot-map monotonicity (`mergedRightChildSlot_pos_lt`):** for `< k` positions `j₁ < j₂`,
    the merge group of `j₁`'s weakened right child is to the left of `j₂`'s. -/
lemma mergedRightChildSlot_pos_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (j₁ j₂ : Fin (s.comps i).arity) (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (hne₁ : (MComponent.rightChild nba (s.comps i) j₁ x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne₂ : (MComponent.rightChild nba (s.comps i) j₂ x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hr₁ : ((s.comps i).rank j₁ : ℕ) < k) (hr₂ : ((s.comps i).rank j₂ : ℕ) < k) :
    (mergedRightChildSlot nba s x dec σs i j₁ hne₁).val
      < (mergedRightChildSlot nba s x dec σs i j₂ hne₂).val := by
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
  let hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁
  have hle : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨a₁, ha₁⟩
      ≤ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨a₂, ha₂⟩ :=
    mergeSlotOf_le _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ (Nat.le_of_lt hlt)
  have hne_slot : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨a₁, ha₁⟩
      ≠ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨a₂, ha₂⟩ := by
    intro heq
    have hpw' : ((pruneTuple nba s x dec i).slice).Pairwise (fun a b => Disjoint a.s b.s) := by
      rw [show (pruneTuple nba s x dec i).slice = (prune ps).slice from rfl]
      exact prune_slice_pairwise_disjoint ps hpw
    have hne_all : ∀ e ∈ (pruneTuple nba s x dec i).slice, e.s.Nonempty :=
      prune_keeps_nonempty ps
    have hr₁'' : ((pruneTuple nba s x dec i).slice[a₁]'ha₁).r < k :=
      lt_of_le_of_lt hr₁' hr₁
    have hr₂'' : ((pruneTuple nba s x dec i).slice[a₂]'ha₂).r < k :=
      lt_of_le_of_lt hr₂' hr₂
    have hinj := mergeSlotOf_inj_of_lt_k _ hpw' hne_all ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      (lt_of_lt_of_le hr₁'' hk) (lt_of_lt_of_le hr₂'' hk) heq
    have h2 : a₁ = a₂ := hinj
    omega
  have hv₁ : (mergedRightChildSlot nba s x dec σs i j₁ hne₁).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)).grp ⟨a₁, ha₁⟩ :=
    mergedRightChildSlot_val nba s x dec σs i j₁ hne₁
  have h₂eq : σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x
      dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le a₂) ha₂)
      = σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁) :=
    choose_irrel σs (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
      (Nat.lt_of_le_of_lt (Nat.zero_le a₂) ha₂) (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)
  have hv₂ : (mergedRightChildSlot nba s x dec σs i j₂ hne₂).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le a₁) ha₁)).grp ⟨a₂, ha₂⟩ :=
    (mergedRightChildSlot_val nba s x dec σs i j₂ hne₂).trans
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
lemma pruneTuple_rc_survivor_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ)
    (hdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity) (hjk : ((s.comps i).rank p : ℕ) < k)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∃ e' ∈ (pruneTuple nba s x dec i).slice, e'.s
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

/-- **The merged rank at `mergedRightChildSlot p` is EXACTLY `(s.comps i).rank p`** (the modular
    `hmerged_at`): for `(s.comps i).rank p < k ≤ domRank` and nonempty weakened
    right child, `mergedEntry (mergedRightChildSlot p)` is the survivor entry, whose rank is
    exactly `(s.comps i).rank p`. -/
lemma mergedRightChildSlot_mergedEntry_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    (mergedEntry (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose))
      (mergedRightChildSlot nba s x dec σs i p hne)).r = ((s.comps i).rank p : ℕ) := by
  classical
  have hme := mergedRightChildSlot_mergedEntry nba s x dec σs i hk p hne hjk
  obtain ⟨e', he'mem, he's, he'r⟩ := pruneTuple_rc_survivor_rank nba s x dec i k kdom p hjk hne
  have hsp := rightChild_survivor_pos nba s x dec i p hne
  have ha_set : ((pruneTuple nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
      = (MComponent.rightChild nba (s.comps i) p x \ Relocate.Wi σ (mStep nba s x).comps i) :=
    hsp.choose_spec.choose_spec.1
  have hslice_eq : (pruneTuple nba s x dec i).slice
      = (prune ((mReloc nba s x).comps i).toPreSlice).slice := rfl
  have hpw : ((mReloc nba s x).comps i).toPreSlice.Pairwise (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have ha_eq : ((pruneTuple nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose) = e' := by
    obtain ⟨b, hb_len, hb_eq⟩ := List.mem_iff_getElem.mp he'mem
    have hleft : ((pruneTuple nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).s
        = e'.s := ha_set.trans he's.symm
    have hright : ((pruneTuple nba s x dec i).slice[b]'hb_len).s = e'.s := congrArg PreEntry.s hb_eq
    have h : ((prune ((mReloc nba s x).comps i).toPreSlice).slice[hsp.choose]'
        hsp.choose_spec.choose).s
        = ((prune ((mReloc nba s x).comps i).toPreSlice).slice[b]'hb_len).s :=
      hleft.trans hright.symm
    have hinj := prune_slice_set_injective ((mReloc nba s x).comps i).toPreSlice hpw hsp.choose b
      hsp.choose_spec.choose hb_len h
    subst hinj; exact hb_eq
  rw [hme, ha_eq]
  exact he'r

/-- **Inverse of `mergedRightChildSlot_pos_lt`:**
    `mergedRightChildSlot j < mergedRightChildSlot m` implies `j < m`
    (for `< k` positions), by trichotomy. -/
lemma mergedRightChildSlot_lt_of_slot_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (j m : Fin (s.comps i).arity) (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (h : (mergedRightChildSlot nba s x dec σs i j hne_j).val
      < (mergedRightChildSlot nba s x dec σs i m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  by_contra hne_jm
  rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hne_jm) with hmlt | hmeq
  · have := mergedRightChildSlot_pos_lt nba s x dec σs i hk m j hmlt hne_m hne_j hmk hjk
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
lemma pruneTuple_pruned_lt_domRank_origin (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (k : ℕ) (hdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (r : ℕ) (hr_mem : r ∈ (pruneTuple nba s x dec i).slice.map (·.r)) (hrk : r < k) :
    (∃ m : Fin (s.comps i).arity, r = ((s.comps i).rank m : ℕ)) ∨ s.poolSize ≤ r := by
  set ps : PreSlice Q :=
    (((mStep nba s x).comps i).toPreSlice.map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))
      ++ [⟨Relocate.Snew σ (mStep nba s x).comps (nba.setImage s.buffer x) i,
            (mStep nba s x).poolSize + i⟩]) with hps
  have hprune : pruneTuple nba s x dec i = prune ps (dec := dec) := by
    unfold pruneTuple MComponent.mPrune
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
    (hm : 0 < (pruneTuple nba s x dec i).slice.length) :
    (finalComp nba s x dec σs i).arity
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grpMax + 1 := by
  change (mergedSlices nba s x dec σs i).length = _
  rw [mergedSlices_pos nba s x dec σs i hm, mergeSlice_length]

/-- **`mergedRightChildSlot` re-typed into `finalComp` arity** (via `finalComp_arity_eq_grpMax`):
    the final-component slot index of the merge group containing the surviving
    weakened right-child entry of `p`. -/
noncomputable def mergedRightChildFinalCompSlot (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    Fin (finalComp nba s x dec σs i).arity :=
  Fin.cast (finalComp_arity_eq_grpMax nba s x dec σs i
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i p hne).choose_spec.choose)).symm
    (mergedRightChildSlot nba s x dec σs i p hne)

/-- The value of `mergedRightChildFinalCompSlot` is the merge-spec group value of
    `mergedRightChildSlot`. -/
@[simp] lemma mergedRightChildFinalCompSlot_val (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedRightChildFinalCompSlot nba s x dec σs i p hne).val = (mergedRightChildSlot nba s x dec
        σs i p hne).val := rfl

/-- **The merged rank at `mergedRightChildFinalCompSlot p` is EXACTLY `(s.comps i).rank p`** (the
    `finalComp`-typed `hmerged_at`). -/
lemma mergedRightChildFinalCompSlot_mergedEntry_rank (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((mergedSlices nba s x dec σs i).get (mergedRightChildFinalCompSlot nba s x dec σs i p hne)).r
      = ((s.comps i).rank p : ℕ) := by
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mergedRightChildSlot nba s x dec σs i p hne with hg0
  have hgetidx : (mergedRightChildFinalCompSlot nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length)
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mergedRightChildFinalCompSlot_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  exact mergedRightChildSlot_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk

/-- **`mergedRightChildFinalCompSlot` rank `≤` old rank:** the `finalComp` global rank at
    `mergedRightChildFinalCompSlot p` is
    `≤ (s.comps i).rank p` (the `h_rank_le` input for the chain lemma). -/
lemma mergedRightChildFinalCompSlot_rank_le (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank p : ℕ) < k) :
    ((finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  rw [finalComp_rank_val,
    mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom p hne hjk]
  exact rankShift_allRanks_le nba s x dec σs _

/-- **`mergedRightChildFinalCompSlot` slot monotonicity** (`j < q` ⟹ `mergedRightChildFinalCompSlot
    j < mergedRightChildFinalCompSlot q`). -/
lemma mergedRightChildFinalCompSlot_pos_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (j q : Fin (s.comps i).arity) (hjq : (j : ℕ) < (q : ℕ))
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne_q : (MComponent.rightChild nba (s.comps i) q x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hjk : ((s.comps i).rank j : ℕ) < k) (hqk : ((s.comps i).rank q : ℕ) < k) :
    (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val
      < (mergedRightChildFinalCompSlot nba s x dec σs i q hne_q).val := by
  rw [mergedRightChildFinalCompSlot_val, mergedRightChildFinalCompSlot_val]
  exact mergedRightChildSlot_pos_lt nba s x dec σs i hk j q hjq hne_j hne_q hjk hqk

/-- **Inverse `mergedRightChildFinalCompSlot` monotonicity:** `mergedRightChildFinalCompSlot j <
    mergedRightChildFinalCompSlot m` implies `j < m`. -/
lemma mergedRightChildFinalCompSlot_lt_of_slot_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (j m : Fin (s.comps i).arity) (hjk : ((s.comps i).rank j : ℕ) < k)
    (hmk : ((s.comps i).rank m : ℕ) < k)
    (hne_j : (MComponent.rightChild nba (s.comps i) j x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hne_m : (MComponent.rightChild nba (s.comps i) m x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (h : (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val
      < (mergedRightChildFinalCompSlot nba s x dec σs i m hne_m).val) :
    (j : ℕ) < (m : ℕ) := by
  rw [mergedRightChildFinalCompSlot_val, mergedRightChildFinalCompSlot_val] at h
  exact mergedRightChildSlot_lt_of_slot_lt nba s x dec σs i hk j m hjk hmk hne_j hne_m h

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

/-- **Total `mergedRightChildFinalCompSlot` with a default.**  Unlike
    `mergedRightChildFinalCompSlot` (which needs a proof
    that the weakened right child is nonempty), this is defined for *every*
    position by falling back to `dflt` when the weakened right child is empty.
    On nonempty positions it agrees with `mergedRightChildFinalCompSlot`
    (`mergedRightChildSlotOrDefault_of_nonempty`),
    so
    it can serve as a total slot map for `cross_component_profileLEk_chain`
    while the rank-`<k` nonemptiness is discharged via
    `nonempty_of_rank_lt_domRank`. -/
noncomputable def mergedRightChildSlotOrDefault (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity) : Fin (finalComp nba s x dec σs i).arity :=
  if h : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty
  then mergedRightChildFinalCompSlot nba s x dec σs i p h else dflt

/-- `mergedRightChildSlotOrDefault` agrees with `mergedRightChildFinalCompSlot` on nonempty weakened
    right children. -/
lemma mergedRightChildSlotOrDefault_of_nonempty (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p : Fin (s.comps i).arity)
    (h : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    mergedRightChildSlotOrDefault nba s x dec σs i dflt p = mergedRightChildFinalCompSlot nba s x
        dec σs i p h := by
  unfold mergedRightChildSlotOrDefault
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


/-- **Parent of the total `mergedRightChildSlotOrDefault`** (total form of
    `mergedRightChildFinalCompSlot_parent`): for a
    `< k` position `j`, the parent of `mergedRightChildSlotOrDefault j` is the
    `mergedRightChildSlotOrDefault`-image of
    the original parent.  No global nonemptiness hypothesis. -/
lemma mergedRightChildSlotOrDefault_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    {j : Fin (s.comps i).arity} (hjk : ((s.comps i).rank j : ℕ) < k) :
    (finalComp nba s x dec σs i).parent (mergedRightChildSlotOrDefault nba s x dec σs i dflt j)
      = Option.map (mergedRightChildSlotOrDefault nba s x dec σs i dflt) ((s.comps i).parent j) :=
          by
  classical
  have hne_j := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hjk
  have hpsiOr_j : mergedRightChildSlotOrDefault nba s x dec σs i dflt j =
      mergedRightChildFinalCompSlot nba s x dec σs i
      j hne_j :=
    mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt j hne_j
  rw [hpsiOr_j]
  have hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (rightChild_survivor_pos nba s x dec i j hne_j).choose_spec.choose
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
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
        (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)).r = ((s.comps i).rank j : ℕ) :=
    mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom j hne_j hjk
  have hlej : ((finalComp nba s x dec σs i).rank
        (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)).val ≤ ((s.comps i).rank j : ℕ) :=
    mergedRightChildFinalCompSlot_rank_le nba s x dec σs i hk kdom j hne_j hjk
  by_cases hpar : (s.comps i).parent j = none
  · rw [hpar, Option.map_none]
    by_contra hne_parent
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists.mp hne_parent
    have hz'_eq : (finalComp nba s x dec σs i).parent
        (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j) = some z' := hz'.symm
    have h_psi_lt_z : (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val < (z' : ℕ) :=
      RankTuple.parent_right_of (c := (finalComp nba s x dec σs i).toRankTuple) hz'_eq
    have h_rk_z_lt : (finalComp nba s x dec σs i).rank z'
        < (finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)
            :=
      RankTuple.parent_rank_lt (c := (finalComp nba s x dec σs i).toRankTuple) hz'_eq
    have hmerged_z_lt : ((mergedSlices nba s x dec σs i).get z').r
        < ((s.comps i).rank j : ℕ) := by
      have h := (finalComp_rank_lt_iff nba s x dec σs i).mp h_rk_z_lt
      rwa [hmergedj] at h
    have hme_z_lt : (mergedEntry (pruneTuple nba s x dec i).slice σm
        ⟨(z' : ℕ), hgtop z'⟩).r < dominantRank nba s x dec := by
      rw [← hget_me z']; omega
    obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(z' : ℕ), hgtop z'⟩
    have ha_lt_k : ((pruneTuple nba s x dec i).slice[a]'a.isLt).r < k := by
      rw [← ha_eq, ← hget_me z']
      omega
    rcases pruneTuple_pruned_lt_domRank_origin nba s x dec i k kdom
        ((pruneTuple nba s x dec i).slice[a]'a.isLt).r
        (List.mem_map.mpr ⟨(pruneTuple nba s x dec i).slice[a]'a.isLt,
          List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
    · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
      have hne_m := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom m hm_lt_k
      have hz_rank : ((mergedSlices nba s x dec σs i).get z').r
          = ((s.comps i).rank m : ℕ) := by
        rw [hget_me z', ha_eq, hm_rk]
      have hz_eq_m : z' = mergedRightChildFinalCompSlot nba s x dec σs i m hne_m :=
        mergedSlices_get_inj nba s x dec σs i
          (hz_rank.trans (mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom m
              hne_m hm_lt_k).symm)
      have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
        have hlt : (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val
            < (mergedRightChildFinalCompSlot nba s x dec σs i m hne_m).val := by
          rw [← hz_eq_m]; exact h_psi_lt_z
        exact mergedRightChildFinalCompSlot_lt_of_slot_lt nba s x dec σs i hk j m hjk hm_lt_k hne_j
            hne_m hlt
      have hle := RankTuple.parent_none_no_smaller (c := (s.comps i).toRankTuple) hpar h_j_lt_m
      have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
        rw [← hm_rk, ← ha_eq, ← hget_me z']
        exact hmerged_z_lt
      rw [Fin.le_def] at hle
      omega
    · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
      have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
        have h1 : ((pruneTuple nba s x dec i).slice[a]'a.isLt).r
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
    have hpsiOr_q : mergedRightChildSlotOrDefault nba s x dec σs i dflt q =
        mergedRightChildFinalCompSlot nba s x dec σs
        i q hne_q :=
      mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hne_q
    have h_psi_lt : (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val
        < (mergedRightChildFinalCompSlot nba s x dec σs i q hne_q).val :=
      mergedRightChildFinalCompSlot_pos_lt nba s x dec σs i hk j q hj_lt_q hne_j hne_q hjk hq_lt_k
    have h_rk_q_lt_j : (finalComp nba s x dec σs i).rank
        (mergedRightChildFinalCompSlot nba s x dec σs i q hne_q)
        < (finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)
            := by
      rw [finalComp_rank_lt_iff,
        mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom q hne_q hq_lt_k,
        mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom j hne_j hjk]
      exact hq_rk_lt
    have hmin : ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
        (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val < (k' : ℕ) →
        (k' : ℕ) < (mergedRightChildFinalCompSlot nba s x dec σs i q hne_q).val →
        ((finalComp nba s x dec σs i).rank
          (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)).val
          ≤ ((finalComp nba s x dec σs i).rank k').val := by
      intro k' hkj' hkq'
      by_contra hcon
      have hrk' : ((finalComp nba s x dec σs i).rank k').val
          < ((finalComp nba s x dec σs i).rank
            (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)).val := by omega
      have hlt_dense : ((mergedSlices nba s x dec σs i).get k').r
          < ((mergedSlices nba s x dec σs i).get
            (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j)).r :=
        (finalComp_rank_lt_iff nba s x dec σs i).mp (Fin.lt_def.mpr hrk')
      rw [hmergedj] at hlt_dense
      have hme_k_lt : (mergedEntry (pruneTuple nba s x dec i).slice σm
          ⟨(k' : ℕ), hgtop k'⟩).r < dominantRank nba s x dec := by
        rw [← hget_me k']; omega
      obtain ⟨a, _ha_grp, ha_eq⟩ := mergedEntry_rank_mem σm ⟨(k' : ℕ), hgtop k'⟩
      have ha_lt_k : ((pruneTuple nba s x dec i).slice[a]'a.isLt).r < k := by
        rw [← ha_eq, ← hget_me k']; omega
      rcases pruneTuple_pruned_lt_domRank_origin nba s x dec i k kdom
          ((pruneTuple nba s x dec i).slice[a]'a.isLt).r
          (List.mem_map.mpr ⟨(pruneTuple nba s x dec i).slice[a]'a.isLt,
            List.getElem_mem a.isLt, rfl⟩) ha_lt_k with ⟨m, hm_rk⟩ | hfresh
      · have hm_lt_k : ((s.comps i).rank m : ℕ) < k := by rw [← hm_rk]; exact ha_lt_k
        have hne_m := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom m hm_lt_k
        have hk'_rank : ((mergedSlices nba s x dec σs i).get k').r
            = ((s.comps i).rank m : ℕ) := by
          rw [hget_me k', ha_eq, hm_rk]
        have hk'_eq_m : k' = mergedRightChildFinalCompSlot nba s x dec σs i m hne_m :=
          mergedSlices_get_inj nba s x dec σs i
            (hk'_rank.trans (mergedRightChildFinalCompSlot_mergedEntry_rank nba s x dec σs i hk kdom
                m
              hne_m hm_lt_k).symm)
        have h_j_lt_m : (j : ℕ) < (m : ℕ) := by
          have hlt : (mergedRightChildFinalCompSlot nba s x dec σs i j hne_j).val
              < (mergedRightChildFinalCompSlot nba s x dec σs i m hne_m).val := by
            rw [← hk'_eq_m]; exact hkj'
          exact mergedRightChildFinalCompSlot_lt_of_slot_lt nba s x dec σs i hk j m hjk hm_lt_k
              hne_j hne_m hlt
        have h_m_lt_q : (m : ℕ) < (q : ℕ) := by
          have hlt : (mergedRightChildFinalCompSlot nba s x dec σs i m hne_m).val
              < (mergedRightChildFinalCompSlot nba s x dec σs i q hne_q).val := by
            rw [← hk'_eq_m]; exact hkq'
          exact mergedRightChildFinalCompSlot_lt_of_slot_lt nba s x dec σs i hk m q hm_lt_k hq_lt_k
              hne_m hne_q hlt
        have hle := RankTuple.parent_interval (c := (s.comps i).toRankTuple) hpar_eq
          h_j_lt_m h_m_lt_q
        have hlt : ((s.comps i).rank m : ℕ) < ((s.comps i).rank j : ℕ) := by
          rw [← hm_rk, ← ha_eq, ← hget_me k']
          exact hlt_dense
        rw [Fin.le_def] at hle
        omega
      · have hcj : ((s.comps i).rank j : ℕ) < s.poolSize := ((s.comps i).rank j).isLt
        have hlt : ((s.comps i).rank j : ℕ) < ((s.comps i).rank j : ℕ) := by
          have h1 : ((pruneTuple nba s x dec i).slice[a]'a.isLt).r
              < ((s.comps i).rank j : ℕ) := by
            rw [← ha_eq, ← hget_me k']; exact hlt_dense
          omega
        exact absurd hlt (lt_irrefl _)
    rw [RankTuple.parent_eq_some (c := (finalComp nba s x dec σs i).toRankTuple)
      h_psi_lt h_rk_q_lt_j hmin]
    simp only [hpsiOr_q]

/-- **`mergedRightChildFinalCompSlot` rank `≤` old rank, unconditionally** (no `< k` hypothesis):
    the merged rank at `mergedRightChildFinalCompSlot p` is at most the (surviving) old rank
    `(s.comps i).rank p`.  Needed for the `≥ k` seam. -/
lemma mergedRightChildFinalCompSlot_rank_le' (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m)
    (p : Fin (s.comps i).arity)
    (hne : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ((finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i p hne)).val
      ≤ ((s.comps i).rank p : ℕ) := by
  rw [finalComp_rank_val]
  set hsp := rightChild_survivor_pos nba s x dec i p hne with hhsp
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.choose_spec.choose with hhm
  set g0 : Fin ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1) := mergedRightChildSlot nba s x dec σs i p hne with hg0
  have hgetidx : ((mergedRightChildFinalCompSlot nba s x dec σs i p hne
        : Fin (mergedSlices nba s x dec σs i).length))
      = (⟨(g0 : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]
          exact g0.isLt⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
    apply Fin.ext
    rw [mergedRightChildFinalCompSlot_val, hg0]
  rw [hgetidx, mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0, hg0]
  calc rankShift (allRanks nba s x dec σs)
        (mergedEntry (pruneTuple nba s x dec i).slice
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm) (mergedRightChildSlot nba s x dec σs i p hne)).r
      ≤ (mergedEntry (pruneTuple nba s x dec i).slice
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm) (mergedRightChildSlot nba s x dec σs i p hne)).r :=
        rankShift_allRanks_le nba s x dec σs _
    _ ≤ ((pruneTuple nba s x dec i).slice[hsp.choose]'hsp.choose_spec.choose).r :=
        mergedEntry_rank_le_of_grp'
          (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm)
          ⟨hsp.choose, hsp.choose_spec.choose⟩ (mergedRightChildSlot nba s x dec σs i p hne)
          (mergedRightChildSlot_val nba s x dec σs i p hne).symm
    _ ≤ ((s.comps i).rank p : ℕ) := hsp.choose_spec.choose_spec.2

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

/-- **δ-phase strictness (modular):** for `p` with parent `q` of rank `< k`, the
    `mergedRightChildFinalCompSlot` group of `p`'s weakened right child is strictly left of that of
    `q`.
    Mirrors the base `boundary_facts` δ-phase: `lt_k_single` at the `< k` anchor
    `q` forces strictness (no `≥ k` slot injectivity needed). -/
lemma mergedRightChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent (nba : NA.Buchi Q
    Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val := by
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hneQ]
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
  have hanchor : ((pruneTuple nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i q hneQ).choose]'haQ).r < dominantRank nba s x dec := by
    have h1 := (rightChild_survivor_pos nba s x dec i q hneQ).choose_spec.choose_spec.2
    omega
  -- count strictness
  have hcnt_lt : ((ps.take Jp).filter (·.s.Nonempty)).length
      < ((ps.take Jq).filter (·.s.Nonempty)).length :=
    filter_nonempty_position_lt ps Jp Jq hlenP hlenQ (by rw [hJp, hJq]; omega) hneP'
  -- slot strictness
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  have hmono : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s
      x
      dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≤ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    apply mergeSlotOf_le
    change ((rightChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
      ≤ (rightChild_survivor_pos nba s x dec i q hneQ).choose
    omega
  have hne_slot : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba
      s
      x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
      ≠ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    intro heq
    have hsingle := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single
      ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ hanchor
      ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ heq
    have hs : ((rightChild_survivor_pos nba s x dec i p hneP).choose : ℕ)
        = (rightChild_survivor_pos nba s x dec i q hneQ).choose := hsingle
    omega
  have hval : (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ := by
    exact (mergedRightChildFinalCompSlot_val nba s x dec σs i p hneP).trans
      (mergedRightChildSlot_val nba s x dec σs i p hneP)
  have hvalQ : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ := by
    exact (mergedRightChildFinalCompSlot_val nba s x dec σs i q hneQ).trans
      (mergedRightChildSlot_val nba s x dec σs i q hneQ)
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

/-- **ζ-phase window minimality:** for `k'` strictly between the `mergedRightChildFinalCompSlot`
    group of
    `p` and that of its parent `q` (rank `< k`), `c₁.rank u ≤ c₁.rank k'`. -/
lemma mergedRightChildFinalCompSlot_min_window (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (dflt : Fin (finalComp nba s x dec σs i).arity)
    (p q : Fin (s.comps i).arity) (hpar : (s.comps i).parent p = some q)
    (hqk : ((s.comps i).rank q : ℕ) < k)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty) :
    ∀ (k' : Fin (finalComp nba s x dec σs i).arity),
      (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val < (k' : ℕ) →
      (k' : ℕ) < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val →
      ((finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i p
          hneP)).val
        ≤ ((finalComp nba s x dec σs i).rank k').val := by
  intro k' h1 h2
  classical
  have hneQ := rc_weakened_nonempty_of_rank_lt nba s x dec i kdom q hqk
  rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt q hneQ] at h2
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
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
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
  have hu_val : (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec)
        hm).grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mergedRightChildFinalCompSlot_val nba s x dec σs i p hneP).trans
      (mergedRightChildSlot_val nba s x dec σs i p hneP)
  have hwJlen : ((ps.take Jp).filter (·.s.Nonempty)).length
      < (pruneTuple nba s x dec i).slice.length := hcntP ▸ haP
  have hwQlen : ((ps.take Jq).filter (·.s.Nonempty)).length
      < (pruneTuple nba s x dec i).slice.length := hcntQ ▸ haQ
  have hu_cnt : (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      = σm.grp ⟨((ps.take Jp).filter (·.s.Nonempty)).length, hwJlen⟩ := by
    rw [hu_val]
    congr 1
    apply Fin.ext
    exact hcntP
  have hq_val : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
      = σm.grp ⟨((ps.take Jq).filter (·.s.Nonempty)).length, hwQlen⟩ := by
    have hv : (mergedRightChildFinalCompSlot nba s x dec σs i q hneQ).val
        = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x
            dec)
          hm).grp ⟨(rightChild_survivor_pos nba s x dec i q hneQ).choose, haQ⟩ :=
      (mergedRightChildFinalCompSlot_val nba s x dec σs i q hneQ).trans
        (mergedRightChildSlot_val nba s x dec σs i q hneQ)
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
  have hmem : ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      σm.grp i' = (k' : ℕ) → ((s.comps i).rank p : ℕ)
        ≤ ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r := by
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
      ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(k' : ℕ), hk'bound⟩).r :=
    mergedEntry_ge_of_members_ge σm ⟨(k' : ℕ), hk'bound⟩ ((s.comps i).rank p : ℕ) hmem
  have hvu : (mergedEntry (pruneTuple nba s x dec i).slice σm
      ⟨(mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop
          (mergedRightChildFinalCompSlot nba s x dec σs i p hneP)⟩).r
      ≤ ((s.comps i).rank p : ℕ) := by
    calc (mergedEntry (pruneTuple nba s x dec i).slice σm
          ⟨(mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop _⟩).r
        ≤ ((pruneTuple nba s x dec i).slice[(rightChild_survivor_pos nba s x dec i p hneP).choose]'
            haP).r :=
          mergedEntry_rank_le_of_grp'
            σm ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
            ⟨(mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop _⟩ hu_val.symm
      _ ≤ ((s.comps i).rank p : ℕ) :=
          (rightChild_survivor_pos nba s x dec i p hneP).choose_spec.choose_spec.2
  rw [finalComp_rank_val, finalComp_rank_val]
  apply rankShift_mono
  rw [hget_me (mergedRightChildFinalCompSlot nba s x dec σs i p hneP), hget_me k']
  exact le_trans hvu hM1

/-- **Rank floor (`≥k`):** for `c.rank p ≥ k`, the `finalComp` rank of the
    `mergedRightChildFinalCompSlot` group of `p` is `≥ k` (given global density below `k`).
    Survivor
    floor via `consolidated_green_floor`; multi-entry groups have all members
    `≥ dominantRank ≥ k` by `lt_k_single`; then `rankShift_allRanks_ge_of_ge`. -/
lemma mergedRightChildFinalCompSlot_rank_ge (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
    (kdom : k ≤ (prune ((mReloc nba s x).comps i).toPreSlice).domRank)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    k ≤ ((finalComp nba s x dec σs i).rank (mergedRightChildFinalCompSlot nba s x dec σs i p
        hneP)).val := by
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
  have hpr_ge_k : k ≤ ((pruneTuple nba s x dec i).slice[
      (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP).r := by
    by_cases hcons : ((pruneTuple nba s x dec i).slice[
        (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP).r
        = ((s.comps i).rank p : ℕ)
    · rw [hcons]; exact hge
    · have hdom := consolidated_green_floor ps
        ⟨MComponent.rightChild nba (s.comps i) p x
          \ Relocate.Wi σ (mStep nba s x).comps i, ((s.comps i).rank p : ℕ)⟩
        he_mem hneP huniq
        ((pruneTuple nba s x dec i).slice[
          (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP)
        (List.getElem_mem haP) haP_s hcons
      omega
  -- merge spec + get bridge
  set hm : 0 < (pruneTuple nba s x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) haP with hhm
  set σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
    with hσm
  have hgtop : ∀ (g : Fin (finalComp nba s x dec σs i).arity), (g : ℕ) < σm.grpMax + 1 := by
    intro g
    rw [← finalComp_arity_eq_grpMax nba s x dec σs i hm]
    exact g.isLt
  have hget_me : ∀ (g : Fin (finalComp nba s x dec σs i).arity),
      ((mergedSlices nba s x dec σs i).get g).r
        = (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop g⟩).r := by
    intro g
    have hg_eq : (g : Fin (mergedSlices nba s x dec σs i).length)
        = (⟨(g : ℕ), by
              have hms := mergedSlices_pos nba s x dec σs i hm
              rw [hms, mergeSlice_length]
              exact hgtop g⟩ : Fin (mergedSlices nba s x dec σs i).length) := by
      apply Fin.ext; rfl
    rw [hg_eq]
    exact mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop g⟩
  have hu_val : (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      = σm.grp ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩ :=
    (mergedRightChildFinalCompSlot_val nba s x dec σs i p hneP).trans
      (mergedRightChildSlot_val nba s x dec σs i p hneP)
  -- every member of u's group has rank ≥ k
  have hmem : ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      σm.grp i' = (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val →
      k ≤ ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r := by
    intro i' hi'
    by_cases hlt : ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r < dominantRank nba s x dec
    · have hsingle := σm.lt_k_single i' hlt
        ⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
        (by rw [hu_val.symm]; exact hi'.symm)
      have hEq : i' = (⟨(rightChild_survivor_pos nba s x dec i p hneP).choose, haP⟩
          : Fin (pruneTuple nba s x dec i).slice.length) := Fin.ext hsingle.symm
      rw [show ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r
          = ((pruneTuple nba s x dec i).slice[
            (rightChild_survivor_pos nba s x dec i p hneP).choose]'haP).r from by
        rw [hEq]
        rfl]
      exact hpr_ge_k
    · omega
  have hM1 : k ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm
      ⟨(mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop
          (mergedRightChildFinalCompSlot nba s x dec σs i p hneP)⟩).r :=
    mergedEntry_ge_of_members_ge σm
      ⟨(mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val, hgtop _⟩ k hmem
  rw [finalComp_rank_val, hget_me (mergedRightChildFinalCompSlot nba s x dec σs i p hneP)]
  exact rankShift_allRanks_ge_of_ge nba s x dec σs hdense hM1

/-- **Right-child `≥k` seam, `parent < k` branch:** for `c.rank p ≥ k` with parent
    `q` of rank `< k`, `profileLEk k (rankProfile finalComp (mergedRightChildFinalCompSlot p))
    (rankProfile c p)`.  Assembles the generic seam lemma with `hu_lt`
    (`mergedRightChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent`), `hmin_window`
    (`mergedRightChildFinalCompSlot_min_window`), the
    floor `hge₁` (`mergedRightChildFinalCompSlot_rank_ge`), `hψ_rank`
    (`mergedRightChildFinalCompSlot_rank_le'`), and
    `hψ_parent` (`mergedRightChildSlotOrDefault_parent`). -/
theorem mergedRightChildFinalCompSlot_profileLEk_ge_parent (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ} (hk : k ≤ dominantRank nba s x dec)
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
        (mergedRightChildFinalCompSlot nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) := by
  have hψ_rank : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ((finalComp nba s x dec σs i).rank (mergedRightChildSlotOrDefault nba s x dec σs i dflt
          j)).val
        ≤ ((s.comps i).rank j : ℕ) := by
    intro j hj
    rw [mergedRightChildSlotOrDefault_of_nonempty nba s x dec σs i dflt j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)]
    exact mergedRightChildFinalCompSlot_rank_le' nba s x dec σs i j
      (rc_weakened_nonempty_of_rank_lt nba s x dec i kdom j hj)
  have hψ_parent : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      (finalComp nba s x dec σs i).parent (mergedRightChildSlotOrDefault nba s x dec σs i dflt j)
        = Option.map (mergedRightChildSlotOrDefault nba s x dec σs i dflt) ((s.comps i).parent j) :=
    fun j hj => mergedRightChildSlotOrDefault_parent nba s x dec σs i hk kdom dflt hj
  have h_parent_stays : ∀ j : Fin (s.comps i).arity, ((s.comps i).rank j : ℕ) < k →
      ∀ q' : Fin (s.comps i).arity, (s.comps i).parent j = some q' →
      ((s.comps i).rank q' : ℕ) < k := by
    intro j hj q' hq'
    have := RankTuple.parent_rank_lt (c := (s.comps i).toRankTuple) hq'
    rw [Fin.lt_def] at this
    omega
  have hu_lt : (mergedRightChildFinalCompSlot nba s x dec σs i p hneP).val
      < (mergedRightChildSlotOrDefault nba s x dec σs i dflt q).val :=
    mergedRightChildFinalCompSlot_lt_mergedRightChildSlotOrDefault_of_parent nba s x dec σs i hk
        kdom dflt p q hpar hqk
        hneP
  have hmin := mergedRightChildFinalCompSlot_min_window nba s x dec σs i kdom dflt p q hpar hqk hneP
  have hge₁ : k ≤ ((finalComp nba s x dec σs i).rank
      (mergedRightChildFinalCompSlot nba s x dec σs i p hneP)).val :=
    mergedRightChildFinalCompSlot_rank_ge nba s x dec σs i hk kdom hdense p hneP hge
  have hle₁ : ((finalComp nba s x dec σs i).rank
      (mergedRightChildFinalCompSlot nba s x dec σs i p hneP)).val ≤ ((s.comps i).rank p : ℕ) :=
    mergedRightChildFinalCompSlot_rank_le' nba s x dec σs i p hneP
  rw [show RankTuple.rankProfile (s.comps i).toRankTuple p
      = RankTuple.rankProfile (s.comps i).toRankTuple q ++ [((s.comps i).rank p : ℕ)] from
    RankTuple.rankProfile_cons_parent (s.comps i).toRankTuple hpar]
  exact profileLEk_boundary_of_parent_lt_k_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p q
    (mergedRightChildFinalCompSlot nba s x dec σs i p hneP) (mergedRightChildSlotOrDefault nba s x
        dec σs i dflt)
    hψ_rank hψ_parent h_parent_stays hqk hge hge₁ hle₁ hu_lt hmin

/-- **Right-child `≥k` seam, root branch:** if `p` is a rank-tree root and
    `c.rank p ≥ k`, then `profileLEk k (rankProfile finalComp (mergedRightChildFinalCompSlot p))
    (rankProfile c p)`. -/
theorem mergedRightChildFinalCompSlot_profileLEk_ge_root (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (p : Fin (s.comps i).arity)
    (hneP : (MComponent.rightChild nba (s.comps i) p x
      \ Relocate.Wi σ (mStep nba s x).comps i).Nonempty)
    (hpar : (s.comps i).parent p = none)
    (hge : k ≤ ((s.comps i).rank p : ℕ)) :
    profileLEk k
      (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
        (mergedRightChildFinalCompSlot nba s x dec σs i p hneP))
      (RankTuple.rankProfile (s.comps i).toRankTuple p) :=
  profileLEk_root_of_rank_le_rt (s.comps i).toRankTuple
    (finalComp nba s x dec σs i).toRankTuple k p (mergedRightChildFinalCompSlot nba s x dec σs i p
        hneP)
    hpar hge (mergedRightChildFinalCompSlot_rank_le' nba s x dec σs i p hneP)

end LeanNbadet.Determinize
