/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.LineageStep
public import LeanNbadet.Determinize.Correctness.Completeness.E2

/-! # Right-side no-entry on the fixed tuple -/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata Filter

open MacroState

variable {Q Symbol : Type*}

-- The local `letI` below is needed so that `prune` in the reused base lemma uses
-- `ambientDec`; the `haveILetI` linter misclassifies it as proof-irrelevant.
set_option linter.style.haveILetI false

/-- **Access lemma for the relocated pre-slice.**  Positions `n` below the
    step pre-slice length keep their rank; their set is the step set with the
    wrongly-placed part `Wᵢ` removed (`mReloc_toPreSlice`). -/
lemma mReloc_toPreSlice_getElem_lt (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (n : ℕ)
    (hn : n < ((mStep nba s x).comps i).toPreSlice.length)
    (ha : n < ((mReloc nba s x).comps i).toPreSlice.length) :
    ((mReloc nba s x).comps i).toPreSlice[n]'ha =
      (⟨(((mStep nba s x).comps i).toPreSlice[n]'hn).s
          \ Relocate.Wi σ (mStep nba s x).comps i,
        (((mStep nba s x).comps i).toPreSlice[n]'hn).r⟩ : PreEntry Q) := by
  have hlen : ((((mStep nba s x).comps i).toPreSlice).map
      (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
      = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
  have hEq := mReloc_toPreSlice (nba := nba) (σ := σ) (s := s) (x := x) i
  refine (getElem_congr_coll (i := n) hEq).trans ?_
  refine (List.getElem_append_left (h := by rw [hlen]; exact hn)).trans ?_
  exact List.getElem_map _

/-- **The rank-`k` right-child entry in the relocated pre-slice.**  The unique
    pre-position with rank `k` is the right child of the rank-`k` position
    `rIdx`; its set is `rightChild · \ Wᵢ`. -/
lemma mReloc_rightChild_rankK (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (rIdx : Fin ((s.comps i).arity))
    (hrIdx : (((s.comps i).rank rIdx).val) = k) :
    ∃ (a : ℕ) (ha : a < ((mReloc nba s x).comps i).toPreSlice.length),
      a = (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (rIdx, (1 : Fin 2))).val
      ∧ (((mReloc nba s x).comps i).toPreSlice[a]'ha).r = k
      ∧ (((mReloc nba s x).comps i).toPreSlice[a]'ha).s
          = MComponent.rightChild nba (s.comps i) rIdx x
              \ Relocate.Wi σ (mStep nba s x).comps i := by
  classical
  obtain ⟨hp, hrank⟩ := mStep_rightChild_rank nba σ s x i rIdx
  obtain ⟨_, hset⟩ := mStep_rightChild_set nba σ s x i rIdx
  refine ⟨_, ?_, rfl, ?_, ?_⟩
  · rw [mReloc_toPreSlice, List.length_append]
    have hmap : ((((mStep nba s x).comps i).toPreSlice).map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
        = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
    omega
  · rw [mReloc_toPreSlice_getElem_lt nba σ s x i _ hp (by
        rw [mReloc_toPreSlice, List.length_append]
        have hmap : ((((mStep nba s x).comps i).toPreSlice).map
            (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
            = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
        omega)]
    exact hrank.trans hrIdx
  · rw [mReloc_toPreSlice_getElem_lt nba σ s x i _ hp (by
        rw [mReloc_toPreSlice, List.length_append]
        have hmap : ((((mStep nba s x).comps i).toPreSlice).map
            (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
            = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
        omega)]
    exact congrArg (fun t => t \ Relocate.Wi σ (mStep nba s x).comps i) hset

/-- **The left-child entry of the step pre-slice** (companion of
    `mStep_rightChild_set`; accepting reduced successors). -/
lemma mStep_leftChild_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        < ((mStep nba s x).comps i).toPreSlice.length),
      (((mStep nba s x).comps i).toPreSlice[
          (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'h).s
        = MComponent.leftChild nba (s.comps i) j x := by
  let p : Fin ((s.comps i).arity * 2) := finProdFinEquiv (j, (0 : Fin 2))
  have hp : p.val < ((mStep nba s x).comps i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length,
      show ((mStep nba s x).comps i).arity = (s.comps i).arity * 2 from rfl]
    exact p.isLt
  refine ⟨hp, ?_⟩
  rw [toPreSlice_getElem]
  change (s.comps i).stepSet nba x p = MComponent.leftChild nba (s.comps i) j x
  have hsplit : (s.comps i).stepSplit p = (j, (0 : Fin 2)) := by
    simp only [MComponent.stepSplit, p]
    exact Equiv.symm_apply_apply _ _
  simp only [MComponent.stepSet, hsplit]
  simp

/-- **A reduced successor lands in a left- or right-child entry of the
    relocated pre-slice.**  The pre-position is `2j` (left, accepting) or
    `2j+1` (right, non-accepting), and the state survives the `\ Wᵢ` filter
    because it lies in `prt i`. -/
lemma mReloc_child_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity)
    {q : Q} (hqprt : q ∈ σ.prt i)
    (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    (∃ (pE : ℕ) (hpE : pE < ((mReloc nba s x).comps i).toPreSlice.length),
      pE = (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        ∧ q ∈ (((mReloc nba s x).comps i).toPreSlice[pE]'hpE).s)
    ∨ (∃ (pE : ℕ) (hpE : pE < ((mReloc nba s x).comps i).toPreSlice.length),
      pE = (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val
        ∧ q ∈ (((mReloc nba s x).comps i).toPreSlice[pE]'hpE).s) := by
  have hbound : ∀ (u : ℕ), u < ((mStep nba s x).comps i).toPreSlice.length →
      u < ((mReloc nba s x).comps i).toPreSlice.length := by
    intro u hu
    rw [mReloc_toPreSlice, List.length_append]
    have hmap : ((((mStep nba s x).comps i).toPreSlice).map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
        = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
    omega
  by_cases hacc : q ∈ nba.accept
  · obtain ⟨hp, hset⟩ := mStep_leftChild_set nba σ s x i j
    have hpE := hbound _ hp
    refine Or.inl ⟨_, hpE, rfl, ?_⟩
    have hqstep : q ∈ (((mStep nba s x).comps i).toPreSlice[
        (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val]'hp).s := by
      rw [hset]; exact ⟨hq, hacc⟩
    rw [mReloc_toPreSlice_getElem_lt nba σ s x i _ hp hpE]
    exact ⟨hqstep, fun hw => hw.2 hqprt⟩
  · obtain ⟨hp, hset⟩ := mStep_rightChild_set nba σ s x i j
    have hpE := hbound _ hp
    refine Or.inr ⟨_, hpE, rfl, ?_⟩
    have hqstep : q ∈ (((mStep nba s x).comps i).toPreSlice[
        (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val]'hp).s := by
      rw [hset]; exact ⟨hq, hacc⟩
    rw [mReloc_toPreSlice_getElem_lt nba σ s x i _ hp hpE]
    exact ⟨hqstep, fun hw => hw.2 hqprt⟩

/-- **Positional `nextComp_sets_mem`:** if `q` lies in the merged group `g`, it
    lies in the `finalComp` set at position `g`. -/
lemma finalComp_sets_mergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (s : MacroState Q σ) (x : Symbol)
    (i : Fin σ.m) (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (g : Fin ((σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm) g).s) :
    q ∈ (finalComp nba s x dec σs i).sets
      ⟨(g : ℕ), by
        have hms := mergedSlices_pos nba s x dec σs i hm
        rw [show (finalComp nba s x dec σs i).arity
            = (mergedSlices nba s x dec σs i).length from rfl, hms, mergeSlice_length]
        exact g.isLt⟩ := by
  have hms := mergedSlices_pos nba s x dec σs i hm
  have hg : (g : ℕ) < (finalComp nba s x dec σs i).arity := by
    rw [show (finalComp nba s x dec σs i).arity
        = (mergedSlices nba s x dec σs i).length from rfl, hms, mergeSlice_length]
    exact g.isLt
  change q ∈ ((mergedSlices nba s x dec σs i).get ⟨(g : ℕ), hg⟩).s
  rw [List.get_eq_getElem, getElem_congr_coll (i := (g : ℕ)) hms, mergeSlice_getElem]
  exact hq

/-- The modular run state at time `t` (canonical `ambientDec`). -/
noncomputable abbrev mR [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t : ℕ) : MacroState Q σ :=
  mRun nba σs (ambientDec Q) (mInit nba σ) w t

lemma finProdFinEquiv_val_zero {m : ℕ} (j : Fin m) :
    (finProdFinEquiv (m := m) (n := 2) (j, (0 : Fin 2))).val = 2 * (j : ℕ) := by
  simp [finProdFinEquiv]

set_option maxHeartbeats 4000000 in
-- reason: large `mState`/`mSlot`/`mergeSlice` terms; refactor pending.
/-- **Existence of the rank-`r` successor position**: a rank-`r` entry of the
pruned slice yields a `finalComp` position of rank `r`, provided `r ≤ mK`
(the merge threshold) and `r` is frozen (`rankShift … r = r`). -/
lemma finalComp_exists_rank_of_slice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length) {r : ℕ}
    (hk_le : r ≤ mK nba s x dec)
    (hfrozen : rankShift (allRanks nba s x dec σs) r = r)
    (sl : Fin (mPruneOf nba s x dec i).slice.length)
    (hsl : ((mPruneOf nba s x dec i).slice.get sl).r = r) :
    ∃ p : Fin (finalComp nba s x dec σs i).arity,
      ((finalComp nba s x dec σs i).rank p).val = r := by
  classical
  let sp := σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
    (mGreen nba s x dec) hm
  have hsl' : ((mPruneOf nba s x dec i).slice[sl.val]'sl.isLt).r = r := by
    have h := hsl; rw [List.get_eq_getElem] at h; exact h
  have hmerged : (mergedEntry (mPruneOf nba s x dec i).slice sp
      ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩).r = r :=
    mergedEntry_rank_eq_of_member sp hk_le sl hsl'
  have hgK_lt : (sp.grp sl : ℕ) < (finalComp nba s x dec σs i).arity := by
    rw [show (finalComp nba s x dec σs i).arity
        = (mergedSlices nba s x dec σs i).length from rfl,
      mergedSlices_pos nba s x dec σs i hm, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax sl)
  refine ⟨⟨sp.grp sl, hgK_lt⟩, ?_⟩
  have hraw : ((mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r := by
    have hms := mergedSlices_pos nba s x dec σs i hm
    have hget : (mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩
        = mergedEntry (mPruneOf nba s x dec i).slice sp
            ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩ := by
      rw [List.get_of_eq hms, List.get_eq_getElem]
      exact mergeSlice_getElem sp (j := ⟨sp.grp sl, mergeSlotOf_lt_grpMax sp sl⟩)
        (by rw [mergeSlice_length]; exact Nat.lt_succ_of_le (sp.grp_le_grpMax sl))
    rw [hget]; exact hmerged
  change rankShift (allRanks nba s x dec σs)
    ((mergedSlices nba s x dec σs i).get ⟨sp.grp sl, hgK_lt⟩).r = r
  rw [hraw, hfrozen]

/-- **Every current component rank reappears in the next step's relocated
pre-slice.**  Each component slot spawns a right child inheriting its rank
(`mStep_rightChild_rank`), so the rank is present before `prune`.  This is the
"smaller ranks are all still there" pool used to show the important rank is
`≤ poolSize` and renormalization fixes it (thesis: the minimum event rank is
stable). -/
lemma mem_reloc_preSlice_of_comp_rank (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (j : Fin (s.comps i).arity) :
    ((s.comps i).rank j).val
      ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
  classical
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  rw [mReloc_toPreSlice, List.map_append]
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩),
    List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
  change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = ((s.comps i).rank j).val
  rw [List.get_eq_getElem, hrank]

/-- **Existence persists across a step:** if rank `r` is a component rank at
state `s` and `r` is not red at the step (`r ∉ red_i`), then rank `r` is again a
component rank of `finalComp` (the successor component), using `r ≤ mK` and
frozenness.  (The right child inherits the rank `r`; `r ∉ red` keeps it in the
pruned slice.) -/
lemma exists_comp_rank_succ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (mPruneOf nba s x dec i).red)
    (hk_le : r ≤ mK nba s x dec)
    (hfrozen : rankShift (allRanks nba s x dec σs) r = r) :
    ∃ p : Fin (finalComp nba s x dec σs i).arity,
      ((finalComp nba s x dec σs i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  obtain ⟨hstep, hrank⟩ := mStep_rightChild_rank nba σ s x i j
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q)
  have hreloc : r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) := by
    rw [mReloc_toPreSlice, List.map_append]
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨F (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩),
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, ?_⟩
    change (((mStep nba s x).comps i).toPreSlice.get ⟨_, hstep⟩).r = r
    rw [List.get_eq_getElem, hrank, hj]
  have hsl_mem := not_red_mem_slice_of_rank nba σ s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl_mem
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x dec i).slice.length := ⟨sl, hsl_idx⟩
  have hm : 0 < (mPruneOf nba s x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((mPruneOf nba s x dec i).slice.get slF).r = r := by
    change ((mPruneOf nba s x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact finalComp_exists_rank_of_slice nba σ σs dec s x i hm hk_le hfrozen slF hsl_r

lemma finProdFinEquiv_val_one {m : ℕ} (j : Fin m) :
    (finProdFinEquiv (m := m) (n := 2) (j, (1 : Fin 2))).val = 2 * (j : ℕ) + 1 := by
  simp [finProdFinEquiv]; omega

set_option maxHeartbeats 4000000 in
-- reason: large `mState`/`mSlot`/`mergeSlice` terms; refactor pending.
set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `ambientDec` to match `mPruneOf`.
/-- **The successor rank-`k` index is the merge group of the rank-`k` slot.** -/
lemma mRankIdx_eq_grp_kSlot [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ} (i : Fin σ.m)
    (hm : 0 < (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hk_le : k ≤ mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
    (hfrozen : rankShift (allRanks nba (mState nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (kSlot : Fin (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.length)
    (hslot : ((mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice.get kSlot).r = k)
    (hk' : ∃ p : Fin ((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).arity,
      (((mRun nba σs (ambientDec Q) (mInit nba σ) w (t + 1)).comps i).rank p).val = k) :
    ∃ (hg : (σs.choose (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice
          (mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
          (mGreen nba (mState nba σ σs w t) (w t) (ambientDec Q)) hm).grp kSlot
        < (finalComp nba (mState nba σ σs w t) (w t) (ambientDec Q) σs i).arity),
      mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk'
        = ⟨(σs.choose (mPruneOf nba (mState nba σ σs w t) (w t) (ambientDec Q) i).slice
            (mK nba (mState nba σ σs w t) (w t) (ambientDec Q))
            (mGreen nba (mState nba σ σs w t) (w t) (ambientDec Q)) hm).grp kSlot, hg⟩ := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := (ambientDec Q)
  let s : MacroState Q σ := mState nba σ σs w t
  let x : Symbol := w t
  let sp := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hm
  have hslot' : ((mPruneOf nba s x (ambientDec Q) i).slice.get kSlot).r = k := by
    simpa only [s, x] using hslot
  have hk_le' : k ≤ mK nba s x (ambientDec Q) := by simpa only [s, x] using hk_le
  have hfrozen' : rankShift (allRanks nba s x (ambientDec Q) σs) k = k := by
    simpa only [s, x] using hfrozen
  have hgk_rank : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice sp
      ⟨sp.grp kSlot, mergeSlotOf_lt_grpMax sp kSlot⟩).r = k :=
    mergedEntry_rank_eq_of_member sp hk_le' kSlot
      (by have h := hslot'; rw [List.get_eq_getElem] at h; exact h)
  have hgK_lt : (sp.grp kSlot : ℕ) < (finalComp nba s x (ambientDec Q) σs i).arity := by
    rw [show (finalComp nba s x (ambientDec Q) σs i).arity
        = (mergedSlices nba s x (ambientDec Q) σs i).length from rfl,
      mergedSlices_pos nba s x (ambientDec Q) σs i hm, mergeSlice_length]
    exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot)
  have hraw : ((mergedSlices nba s x (ambientDec Q) σs i).get ⟨sp.grp kSlot, hgK_lt⟩).r = k := by
    have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hm
    have hget : (mergedSlices nba s x (ambientDec Q) σs i).get ⟨sp.grp kSlot, hgK_lt⟩
        = mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice sp
            ⟨sp.grp kSlot, mergeSlotOf_lt_grpMax sp kSlot⟩ := by
      rw [List.get_of_eq hms, List.get_eq_getElem]
      exact mergeSlice_getElem sp (j := ⟨sp.grp kSlot, mergeSlotOf_lt_grpMax sp kSlot⟩)
        (by rw [mergeSlice_length]; exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot))
    rw [hget]; exact hgk_rank
  have hrank_g : ((finalComp nba s x (ambientDec Q) σs i).rank ⟨sp.grp kSlot, hgK_lt⟩).val = k := by
    change rankShift (allRanks nba s x (ambientDec Q) σs)
      ((mergedSlices nba s x (ambientDec Q) σs i).get ⟨sp.grp kSlot, hgK_lt⟩).r = k
    rw [hraw, hfrozen']
  refine ⟨hgK_lt, ?_⟩
  apply (finalComp nba s x (ambientDec Q) σs i).rank_injective
  apply Fin.ext
  exact (show ((finalComp nba s x (ambientDec Q) σs i).rank
      (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk')).val = k from by
    simpa only [s, x, mRun_succ, mTransition] using
      mRankIdx_spec nba σ σs (ambientDec Q) w (t + 1) i k hk').trans hrank_g.symm

/-- **The rank-`k` slice entry exists whenever `k` is not red.**  The rank-`k`
right-child pre-entry puts `k` in `imgAlphaHat`; if `k` were also absent from
the slice, `prune` would mark it red. -/
lemma exists_slice_entry_of_nred [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin σ.m) {k : ℕ}
    (hk_t : ∃ p : Fin ((mRun nba σs dec (mInit nba σ) w t).comps i).arity,
      (((mRun nba σs dec (mInit nba σ) w t).comps i).rank p).val = k)
    (hnred : k ∉ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i).red) :
    ∃ e ∈ (mPruneOf nba (mRun nba σs dec (mInit nba σ) w t) (w t) dec i).slice, e.r = k := by
  classical
  let s : MacroState Q σ := mRun nba σs dec (mInit nba σ) w t
  let x : Symbol := w t
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  obtain ⟨rIdx, hrIdx⟩ := hk_t
  obtain ⟨a, ha, -, harank, -⟩ := mReloc_rightChild_rankK nba σ s x i rIdx hrIdx
  have hmem : k ∈ ps.map (·.r) :=
    List.mem_map.mpr ⟨ps[a]'ha, List.getElem_mem ha, harank⟩
  have himg : k ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
    have := imgAlphaHat_mem_of_mem ps (ps[a]'ha) (List.getElem_mem ha)
    rwa [harank] at this
  have hred := hnred
  rw [show (mPruneOf nba s x dec i).red = (prune ps).red from rfl, prune_red,
    Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_iff] at hred
  by_contra hcon
  apply hred
  refine ⟨himg, ?_⟩
  intro hslice
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  exact hcon ⟨e, he, her⟩

set_option maxHeartbeats 4000000 in
-- reason: temporary workaround for the large `mState`/`mSlot` terms; refactor pending.
/-- **Right-side no-entry** (thesis det:1895–1898, fixed tuple): a state reached
from a position strictly right of the rank-`k` position lands strictly right of
the rank-`k` position at the next level. -/
theorem mRightCore [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    {t k : ℕ} (i : Fin σ.m)
    (hk_le : k ≤ mK nba (mR nba σ σs w t) (w t) (ambientDec Q))
    (_hk_pool : k ≤ (mR nba σ σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ mEvents nba (mR nba σ σs w t) (w t) (ambientDec Q))
    (hnred : k ∉ (mPruneOf nba (mR nba σ σs w t) (w t) (ambientDec Q) i).red)
    (hfrozen : rankShift (allRanks nba (mR nba σ σs w t) (w t) (ambientDec Q) σs) k = k)
    (rIdx : Fin ((mR nba σ σs w t).comps i).arity)
    (hrIdx : (((mR nba σ σs w t).comps i).rank rIdx).val = k)
    (j : Fin ((mR nba σ σs w t).comps i).arity)
    (hj : (rIdx : ℕ) < (j : ℕ))
    {q : Q} (hq : q ∈ ((mR nba σ σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin (finalComp nba (mR nba σ σs w t) (w t) (ambientDec Q) σs i).arity)
    (hqj' : q ∈ (finalComp nba (mR nba σ σs w t) (w t) (ambientDec Q) σs i).sets j')
    (hk' : ∃ p : Fin ((mR nba σ σs w (t + 1)).comps i).arity,
      (((mR nba σ σs w (t + 1)).comps i).rank p).val = k) :
    mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk' < j' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := (ambientDec Q)
  let s : MacroState Q σ := mRun nba σs (ambientDec Q) (mInit nba σ) w t
  let x : Symbol := w t
  let ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice
  have hqprt : q ∈ σ.prt i := finalComp_sets_subset_prt nba σ σs s x (ambientDec Q) i j' hqj'
  obtain ⟨a, ha, haeq, harank, -⟩ := mReloc_rightChild_rankK nba σ s x i rIdx hrIdx
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  have huniq : ∀ (u v : ℕ) (hu : u < ps.length) (hv : v < ps.length),
      (ps[u]'hu).r = (ps[v]'hv).r → u = v := by
    intro u v hu hv huv
    have hu' : u < ((mReloc nba s x).comps i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hu
    have hv' : v < ((mReloc nba s x).comps i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hv
    have e1 : (ps[u]'hu).r = (((mReloc nba s x).comps i).rank ⟨u, hu'⟩).val := by
      simp only [ps]
      rw [toPreSlice_getElem]
    have e2 : (ps[v]'hv).r = (((mReloc nba s x).comps i).rank ⟨v, hv'⟩).val := by
      simp only [ps]
      rw [toPreSlice_getElem]
    rw [e1, e2] at huv
    exact congrArg Fin.val (((mReloc nba s x).comps i).rank_injective (Fin.ext huv))
  obtain ⟨e, he, her⟩ := exists_slice_entry_of_nred nba σ σs (ambientDec Q) w t i
    ⟨rIdx, hrIdx⟩ (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  have hk_mem' : k ∈ (mPruneOf nba (mR nba σ σs w t) (w t) (ambientDec Q) i).slice.map
      (·.r) := by simpa only [s, x] using hk_mem
  let kSlot := mSlot nba σ σs (ambientDec Q) w t i k hk_mem'
  have hkSl_lt : (kSlot : ℕ) < (mPruneOf nba s x (ambientDec Q) i).slice.length := by
    simpa only [s, x] using kSlot.isLt
  have hslot : ((mPruneOf nba s x (ambientDec Q) i).slice.get ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using mSlot_spec nba σ σs (ambientDec Q) w t i k hk_mem'
  have hpos : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hkSl_lt
  have hk_le' : k ≤ mK nba s x (ambientDec Q) := by
    simpa only [mR, s, x] using hk_le
  let sp := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hpos
  -- case on which child `q` is in
  have hbound : ∀ u : ℕ, u < ((mStep nba s x).comps i).toPreSlice.length →
      u < ((mReloc nba s x).comps i).toPreSlice.length := by
    intro u hu
    rw [mReloc_toPreSlice, List.length_append]
    have hmap : ((((mStep nba s x).comps i).toPreSlice).map
        (fun e => (⟨e.s \ Relocate.Wi σ (mStep nba s x).comps i, e.r⟩ : PreEntry Q))).length
        = ((mStep nba s x).comps i).toPreSlice.length := List.length_map _
    omega
  have core : ∀ (pE : ℕ) (hpE : pE < ps.length), a < pE →
      q ∈ (ps[pE]'hpE).s → mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk' < j' := by
    intro pE hpE hgt hqE
    -- k-slot is strictly left of q's slot
    have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
      change (kSlot : ℕ) < (mPruneOf nba s x (ambientDec Q) i).slice.length
      exact hkSl_lt
    have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
      change ((mPruneOf nba s x (ambientDec Q) i).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
      exact hslot
    have hcount : (kSlot : ℕ) < ((ps.take pE).filter (·.s.Nonempty)).length :=
      Completeness.kSlot_lt_count_of_right ps hdisj a
        (by simpa only [ps, MComponent.toPreSlice_length] using ha)
        harank huniq (kSlot : ℕ) hkSl_lt' hslot' hpE hgt
    obtain ⟨u, hu, huset, hucount⟩ := prune_slice_getElem_of_nonempty ps pE hpE ⟨q, hqE⟩
    have hklt_u : (kSlot : ℕ) < u := by omega
    have hq_ps : q ∈ ((prune ps).slice[u]'hu).s := by rw [huset]; exact hqE
    have hqmem : q ∈ ((mPruneOf nba s x (ambientDec Q) i).slice[u]'hu).s := by
      simpa only [mPruneOf, MComponent.mPrune, ps, ambientDec] using hq_ps
    have hq' := Completeness.mem_mergedEntry_of_mem (l := ⟨u, hu⟩) sp hqmem
    have hgrp : sp.grp kSlot < sp.grp ⟨u, hu⟩ :=
      Completeness.MergeSpec.grp_lt_of_right sp hk_le' hslot ⟨u, hu⟩ hklt_u
    have hgU_lt : (sp.grp ⟨u, hu⟩ : ℕ) < (finalComp nba s x (ambientDec Q) σs i).arity := by
      rw [show (finalComp nba s x (ambientDec Q) σs i).arity
          = (mergedSlices nba s x (ambientDec Q) σs i).length from rfl,
        mergedSlices_pos nba s x (ambientDec Q) σs i hpos, mergeSlice_length]
      exact Nat.lt_succ_of_le (sp.grp_le_grpMax ⟨u, hu⟩)
    have hq_comp : q ∈ (finalComp nba s x (ambientDec Q) σs i).sets ⟨sp.grp ⟨u, hu⟩, hgU_lt⟩ :=
      finalComp_sets_mergedEntry nba σ σs (ambientDec Q) s x i hpos
        ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hq'
    have hj'_eq : j' = ⟨sp.grp ⟨u, hu⟩, hgU_lt⟩ := by
      by_contra hne
      exact (Set.disjoint_left.mp
        ((finalComp nba s x (ambientDec Q) σs i).disjoint j' _ hne) hqj') hq_comp
    have hgk_rank : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice sp
        ⟨sp.grp kSlot, mergeSlotOf_lt_grpMax sp kSlot⟩).r = k :=
      mergedEntry_rank_eq_of_member sp hk_le' kSlot
        (by have h := hslot; rw [List.get_eq_getElem] at h; exact h)
    have hgK_lt : (sp.grp kSlot : ℕ) < (finalComp nba s x (ambientDec Q) σs i).arity := by
      rw [show (finalComp nba s x (ambientDec Q) σs i).arity
          = (mergedSlices nba s x (ambientDec Q) σs i).length from rfl,
        mergedSlices_pos nba s x (ambientDec Q) σs i hpos, mergeSlice_length]
      exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot)
    have hraw : ((mergedSlices nba s x (ambientDec Q) σs i).get ⟨sp.grp kSlot, hgK_lt⟩).r = k := by
      have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
      have hget : (mergedSlices nba s x (ambientDec Q) σs i).get ⟨sp.grp kSlot, hgK_lt⟩
          = mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice sp
              ⟨sp.grp kSlot, mergeSlotOf_lt_grpMax sp kSlot⟩ := by
        rw [List.get_of_eq hms, List.get_eq_getElem]
        exact mergeSlice_getElem sp (j := ⟨sp.grp kSlot, mergeSlotOf_lt_grpMax sp kSlot⟩)
          (by rw [mergeSlice_length]; exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot))
      rw [hget]; exact hgk_rank
    have hrank_g :
        ((finalComp nba s x (ambientDec Q) σs i).rank ⟨sp.grp kSlot, hgK_lt⟩).val = k := by
      change rankShift (allRanks nba s x (ambientDec Q) σs)
        ((mergedSlices nba s x (ambientDec Q) σs i).get ⟨sp.grp kSlot, hgK_lt⟩).r = k
      rw [hraw, hfrozen]
    have hmr_eq : mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk'
        = ⟨sp.grp kSlot, hgK_lt⟩ := by
      apply (finalComp nba s x (ambientDec Q) σs i).rank_injective
      apply Fin.ext
      exact (show ((finalComp nba s x (ambientDec Q) σs i).rank
          (mRankIdx nba σ σs (ambientDec Q) w (t + 1) i k hk')).val = k from by
        simpa only [s, x, mRun_succ, mTransition] using
          mRankIdx_spec nba σ σs (ambientDec Q) w (t + 1) i k hk').trans hrank_g.symm
    rw [hj'_eq, hmr_eq]
    exact Fin.lt_def.mpr hgrp
  rcases mReloc_child_mem nba σ s x i j hqprt hq with ⟨pE, hpE, hpEeq, hqE⟩
    | ⟨pE, hpE, hpEeq, hqE⟩
  · refine core pE (by simpa only [ps, MComponent.toPreSlice_length] using hpE) ?_ hqE
    have : pE = 2 * (j : ℕ) := by rw [hpEeq, finProdFinEquiv_val_zero]
    have ha2 : a = 2 * (rIdx : ℕ) + 1 := by rw [haeq, finProdFinEquiv_val_one]
    omega
  · refine core pE (by simpa only [ps, MComponent.toPreSlice_length] using hpE) ?_ hqE
    have : pE = 2 * (j : ℕ) + 1 := by rw [hpEeq, finProdFinEquiv_val_one]
    have ha2 : a = 2 * (rIdx : ℕ) + 1 := by rw [haeq, finProdFinEquiv_val_one]
    omega

/-- **Offset covering:** every `q < totalArity` is `offset i + j` for a position
`j` in tuple `i`. -/
lemma offset_cover {s : MacroState Q σ} {q : ℕ} (hq : q < s.totalArity) :
    ∃ (i : Fin σ.m) (j : Fin (s.comps i).arity), s.offset i + (j : ℕ) = q := by
  have aux : ∀ (n : ℕ) (hn : n ≤ σ.m), ∀ q, q < s.offsetNat n hn →
      ∃ (i : Fin σ.m) (_ : (i : ℕ) < n) (j : Fin (s.comps i).arity),
        s.offset i + (j : ℕ) = q := by
    intro n
    induction n with
    | zero =>
      intro hn q hq
      simp only [MacroState.offsetNat_zero] at hq
      exact absurd hq (Nat.not_lt_zero q)
    | succ n ih =>
      intro hn q hq
      rw [MacroState.offsetNat_succ] at hq
      set O := s.offsetNat n (Nat.le_of_succ_le hn) with hO
      set A := (s.comps ⟨n, Nat.lt_of_succ_le hn⟩).arity with hA
      by_cases hqn : q < O
      · obtain ⟨i, hin, j, h⟩ := ih (Nat.le_of_succ_le hn) q (hO ▸ hqn)
        exact ⟨i, Nat.lt_succ_of_lt hin, j, h⟩
      · have hqn' : O ≤ q := not_lt.mp hqn
        have harm : q - O < A := by omega
        refine ⟨⟨n, Nat.lt_of_succ_le hn⟩, Nat.lt_succ_self n, ⟨q - O, harm⟩, ?_⟩
        have hoff : s.offset ⟨n, Nat.lt_of_succ_le hn⟩ = O := by
          rw [MacroState.offset, hO]
        rw [hoff]
        change O + (q - O) = q
        omega
  obtain ⟨i, -, j, h⟩ := aux σ.m le_rfl q (by simpa [MacroState.totalArity] using hq)
  exact ⟨i, j, h⟩

/-- **Every rank below `stepPool + σ.m` occurs in the relocated pre-slice.** Old
component ranks (`< poolSize`), fresh left-child ranks (`< stepPool`), and the
`S_new` ranks (`< stepPool + σ.m`) together cover `0 … stepPool+σ.m-1`. -/
lemma mReloc_preSlice_rank_mem [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {n : ℕ} (hn : 0 < n) {v : ℕ}
    (hv : v < (mState nba σ σs w n).stepPool + σ.m) :
    ∃ i : Fin σ.m, v ∈ ((mReloc nba (mState nba σ σs w n) (w n)).comps i).toPreSlice.map
      (·.r) := by
  classical
  let s := mState nba σ σs w n
  let x := w n
  rcases Nat.lt_or_ge v s.poolSize with hvold | hvnew
  · obtain ⟨i, j, hj⟩ := comps_rank_dense nba σ σs w hn (n := n) hvold
    refine ⟨i, ?_⟩
    have h := mem_reloc_preSlice_of_comp_rank (nba := nba) (σ := σ) s x i j
    rw [hj] at h
    simpa only [s, x] using h
  · have hvq : s.poolSize + (v - s.poolSize) = v := by
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvnew
    rcases Nat.lt_or_ge v s.stepPool with hvfresh | hvsnew
    · obtain ⟨i, j, hoff⟩ := offset_cover (s := s) (q := v - s.poolSize) (by
        rw [Nat.sub_lt_iff_lt_add hvnew]
        have hsp : s.stepPool = s.poolSize + s.totalArity := rfl
        exact Nat.add_comm s.poolSize s.totalArity ▸ (hsp ▸ hvfresh))
      obtain ⟨hpos, hrank⟩ := mStep_leftChild_rank nba σ s x i j
      refine ⟨i, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      left
      have hsr : (((mStep nba s x).comps i).toPreSlice.get
          ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩).r
          = v := by
        rw [List.get_eq_getElem, hrank]
        calc s.poolSize + s.offset i + (j : ℕ)
            = s.poolSize + (s.offset i + (j : ℕ)) := by omega
          _ = s.poolSize + (v - s.poolSize) := by rw [hoff]
          _ = v := hvq
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨_, List.get_mem _
            ⟨(finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val, hpos⟩,
          rfl⟩, ?_⟩
      simpa using hsr
    · have hi : v - s.stepPool < σ.m := by
        rw [Nat.sub_lt_iff_lt_add hvsnew]
        exact Nat.add_comm s.stepPool σ.m ▸ hv
      refine ⟨⟨v - s.stepPool, hi⟩, ?_⟩
      rw [mReloc_toPreSlice, List.map_append, List.mem_append]
      right
      refine List.mem_map.mpr ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      change s.stepPool + (v - s.stepPool) = v
      rw [Nat.add_comm]; exact Nat.sub_add_cancel hvsnew

/-- **Density of `allRanks` below `r` from "no event below `r`"** (the
stabilization argument): if `r ≤ mK` and no rank `< r` is an event, then every
`v < r` is a present global rank.  Unlike `allRanks_dense_below_k` this needs no
`r ≤ poolSize` hypothesis (fresh and `S_new` ranks are covered by
`mReloc_preSlice_rank_mem`). -/
lemma allRanks_dense_below_of_no_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n r : ℕ}
    (hn : 0 < n) (hrB : r < (mState nba σ σs w n).stepPool + σ.m)
    (hk_le : r ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hno : ∀ v < r, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    ∀ v < r, v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs := by
  intro v hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let s : MacroState Q σ := mState nba σ σs w (m + 1)
  let x : Symbol := w (m + 1)
  have hvr : v < s.stepPool + σ.m := lt_trans hv (by simpa only [s] using hrB)
  obtain ⟨i, hmem⟩ := mReloc_preSlice_rank_mem nba σ σs w (n := m + 1) (by omega) (v := v)
    (by simpa only [s, x] using hvr)
  have hvred : v ∉ (mPruneOf nba s x (ambientDec Q) i).red := by
    intro hred
    exact (hno v hv) (Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩))
  have hsl : v ∈ (mPruneOf nba s x (ambientDec Q) i).slice.map (·.r) :=
    not_red_mem_slice_of_rank nba σ s x (ambientDec Q) i hmem hvred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  obtain ⟨sl, hsl_slice, hsl_e⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (mPruneOf nba s x (ambientDec Q) i).slice.length := ⟨sl, hsl_slice⟩
  have hsl_r : ((mPruneOf nba s x (ambientDec Q) i).slice[sl]'hsl_slice).r = v := by
    rw [hsl_e]; exact her
  have hpos : 0 < (mPruneOf nba s x (ambientDec Q) i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨_, he⟩
  let σg := σs.choose (mPruneOf nba s x (ambientDec Q) i).slice (mK nba s x (ambientDec Q))
    (mGreen nba s x (ambientDec Q)) hpos
  have hvk : v < mK nba s x (ambientDec Q) := lt_of_lt_of_le hv (by simpa only [s, x] using hk_le)
  have hmerged : (mergedEntry (mPruneOf nba s x (ambientDec Q) i).slice σg
      ⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩).r = v :=
    mergedEntry_rank_of_lt_k (sl := slF) σg hsl_r hvk
  have hms := mergedSlices_pos nba s x (ambientDec Q) σs i hpos
  have hmm : v ∈ (mergedSlices nba s x (ambientDec Q) σs i).map (·.r) := by
    rw [hms]
    refine List.mem_map.mpr ⟨_, ?_, hmerged⟩
    rw [mergeSlice_eq]
    exact List.mem_ofFn.mpr ⟨⟨σg.grp slF, Nat.lt_succ_of_le (σg.grp_le_grpMax slF)⟩, rfl⟩
  rw [allRanks, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hmm⟩

/-- **The important rank is stabilized:** if `r ≤ mK` and no rank `< r` is an
event, then the global renumbering fixes `r` (`rankShift (allRanks) r = r`). -/
lemma rankShift_allRanks_eq_of_no_events [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (σs : MergeStrategy Q) (w : ωSequence Symbol) {n r : ℕ}
    (hn : 0 < n) (hrB : r < (mState nba σ σs w n).stepPool + σ.m)
    (hk_le : r ≤ mK nba (mState nba σ σs w n) (w n) (ambientDec Q))
    (hno : ∀ v < r, v ∉ mEvents nba (mState nba σ σs w n) (w n) (ambientDec Q)) :
    rankShift (allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) r = r :=
  rankShift_allRanks_eq_of_density nba _ (w n) (ambientDec Q) σs
    (allRanks_dense_below_of_no_events nba σ σs w hn hrB hk_le hno)

end LeanNbadet.Determinize
