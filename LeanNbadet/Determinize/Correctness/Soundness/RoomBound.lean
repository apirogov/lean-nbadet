/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Soundness.ProfileMono

/-!
# Soundness step 3: the room bound (det:1508–1516)

## Contents
- `arity_doubles_of_red_emptyσ`, `red_ne_empty_ioσ`.
- The bounded-minimum argument (`exists_smallest_io_of_bounded`) and
  `exists_domRank_kσ`.
- `active_below_k_finiteσ`, `frozen_of_arity_geσ`.
-/

@[expose] public section

namespace LeanNbadet.Determinize.Soundness

open Set Cslib Automata Determinize
variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **The σ arity-doubling under `red = ∅` (the σ mirror of
    `arity_doubles_of_red_empty`, valid DESPITE the coalescing merge):**
    with every step-rank surviving (`red = ∅`) and the step ranks pairwise
    distinct, the rank counting forces every step entry to be non-empty and
    unconsolidated, so no rank is recorded at an empty — `A = ∅` and
    `domRank` is the default `2|Q|+1`.  Every pruned rank is a step rank,
    hence `< poolSize + arity ≤ 2|Q| < 2|Q|+1 = domRank`, so the merge spec's
    C1 makes every group a singleton and the merge is trivial:
    `arity_{i+1} = grpMax + 1 = |prune.slice| = 2·arity_i`. -/
lemma arity_doubles_of_red_emptyσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (_hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (i : ℕ) (hi1 : 1 ≤ i)
    (hred : (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).red = ∅) :
    (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity =
      2 * (macroStateSeqσ nba σs ms0 w htrans i).comp.arity := by
  classical
  set ms_i := macroStateSeqσ nba σs ms0 w htrans i with hms_i
  set ps := step nba ms_i.comp (w i) with hps
  -- the rank counting: every step rank survives, so |prune.slice| = |ps|
  have hnodup : (ps.map (·.r)).Nodup := step_ranks_nodup_gen nba ms_i.comp (w i)
  have h_len0 : (prune ps).slice.length = ps.length :=
    slice_length_eq_of_red_empty ps hnodup hred
  have h_len : (prune ps).slice.length = 2 * ms_i.comp.arity := by
    rw [h_len0]; exact step_length nba ms_i.comp (w i)
  -- every step entry is non-empty (the filter keeps everything)
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have h1 : ((ps.filter (fun e : PreEntry Q => e.s.Nonempty)).map (·.s)).length
      = ps.length := by
    rw [← hmap, List.length_map]
    exact h_len0
  have h2 : (ps.filter (fun e : PreEntry Q => e.s.Nonempty)).length = ps.length := by
    have h2a : ((ps.filter (fun e : PreEntry Q => e.s.Nonempty)).map
        (fun e : PreEntry Q => e.s)).length
        = (ps.filter (fun e : PreEntry Q => e.s.Nonempty)).length := by
      simp
    omega
  have hsub : (ps.filter (fun e : PreEntry Q => e.s.Nonempty)).Sublist ps :=
    List.filter_sublist
  have hfilteq : ps.filter (fun e : PreEntry Q => e.s.Nonempty) = ps :=
    List.Sublist.eq_of_length hsub h2
  have hall : ∀ e ∈ ps, e.s.Nonempty := by
    intro e he
    rw [← hfilteq] at he
    exact decide_eq_true_iff.mp (List.mem_filter.mp he).2
  -- the walk records nothing at an empty (there are none)
  have hwalk : ∀ (l : PreSlice Q) (held : Option (PreEntry Q)) (tr : List ℕ)
      (acc : PruneWalkResult Q), (∀ e ∈ l, e.s.Nonempty) →
      (pruneWalk l held tr acc).ranksAtEmpty = acc.ranksAtEmpty := by
    intro l
    induction l with
    | nil =>
      intro held tr acc _
      simp only [pruneWalk]
      cases held with
      | none => rfl
      | some e => rfl
    | cons hd tl ih =>
      intro held tr acc h
      have hhd : hd.s.Nonempty := h hd List.mem_cons_self
      simp only [pruneWalk, ite_eq_left hhd]
      cases held with
      | none =>
        exact ih (some hd) []
          { acc with imgAlphaHat := hd.r :: acc.imgAlphaHat }
          (fun e he => h e (List.mem_cons_of_mem _ he))
      | some h0 =>
        exact ih (some hd) []
          { acc with sliceRev := ⟨h0.s, (h0.r :: tr).minD h0.r⟩ :: acc.sliceRev,
                     imgAlphaHat := hd.r :: acc.imgAlphaHat }
          (fun e he => h e (List.mem_cons_of_mem _ he))
  have hrae : (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty = [] :=
    hwalk ps none [] ⟨[], [], []⟩ hall
  -- A = ∅ and domRank is the default
  have hne : 0 < (prune ps).slice.length := by
    rw [h_len]
    have := ms_i.comp.arity_pos
    omega
  have hdom : (prune ps).domRank = 2 * Fintype.card Q + 1 := by
    simp only [prune]
    set w0 := pruneWalk ps none [] ⟨[], [], []⟩ with hw0
    have hG : (w0.sliceRev.reverse.map (·.r)).filter (· ∈ w0.ranksAtEmpty) = [] := by
      rw [hrae]
      simp
    have hR : w0.imgAlphaHat.filter
        (· ∉ (w0.sliceRev.reverse.map (·.r))) = [] := by
      by_contra hneR
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil
        (w0.imgAlphaHat.filter (· ∉ (w0.sliceRev.reverse.map (·.r)))) hneR
      have hpair := List.mem_filter.mp hr
      have he1 := hpair.1
      have he2 : r ∉ (prune ps).slice.map (·.r) := decide_eq_true_iff.mp hpair.2
      have hred'' : r ∈ (prune ps).red := (red_iff ps r).mpr ⟨he1, he2⟩
      rw [hred] at hred''
      exact absurd hred'' (Set.notMem_empty _)
    rw [hG, hR]
    rfl
  -- every pruned rank is a step rank < poolSize + arity ≤ 2|Q| < domRank
  have hpool_le : ms_i.poolSize ≤ Fintype.card Q :=
    macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i hi1
  have har_le : ms_i.comp.arity ≤ Fintype.card Q := Component.arity_le_card _
  have hlt_dom : ∀ (i' : Fin (prune ps).slice.length),
      ((prune ps).slice[i']'i'.isLt).r < (prune ps).domRank := by
    intro i'
    have hmem : ((prune ps).slice[i']'i'.isLt).r ∈ (prune ps).slice.map (·.r) :=
      List.mem_map.mpr ⟨(prune ps).slice[i']'i'.isLt, List.getElem_mem i'.isLt, rfl⟩
    have htrack := consolidated_rank_tracking ps _ hmem
    rcases htrack with h_rae | ⟨e, he, _, he_r⟩
    · rw [hrae] at h_rae
      exact absurd h_rae List.not_mem_nil
    · have hstep := mem_step_rank_lt nba ms_i.comp (w i) e he
      have h1 : e.r < ms_i.poolSize + ms_i.comp.arity := hstep
      rw [← he_r, hdom]
      omega
  -- the merge spec's groups are all singletons → the merge is trivial
  set SPEC := σs.choose (prune ps).slice (prune ps).domRank (prune ps).green hne with hSPEC
  have hinj : ∀ (a b : Fin (prune ps).slice.length), SPEC.grp a = SPEC.grp b → a = b := by
    intro a b hab
    by_contra hne_ab
    have hsingle := SPEC.lt_k_single a (hlt_dom a) b (by rw [← hab])
    exact hne_ab (Fin.ext hsingle).symm
  have hgm : SPEC.grpMax + 1 = (prune ps).slice.length :=
    SPEC.grpMax_eq_of_injective hinj
  -- the σ-arity is the merged-normalized length
  rw [macroStateSeqσ_succ nba σs ms0 w htrans i]
  change (normalize (mergeSlice (prune (step nba ms_i.comp (w i))).slice
    (σs.choose (prune (step nba ms_i.comp (w i))).slice
      (prune (step nba ms_i.comp (w i))).domRank
      (prune (step nba ms_i.comp (w i))).green hne))).length
    = 2 * ms_i.comp.arity
  rw [normalize_length, mergeSlice_length, hgm, h_len]

/-- **Some rank disappears infinitely often (σ-general):** mirror of
    `red_ne_empty_io` — otherwise `red = ∅` from some point on, the σ-arity
    doubles each step (`arity_doubles_of_red_emptyσ`, from `max d 1` on — the
    σ-doubling needs `1 ≤ i` for the pool bound), contradicting the global
    bound `arity ≤ |Q|`. -/
lemma red_ne_empty_ioσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∀ d, ∃ i ≥ d,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).red ≠ ∅ := by
  intro d
  by_contra hcon
  push Not at hcon
  -- the doubling from max d 1 on
  have hdoub : ∀ i ≥ max d 1,
      (macroStateSeqσ nba σs ms0 w htrans (i + 1)).comp.arity
        = 2 * (macroStateSeqσ nba σs ms0 w htrans i).comp.arity := by
    intro i hi
    exact arity_doubles_of_red_emptyσ nba σs w haccept ms0 hinit htrans i
      (by omega) (hcon i (by omega))
  have hgrow : ∀ t,
      2 ^ t ≤ (macroStateSeqσ nba σs ms0 w htrans (max d 1 + t)).comp.arity := by
    intro t
    induction t with
    | zero =>
      change 1 ≤ (macroStateSeqσ nba σs ms0 w htrans (max d 1 + 0)).comp.arity
      rw [Nat.add_zero]
      exact (macroStateSeqσ nba σs ms0 w htrans (max d 1)).comp.arity_pos
    | succ t ih =>
      have h1 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
      rw [h1]
      calc 2 ^ t * 2
          ≤ (macroStateSeqσ nba σs ms0 w htrans (max d 1 + t)).comp.arity * 2 :=
            Nat.mul_le_mul ih (Nat.le_refl 2)
        _ = 2 * (macroStateSeqσ nba σs ms0 w htrans (max d 1 + t)).comp.arity := by
            rw [mul_comm]
        _ = (macroStateSeqσ nba σs ms0 w htrans ((max d 1 + t) + 1)).comp.arity :=
            (hdoub (max d 1 + t) (by omega)).symm
        _ = (macroStateSeqσ nba σs ms0 w htrans (max d 1 + (t + 1))).comp.arity := by
            rw [show max d 1 + (t + 1) = (max d 1 + t) + 1 from by omega]
  -- Contradiction: arity cannot exceed |Q|, but 2^t eventually does.
  have hpow : Fintype.card Q < 2 ^ (Fintype.card Q) := by
    induction (Fintype.card Q) with
    | zero => decide
    | succ n ih =>
      have h2n : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      rw [h2n]
      omega
  have hbound := hgrow (Fintype.card Q)
  have hcard : (macroStateSeqσ nba σs ms0 w htrans
      (max d 1 + Fintype.card Q)).comp.arity ≤ Fintype.card Q :=
    Component.arity_le_card _
  omega

/-- **Smallest infinitely-occurring value of a bounded sequence** (thesis
    det:1441: `k` is the smallest dominating rank appearing infinitely
    often). From `f i < B ∀i`: pigeonhole gives one value occurring i.o.;
    taking the smallest kills every smaller value eventually. -/
lemma exists_smallest_io_of_bounded (f : ℕ → ℕ) (B : ℕ) (hB : ∀ i, f i < B) :
    ∃ k, (∃ N, ∀ i ≥ N, k ≤ f i) ∧ (∀ d, ∃ i ≥ d, f i = k) := by
  classical
  have h_inf : ∃ v, {i | f i = v}.Infinite := by
    obtain ⟨⟨v, hv⟩, hinf⟩ := Finite.exists_infinite_fiber
      (fun i : ℕ => (⟨f i, hB i⟩ : Fin B))
    refine ⟨v, ?_⟩
    have heq : {i | f i = v} =
        (fun i : ℕ => (⟨f i, hB i⟩ : Fin B)) ⁻¹' {⟨v, hv⟩} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Fin.mk.injEq]
    rw [heq]
    exact Set.infinite_coe_iff.mp hinf
  obtain ⟨v, hv⟩ := h_inf
  set S : Set ℕ := { v | {i | f i = v}.Infinite } with hS
  have hne : S.Nonempty := ⟨v, hv⟩
  set k := sInf S with hk
  have hk_mem : {i | f i = k}.Infinite := Nat.sInf_mem hne
  refine ⟨k, ?_, ?_⟩
  · have hfin_below : ∀ j < k, {i | f i = j}.Finite := by
      intro j hj
      by_contra hn
      have hinf_j : {i | f i = j}.Infinite := Set.not_finite.mp hn
      have hjS : j ∈ S := hinf_j
      have hjk : j < sInf S := hk ▸ hj
      exact Nat.notMem_of_lt_sInf hjk hjS
    have hunion : (⋃ j ∈ Finset.range k, {i | f i = j}).Finite :=
      Set.Finite.biUnion (Set.toFinite _)
        (fun j hj => hfin_below j (Finset.mem_range.mp (Finset.mem_coe.mp hj)))
    obtain ⟨N, hN⟩ := hunion.bddAbove
    refine ⟨N + 1, fun i hi => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmemU : i ∈ (⋃ j ∈ Finset.range k, {i | f i = j}) := by
      rw [Set.mem_iUnion]
      refine ⟨f i, ?_⟩
      rw [Set.mem_iUnion]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
    have : i ≤ N := hN hmemU
    omega
  · intro d
    obtain ⟨i, hi_mem, hi_gt⟩ := hk_mem.exists_gt d
    exact ⟨i, Nat.le_of_lt hi_gt, hi_mem⟩

/-- **The k-extraction (σ-general):** from the bounded dominating-rank
    sequence along the σ-general construction, extract the smallest
    infinitely-occurring value `k` together with (E1) the eventual
    domination and (E2) the infinite hits.  The σ mirror of
    `exists_domRank_k` — the bound is engine-agnostic (`domRank` is bounded
    by `poolSize + arity` on any component, and the σ-pool is bounded by
    `|Q|` from step 1 on). -/
lemma exists_domRank_kσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (_hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length) :
    ∃ k, (∃ N, ∀ i ≥ N,
        k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).domRank) ∧
      (∀ d, ∃ i ≥ d,
        (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
          (w i))).domRank = k) := by
  classical
  have hB : ∀ i,
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).domRank < ms0.poolSize + 2 * Fintype.card Q + 2 := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases domRank_le_poolSize_plus_arity nba
          (macroStateSeqσ nba σs ms0 w htrans 0).comp (w 0) with h | h
      · have hP0 : (macroStateSeqσ nba σs ms0 w htrans 0).poolSize
            = ms0.poolSize := rfl
        have har := Component.arity_le_card
          (macroStateSeqσ nba σs ms0 w htrans 0).comp
        omega
      · omega
    · rcases domRank_le_poolSize_plus_arity nba
          (macroStateSeqσ nba σs ms0 w htrans i).comp (w i) with h | h
      · have hpc := macroStateSeqσ_poolSize_le_card nba σs ms0 w htrans i hi
        have har := Component.arity_le_card
          (macroStateSeqσ nba σs ms0 w htrans i).comp
        omega
      · omega
  exact exists_smallest_io_of_bounded _ _ hB


/-- **Activity form (σ-general):** below the extracted `k`, no rank is
    active eventually — along the σ-general sequence.  Engine-agnostic
    (only `domRank_le_of_green`/`domRank_le_of_red` + the eventual
    domination); the σ mirror of `active_below_k_finite`. -/
lemma active_below_k_finiteσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (w : Cslib.ωSequence Symbol)
    (haccept : ωAcceptor.Accepts nba w)
    (ms0 : MacroStateAt Q)
    (_hinit : (acceptingRun nba w haccept) 0 ∈ ms0.comp.Q_t)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (N : ℕ)
    (hN : ∀ i ≥ N,
      k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).domRank) :
    ∀ i ≥ N, ∀ v < k,
      v ∉ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).green ∧
      v ∉ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).red := by
  intro i hi v hv
  constructor
  · intro hmem
    have hle := domRank_le_of_green
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) v hmem
    have hdom := hN i hi
    omega
  · intro hmem
    have hle := domRank_le_of_red
      (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp (w i)) v hmem
    have hdom := hN i hi
    omega

/-- **Frozen-count reduction (σ-general):** if `k ≤ domRank` and
    `k ≤ arity` at a σ-transition (i ≥ 1), then at least `k` entries of the
    pruned slice have rank `< k`.  The σ mirror of `frozen_of_arity_ge`:
    the rank-occurrence comes from `macroStateSeqσ_rank_density` (the σ
    rank-surjectivity), the survivor extraction and the counting are
    engine-agnostic. -/
lemma frozen_of_arity_geσ (nba : NA.Buchi Q Symbol) [Fintype Q]
    (σs : MergeStrategy Q)
    (ms0 : MacroStateAt Q) (w : Cslib.ωSequence Symbol)
    (htrans : ∀ (i : ℕ) (ms : MacroStateAt Q),
      0 < (normalize (prune (step nba ms.comp (w i))).slice).length)
    (k : ℕ) (i : ℕ) (hi : 1 ≤ i)
    (hdom : k ≤ (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
      (w i))).domRank)
    (har : k ≤ (macroStateSeqσ nba σs ms0 w htrans i).comp.arity) :
    k ≤ List.length (List.filter (fun e => e.r < k)
      (prune (step nba (macroStateSeqσ nba σs ms0 w htrans i).comp
        (w i))).slice) := by
  classical
  set msi := macroStateSeqσ nba σs ms0 w htrans i with hmsi
  set sl := (prune (step nba msi.comp (w i))).slice with hsl
  -- every v < k occurs as the rank of a filter entry
  have hsub : ∀ v < k, v ∈ (sl.filter (fun e => e.r < k)).map (·.r) := by
    intro v hv
    have hv_arity : v < msi.comp.arity := Nat.lt_of_lt_of_le hv har
    obtain ⟨j, hj⟩ := macroStateSeqσ_rank_density nba σs ms0 w htrans i hi v
      hv_arity
    obtain ⟨idx, hidx, _, hr⟩ :=
      rc_survives_position_exact nba msi.comp (w i) k j hdom (by rw [hj]; exact hv)
    have hmem : (sl.get ⟨idx, hidx⟩ : PreEntry Q) ∈ sl := List.getElem_mem hidx
    have hmem' : (sl.get ⟨idx, hidx⟩ : PreEntry Q) ∈ sl.filter (fun e => e.r < k) := by
      refine List.mem_filter.mpr ⟨hmem, ?_⟩
      rw [hr, hj]
      exact decide_eq_true_iff.mpr hv
    exact List.mem_map.mpr ⟨sl.get ⟨idx, hidx⟩, hmem', by rw [hr, hj]⟩
  -- the surviving ranks are pairwise distinct
  have hnodup : ((sl.filter (fun e => e.r < k)).map (·.r)).Nodup := by
    have h1 : (sl.map (·.r)).Nodup := by
      refine prune_ranks_nodup (step nba msi.comp (w i)) ?_
      exact step_ranks_nodup_gen nba msi.comp (w i)
    refine h1.sublist ?_
    exact List.Sublist.map (fun x : PreEntry Q => x.r) List.filter_sublist
  -- the counting: k distinct values ⟹ the filter has ≥ k entries
  have hcard : (Finset.range k).card
      ≤ ((sl.filter (fun e => e.r < k)).map (·.r)).toFinset.card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_range] at hv
    exact List.mem_toFinset.mpr (hsub v hv)
  have hnoduplen : ((sl.filter (fun e => e.r < k)).map (·.r)).toFinset.card
      = ((sl.filter (fun e => e.r < k)).map (·.r)).length :=
    List.toFinset_card_of_nodup hnodup
  have hmaplen : ((sl.filter (fun e => e.r < k)).map (·.r)).length
      = (sl.filter (fun e => e.r < k)).length := List.length_map _
  have hrcard : (Finset.range k).card = k := Finset.card_range k
  omega



end LeanNbadet.Determinize.Soundness
