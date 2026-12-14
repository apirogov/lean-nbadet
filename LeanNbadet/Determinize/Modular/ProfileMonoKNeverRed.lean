/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.ProfileMonoReloc

/-!
# Shared modular pruning utilities

The micro-lemmas about `mStep`/`mReloc`/`mPruneOf`/`mRed` that are shared by the
arbitrary-start never-red engine (`EngineFrom`) and the language capstone: step
entry shapes, the death/survivor and merged-rank facts, red-slice containment,
the density-to-pool bridge, and the hit-local event lemmas.

The k-never-red engine itself lives in `Modular/EngineFrom.lean`.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata MacroState
open LeanNbadet.Determinize.Soundness

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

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


/-- **`rankShift` drops by one past a missing rank:** if `k < r` and `k` is
    absent from the (nodup) rank list, then `rankShift ranks r ≤ r - 1`
    (the present ranks `< r` inject into `{0,…,r-1} \ {k}`). -/
lemma rankShift_le_pred_of_missing {ranks : List ℕ} {k r : ℕ}
    (hnd : ranks.Nodup) (hklt : k < r) (hkmiss : k ∉ ranks) :
    rankShift ranks r ≤ r - 1 := by
  unfold rankShift
  set l := ranks.filter (fun x => decide (x < r)) with hl
  have hndl : l.Nodup := hnd.filter _
  have hsub : l.toFinset ⊆ (Finset.Iio r).erase k := by
    intro x hx
    rw [List.mem_toFinset, hl, List.mem_filter] at hx
    simp only [decide_eq_true_iff] at hx
    rw [Finset.mem_erase, Finset.mem_Iio]
    exact ⟨fun hxk => hkmiss (hxk ▸ hx.1), hx.2⟩
  rw [← List.toFinset_card_of_nodup hndl]
  calc (ranks.filter (fun x => decide (x < r))).toFinset.card
      ≤ ((Finset.Iio r).erase k).card := Finset.card_le_card hsub
    _ = (Finset.Iio r).card - 1 := Finset.card_erase_of_mem (Finset.mem_Iio.mpr hklt)
    _ = r - 1 := by simp


/-- **Pruned-slice ranks stay in the pre-slice `imgAlphaHat`:** every rank of a
    `prune` survivor is a pre-slice entry's rank or a `ranksAtEmpty` value. -/
lemma prune_slice_rank_mem_imgAlphaHat (ps : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (r : ℕ)
    (hr : r ∈ (prune ps).slice.map (·.r)) :
    r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat := by
  rcases consolidated_rank_tracking ps r hr with hrae | ⟨e, he, _, her⟩
  · exact ranksAtEmpty_mem_imgAlphaHat ps r hrae
  · rw [← her]; exact imgAlphaHat_mem_of_mem ps e he

/-- **Origin of a pruned rank below `poolSize`:** a pruned-slice rank `r` with
    `r < s.poolSize` is an old rank `(s.comps i).rank m`. -/
lemma mPruneOf_pruned_lt_pool_origin (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) (r : ℕ)
    (hr_mem : r ∈ (mPruneOf nba s x dec i).slice.map (·.r)) (hr_pool : r < s.poolSize) :
    ∃ m : Fin (s.comps i).arity, r = ((s.comps i).rank m : ℕ) := by
  set ps : PreSlice Q := ((mReloc nba s x).comps i).toPreSlice with hps
  have hprune : mPruneOf nba s x dec i = prune ps (dec := dec) := by
    unfold mPruneOf MComponent.mPrune
    rw [hps, mReloc_toPreSlice]
  rw [hprune] at hr_mem
  have hhat : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).imgAlphaHat :=
    prune_slice_rank_mem_imgAlphaHat ps r hr_mem
  obtain ⟨e, he_mem, he_r⟩ := imgAlphaHat_rank_of_entry ps r hhat
  rw [hps, mReloc_toPreSlice] at he_mem
  rcases List.mem_append.mp he_mem with hmap | hsingle
  · obtain ⟨e0, he0_mem, he0_eq⟩ := List.mem_map.mp hmap
    have he0_r : e0.r = r := (congrArg PreEntry.r he0_eq).trans he_r
    rcases mStep_preSlice_rank_shape nba s x i e0 he0_mem with hfresh | hold
    · rw [he0_r] at hfresh; omega
    · obtain ⟨m, hm⟩ := hold
      exact ⟨m, he0_r ▸ hm⟩
  · rw [List.mem_singleton] at hsingle
    rw [← he_r, hsingle] at hr_pool
    simp only [mStep, stepPool] at hr_pool
    omega


/-- **Merged-slice ranks are pruned-slice ranks:** a rank in
    `(mergedSlices i).map (·.r)` is a rank of tuple `i`'s pruned slice. -/
lemma mergedSlices_rank_mem_pruned (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mergedSlices nba s x dec σs i).map (·.r)) :
    r ∈ (mPruneOf nba s x dec i).slice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hm : 0 < (mPruneOf nba s x dec i).slice.length := by
    by_contra h0
    have hnil : mergedSlices nba s x dec σs i = [] := by
      unfold mergedSlices; rw [dite_eq_right h0]
    rw [hnil] at he; exact absurd he List.not_mem_nil
  rw [mergedSlices_pos nba s x dec σs i hm, mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨g, rfl⟩ := he
  obtain ⟨m, _, hmr⟩ := mergedEntry_rank_mem
    (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec) (mGreen nba s x dec) hm) g
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, hmr.symm.trans her⟩

/-- **The group member of `z` (modular `res` provenance, step 4σ):** the merged
    group of `z` contains a slice slot `n'` whose pruned rank is `z`'s raw.  This
    `n'` is the ψ-image the slot-order argument tracks. -/
lemma mRun_k_never_red_res_group_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (mPruneOf nba s x dec i).slice.length)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_raw : ((mergedSlices nba s x dec σs i).get z).r < k) :
    ∃ n' : Fin (mPruneOf nba s x dec i).slice.length,
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm).grp n' = (z : ℕ) ∧
      (((mPruneOf nba s x dec i).slice[n']'n'.isLt).r =
        ((mergedSlices nba s x dec σs i).get z).r) ∧
      (((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k) := by
  have hbndz : (z : ℕ) < (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1 := by
    have h1 : (z : ℕ) < (mergedSlices nba s x dec σs i).length := z.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    have h2 := mergeSlice_length (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm)
    omega
  have hbndzM : (z : ℕ) < (mergeSlice (mPruneOf nba s x dec i).slice
      (σs.choose (mPruneOf nba s x dec i).slice (mK nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    have h1 : (z : ℕ) < (mergedSlices nba s x dec σs i).length := z.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    exact h1
  have hkey : ((mergedSlices nba s x dec σs i).get z).r =
      (mergedEntry (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
        (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩).r := by
    have h1 : (mergedSlices nba s x dec σs i).get z =
        (mergeSlice (mPruneOf nba s x dec i).slice (σs.choose (mPruneOf nba s x dec i).slice
          (mK nba s x dec) (mGreen nba s x dec) hm))[(z : ℕ)]'hbndzM :=
      List.getElem_of_eq (mergedSlices_pos nba s x dec σs i hm) _
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem (σs.choose (mPruneOf nba s x dec i).slice
      (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩ hbndzM)
  obtain ⟨n', hn'grp, hn'r⟩ := mergedEntry_rank_mem (σs.choose (mPruneOf nba s x dec i).slice
    (mK nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩
  exact ⟨n', hn'grp, by rw [← hn'r, ← hkey], by rw [← hn'r, ← hkey]; exact hz_raw⟩


/-- **Provenance to a non-empty pre-slice entry (modular `res` step 4aσ):** a
    pruned rank `< k` comes from a non-empty relocated-pre-slice entry `e` (not
    from an emptied rank, which would be green `< k`, contradicting
    `k ≤ domRank`). -/
lemma mRun_k_never_red_res_provenance_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (n' : Fin (mPruneOf nba s x dec i).slice.length)
    (hn'lt : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k) :
    ∃ e ∈ ((mReloc nba s x).comps i).toPreSlice, e.s.Nonempty ∧
      e.r = ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r := by
  have hz_r_mem : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r ∈
      (mPruneOf nba s x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have htrack := consolidated_rank_tracking ((mReloc nba s x).comps i).toPreSlice
    _ hz_r_mem
  rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
  · exfalso
    have h_green : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r ∈
        (mPruneOf nba s x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice _).mpr
        ⟨hz_r_mem, h_rae⟩
    have hdom : (mPruneOf nba s x dec i).domRank ≤
        ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r :=
      domRank_le_of_green ((mReloc nba s x).comps i).toPreSlice _ h_green
    omega
  · exact ⟨e, he_mem, he_ne, he_r⟩


omit [Fintype Q] in
/-- **Relocated-pre-slice entries with the same set have the same rank**
    (modular `step_rank_eq_of_set_eq`): the relocated pre-slice is pairwise
    disjoint (`toPreSlice_pairwise_disjoint`), so a nonempty set determines its
    entry.  This is the `hunique` input of `prune_preserves_low_rank_nonempty`. -/
lemma mReloc_rank_eq_of_set_eq (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (e₀ e' : PreEntry Q) (he₀ : e₀ ∈ ((mReloc nba s x).comps i).toPreSlice)
    (he' : e' ∈ ((mReloc nba s x).comps i).toPreSlice)
    (hs : e'.s = e₀.s) (hne₀ : e₀.s.Nonempty) :
    e'.r = e₀.r := by
  have hpw := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨i', hi', hget'⟩ := List.mem_iff_getElem.mp he'
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp he₀
  have hget'' : List.get (((mReloc nba s x).comps i).toPreSlice) ⟨i', hi'⟩ = e' := by
    rw [List.get_eq_getElem]; exact hget'
  have hget₀' : List.get (((mReloc nba s x).comps i).toPreSlice) ⟨i₀, hi₀⟩ = e₀ := by
    rw [List.get_eq_getElem]; exact hget₀
  have h_idx_eq : i' = i₀ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i', hi'⟩ ⟨i₀, hi₀⟩ hlt
      rw [hget'', hget₀'] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₀, hi₀⟩ ⟨i', hi'⟩ hgt
      rw [hget₀', hget''] at h_pair
      rw [hs] at h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
      rw [Set.inter_self] at h_inter
      exact absurd h_inter hne₀.ne_empty
  subst h_idx_eq
  exact congrArg PreEntry.r (hget''.symm.trans hget₀')


/-- **The survivor's set (modular `res` step 6σ):** the group member `n'` of `z`
    is the survivor of the provenance entry `e`, so its set is `e.s`.  Via
    `prune_preserves_low_rank_nonempty` (with the reloc `hunique`) and
    `mPrunedSlice_rank_inj` (the survivor slot is `n'`). -/
lemma mRun_k_never_red_res_survivor_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (mPruneOf nba s x dec i).domRank)
    (n' : Fin (mPruneOf nba s x dec i).slice.length)
    (hn'lt : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r < k)
    (e : PreEntry Q) (he_mem : e ∈ ((mReloc nba s x).comps i).toPreSlice)
    (he_ne : e.s.Nonempty) (he_r : e.r = ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r) :
    ((mPruneOf nba s x dec i).slice[n']'n'.isLt).s = e.s := by
  have hunique : ∀ e' ∈ ((mReloc nba s x).comps i).toPreSlice, e'.s = e.s → e'.r = e.r :=
    fun e' he' hs' => mReloc_rank_eq_of_set_eq nba σ s x i e e' he_mem he' hs' he_ne
  have he_lt : e.r < (mPruneOf nba s x dec i).domRank := by
    rw [he_r]; exact lt_of_lt_of_le hn'lt kdom
  obtain ⟨ez, hez_mem, hez_s, hez_r⟩ := prune_preserves_low_rank_nonempty
    ((mReloc nba s x).comps i).toPreSlice e he_mem he_ne hunique he_lt
  obtain ⟨n_z, hn_z, hn_z_eq⟩ := List.mem_iff_getElem.mp
    (show ez ∈ (mPruneOf nba s x dec i).slice from hez_mem)
  have hnz_r : ((mPruneOf nba s x dec i).slice[n_z]'hn_z).r = e.r := by
    rw [hn_z_eq]; exact hez_r
  have hsame : ((mPruneOf nba s x dec i).slice[n']'n'.isLt).r =
      ((mPruneOf nba s x dec i).slice[n_z]'hn_z).r := (hnz_r.trans he_r).symm
  have hn_eq : n' = ⟨n_z, hn_z⟩ :=
    mPrunedSlice_rank_inj nba σ s x dec i hsame
  have hz_eq : ((mPruneOf nba s x dec i).slice[n']'n'.isLt) = ez := by
    rw [hn_eq]; exact hn_z_eq
  exact (congrArg PreEntry.s hz_eq).trans hez_s


omit [Fintype Q] in
/-- **The relocated right-child entry's set:** the relocated pre-slice entry at
    `2 j_z + 1` (the right child of `j_z`) has set `MComponent.rightChild j_z \ Wᵢ`
    (the step entry `mStep_rightChild_set` mapped by `\ Wᵢ`, before the `S_new`). -/
lemma mReloc_toPreSlice_rightChild_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j_z : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j_z, (1 : Fin 2))).val
        < ((mReloc nba s x).comps i).toPreSlice.length),
      (((mReloc nba s x).comps i).toPreSlice[(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j_z, (1 : Fin 2))).val]'h).s =
        MComponent.rightChild nba (s.comps i) j_z x \ Relocate.Wi σ (mStep nba s x).comps i := by
  obtain ⟨hstep, hset⟩ := mStep_rightChild_set nba σ s x i j_z
  rw [mReloc_toPreSlice]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_singleton]
    have := hstep; omega
  · rw [List.getElem_append_left (by rw [List.length_map]; exact hstep), List.getElem_map]
    exact congrArg (· \ Relocate.Wi σ (mStep nba s x).comps i) hset


/-- **`finalComp` arity is positive:** the modular pruned slice is always nonempty
    (`stepRegime_hlen`), so the merged successor component is nonempty. -/
lemma mRun_finalComp_arity_pos (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (n : ℕ) :
    0 < (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity := by
  rw [finalComp_arity_eq_grpMax nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i
    (stepRegime_hlen nba σ σs w u i hstart hrun hprt n)]
  omega

/-- **The `dlt` density witness** (`∀ n, Fin (finalComp …).arity`). -/
noncomputable def mRunDlt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∀ n, Fin (finalComp nba (mState nba σ σs w n) (w n) (ambientDec Q) σs i).arity :=
  fun n => ⟨0, mRun_finalComp_arity_pos nba σ σs w u i hstart hrun hprt n⟩

/-- **Red ranks are relocated-slice ranks:** every `red` rank of `mPruneOf i` lies in
    the relocated pre-slice's rank list (via `imgAlphaHat`). -/
lemma mPruneOf_red_subset (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) :
    (mPruneOf nba s x dec i).red ⊆
      { r : ℕ | r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r) } := by
  intro r hr
  have hri : r ∈ (prune ((mReloc nba s x).comps i).toPreSlice (dec := dec)).red := hr
  rw [prune_red, Set.mem_ofPred_eq, List.mem_filter] at hri
  have hsub := pruneWalk_imgAlphaHat_subset ((mReloc nba s x).comps i).toPreSlice none []
    ⟨[], [], []⟩ (dec := dec) r hri.1
  rcases hsub with h | h
  · simp at h
  · exact h

/-- **A relocated rank of one tuple is never red in another:** red ranks of `j`
    are relocated ranks of `j`, and relocated rank sets of distinct tuples are
    disjoint. -/
lemma mPruneOf_red_not_mem_of_reloc_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {i j : Fin σ.m} (hij : i ≠ j) {r : ℕ}
    (hr : r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r)) :
    r ∉ (mPruneOf nba s x dec j).red := by
  intro hrj
  have hj := mPruneOf_red_subset nba σ s x dec j hrj
  simp only [MComponent.toPreSlice, List.map_ofFn, List.mem_ofFn] at hr hj
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hj
  have heq : ((mReloc nba s x).comps i).rank p = ((mReloc nba s x).comps j).rank q :=
    Fin.ext (hp.trans hq.symm)
  exact Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij)
    (Set.mem_range.mpr ⟨p, rfl⟩) (heq ▸ Set.mem_range.mpr ⟨q, rfl⟩)

/-- **Density forces the next pool bound:** if every natural below `k` occurs
    in `allRanks`, nodupness gives at least `k` entries, and the successor pool
    size is exactly that list's length. -/
lemma mRun_poolSize_succ_ge_of_dense (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (n k : ℕ)
    (hdense : ∀ v : ℕ, v < k →
      v ∈ allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs) :
    k ≤ (mState nba σ σs w (n + 1)).poolSize := by
  let ranks := allRanks nba (mState nba σ σs w n) (w n) (ambientDec Q) σs
  have hsub : (Finset.Iio k) ⊆ ranks.toFinset := by
    intro v hv
    rw [Finset.mem_Iio] at hv
    exact List.mem_toFinset.mpr (hdense v hv)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Iio, List.toFinset_card_of_nodup (allRanks_nodup nba
    (mState nba σ σs w n) (w n) (ambientDec Q) σs)] at hc
  simpa only [mState, mRun_succ, mTransition, mPool] using hc

end LeanNbadet.Determinize
