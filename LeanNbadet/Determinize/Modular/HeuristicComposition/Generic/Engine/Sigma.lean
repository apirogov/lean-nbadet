/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Engine.Core

/-!
# Generic engine: sigma configuration and global never-red

The sigma-profile configuration and the global never-red engine.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
open LeanNbadet.Determinize.Soundness
variable {Q Symbol : Type*}

/-- **Step pre-slice entry shape (family):** every entry is a left child with a
    fresh rank or a right child with its inherited rank. -/
lemma heuristicStepEntryShape (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice) :
    (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.leftChild nba (s.comps i) p x,
          s.poolSize + s.offset i + (p : ℕ)⟩)
    ∨ (∃ p : Fin (s.comps i).arity,
        e = ⟨MComponent.rightChild nba (s.comps i) p x, ((s.comps i).rank p : ℕ)⟩) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have hpf : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
      = List.ofFn (fun (j : Fin ((s.comps i).arity * 2)) =>
          (⟨(s.comps i).stepSet nba x j,
            ((s.comps i).stepRank (s.offset i) s.stepPool hstepb j).val⟩ : PreEntry Q)) := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    rfl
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

/-- **A rank-`< poolSize` step pre-slice entry is a right child (family).** -/
lemma heuristicStepEntryRightOfLt (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = MComponent.rightChild nba (s.comps i) p x ∧
      e.r = ((s.comps i).rank p : ℕ) := by
  rcases heuristicStepEntryShape nba s x i hstd e he with ⟨p, hpe⟩ | ⟨p, hpe⟩
  · exfalso
    rw [hpe] at hr
    change s.poolSize + s.offset i + (p : ℕ) < s.poolSize at hr
    omega
  · refine ⟨p, ?_, ?_⟩
    · rw [hpe]
    · rw [hpe]

/-- **Relocated-pre-slice rank `< poolSize` entries are right-child entries
    (family).** -/
lemma heuristicRelocRankLtPoolIsRightChild (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (e : PreEntry Q) (he : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hr : e.r < s.poolSize) :
    ∃ p : Fin (s.comps i).arity,
      e.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) ∧
      e.r = ((s.comps i).rank p : ℕ) := by
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he
  rcases List.mem_append.mp he with he' | he'
  · obtain ⟨e0, he0, heeq⟩ := List.mem_map.mp he'
    rw [← heeq] at hr ⊢
    have hr0 : e0.r < s.poolSize := hr
    obtain ⟨p, hsp, hrp⟩ :=
      heuristicStepEntryRightOfLt nba s x i hstd e0 he0 hr0
    refine ⟨p, ?_, ?_⟩
    · simpa only [PreEntry.s] using
        congrArg (fun st => st \ s.WiFam (heuristicFamily nba) nba x i) hsp
    · simpa only [PreEntry.r] using hrp
  · rw [List.mem_singleton] at he'
    subst he'
    exfalso
    change s.stepPool + (i : ℕ) < s.poolSize at hr
    omega

/-- **Provenance assembly (family residual):** from the landing `z` with `< k`
    merged raw rank, produce the group member `n'` and the right-child index
    `j_z` — the ψ-image of a `< k` old-chain member. -/
lemma heuristicKNeverRedResProvenanceJz [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hkmin : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hpool : k ≤ s.poolSize)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_raw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r < k) :
    ∃ (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (j_z : Fin (s.comps i).arity),
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ) ∧
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s =
        (MComponent.rightChild nba (s.comps i) j_z x
          \ s.WiFam (heuristicFamily nba) nba x i) ∧
      (((s.comps i).rank j_z : ℕ)
        = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get z).r) ∧
      (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k) := by
  obtain ⟨n', hn'grp, hn'r, hn'lt⟩ :=
    heuristicKNeverRedResGroupMem nba s x dec σs i k hm z hz_raw
  obtain ⟨e, he_mem, he_ne, he_r⟩ :=
    heuristicKNeverRedResProvenanceEntry nba s x dec i hstd k hkmin n' hn'lt
  have he_pool : e.r < s.poolSize := by
    rw [he_r]; exact lt_of_lt_of_le hn'lt hpool
  obtain ⟨j_z, he_s, hjz_r⟩ :=
    heuristicRelocRankLtPoolIsRightChild nba s x i hstd e he_mem he_pool
  have hz_set := heuristicKNeverRedResSurvivorSet nba s x dec i hstd k hkmin n' hn'lt e
    he_mem he_ne he_r
  exact ⟨n', j_z, hn'grp, by rw [hz_set]; exact he_s,
    by rw [← hjz_r, he_r, hn'r], hn'lt⟩

/-- **The slot-order endgame of the family k-never-red residual:** the residual
    slot `n_v` (set `= toPreSlice[t].s`, `t ≤ 2B+1`) sits strictly left of `n'`
    (set `= toPreSlice[2 j_z+1].s`, `2B+1 < 2 j_z+1` since `B < j_z`), so
    `grp n_v < z`, contradicting the landing `z ≤ grp n_v`. -/
lemma heuristicKNeverRedResSlotOrder [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hdom : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (B : Fin (s.comps i).arity) (t : ℕ)
    (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (htle : t ≤ 2 * (B : ℕ) + 1)
    (htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
    (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s)
    (z : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hz_le : (z : ℕ) ≤ (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩)
    (n' : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hn'grp : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' = (z : ℕ))
    (hn'lt : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).r < k)
    (j_z : Fin (s.comps i).arity)
    (hjz_gt_B : (B : ℕ) < (j_z : ℕ))
    (hz_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n']'n'.isLt).s
      = MComponent.rightChild nba (s.comps i) j_z x
        \ s.WiFam (heuristicFamily nba) nba x i) :
    False := by
  have hdisj := toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hpos : 1 + 2 * (j_z : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]; have := j_z.isLt; omega
  have h21 : 1 + 2 * (j_z : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]; exact hpos
  have hset21 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s
      = MComponent.rightChild nba (s.comps i) j_z x
        \ s.WiFam (heuristicFamily nba) nba x i := by
    rw [heuristicRelocEntryRight nba s x i hstd j_z hpos]
  have hne21 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s.Nonempty := by
    rw [hset21, ← hz_set]
    exact prune_keeps_nonempty _ _ (List.getElem_mem _)
  have hm_s : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[(n' : ℕ)]'n'.isLt).s
      = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (j_z : ℕ)]'h21).s := by
    rw [hset21]; exact hz_set
  let cnt : ℕ → ℕ := fun n =>
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.take n).filter
      (·.s.Nonempty)).length
  have hz_slot : (n' : ℕ) = cnt (1 + 2 * (j_z : ℕ)) :=
    prune_slice_slot_eq_filter_count _ hdisj _ h21 hne21 _ n'.isLt hm_s
  have hv_slot : (n_v : ℕ) = cnt t :=
    prune_slice_slot_eq_filter_count _ hdisj t ht htne _ hnv hset
  have hσ : cnt t < cnt (1 + 2 * (j_z : ℕ)) :=
    filter_nonempty_position_lt _ t _ ht h21 (by omega) htne
  rw [← hz_slot, ← hv_slot] at hσ
  have hnslt2 : n_v < (n' : ℕ) := by omega
  have hmono2 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm).mono ⟨n_v, hnv⟩ n' (Nat.le_of_lt hnslt2)
  have hstrict : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩ < (z : ℕ) := by
    rcases Nat.lt_or_ge ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩) (z : ℕ) with h | h
    · exact h
    · have hn'veq : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
          = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp n' := by omega
      have hsing := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).lt_k_single n'
        (lt_of_lt_of_le hn'lt hdom) ⟨n_v, hnv⟩ hn'veq
      exact absurd hsing (Nat.ne_of_lt hnslt2)
  exact (Nat.not_le.mpr hstrict) hz_le

/-- **Final rank equals merged rank below `k` (family),** given density. -/
lemma heuristicFinalCompRankEqMergedOfLtK [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hg : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r < k) :
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank g).val
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r := by
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get g).r = _
  exact rankShift_eq_of_dense
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba s x dec σs)
    (fun v hv => hdense v (lt_trans hv hg))

/-- **The family k-never-red residual kill:** a residual slot `n_v > n_s` with
    rank `≤ b` and set `= toPreSlice[t].s` (`t ≤ 2B+1`) is impossible. -/
lemma heuristicKNeverRedRes [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hdom : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hpool : k ≤ s.poolSize)
    (hdense : ∀ v : ℕ, v < k → v ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (h_step3_4 : k ≤ b)
    (p_old p_new : List ℕ)
    (h_at' : p_old = RankTuple.rankProfile (s.comps i).toRankTuple
      ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩)
    (p_old_mi : b ∈ p_old)
    (h_prof_new : kcutLast k p_new = bnew)
    (h_at_i1 : p_new = RankTuple.rankProfile
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
    (hcut_eq : kcut k p_new = kcut k p_old)
 :
    ∀ (t : ℕ) (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 2 * (B : ℕ) + 1)
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s), False := by
  intro t ht _htle _htne n_v hnv _hnslt _hrle _hset
  have huv := heuristicKNeverRedResGrpGtPos nba s x dec σs i k b bnew rho1 hm pos_i1
    n_s n_v hn_s hnv _hnslt hgrp_s _hrle h_hat_not hk_not_allRanks h_fact3 hrank_c h_meq h_step3_4
  have hbnd : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n_v, hnv⟩
    have h2 := mergeSlice_length (σs.choose
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm)
    have h3 := congrArg List.length
      (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
    omega
  have hrk := heuristicKNeverRedResGrpRankLt nba s x dec σs i k b hm n_v hnv _hrle
    h_hat_not hk_not_allRanks h_step3_4 hbnd
  have hprof_new_eq : kcutLast k p_new
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val := by
    change kcutLast k p_new ≤ rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r
    rw [h_prof_new, ← hrank_c]
    exact h_fact3
  obtain ⟨z, hz_mem, hz_le, hz_rk⟩ := heuristicKNeverRedLanding nba s x dec σs i k
    pos_i1 p_new p_new h_at_i1 hprof_new_eq rfl
    ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_v, hnv⟩, hbnd⟩ huv
    (by rw [h_prof_new, ← h_meq]; exact hrk)
  have hz_raw := heuristicMergedRankLtOfFinalRankLt nba s x dec σs i hdense z hz_rk
  obtain ⟨n', j_z, hn'grp, hz_set, hjz_rank_m, hn'lt⟩ :=
    heuristicKNeverRedResProvenanceJz nba s x dec σs i hstd k hm hdom hpool z hz_raw
  have hz_dense := heuristicFinalCompRankEqMergedOfLtK nba s x dec σs i hdense z hz_raw
  have hjz_rank : ((s.comps i).rank j_z : ℕ)
      = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val := by
    rw [hjz_rank_m, ← hz_dense]
  have hjz_prof : ((s.comps i).rank j_z : ℕ) ∈
      RankTuple.rankProfile (s.comps i).toRankTuple
        ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩ := by
    have hinc : (RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1).Pairwise
          (· < ·) :=
      RankTuple.rankProfile_strictly_increasing
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) pos_i1
    have hz_in_cut : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank z).val ∈
        kcut k (RankTuple.rankProfile
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1) :=
      kcut_mem_lt (p := RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1)
        hinc hz_mem hz_rk
    rw [← h_at_i1] at hz_in_cut
    rw [hcut_eq, h_at'] at hz_in_cut
    have h1 := kcut_subset_self k _ _ hz_in_cut
    exact hjz_rank.symm ▸ h1
  have hjz_lt_k : ((s.comps i).rank j_z : ℕ) < k := by rw [hjz_rank]; exact hz_rk
  have hB_rank : ((s.comps i).rank B : ℕ) = b := by
    have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
        = (s.comps i).arity * 2 + 1 := by
      rw [RawState.relocCompFam_eq, hstd]
      simp only [standardComponentRule]
      change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
        = (s.comps i).arity * 2 + 1
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
      simp [MComponent.step]
    have hpos : 1 + 2 * (B : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; have := B.isLt; omega
    have hentry := heuristicRelocEntryRight nba s x i hstd B hpos
    rw [← hB_r]
    exact (congrArg PreEntry.r hentry).symm
  have hjz_gt_B := heuristicKNeverRedResJzGtB (s.comps i).toRankTuple k b h_step3_4
    ⟨pos_i, by have := hB_ge; have := B.isLt; omega⟩ B j_z hB_rank (h_at' ▸ p_old_mi)
    hjz_prof hjz_lt_k
  exact heuristicKNeverRedResSlotOrder nba s x dec σs i hstd k hm hdom B t ht
    (by omega) _htne n_v hnv _hset z hz_le n' hn'grp hn'lt j_z hjz_gt_B hz_set

/-- **The family k-never-red tail:** given the residual proposition `h_res`,
    the case-2 proposition `h_case2`, and the run's successor entry `e*` with
    its slot, the mᵢ-entry at `1 + 2B` cannot exist. -/
lemma heuristicKNeverRedTail [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (k b bnew rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (e_star : PreEntry Q) (hne_star : e_star.s.Nonempty)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (e_s : PreEntry Q) (he_s_s : e_s.s = e_star.s)
    (hn_s_eq : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s)
    {rho : Q} (h_rho_star : rho ∈ e_star.s)
    (h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (B : Fin (s.comps i).arity)
    (hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b)
    (pos_i : ℕ) (hB_ge : (pos_i : ℕ) ≤ (B : ℕ))
    (hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r)
    (h_fact3 : bnew ≤ rho1) (h_meq : b = bnew)
    (h_dropσ : rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1)
    (p : Fin (s.comps i).arity)
    (h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (h2p1 : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hp_le : (p : ℕ) ≤ (pos_i : ℕ))
    (h_slot : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star)
    (h_case2 : ∀ (nE : ℕ)
      (hnE : nE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_hnEj : nE < 1 + 2 * (B : ℕ))
      (_hgetE : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[nE]'hnE) = e_star)
      (_hbetween : ∀ m, nE < m → m < 1 + 2 * (B : ℕ) →
        ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty)
      (_hemptyB : ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty), False)
    (h_res : ∀ (t : ℕ)
      (ht : t < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (_htle : t ≤ 1 + 2 * (B : ℕ))
      (_htne : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s.Nonempty)
      (n_v : ℕ) (hnv : n_v < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (_hnslt : n_s < n_v)
      (_hrle : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).r ≤ b)
      (_hset : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_v]'hnv).s
        = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[t]'ht).s), False) :
    False := by
  have h_res3 := heuristicKNeverRedRes3 nba s x dec i b B hB_slot_lt n_s h_res e_star
    hne_star e_s he_s_s hn_s hn_s_eq hB_r
  by_cases hRCB : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).s.Nonempty
  · obtain ⟨e_v, he_v_mem, he_v_set, he_v_rle⟩ :=
      nonempty_entry_survives_prune_rank_le
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
          1 + 2 * (B : ℕ)]'hB_slot_lt) (List.getElem_mem hB_slot_lt) hRCB
    obtain ⟨v'', hv''_lt, hv''_eq⟩ := List.mem_iff_getElem.mp
      (show e_v ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from he_v_mem)
    have hv''_ord := heuristicKNeverRedTailOrd nba s x dec σs i k b bnew rho1
      pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star hm h_rho_pruned_ns
      h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
      h_slot e_v he_v_set v'' hv''_lt hv''_eq hRCB
    have hrle'' :
        ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r ≤ b := by
      have h1 := he_v_rle
      have h2 := hB_r
      have h3 : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[v'']'hv''_lt).r
          = e_v.r := by
        rw [hv''_eq]
      omega
    exact (h_res (1 + 2 * (B : ℕ)) hB_slot_lt (Nat.le_refl _) hRCB v'' hv''_lt hv''_ord hrle''
      (by rw [hv''_eq]; exact he_v_set)).elim
  · rcases h_slot with hE | hE
    · by_cases hbet : ∃ m, 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) →
          ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
            ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (2 * (p : ℕ)) h2p (by omega) hE hbet2 hRCB).elim
    · have hpb : (p : ℕ) < (B : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hpeq : (B : ℕ) = (p : ℕ) := by have h1 := hp_le; have h2 := hB_ge; omega
        have hE4 : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
            1 + 2 * (B : ℕ)]'hB_slot_lt) = e_star := by
          have hBp : B = p := Fin.ext hpeq
          subst hBp
          exact hE
        exact hRCB (by rw [hE4]; exact hne_star)
      by_cases hbet : ∃ m, 1 + 2 * (p : ℕ) < m ∧ m < 1 + 2 * (B : ℕ) ∧
        ∃ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
          ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty
      · exact (h_res3 (1 + 2 * (p : ℕ)) (by obtain ⟨m, hm1, hm2, _⟩ := hbet; omega)
          ⟨h2p1, hE⟩ hRCB hbet).elim
      · have hbet2 : ∀ m, 1 + 2 * (p : ℕ) < m → m < 1 + 2 * (B : ℕ) →
          ∀ hm : m < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length,
            ¬ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[m]'hm).s.Nonempty :=
          fun m hm1 hm2 hmlen hcon => hbet ⟨m, hm1, hm2, hmlen, hcon⟩
        exact (h_case2 (1 + 2 * (p : ℕ)) h2p1 (by omega) hE hbet2 hRCB).elim

/-- **Profile facts (family `σ_lt_pool` stage 1):** the run's positions at times
    `m` and `m+1`, the global-profile equations, the boundary bound, and the cut
    stability. -/
lemma heuristicKNeverRedSigmaProfile [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hstable : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1))) :
    ∃ (pos_i : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
      (pos_i1 : Fin ((heuristicRun nba dec σs w (N + (m + 1))).comps i).arity),
      heuristicProfileFrom nba dec σs w i N htrack m
        = RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple pos_i ∧
      heuristicProfileFrom nba dec σs w i N htrack (m + 1)
        = RankTuple.rankProfile
          ((heuristicRun nba dec σs w (N + (m + 1))).comps i).toRankTuple pos_i1 ∧
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
        ≤ (((heuristicRun nba dec σs w (N + (m + 1))).comps i).rank pos_i1).val) ∧
      kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)
        = kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
  have hstate : N + (m + 1) = N + m + 1 := by omega
  obtain ⟨pos_i, _hidx, h_at⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
  obtain ⟨pos_i1, _hidx1, h_at1⟩ :=
    heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack (m + 1)
  refine ⟨pos_i, pos_i1, h_at, h_at1, ?_, ?_⟩
  · rw [h_at1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  · rw [kcutLast, kcutLast, hstable]

/-- **Rank-`k` relocated entries are empty when `domRank = k` and `k` is red
    (family).** -/
lemma heuristicRelocRankKEntryEmpty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) (k : ℕ)
    (hdom_eq : (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank = k)
    (hk_red : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    ∀ e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
      e.r = k → ¬ e.s.Nonempty := by
  intro e he hrk hne
  have hdisj : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
      (fun a b => Disjoint a.s b.s) :=
    toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  change (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).domRank = k at hdom_eq
  change k ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).red at hk_red
  obtain ⟨e', he'mem, he's, he'r_le⟩ :=
    nonempty_entry_survives_prune_rank_le
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he hne
  have hle : e'.r ≤ k := by rw [hrk] at he'r_le; exact he'r_le
  have h_r_map : e'.r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).slice.map
      (·.r) :=
    List.mem_map.mpr ⟨e', he'mem, rfl⟩
  by_cases hr_eq : e'.r = k
  · rw [hr_eq] at h_r_map
    obtain ⟨_, h2⟩ :=
      (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice k).mp hk_red
    exact h2 h_r_map
  · have hlt : e'.r < k := by omega
    have h_uniq : ∀ e'' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
        e''.s = e.s → e''.r = e.r := by
      intro e'' he'' hs''
      have heq := pairwise_set_entry_eq _ hdisj e e'' he he'' hne (hs''.symm)
      exact congrArg PreEntry.r heq.symm
    have h_rae : e'.r ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        none [] ⟨[], [], []⟩).ranksAtEmpty :=
      consolidated_lt_original_in_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he hne h_uniq e'.r
        ⟨e', he'mem, he's, rfl⟩ (fun h => hr_eq (h.trans hrk))
    have h_green : e'.r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice).green :=
      (green_iff_in_slice_and_ranksAtEmpty
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e'.r).mpr ⟨h_r_map, h_rae⟩
    have h_dom_le := domRank_le_of_green
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e'.r h_green
    rw [hdom_eq] at h_dom_le
    omega

/-- **The rank-`k` entry (`e_k` construction, family σ_lt_pool part 1):** from
    `domRank = k` and `k ∈ red`, produce a rank-`k` relocated entry `e_k` — the
    right child of some `j₀`, with `e_k.r = rank j₀ = k`, which is empty. -/
lemma heuristicKNeverRedSigmaEk [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (k n : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hklt : k < (heuristicRun nba dec σs w n).poolSize)
    (hdom_eq : ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).domRank = k)
    (hk_red : k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).red) :
    ∃ (e_k : PreEntry Q) (j₀ : Fin ((heuristicRun nba dec σs w n).comps i).arity),
      e_k ∈ ((heuristicRun nba dec σs w n).relocCompFam
        (heuristicFamily nba) nba (w n) i).toPreSlice ∧
      (e_k.s = (MComponent.rightChild nba ((heuristicRun nba dec σs w n).comps i) j₀ (w n)
          \ (heuristicRun nba dec σs w n).WiFam (heuristicFamily nba) nba (w n) i)) ∧
      (e_k.r = (((heuristicRun nba dec σs w n).comps i).rank j₀ : ℕ)) ∧
      (e_k.r = k) ∧ ¬ e_k.s.Nonempty := by
  obtain ⟨h_hat, _⟩ := (red_iff ((heuristicRun nba dec σs w n).relocCompFam
    (heuristicFamily nba) nba (w n) i).toPreSlice k).mp hk_red
  obtain ⟨e_k, he_k, hr_k⟩ := imgAlphaHat_rank_of_entry ((heuristicRun nba dec σs w n).relocCompFam
    (heuristicFamily nba) nba (w n) i).toPreSlice k h_hat
  have he_k_pool : e_k.r < (heuristicRun nba dec σs w n).poolSize := by
    rw [hr_k]; exact hklt
  obtain ⟨j₀, hj₀s, hj₀r⟩ := heuristicRelocRankLtPoolIsRightChild nba
    (heuristicRun nba dec σs w n) (w n) i hstd e_k he_k he_k_pool
  have h_empty := heuristicRelocRankKEntryEmpty nba (heuristicRun nba dec σs w n) (w n)
    dec i k hdom_eq hk_red e_k he_k hr_k
  exact ⟨e_k, j₀, he_k, hj₀s, hj₀r, hr_k, h_empty⟩

/-- **Run successor lies in a step entry (family):** the run's position `pos` has
    index `idxOf (u (N+m))`, and the successor `u (N+m+1)` lies in `leftChild` or
    `rightChild` of a claimer `p ≤ pos`. -/
lemma heuristicSuccInStepEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (_hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i) :
    ∃ pos p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity,
      ((heuristicRun nba dec σs w (N + m)).comps i).idxOf (u (N + m)) = some pos ∧
      u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).sets pos ∧
      (p : ℕ) ≤ (pos : ℕ) ∧
      (u (N + m + 1) ∈ MComponent.leftChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))
        ∨ u (N + m + 1) ∈ MComponent.rightChild nba
          ((heuristicRun nba dec σs w (N + m)).comps i) p (w (N + m))) := by
  let c := (heuristicRun nba dec σs w (N + m)).comps i
  let x := w (N + m)
  have h_rc_qt : u (N + m) ∈ c.Qt := htrack (N + m) (by omega)
  have h_rc_i := h_rc_qt
  rw [MComponent.mem_Qt] at h_rc_i
  obtain ⟨pos, hpos⟩ := h_rc_i
  have hidx : c.idxOf (u (N + m)) = some pos :=
    RankTuple.idxOf_eq_some_of_mem (c := c.toRankTuple) hpos
  have h_img_pos : u (N + m + 1) ∈ nba.setImage (c.sets pos) x := by
    rw [LTS.mem_setImage]; exact ⟨u (N + m), hpos, hrun (N + m)⟩
  have h_img_qt : u (N + m + 1) ∈ nba.setImage c.Qt x := by
    rw [LTS.mem_setImage]; exact ⟨u (N + m), h_rc_qt, hrun (N + m)⟩
  rw [← MComponent.reducedSucc_union_eq_image nba c x] at h_img_qt
  simp only [Set.mem_iUnion] at h_img_qt
  obtain ⟨p, hp_reduced⟩ := h_img_qt
  have hp_le : (p : ℕ) ≤ (pos : ℕ) := by
    by_contra hnot
    have hp_gt : (pos : ℕ) < (p : ℕ) := by omega
    have h_subset : c.sets pos ⊆ c.leftUnion p := by
      intro q hq; exact Set.mem_iUnion.mpr ⟨⟨pos, hp_gt⟩, hq⟩
    have h_img_sub : nba.setImage (c.sets pos) x ⊆ nba.setImage (c.leftUnion p) x := by
      intro q' hq'; rw [LTS.mem_setImage] at hq' ⊢
      obtain ⟨s, hs, htr⟩ := hq'; exact ⟨s, h_subset hs, htr⟩
    have hpd := hp_reduced
    rw [MComponent.reducedSucc] at hpd
    exact absurd (h_img_sub h_img_pos) hpd.2
  refine ⟨pos, p, hidx, hpos, hp_le, ?_⟩
  by_cases hacc : u (N + m + 1) ∈ nba.accept
  · exact Or.inl ⟨hp_reduced, hacc⟩
  · exact Or.inr ⟨hp_reduced, hacc⟩

/-- **The run's successor entry (`e*` construction, family σ_lt_pool part 2):**
    the run's successor lies in a left/right child of some `p ≤ pos`; that
    child's relocated pre-slice entry `e*` is nonempty and contains the
    successor, and every pruned survivor of `e*`'s set has rank `> k`. -/
lemma heuristicKNeverRedSigmaEstar [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hnotMem : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r)) :
    ∃ (e_star : PreEntry Q) (p : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity)
      (pos : Fin ((heuristicRun nba dec σs w (N + m)).comps i).arity),
      e_star ∈ ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice ∧
      e_star.s.Nonempty ∧ (u (N + m + 1) ∈ e_star.s) ∧ ((p : ℕ) ≤ (pos : ℕ)) ∧
      (u (N + m) ∈ ((heuristicRun nba dec σs w (N + m)).comps i).sets pos) ∧
      ((∃ h : 2 * (p : ℕ) < ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice.length,
          ((heuristicRun nba dec σs w (N + m)).relocCompFam
            (heuristicFamily nba) nba (w (N + m)) i).toPreSlice[2 * (p : ℕ)]'h = e_star) ∨
       (∃ h : 1 + 2 * (p : ℕ) < ((heuristicRun nba dec σs w (N + m)).relocCompFam
          (heuristicFamily nba) nba (w (N + m)) i).toPreSlice.length,
          ((heuristicRun nba dec σs w (N + m)).relocCompFam
            (heuristicFamily nba) nba (w (N + m)) i).toPreSlice[
              1 + 2 * (p : ℕ)]'h = e_star)) ∧
      (∀ e' ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice,
        e'.s = e_star.s → k < e'.r) := by
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  obtain ⟨pos, p, _hidx, hpos_mem, hp_le, hp_lr⟩ :=
    heuristicSuccInStepEntry nba dec σs w i N m htrack hrun hprt
  have hprt' := hprt (N + m + 1) (by omega)
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  rcases hp_lr with hL | hR
  · have hposL : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; dsimp only [s]; have := p.isLt; omega
    have hlenL : 2 * (p : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [MComponent.toPreSlice_length]; exact hposL
    let e_star : PreEntry Q :=
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'hlenL
    have he_s : e_star.s = (MComponent.leftChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
      rw [show e_star = (⟨MComponent.leftChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, s.poolSize + s.offset i + (p : ℕ)⟩
          : PreEntry Q) from by
        simpa only [e_star] using heuristicRelocEntryLeft nba s x i hstd p hposL]
    have hnotW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hprt'
    have hmem : u (N + m + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hL, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (N + m + 1), hmem⟩
    have h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      heuristicKNeverRedSurvivorGt nba dec σs w i N m htrack hk hdense h34 hnotMem e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem hlenL, hs_ne, hmem, hp_le, hpos_mem,
      Or.inl ⟨hlenL, rfl⟩, h_gt⟩
  · have hposR : 1 + 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; dsimp only [s]; have := p.isLt; omega
    have hlenR : 1 + 2 * (p : ℕ)
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [MComponent.toPreSlice_length]; exact hposR
    let e_star : PreEntry Q :=
      (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (p : ℕ)]'hlenR
    have he_s : e_star.s = (MComponent.rightChild nba (s.comps i) p x
        \ s.WiFam (heuristicFamily nba) nba x i) := by
      rw [show e_star = (⟨MComponent.rightChild nba (s.comps i) p x
          \ s.WiFam (heuristicFamily nba) nba x i, ((s.comps i).rank p : ℕ)⟩
          : PreEntry Q) from by
        simpa only [e_star] using heuristicRelocEntryRight nba s x i hstd p hposR]
    have hnotW : u (N + m + 1) ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hprt'
    have hmem : u (N + m + 1) ∈ e_star.s := by rw [he_s]; exact ⟨hR, hnotW⟩
    have hs_ne : e_star.s.Nonempty := ⟨u (N + m + 1), hmem⟩
    have h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
        e'.s = e_star.s → k < e'.r :=
      heuristicKNeverRedSurvivorGt nba dec σs w i N m htrack hk hdense h34 hnotMem e_star hmem
    exact ⟨e_star, p, pos, List.getElem_mem hlenR, hs_ne, hmem, hp_le, hpos_mem,
      Or.inr ⟨hlenR, rfl⟩, h_gt⟩

/-- **Residual config (family σ_lt_pool stage 2a):** the run successor's
    survivor `e_s` at slot `n_s`, with `grp n_s = pos_i1`, the pruned-slice
    membership, and the `mᵢ` holder `B` on the old profile. -/
lemma heuristicKNeverRedSigmaResconfig [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) (b : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i : Fin (s.comps i).arity)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (p_old : List ℕ)
    (h_at' : p_old = RankTuple.rankProfile (s.comps i).toRankTuple pos_i)
    (h_mi_prof : b ∈ p_old)
    {rho : Q} (h_rho_i1 : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      pos_i1)
    (e_star : PreEntry Q)
    (he_star : e_star ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    (hne_star : e_star.s.Nonempty) (h_rho_star : rho ∈ e_star.s) :
    ∃ (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
      (e_s : PreEntry Q),
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s) = e_s ∧
      e_s.s = e_star.s ∧
      ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ)) ∧
      (rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s) ∧
      ∃ (B : Fin (s.comps i).arity),
        ((s.comps i).rank B : ℕ) = b ∧ (pos_i : ℕ) ≤ (B : ℕ) := by
  obtain ⟨e_s, he_s_mem, he_s_s⟩ := nonempty_entry_survives_prune
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e_star he_star hne_star
  obtain ⟨n_s, hn_s, hn_s_eq⟩ := List.mem_iff_getElem.mp
    (show e_s ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice from he_s_mem)
  have h_rho_pruned_ns : rho ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      n_s]'hn_s).s := by
    rw [hn_s_eq]; rw [he_s_s]; exact h_rho_star
  let g : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩, by
      have h1 := (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp_le_grpMax ⟨n_s, hn_s⟩
      have hmlen := congrArg List.length
        (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm)
      have h2 := mergeSlice_length (σs.choose
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      omega⟩
  have h_rho_merged : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g :=
    heuristicPrunedSlotMemFinalComp nba s x dec σs i hm n_s hn_s rho h_rho_pruned_ns
  have hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ) := by
    have hfin_eq : g = pos_i1 := by
      by_contra hne
      have hd := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint g pos_i1 hne
      rw [Set.disjoint_iff_inter_eq_empty] at hd
      have hmem : rho ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets g ∩
          (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets pos_i1 :=
        ⟨h_rho_merged, h_rho_i1⟩
      rw [hd] at hmem
      exact hmem
    exact congrArg Fin.val hfin_eq
  obtain ⟨B, hB_rank, hB_ge⟩ := RankTuple.rankProfile_mem_pos (s.comps i).toRankTuple pos_i b
    (by rw [← h_at']; exact h_mi_prof)
  exact ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, B, hB_rank, hB_ge⟩

/-- **Tail config (family σ_lt_pool stage 2b):** `hB_slot_lt`/`hB_r` (rank `b` at
    `1+2B`), the `finalComp` bound `hn_n`/`hrank_c`, and the drop `h_dropσ`. -/
lemma heuristicKNeverRedSigmaTailconfig [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (k b rho1 : ℕ)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk : k ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r))
    (n_s : ℕ) (hn_s : n_s < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (pos_i1 : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length)
    (hgrp_s : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grp ⟨n_s, hn_s⟩ = (pos_i1 : ℕ))
    (hk_not_allRanks : k ∉ s.allRanksFam (heuristicFamily nba) nba x dec σs)
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e'.s = e_star.s → k < e'.r)
    (hs_set : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s)
    (B : Fin (s.comps i).arity)
    (hB_rank : ((s.comps i).rank B : ℕ) = b)
    (hrho1 : rho1 = ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val) :
    (1 + 2 * (B : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) ∧
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[1 + 2 * (B : ℕ)]'(by
        rw [MComponent.toPreSlice_length, show
          (s.relocCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 + 1 from by
            rw [RawState.relocCompFam_eq, hstd]
            simp only [standardComponentRule]
            change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
              = (s.comps i).arity * 2 + 1
            rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
            simp [MComponent.step]]; have := B.isLt; omega)).r = b) ∧
    ((pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length) ∧
    (rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r) ∧
    (rho1 ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1) := by
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have hB_slot_lt : 1 + 2 * (B : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := B.isLt; omega
  have hB_r : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (B : ℕ)]'hB_slot_lt).r = b := by
    have hpos : 1 + 2 * (B : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]; have := B.isLt; omega
    have hentry := heuristicRelocEntryRight nba s x i hstd B hpos
    rw [← hB_rank]
    exact congrArg PreEntry.r hentry
  have hn_n : (pos_i1 : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    pos_i1.isLt
  have hrank_c : rho1 = rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get pos_i1).r := by
    rw [hrho1]
    rfl
  have hgrp_gt := heuristicKNeverRedGrpGt nba s x dec σs i k hm hk h_hat_not
    e_star h_gt n_s hn_s hs_set
  have hk_lt_merged : k < (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩).r := by
    obtain ⟨i'', hi''grp, hi''r⟩ := mergedEntry_rank_mem
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm)
      ⟨(mergeSlotOf (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose
          (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩⟩
    rw [hi''r]
    exact hgrp_gt i'' (hi''grp.trans (mergeSlotOf_val
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩))
  have hpos_val : (pos_i1 : ℕ) = (mergeSlotOf
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) ⟨n_s, hn_s⟩ : ℕ) :=
    hgrp_s.symm.trans (mergeSlotOf_val _ _).symm
  have h_dropσ : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      ≤ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).r - 1 :=
    heuristicKNeverRedDropSigma nba s x dec σs i k hm n_s hn_s hk_not_allRanks
      hk_lt_merged pos_i1 hpos_val
  exact ⟨hB_slot_lt, hB_r, hn_n, hrank_c, by rw [hrho1]; exact h_dropσ⟩

/-- **`σ_lt_pool` assembly (family):** with `k < poolSize`, the config layer
    (`estar`/`ek`/`resconfig`/`tailconfig`) feeds the residual/tail killers,
    contradicting `k ∈ red`. -/
lemma heuristicKNeverRedSigmaLtPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N m k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hdom : k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
      (heuristicFamily nba) nba (w (N + m)) dec)
    (hpool : k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hstable : Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hdense : ∀ v : ℕ, v < k → v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs)
    (h_hat_not : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
      (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r))
    (hk_not_allRanks : k ∉ (heuristicRun nba dec σs w (N + m)).allRanksFam
      (heuristicFamily nba) nba (w (N + m)) dec σs) :
    False := by
  classical
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  have h_meq : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)
      = kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
    rw [kcutLast, kcutLast, hstable]
  have h34 : k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) := by
    rw [← h_meq]; exact h_step3_4
  obtain ⟨e_star, p, pos_i, he_star, hne_star, h_rho_star, hp_le, hpos_mem, h_slot, h_gt⟩ :=
    heuristicKNeverRedSigmaEstar nba dec σs w i N m k htrack hrun hprt hstd hdom hdense h34
      h_hat_not
  obtain ⟨hq_succ, heq_succ⟩ := heuristicProfileFrom_succ_eq nba dec σs w i N htrack m
  have hq_qt : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := by
    have hqt : u (N + m + 1)
        ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt := by
      simpa only [s, x, heuristicRun_succ] using htrack (N + m + 1) (by omega)
    simpa only [RawState.finalStepFam, RawState.finalStepOf] using hqt
  have hq_qt' : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).Qt := hq_qt
  rw [MComponent.mem_Qt] at hq_qt
  obtain ⟨pos_i1, hpos_i1⟩ := hq_qt
  have hidx_i1 : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).idxOf
      (u (N + m + 1)) = some pos_i1 :=
    RankTuple.idxOf_eq_some_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple) hpos_i1
  have heq_succ' : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfileOf
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple
        (u (N + m + 1)) hq_qt' := by
    simpa only [RawState.finalStepFam, RawState.finalStepOf] using heq_succ
  have h_at_i1 : heuristicProfileFrom nba dec σs w i N htrack (m + 1)
      = RankTuple.rankProfile
        (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple pos_i1 := by
    rw [heq_succ']
    exact RankTuple.rankProfileOf_eq_of_mem
      (c := (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).toRankTuple)
      (u (N + m + 1)) hq_qt' pos_i1 hpos_i1
  have h_rho_i1 : u (N + m + 1) ∈
      (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets pos_i1 := hpos_i1
  have h_at' : heuristicProfileFrom nba dec σs w i N htrack m
      = RankTuple.rankProfile (s.comps i).toRankTuple pos_i := by
    unfold heuristicProfileFrom
    exact RankTuple.rankProfileOf_eq_of_mem (c := (s.comps i).toRankTuple)
      (u (N + m)) _ pos_i hpos_mem
  have h_fact3 : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1))
      ≤ ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val := by
    rw [h_at_i1]
    exact kcutLast_le_of_forall_le _ (RankTuple.rankProfile_elems_le _ pos_i1)
  have h_mi_prof : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) ∈
      heuristicProfileFrom nba dec σs w i N htrack m := by
    have hne : kcut k (heuristicProfileFrom nba dec σs w i N htrack m) ≠ [] := by
      obtain ⟨q, _hidxq, hq⟩ := heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
      rw [hq]
      have hne_prof : ((s.comps i).rankProfile q) ≠ [] := by
        intro hnil
        have h := RankTuple.rankProfile_nonempty (s.comps i).toRankTuple q
        rw [hnil] at h
        exact Nat.not_succ_le_zero 0 h
      exact kcut_ne_nil_of_ne_nil hne_prof
    have hmem : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) ∈
        kcut k (heuristicProfileFrom nba dec σs w i N htrack m) := by
      rw [kcutLast]
      cases hgl : (kcut k (heuristicProfileFrom nba dec σs w i N htrack m)).getLast? with
      | none => exact (hne (List.getLast?_eq_none_iff.mp hgl)).elim
      | some y => exact List.mem_of_getLast? hgl
    exact kcut_subset_self k _ _ hmem
  obtain ⟨n_s, hn_s, e_s, hn_s_eq, he_s_s, hgrp_s, h_rho_pruned_ns, B, hB_rank, hB_ge⟩ :=
    heuristicKNeverRedSigmaResconfig nba s x dec σs i
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m)) hm pos_i pos_i1
      (heuristicProfileFrom nba dec σs w i N htrack m) h_at' h_mi_prof
      h_rho_i1 e_star he_star hne_star h_rho_star
  have hs_set :
      ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[n_s]'hn_s).s = e_star.s := by
    rw [hn_s_eq]; exact he_s_s
  obtain ⟨hB_slot_lt, hB_r, hn_n, hrank_c, h_dropσ⟩ :=
    heuristicKNeverRedSigmaTailconfig nba s x dec σs i hstd k
      (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
      hm hdom h_hat_not n_s hn_s pos_i1 hgrp_s hk_not_allRanks e_star h_gt hs_set B hB_rank rfl
  have harity : (s.relocCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 + 1 := by
    rw [RawState.relocCompFam_eq, hstd]
    simp only [standardComponentRule]
    change (s.stepCompFam (heuristicFamily nba) nba x i).arity + 1
      = (s.comps i).arity * 2 + 1
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
    simp [MComponent.step]
  have h2p : 2 * (p : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have h2p1 : 1 + 2 * (p : ℕ)
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]; have := p.isLt; omega
  have h_slot' :
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (p : ℕ)]'h2p) = e_star
      ∨ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        1 + 2 * (p : ℕ)]'h2p1) = e_star := by
    rcases h_slot with ⟨h, hEq⟩ | ⟨h, hEq⟩
    · exact Or.inl hEq
    · exact Or.inr hEq
  have hgrp_gt := heuristicKNeverRedGrpGt nba s x dec σs i k hm hdom h_hat_not
    e_star h_gt n_s hn_s hs_set
  have h_case2 := heuristicKNeverRedCase2 nba s x dec σs i k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    n_s hn_s e_star hne_star h_rho_star h_rho_pruned_ns hm hgrp_gt B hB_slot_lt hB_r
    h_fact3 h_meq h_dropσ
  have h_res := heuristicKNeverRedRes nba s x dec σs i hstd k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    hm hdom hpool hdense pos_i1 n_s hn_s B hB_slot_lt hB_r pos_i hB_ge hrank_c
    h_fact3 h_meq hgrp_s h_hat_not hk_not_allRanks h_step3_4
    (heuristicProfileFrom nba dec σs w i N htrack m)
    (heuristicProfileFrom nba dec σs w i N htrack (m + 1)) h_at' h_mi_prof rfl h_at_i1
    hstable.symm
  exact heuristicKNeverRedTail nba s x dec σs i k
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (kcutLast k (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank pos_i1).val
    hm pos_i1 n_s hn_s e_star hne_star he_star e_s he_s_s hn_s_eq h_rho_star h_rho_pruned_ns
    h_gt B hB_slot_lt hB_r pos_i hB_ge hn_n hrank_c h_fact3 h_meq h_dropσ p h2p h2p1 hp_le
    h_slot' h_case2 (fun t ht htle htne n_v hnv hnslt hrle hset =>
      h_res t ht (by omega) htne n_v hnv hnslt hrle hset)

/-- **`k_never_redσ` (family wrapper):** for every `m ≥ i₀`, `k` cannot be a red
    rank of the pruned step. Case `k = poolSize` dies via `kcutLast < k`; case
    `k < poolSize` is `heuristicKNeverRedSigmaLtPool`. -/
lemma heuristicKNeverRedSigma [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N i₀ k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm_ev : ∀ m ≥ i₀,
      0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hstable_ev : ∀ m ≥ i₀, Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hpool_ev : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4_ev : ∀ m ≥ i₀,
      k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hdense_ev : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hdom_mK_ev : ∀ m ≥ i₀,
      k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec) :
    ∀ m ≥ i₀,
      ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).domRank = k →
      k ∈ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).red → False := by
  intro m hm hdom_eq hk_red
  by_cases hkpool : k = (heuristicRun nba dec σs w (N + m)).poolSize
  · exfalso
    obtain ⟨pos_i, _hidx, h_at'⟩ :=
      heuristicProfileFrom_eq_rankProfile nba dec σs w i N htrack m
    have hlt : kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m) < k := by
      rw [h_at']
      have hri :
          (((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple.rank pos_i : ℕ) < k := by
        rw [hkpool]; exact Fin.isLt _
      exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt
        (c := ((heuristicRun nba dec σs w (N + m)).comps i).toRankTuple) pos_i hri
    have h34 := h_step3_4_ev m hm
    omega
  · have hklt : k < (heuristicRun nba dec σs w (N + m)).poolSize := by
      have := hpool_ev m hm; omega
    have h_hat_not : k ∉ ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.map (·.r) :=
      ((red_iff (dec := dec) ((heuristicRun nba dec σs w (N + m)).relocCompFam
        (heuristicFamily nba) nba (w (N + m)) i).toPreSlice k).mp hk_red).2
    have hk_not_allRanks : k ∉ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs :=
      heuristicPrunedRedNotMemAllRanks nba (heuristicRun nba dec σs w (N + m))
        (w (N + m)) dec σs hk_red
    exact heuristicKNeverRedSigmaLtPool nba dec σs w i N m k htrack hrun hprt hstd
      (hm_ev m hm) (hdom_mK_ev m hm) (hpool_ev m hm) (h_step3_4_ev m hm)
      (hstable_ev m hm) (hdense_ev m hm) h_hat_not hk_not_allRanks

/-- **Global `k`-never-red engine (family):** a red event in any tuple disappears
    from `allRanks`; rank disjointness excludes it from the run tuple's pruned
    slice, so the σ engine applies to the run profile. -/
lemma heuristicKNeverRedGlobal [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {u : ℕ → Q} (i : Fin (extSetup nba).m) (N i₀ k : ℕ)
    (htrack : ∀ n ≥ N, u n ∈ ((heuristicRun nba dec σs w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n ≥ N, u n ∈ (extSetup nba).prt i)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm_ev : ∀ m ≥ i₀,
      0 < ((heuristicRun nba dec σs w (N + m)).pruneCompFam
        (heuristicFamily nba) nba (w (N + m)) dec i).slice.length)
    (hstable_ev : ∀ m ≥ i₀, Soundness.profileEqk k
      (heuristicProfileFrom nba dec σs w i N htrack m)
      (heuristicProfileFrom nba dec σs w i N htrack (m + 1)))
    (hpool_ev : ∀ m ≥ i₀, k ≤ (heuristicRun nba dec σs w (N + m)).poolSize)
    (h_step3_4_ev : ∀ m ≥ i₀,
      k ≤ kcutLast k (heuristicProfileFrom nba dec σs w i N htrack m))
    (hdense_ev : ∀ m ≥ i₀, ∀ v : ℕ, v < k →
      v ∈ (heuristicRun nba dec σs w (N + m)).allRanksFam
        (heuristicFamily nba) nba (w (N + m)) dec σs)
    (hdom_mK_ev : ∀ m ≥ i₀,
      k ≤ (heuristicRun nba dec σs w (N + m)).mKFam
        (heuristicFamily nba) nba (w (N + m)) dec) :
    ∀ m ≥ i₀,
      k ∉ (heuristicRun nba dec σs w (N + m)).redFam
        (heuristicFamily nba) nba (w (N + m)) dec := by
  intro m hm hred
  let s := heuristicRun nba dec σs w (N + m)
  let x := w (N + m)
  rw [heuristicRedFam] at hred
  obtain ⟨j, hredj⟩ := hred
  have h_hat_not : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
    intro hmem
    have hreloc :=
      prune_slice_ranks_subset (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) k hmem
    by_cases hji : j = i
    · subst j
      exact (red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) k).mp hredj |>.2 hmem
    · exact heuristicPrunedRedNotMemOfRelocMem nba s x dec (Ne.symm hji) hreloc hredj
  exact heuristicKNeverRedSigmaLtPool nba dec σs w i N m k htrack hrun hprt hstd
    (hm_ev m hm) (hdom_mK_ev m hm) (hpool_ev m hm) (h_step3_4_ev m hm)
    (hstable_ev m hm) (hdense_ev m hm) h_hat_not
    (heuristicPrunedRedNotMemAllRanks nba s x dec σs hredj)


end LeanNbadet.Determinize.GenericHeuristic
