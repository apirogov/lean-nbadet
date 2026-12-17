/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.DirectProof
public import LeanNbadet.Determinize.Modular.ProfileMonoReloc

/-!
# Shared modular pruning utilities

The micro-lemmas about `mStep`/`mReloc`/`pruneTuple`/`mRed` that are shared by the
arbitrary-start never-red analysis construction (`RunAnalysisConstruction`) and the language
capstone: step
entry shapes, the death/survivor and merged-rank facts, red-slice containment,
the density-to-pool bridge, and the hit-local event lemmas.

The k-never-red analysis construction itself lives in
`Modular/RunAnalysisConstruction.lean`.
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


/-- **Death lemma (modular `kcutLast_lt_of_merged_survivor_rank_lt`):** if a
    pruned survivor slot `n` has rank `< k` (with `k ≤ dominantRank`) and ranks are dense
    below `k`, then the `finalComp` profile at `n`'s merged group has `k`-cut
    last `< k`. -/
lemma mRun_death_survivor (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) {k : ℕ}
    (hk : k ≤ dominantRank nba s x dec)
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (n : ℕ) (hn : n < (pruneTuple nba s x dec i).slice.length)
    (hrk : ((pruneTuple nba s x dec i).slice[n]'hn).r < k) :
    kcutLast k (RankTuple.rankProfile (finalComp nba s x dec σs i).toRankTuple
      (⟨(σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩)) < k := by
  classical
  set σm := σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
    (mGreen nba s x dec) hm with hσm
  set g : Fin (finalComp nba s x dec σs i).arity :=
    ⟨σm.grp ⟨n, hn⟩, by
      rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
      exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)⟩ with hg
  have hgtop : (g : ℕ) < σm.grpMax + 1 := by
    rw [hg]; exact Nat.lt_succ_of_le (σm.grp_le_grpMax ⟨n, hn⟩)
  have hmerged : (mergedEntry (pruneTuple nba s x dec i).slice σm ⟨(g : ℕ), hgtop⟩).r
      = ((pruneTuple nba s x dec i).slice[n]'hn).r := by
    have h := mergedEntry_rank_of_lt_k σm (sl := ⟨n, hn⟩)
      (v := ((pruneTuple nba s x dec i).slice[n]'hn).r) rfl (hrk.trans_le hk)
    simpa only [hg, Fin.val_mk] using h
  have hget : (mergedSlices nba s x dec σs i).get g
      = (mergedSlices nba s x dec σs i).get ⟨(g : ℕ), by
          have hms := mergedSlices_pos nba s x dec σs i hm
          rw [hms, mergeSlice_length]; exact hgtop⟩ := by
    congr 1
  have hrankval : ((finalComp nba s x dec σs i).rank g).val
      = ((pruneTuple nba s x dec i).slice[n]'hn).r := by
    rw [finalComp_rank_val, hget,
      mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm ⟨(g : ℕ), hgtop⟩, hmerged]
    exact rankShift_allRanks_eq_of_density nba s x dec σs (fun v hv => hdense v (lt_trans hv hrk))
  exact RankTuple.rankProfile_kcutLast_lt_of_rank_lt g (by rw [hrankval]; exact hrk)


omit [Fintype Q] in
/-- **The maximal nonempty slot below a bound** (generic slice fact): if some
    nonempty position lies in `(lo, k₀]` of `L`, there is a MAXIMAL such position.
    Descending induction on `k₀`. -/
lemma exists_max_nonempty_le (L : PreSlice Q) (lo k₀ : ℕ)
    (h : ∃ m, lo < m ∧ m ≤ k₀ ∧
      ∃ hm : m < L.length, (L[m]'hm).s.Nonempty) :
    ∃ m, lo < m ∧ m ≤ k₀ ∧
      (∃ hm : m < L.length, (L[m]'hm).s.Nonempty) ∧
      (∀ m', m < m' → m' ≤ k₀ →
        ∀ hm' : m' < L.length, ¬((L[m']'hm').s.Nonempty)) := by
  classical
  revert h
  induction k₀ with
  | zero =>
    intro hex
    obtain ⟨m, hm1, hm2, _, _⟩ := hex
    omega
  | succ k₁ ih =>
    intro hex
    by_cases htop : ∃ hm : k₁ + 1 < L.length, (L[k₁+1]'hm).s.Nonempty
    · refine ⟨k₁+1, ?_, by omega, htop, ?_⟩
      · obtain ⟨mm, hmm1, hmm2, _, _⟩ := hex; omega
      · intro m' hm'1 hm'2 hm'len hcon
        omega
    · obtain ⟨mm, hmm1, hmm2, hmm3⟩ := hex
      have hmm2' : mm ≤ k₁ := by
        rcases Nat.lt_or_ge mm (k₁ + 1) with hlt' | hge'
        · omega
        · have heq'' : mm = k₁ + 1 := by omega
          subst heq''
          exact absurd hmm3 htop
      obtain ⟨m'', hm1'', hm2'', hm3'', hm4''⟩ := ih ⟨mm, hmm1, hmm2', hmm3⟩
      refine ⟨m'', hm1'', by omega, hm3'', ?_⟩
      intro m' hm'1 hm'2 hm'len hcon
      rcases Nat.lt_or_ge m' (k₁ + 1) with hlt' | hge'
      · exact hm4'' m' hm'1 (by omega) hm'len hcon
      · have heq' : m' = k₁ + 1 := by omega
        subst heq'
        exact htop ⟨hm'len, hcon⟩


/-- **Every member of `e_star`'s group has rank `> k`** (modular
    `k_never_red_grp_gt`): a `≤ k` member would be `= k` (contra `k ∉` slice) or
    `< k` (a `<k` singleton, hence `n_s`, whose rank is `> k`). -/
lemma mRun_k_never_red_grp_gt (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (hk : k ≤ dominantRank nba s x dec)
    (h_not_mem : k ∉ (pruneTuple nba s x dec i).slice.map (·.r))
    (e_star : PreEntry Q)
    (h_gt : ∀ e' ∈ (pruneTuple nba s x dec i).slice, e'.s = e_star.s → k < e'.r)
    (n_s : ℕ) (hn_s : n_s < (pruneTuple nba s x dec i).slice.length)
    (hs_set : ((pruneTuple nba s x dec i).slice[n_s]'hn_s).s = e_star.s) :
    ∀ i' : Fin (pruneTuple nba s x dec i).slice.length,
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grp i'
        = (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_s, hn_s⟩ →
      k < ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r := by
  intro i' hig
  by_contra hle
  have hmem' : ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r
      ∈ (pruneTuple nba s x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨((pruneTuple nba s x dec i).slice[i']'i'.isLt),
      List.getElem_mem i'.isLt, rfl⟩
  have hne_k : ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r ≠ k := by
    intro h; rw [h] at hmem'; exact h_not_mem hmem'
  rcases Nat.lt_or_ge ((pruneTuple nba s x dec i).slice[i']'i'.isLt).r k with hlt' | hge'
  · have hsingle :=
        (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).lt_k_single i' (Nat.lt_of_lt_of_le hlt' hk)
        ⟨n_s, hn_s⟩ hig.symm
    have hfin : (⟨n_s, hn_s⟩ : Fin (pruneTuple nba s x dec i).slice.length) = i' := Fin.ext hsingle
    subst hfin
    exact hle (h_gt _ (List.getElem_mem hn_s) hs_set)
  · omega

/-- **Pruned-slot → `finalComp` membership** (modular `comp_sets_of_pruned_slotσ`):
    a state in pruned slot `n`'s set lies in `finalComp`'s set at the merged
    position of `n`. -/
lemma mRun_pruned_slot_mem_finalComp (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (n : ℕ) (hn : n < (pruneTuple nba s x dec i).slice.length) (q : Q)
    (hq : q ∈ ((pruneTuple nba s x dec i).slice[n]'hn).s) :
    q ∈ (finalComp nba s x dec σs i).sets
      ⟨(σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩,
        by
          have h1 := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
            (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩
          rw [finalComp_arity_eq_grpMax nba s x dec σs i hm]
          omega⟩ := by
  have hgtop : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n, hn⟩
      < (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).grpMax + 1 :=
    Nat.lt_succ_of_le ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp_le_grpMax ⟨n, hn⟩)
  have hq_me : q ∈ (mergedEntry (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm)
      ⟨(σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n, hn⟩, hgtop⟩).s := by
    rw [mem_mergedEntry_s]
    exact ⟨⟨n, hn⟩, rfl, hq⟩
  exact finalComp_sets_mergedEntry nba σ σs dec s x i hm _ hq_me


/-- **Merged-slice ranks are pruned-slice ranks:** a rank in
    `(mergedSlices i).map (·.r)` is a rank of tuple `i`'s pruned slice. -/
lemma mergedSlices_rank_mem_pruned (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (r : ℕ)
    (hr : r ∈ (mergedSlices nba s x dec σs i).map (·.r)) :
    r ∈ (pruneTuple nba s x dec i).slice.map (·.r) := by
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr
  have hm : 0 < (pruneTuple nba s x dec i).slice.length := by
    by_contra h0
    have hnil : mergedSlices nba s x dec σs i = [] := by
      unfold mergedSlices; rw [dite_eq_right h0]
    rw [hnil] at he; exact absurd he List.not_mem_nil
  rw [mergedSlices_pos nba s x dec σs i hm, mergeSlice_eq, List.mem_ofFn] at he
  obtain ⟨g, rfl⟩ := he
  obtain ⟨m, _, hmr⟩ := mergedEntry_rank_mem
    (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm)
        g
  exact List.mem_map.mpr ⟨_, List.getElem_mem _, hmr.symm.trans her⟩

/-- **Dense-rerank drop (modular `k_never_red_dropσ`):** the `finalComp` rank at
    the merged position of `n_s` (identified by `hpos_val`) is `≤ pr[n_s].r - 1`. -/
lemma mRun_k_never_red_dropσ (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (n_s : ℕ) (hn_s : n_s < (pruneTuple nba s x dec i).slice.length)
    (hk_all : k ∉ allRanks nba s x dec σs)
    (hk_lt_merged : k < (mergedEntry (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm)
      ⟨(mergeSlotOf (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ),
        mergeSlotOf_lt_grpMax (σs.choose (pruneTuple nba s x dec i).slice
          (dominantRank nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩⟩).r)
    (pos_i1 : Fin (finalComp nba s x dec σs i).arity)
    (hpos_val : (pos_i1 : ℕ) = (mergeSlotOf (σs.choose (pruneTuple nba s x dec i).slice
        (dominantRank nba s x dec) (mGreen nba s x dec) hm) ⟨n_s, hn_s⟩ : ℕ)) :
    ((finalComp nba s x dec σs i).rank pos_i1).val
      ≤ ((pruneTuple nba s x dec i).slice[n_s]'hn_s).r - 1 := by
  classical
  let σm : MergeSpec (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) :=
    σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec) (mGreen nba s x dec) hm
  let g0 : Fin (σm.grpMax + 1) :=
    ⟨(mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ), mergeSlotOf_lt_grpMax σm ⟨n_s, hn_s⟩⟩
  have hg0v : (g0 : ℕ) = (mergeSlotOf σm ⟨n_s, hn_s⟩ : ℕ) := rfl
  let gj : Fin (mergedSlices nba s x dec σs i).length :=
    ⟨(g0 : ℕ), by
      have hms := mergedSlices_pos nba s x dec σs i hm
      rw [hms, mergeSlice_length]; exact g0.isLt⟩
  have hfin : (pos_i1 : Fin (mergedSlices nba s x dec σs i).length) = gj := by
    apply Fin.ext
    change (pos_i1 : ℕ) = (g0 : ℕ)
    rw [hpos_val, hg0v]
  have hkey : (mergedSlices nba s x dec σs i).get
        (pos_i1 : Fin (mergedSlices nba s x dec σs i).length)
      = (mergedSlices nba s x dec σs i).get gj :=
    congrArg (fun f => (mergedSlices nba s x dec σs i).get f) hfin
  have hrankval : ((finalComp nba s x dec σs i).rank pos_i1).val
      = rankShift (allRanks nba s x dec σs)
        (mergedEntry (pruneTuple nba s x dec i).slice σm g0).r := by
    rw [finalComp_rank_val, hkey,
      mergedSlices_rank_eq_mergedEntry nba s x dec σs i hm g0]
  have hdrop : rankShift (allRanks nba s x dec σs)
      (mergedEntry (pruneTuple nba s x dec i).slice σm g0).r
      ≤ (mergedEntry (pruneTuple nba s x dec i).slice σm g0).r - 1 :=
    rankShift_le_pred_of_missing (allRanks_nodup nba s x dec σs) hk_lt_merged hk_all
  have hle : (mergedEntry (pruneTuple nba s x dec i).slice σm g0).r
      ≤ ((pruneTuple nba s x dec i).slice[n_s]'hn_s).r :=
    mergedEntry_rank_le_of_grp' σm ⟨n_s, hn_s⟩ g0
      (by rw [hg0v]; exact (mergeSlotOf_val σm ⟨n_s, hn_s⟩).symm)
  rw [hrankval]
  exact hdrop.trans (Nat.pred_le_pred hle)


/-- **Modular `hz_raw_lt`:** a `< k` `finalComp` rank has a `< k` merged raw rank
    (contrapositive of `finalComp_rank_ge_k_of_merged_ge`).  Used in the
    k-never-red residual to bring the landing rank below `k` before applying
    `finalComp_rank_eq_merged_of_lt_k`. -/
lemma finalComp_merged_rank_lt_of_rank_lt (nba : NA.Buchi Q Symbol)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (i : Fin σ.m) {k : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs)
    (g : Fin (finalComp nba s x dec σs i).arity)
    (hg : ((finalComp nba s x dec σs i).rank g).val < k) :
    ((mergedSlices nba s x dec σs i).get g).r < k := by
  by_contra hcon
  push Not at hcon
  have := finalComp_rank_ge_k_of_merged_ge nba s x dec σs i hdense g hcon
  omega


/-- **The group member of `z` (modular `res` provenance, step 4σ):** the merged
    group of `z` contains a slice slot `n'` whose pruned rank is `z`'s raw.  This
    `n'` is the ψ-image the slot-order argument tracks. -/
lemma mRun_k_never_red_res_group_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_raw : ((mergedSlices nba s x dec σs i).get z).r < k) :
    ∃ n' : Fin (pruneTuple nba s x dec i).slice.length,
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).grp n' = (z : ℕ) ∧
      (((pruneTuple nba s x dec i).slice[n']'n'.isLt).r =
        ((mergedSlices nba s x dec σs i).get z).r) ∧
      (((pruneTuple nba s x dec i).slice[n']'n'.isLt).r < k) := by
  have hbndz : (z : ℕ) < (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grpMax + 1 := by
    have h1 : (z : ℕ) < (mergedSlices nba s x dec σs i).length := z.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    have h2 := mergeSlice_length (σs.choose (pruneTuple nba s x dec i).slice
      (dominantRank nba s x dec) (mGreen nba s x dec) hm)
    omega
  have hbndzM : (z : ℕ) < (mergeSlice (pruneTuple nba s x dec i).slice
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm)).length := by
    have h1 : (z : ℕ) < (mergedSlices nba s x dec σs i).length := z.isLt
    rw [mergedSlices_pos nba s x dec σs i hm] at h1
    exact h1
  have hkey : ((mergedSlices nba s x dec σs i).get z).r =
      (mergedEntry (pruneTuple nba s x dec i).slice (σs.choose (pruneTuple nba s x dec i).slice
        (dominantRank nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩).r := by
    have h1 : (mergedSlices nba s x dec σs i).get z =
        (mergeSlice (pruneTuple nba s x dec i).slice (σs.choose (pruneTuple nba s x dec i).slice
          (dominantRank nba s x dec) (mGreen nba s x dec) hm))[(z : ℕ)]'hbndzM :=
      List.getElem_of_eq (mergedSlices_pos nba s x dec σs i hm) _
    rw [h1]
    exact congrArg PreEntry.r (mergeSlice_getElem (σs.choose (pruneTuple nba s x dec i).slice
      (dominantRank nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩ hbndzM)
  obtain ⟨n', hn'grp, hn'r⟩ := mergedEntry_rank_mem (σs.choose (pruneTuple nba s x dec i).slice
    (dominantRank nba s x dec) (mGreen nba s x dec) hm) ⟨(z : ℕ), hbndz⟩
  exact ⟨n', hn'grp, by rw [← hn'r, ← hkey], by rw [← hn'r, ← hkey]; exact hz_raw⟩


/-- **Provenance to a non-empty pre-slice entry (modular `res` step 4aσ):** a
    pruned rank `< k` comes from a non-empty relocated-pre-slice entry `e` (not
    from an emptied rank, which would be green `< k`, contradicting
    `k ≤ domRank`). -/
lemma mRun_k_never_red_res_provenance_entry (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (n' : Fin (pruneTuple nba s x dec i).slice.length)
    (hn'lt : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r < k) :
    ∃ e ∈ ((mReloc nba s x).comps i).toPreSlice, e.s.Nonempty ∧
      e.r = ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r := by
  have hz_r_mem : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r ∈
      (pruneTuple nba s x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  have htrack := consolidated_rank_tracking ((mReloc nba s x).comps i).toPreSlice
    _ hz_r_mem
  rcases htrack with h_rae | ⟨e, he_mem, he_ne, he_r⟩
  · exfalso
    have h_green : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r ∈
        (pruneTuple nba s x dec i).green :=
      (green_iff_in_slice_and_ranksAtEmpty ((mReloc nba s x).comps i).toPreSlice _).mpr
        ⟨hz_r_mem, h_rae⟩
    have hdom : (pruneTuple nba s x dec i).domRank ≤
        ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r :=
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
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (n' : Fin (pruneTuple nba s x dec i).slice.length)
    (hn'lt : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r < k)
    (e : PreEntry Q) (he_mem : e ∈ ((mReloc nba s x).comps i).toPreSlice)
    (he_ne : e.s.Nonempty) (he_r : e.r = ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r) :
    ((pruneTuple nba s x dec i).slice[n']'n'.isLt).s = e.s := by
  have hunique : ∀ e' ∈ ((mReloc nba s x).comps i).toPreSlice, e'.s = e.s → e'.r = e.r :=
    fun e' he' hs' => mReloc_rank_eq_of_set_eq nba σ s x i e e' he_mem he' hs' he_ne
  have he_lt : e.r < (pruneTuple nba s x dec i).domRank := by
    rw [he_r]; exact lt_of_lt_of_le hn'lt kdom
  obtain ⟨ez, hez_mem, hez_s, hez_r⟩ := prune_preserves_low_rank_nonempty
    ((mReloc nba s x).comps i).toPreSlice e he_mem he_ne hunique he_lt
  obtain ⟨n_z, hn_z, hn_z_eq⟩ := List.mem_iff_getElem.mp
    (show ez ∈ (pruneTuple nba s x dec i).slice from hez_mem)
  have hnz_r : ((pruneTuple nba s x dec i).slice[n_z]'hn_z).r = e.r := by
    rw [hn_z_eq]; exact hez_r
  have hsame : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r =
      ((pruneTuple nba s x dec i).slice[n_z]'hn_z).r := (hnz_r.trans he_r).symm
  have hn_eq : n' = ⟨n_z, hn_z⟩ :=
    mPrunedSlice_rank_inj nba σ s x dec i hsame
  have hz_eq : ((pruneTuple nba s x dec i).slice[n']'n'.isLt) = ez := by
    rw [hn_eq]; exact hn_z_eq
  exact (congrArg PreEntry.s hz_eq).trans hez_s


/-- **Provenance assembly (modular `res`, steps 4σ–7):** from the landing `z` with
    `< k` merged raw, produce the group member `n'` and the right-child index
    `j_z` — the ψ-image of a `< k` old-chain member.  Packages:
    `grp n' = z`, `slice[n'].s = rightChild j_z \ Wᵢ`, and
    `rank j_z = z`'s raw (hence `< k`). -/
lemma mRun_k_never_red_res_provenance_jz (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (kdom : k ≤ (pruneTuple nba s x dec i).domRank)
    (hpool : k ≤ s.poolSize)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_raw : ((mergedSlices nba s x dec σs i).get z).r < k) :
    ∃ (n' : Fin (pruneTuple nba s x dec i).slice.length) (j_z : Fin (s.comps i).arity),
      (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).grp n' = (z : ℕ) ∧
      ((pruneTuple nba s x dec i).slice[n']'n'.isLt).s =
        (MComponent.rightChild nba (s.comps i) j_z x
          \ Relocate.Wi σ (mStep nba s x).comps i) ∧
      (((s.comps i).rank j_z : ℕ) = ((mergedSlices nba s x dec σs i).get z).r) ∧
      (((pruneTuple nba s x dec i).slice[n']'n'.isLt).r < k) := by
  obtain ⟨n', hn'grp, hn'r, hn'lt⟩ := mRun_k_never_red_res_group_mem nba σ σs dec s x i k
    hm z hz_raw
  obtain ⟨e, he_mem, he_ne, he_r⟩ := mRun_k_never_red_res_provenance_entry nba σ dec s x i k
    kdom n' hn'lt
  have he_pool : e.r < s.poolSize := by rw [he_r]; exact lt_of_lt_of_le hn'lt hpool
  obtain ⟨j_z, he_s, hjz_r⟩ := mReloc_rank_lt_pool_is_rightChild nba σ s x i e he_mem he_pool
  have hz_set := mRun_k_never_red_res_survivor_set nba σ dec s x i k kdom n' hn'lt e
    he_mem he_ne he_r
  exact ⟨n', j_z, hn'grp, by rw [hz_set]; exact he_s, by rw [← hjz_r, he_r, hn'r], hn'lt⟩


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


/-- **The slot-order endgame of the modular k-never-red residual:** the residual
    slot `n_v` (set `= toPreSlice[t].s`, `t ≤ 2B+1`) sits strictly left of `n'`
    (set `= toPreSlice[2 j_z+1].s`, `2B+1 < 2 j_z+1` since `B < j_z`), so
    `grp n_v < z` (C1-strictness via `lt_k_single`), contradicting the landing
    `z ≤ grp n_v`. -/
lemma mRun_k_never_red_res_slot_order (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (k : ℕ)
    (hm : 0 < (pruneTuple nba s x dec i).slice.length)
    (hdom : k ≤ dominantRank nba s x dec)
    (B : Fin (s.comps i).arity) (t : ℕ)
    (ht : t < ((mReloc nba s x).comps i).toPreSlice.length)
    (htle : t ≤ 2 * (B : ℕ) + 1)
    (htne : (((mReloc nba s x).comps i).toPreSlice[t]'ht).s.Nonempty)
    (n_v : ℕ) (hnv : n_v < (pruneTuple nba s x dec i).slice.length)
    (hset : (((pruneTuple nba s x dec i).slice[n_v]'hnv).s) =
      (((mReloc nba s x).comps i).toPreSlice[t]'ht).s)
    (z : Fin (finalComp nba s x dec σs i).arity)
    (hz_le : (z : ℕ) ≤ (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩)
    (n' : Fin (pruneTuple nba s x dec i).slice.length)
    (hn'grp : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp n' = (z : ℕ))
    (hn'lt : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).r < k)
    (j_z : Fin (s.comps i).arity)
    (hjz_gt_B : (B : ℕ) < (j_z : ℕ))
    (hz_set : ((pruneTuple nba s x dec i).slice[n']'n'.isLt).s =
      MComponent.rightChild nba (s.comps i) j_z x \ Relocate.Wi σ (mStep nba s x).comps i) :
    False := by
  have hdisj := toPreSlice_pairwise_disjoint ((mReloc nba s x).comps i)
  obtain ⟨h21', hset_rc⟩ := mReloc_toPreSlice_rightChild_set nba σ s x i j_z
  have hval : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j_z, (1 : Fin 2))).val
      = 2 * (j_z : ℕ) + 1 := finProdFinEquiv_val_one j_z
  have h21 : 2 * (j_z : ℕ) + 1 < ((mReloc nba s x).comps i).toPreSlice.length := by
    rw [← hval]; exact h21'
  have hset21 : (((mReloc nba s x).comps i).toPreSlice[2 * (j_z : ℕ) + 1]'h21).s =
      MComponent.rightChild nba (s.comps i) j_z x \ Relocate.Wi σ (mStep nba s x).comps i := by
    have hget : ((mReloc nba s x).comps i).toPreSlice.get ⟨2 * (j_z : ℕ) + 1, h21⟩ =
        ((mReloc nba s x).comps i).toPreSlice.get ⟨(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j_z, (1 : Fin 2))).val, h21'⟩ := congrArg _ (Fin.ext hval.symm)
    exact (congrArg PreEntry.s hget).trans hset_rc
  have hne21 : (((mReloc nba s x).comps i).toPreSlice[2 * (j_z : ℕ) + 1]'h21).s.Nonempty := by
    rw [hset21, ← hz_set]
    exact prune_keeps_nonempty _ _ (List.getElem_mem _)
  have hm_s : ((pruneTuple nba s x dec i).slice[(n' : ℕ)]'n'.isLt).s =
      (((mReloc nba s x).comps i).toPreSlice[2 * (j_z : ℕ) + 1]'h21).s := by
    rw [hset21]; exact hz_set
  have hz_slot : (n' : ℕ) =
      ((((mReloc nba s x).comps i).toPreSlice.take (2 * (j_z : ℕ) + 1)).filter
        (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count _ hdisj _ h21 hne21 _ n'.isLt hm_s
  have hv_slot : (n_v : ℕ) =
      ((((mReloc nba s x).comps i).toPreSlice.take t).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count _ hdisj t ht htne _ hnv hset
  have hσ : ((((mReloc nba s x).comps i).toPreSlice.take t).filter (·.s.Nonempty)).length <
      ((((mReloc nba s x).comps i).toPreSlice.take (2 * (j_z : ℕ) + 1)).filter
        (·.s.Nonempty)).length :=
    filter_nonempty_position_lt _ t _ ht h21 (by omega) htne
  rw [← hz_slot, ← hv_slot] at hσ
  have hnslt2 : n_v < (n' : ℕ) := by omega
  have hmono2 := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
    (mGreen nba s x dec) hm).mono ⟨n_v, hnv⟩ n' (Nat.le_of_lt hnslt2)
  have hstrict : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
      (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ < (z : ℕ) := by
    rcases Nat.lt_or_ge ((σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩) (z : ℕ) with h | h
    · exact h
    · have hn'veq : (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
          (mGreen nba s x dec) hm).grp ⟨n_v, hnv⟩ = (σs.choose (pruneTuple nba s x dec i).slice
          (dominantRank nba s x dec) (mGreen nba s x dec) hm).grp n' := by omega
      have hsing := (σs.choose (pruneTuple nba s x dec i).slice (dominantRank nba s x dec)
        (mGreen nba s x dec) hm).lt_k_single n' (lt_of_lt_of_le hn'lt hdom) ⟨n_v, hnv⟩ hn'veq
      exact absurd hsing (Nat.ne_of_lt hnslt2)
  exact (Nat.not_le.mpr hstrict) hz_le


omit [Fintype Q] in
/-- **The relocated left-child entry's set:** the relocated pre-slice entry at
    the left-child index of `j` has set `MComponent.leftChild j \ Wᵢ` (the step
    entry `mStep_leftChild_set` mapped by `\ Wᵢ`, before the `S_new`).  Left-twin
    of `mReloc_toPreSlice_rightChild_set`. -/
lemma mReloc_toPreSlice_leftChild_set (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (0 : Fin 2))).val
        < ((mReloc nba s x).comps i).toPreSlice.length),
      (((mReloc nba s x).comps i).toPreSlice[(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j, (0 : Fin 2))).val]'h).s =
        MComponent.leftChild nba (s.comps i) j x \ Relocate.Wi σ (mStep nba s x).comps i := by
  obtain ⟨hstep, hset⟩ := mStep_leftChild_set nba σ s x i j
  rw [mReloc_toPreSlice]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_singleton]
    have := hstep; omega
  · rw [List.getElem_append_left (by rw [List.length_map]; exact hstep), List.getElem_map]
    exact congrArg (· \ Relocate.Wi σ (mStep nba s x).comps i) hset


omit [Fintype Q] in
/-- **The relocated right-child entry's rank:** the relocated pre-slice entry at
    the right-child index of `j` has rank `(s.comps i).rank j` (rank-twin of
    `mReloc_toPreSlice_rightChild_set`; the map preserves `.r`). -/
lemma mReloc_toPreSlice_rightChild_rank (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (i : Fin σ.m) (j : Fin (s.comps i).arity) :
    ∃ (h : (finProdFinEquiv (m := (s.comps i).arity) (n := 2) (j, (1 : Fin 2))).val
        < ((mReloc nba s x).comps i).toPreSlice.length),
      (((mReloc nba s x).comps i).toPreSlice[(finProdFinEquiv (m := (s.comps i).arity)
          (n := 2) (j, (1 : Fin 2))).val]'h).r =
        ((s.comps i).rank j : ℕ) := by
  obtain ⟨hstep, hset⟩ := mStep_rightChild_rank nba σ s x i j
  rw [mReloc_toPreSlice]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, List.length_map, List.length_singleton]
    have := hstep; omega
  · rw [List.getElem_append_left (by rw [List.length_map]; exact hstep), List.getElem_map]
    exact hset

/-- **Red ranks are relocated-slice ranks:** every `red` rank of `pruneTuple i` lies in
    the relocated pre-slice's rank list (via `imgAlphaHat`). -/
lemma pruneTuple_red_subset (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin σ.m) :
    (pruneTuple nba s x dec i).red ⊆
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
lemma pruneTuple_red_not_mem_of_reloc_mem (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {i j : Fin σ.m} (hij : i ≠ j) {r : ℕ}
    (hr : r ∈ ((mReloc nba s x).comps i).toPreSlice.map (·.r)) :
    r ∉ (pruneTuple nba s x dec j).red := by
  intro hrj
  have hj := pruneTuple_red_subset nba σ s x dec j hrj
  simp only [MComponent.toPreSlice, List.map_ofFn, List.mem_ofFn] at hr hj
  obtain ⟨p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hj
  have heq : ((mReloc nba s x).comps i).rank p = ((mReloc nba s x).comps j).rank q :=
    Fin.ext (hp.trans hq.symm)
  exact Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint i j hij)
    (Set.mem_range.mpr ⟨p, rfl⟩) (heq ▸ Set.mem_range.mpr ⟨q, rfl⟩)

/-- **A red rank disappears from the global rank pool:** every rank surviving
    into `allRanks` is a pruned rank of its tuple.  Rank-set disjointness forces
    that tuple to be the red rank's own tuple, contradicting `red_iff`. -/
lemma pruneTuple_red_not_mem_allRanks (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (s : MacroState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {i : Fin σ.m} {r : ℕ}
    (hr : r ∈ (pruneTuple nba s x dec i).red) :
    r ∉ allRanks nba s x dec σs := by
  intro hmem
  rw [allRanks, List.mem_flatten] at hmem
  obtain ⟨l, hl, hrl⟩ := hmem
  rw [List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  have hrpr : r ∈ (pruneTuple nba s x dec j).slice.map (·.r) :=
    mergedSlices_rank_mem_pruned nba σ σs dec s x j r hrl
  by_cases hji : j = i
  · subst j
    exact (red_iff ((mReloc nba s x).comps i).toPreSlice (dec := dec) r).mp hr |>.2 hrpr
  · have hrreloc : r ∈ ((mReloc nba s x).comps j).toPreSlice.map (·.r) :=
      prune_slice_ranks_subset _ (dec := dec) r hrpr
    exact pruneTuple_red_not_mem_of_reloc_mem nba σ s x dec hji hrreloc hr

/-- **Event nonemptiness at hits from the pool bound:** if `k ≤ poolSize`,
    the empty-event sentinel `stepPool + m + 1` is strictly larger than `k`.
    Thus a step with `dominantRank = k` must have a genuine event. -/
lemma mRun_hev_at_hits_of_pool (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (k N : ℕ)
    (hpool : ∀ n ≥ N, k ≤ (runMacroState nba σ σs w n).poolSize) :
    ∀ᶠ n in Filter.atTop, dominantRank nba (runMacroState nba σ σs w n) (w n) (ambientDec Q) = k →
      (mEvents nba (runMacroState nba σ σs w n) (w n) (ambientDec Q)).Nonempty := by
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn hmk => ?_⟩
  by_contra hev
  unfold dominantRank at hmk
  rw [dite_eq_right hev] at hmk
  have hle := hpool n hn
  simp only [MacroState.stepPool] at hmk
  omega

end LeanNbadet.Determinize
