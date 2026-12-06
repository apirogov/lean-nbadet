/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness
public import LeanNbadet.Determinize.Modular.GlobalProfileMono

/-!
# Correctness of the deterministic-SCC heuristic

This file proves the language theorem for the deterministic-SCC component rule
on the all-accepting single-tuple class.  The deterministic rule skips the
left/right split and therefore needs its own rank-order and prune analysis; it
then shares the faithful parity acceptance argument with the breakpoint
heuristic.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

/-- The deterministic rule's step entry at a flat position. -/
lemma detStep_getElem (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (i : ℕ)
    (hi : i < ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
      poolSize' h).toPreSlice.length) :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
        poolSize' h).toPreSlice[i]'hi
      = (⟨c.reducedSucc nba ⟨i, by
            simpa [deterministicComponentRule, MComponent.toPreSlice] using hi⟩ x,
          (c.rank ⟨i, by
            simpa [deterministicComponentRule, MComponent.toPreSlice] using hi⟩).val⟩ :
        PreEntry Q) := by
  rw [toPreSlice_getElem]
  simp only [deterministicComponentRule]
  simp

/-- The deterministic rule's step entry at position `j`. -/
lemma detStep_entry (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (j : Fin c.arity) :
    ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
        poolSize' h).toPreSlice[j]'(by
      simp only [deterministicComponentRule, MComponent.toPreSlice_length]; exact j.isLt)
      = (⟨c.reducedSucc nba j x, (c.rank j).val⟩ : PreEntry Q) := by
  have hl : ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
      poolSize' h).toPreSlice[j.val]? =
      some (⟨c.reducedSucc nba j x, (c.rank j).val⟩ : PreEntry Q) := by
    simp only [deterministicComponentRule, MComponent.toPreSlice, List.getElem?_ofFn]
    simp [j.isLt]
  exact (List.getElem?_eq_some_iff.mp hl).choose_spec


/-- A successor of a tracked state is claimed by a reduced-successor position
    at or left of the source position. -/
lemma existsReducedSuccLeOfMemSet (nba : NA.Buchi Q Symbol)
    {poolSize : ℕ} (c : MComponent Q poolSize) (x : Symbol)
    {q q' : Q} (pos : Fin c.arity) (hq : q ∈ c.sets pos) (htr : nba.Tr q x q') :
    ∃ p : Fin c.arity, q' ∈ c.reducedSucc nba p x ∧ (p : ℕ) ≤ (pos : ℕ) := by
  have hq' : q' ∈ nba.setImage c.Qt x :=
    LTS.mem_setImage.mpr ⟨q, (MComponent.mem_Qt (c := c)).mpr ⟨pos, hq⟩, htr⟩
  rw [← MComponent.reducedSucc_union_eq_image] at hq'
  simp only [Set.mem_iUnion] at hq'
  obtain ⟨p, hp⟩ := hq'
  refine ⟨p, hp, ?_⟩
  by_contra hle
  have hpgt : (pos : ℕ) < (p : ℕ) := by omega
  have hsub : c.sets pos ⊆ c.leftUnion p := by
    intro r hr
    exact Set.mem_iUnion.mpr ⟨⟨pos, hpgt⟩, hr⟩
  have himg : q' ∈ nba.setImage (c.leftUnion p) x :=
    LTS.mem_setImage.mpr ⟨q, hsub hq, htr⟩
  exact hp.2 himg

/-- The deterministic step pre-slice has position-monotone ranks whenever the
    component ranks are position-monotone. -/
lemma detStep_rankMono (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (hmono : c.RankMono) :
    PreSliceRankMono
      ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba c x off
        poolSize' h).toPreSlice := by
  intro i j hi hj hij
  have hi' : i < c.arity := by
    simpa only [MComponent.toPreSlice_length, deterministicComponentRule] using hi
  have hj' : j < c.arity := by
    simpa only [MComponent.toPreSlice_length, deterministicComponentRule] using hj
  rw [detStep_getElem nba c x off poolSize' h i hi,
    detStep_getElem nba c x off poolSize' h j hj]
  exact hmono ⟨i, hi'⟩ ⟨j, hj'⟩ hij

/-- The deterministic family's post-step store is empty. -/
@[simp] lemma det_stepStoreFam_eq_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) :
    s.stepStoreFam (deterministicPluginFamily σ) nba x = ∅ := by
  simp only [RawState.stepStoreFam, RawState.stepStoreOf, deterministicPluginFamily, emptyStoreRule]

/-- With `prt = univ`, the deterministic component has no wrong states. -/
lemma det_WiFam_eq_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) (hprt : σ.prt i = (Set.univ : Set Q)) :
    s.WiFam (deterministicPluginFamily σ) nba x i = ∅ := by
  simp only [RawState.WiFam, RawState.WiOf, hprt, Set.sdiff_univ]

/-- With `prt = univ` and an empty store, the deterministic component has no
    incoming relocated states. -/
lemma det_SnewFam_eq_empty (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    s.SnewFam (deterministicPluginFamily σ) nba x i = ∅ := by
  have hwall : s.WallFam (deterministicPluginFamily σ) nba x = ∅ := by
    rw [RawState.WallFam, RawState.WallOf]
    rw [show (deterministicPluginFamily (Symbol := Symbol) σ).store.carrier
        (s.stepStoreFam (deterministicPluginFamily σ) nba x) = ∅ by
      simp [deterministicPluginFamily, emptyStoreRule, RawState.stepStoreFam, RawState.stepStoreOf]]
    rw [show (⋃ j, s.WiFam (deterministicPluginFamily σ) nba x j) = ∅ from
      Set.iUnion_eq_empty.mpr fun j => det_WiFam_eq_empty nba s x j (hprt j)]
    simp
  simp only [RawState.SnewFam, RawState.SnewOf, hwall, Set.empty_inter, Set.empty_sdiff]

/-- The relocated deterministic pre-slice is the stepped pre-slice followed by
    one empty set carrying the fresh rank. -/
lemma det_relocCompFam_toPreSlice (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice
      = (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.map
          (fun e => (⟨e.s, e.r⟩ : PreEntry Q))
        ++ [(⟨∅, s.stepPool + i.val⟩ : PreEntry Q)] := by
  have hwrong : s.WiFam (deterministicPluginFamily σ) nba x i = ∅ :=
    det_WiFam_eq_empty nba s x i (hprt i)
  have hnew : s.SnewFam (deterministicPluginFamily σ) nba x i = ∅ :=
    det_SnewFam_eq_empty nba s x i hprt
  have hin : Disjoint (s.SnewFam (deterministicPluginFamily σ) nba x i)
      (s.stepCompFam (deterministicPluginFamily σ) nba x i).Qt := by
    rw [RawState.SnewFam, RawState.SnewOf]
    refine Set.disjoint_left.mpr ?_
    intro q hq hq'
    exact hq.2 hq'
  change (standardRelocate (s.stepCompFam (deterministicPluginFamily σ) nba x i)
      (s.WiFam (deterministicPluginFamily σ) nba x i)
      (s.SnewFam (deterministicPluginFamily σ) nba x i)
      (s.stepPool + i.val) (s.stepPool + σ.m) (by have := i.isLt; omega)
      (by omega) (by omega) hin).toPreSlice = _
  rw [toPreSlice_standardRelocate, hwrong, hnew]
  simp

/-- Standard relocation preserves position-monotone ranks when the fresh rank
    is above every old rank. -/
lemma standardRelocate_rankMono (c : MComponent Q poolSize)
    (wrong incoming : Set Q) (freshRank poolSize' : ℕ)
    (hfresh : freshRank < poolSize') (hle : poolSize ≤ poolSize')
    (hpoolFresh : poolSize ≤ freshRank) (hin : Disjoint incoming c.Qt)
    (hmono : c.RankMono) (hbig : ∀ j, (c.rank j).val < freshRank) :
    (standardRelocate c wrong incoming freshRank poolSize'
      hfresh hle hpoolFresh hin).RankMono := by
  intro a b hab
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => exact absurd rfl (ne_of_lt hab)
    | cast j =>
      exfalso
      have hv : (Fin.last c.arity : ℕ) < (Fin.castSucc j : ℕ) := hab
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      have := j.isLt
      omega
  | cast i =>
    cases b using Fin.lastCases with
    | last =>
      rw [standardRelocate_rank_castSucc, standardRelocate_rank_last]
      exact hbig i
    | cast j =>
      rw [standardRelocate_rank_castSucc, standardRelocate_rank_castSucc]
      exact hmono i j (by simpa using hab)

/-- Deterministic relocation is standard relocation with empty wrong/incoming
    sets. -/
lemma det_relocCompFam_eq_standard (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) :
    s.relocCompFam (deterministicPluginFamily σ) nba x i
      = standardRelocate (s.stepCompFam (deterministicPluginFamily σ) nba x i)
          (s.WiFam (deterministicPluginFamily σ) nba x i)
          (s.SnewFam (deterministicPluginFamily σ) nba x i)
          (s.stepPool + i.val) (s.stepPool + σ.m)
          (by have := i.isLt; omega) (by omega) (by omega)
          (by
            rw [RawState.SnewFam, RawState.SnewOf]
            refine Set.disjoint_left.mpr ?_
            intro q hq hq'
            exact hq.2 hq') := by
  rfl


/-- The deterministic relocated pre-slice is the stepped pre-slice with the
    wrong set removed, followed by the incoming set with the fresh rank. -/
lemma detRelocPreSlice (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) :
    (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice
      = (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.map
          (fun e => (⟨e.s \ s.WiFam (deterministicPluginFamily σ) nba x i, e.r⟩ : PreEntry Q))
        ++ [(⟨s.SnewFam (deterministicPluginFamily σ) nba x i,
            s.stepPool + i.val⟩ : PreEntry Q)] := by
  rw [det_relocCompFam_eq_standard, toPreSlice_standardRelocate]


/-- The relocated pre-slice entry carrying a tracked successor has rank at most
    the successor's source rank. -/
lemma detRelocPreSliceEntryRankLe (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m)
    {q q' : Q} (pos : Fin (s.comps i).arity) (hmono : (s.comps i).RankMono)
    (hq : q ∈ (s.comps i).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    ∃ (p : Fin (s.comps i).arity)
      (hp : p.val < (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length),
      q' ∈ ((s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[p.val]'hp).s ∧
      ((s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[p.val]'hp).r
        ≤ ((s.comps i).rank pos).val := by
  obtain ⟨p, hp, hple⟩ := existsReducedSuccLeOfMemSet nba (s.comps i) x pos hq htr
  have hstepEntry : q' ∈ (s.stepCompFam (deterministicPluginFamily σ) nba x i).sets p := by
    simpa only [RawState.stepCompFam,
      RawState.stepCompOf,
      deterministicPluginFamily,
      deterministicFamily,
      deterministicComponentRule] using hp
  have hstepEntryPs : q' ∈ ((s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[p.val]'
      (by rw [MComponent.toPreSlice_length]; exact p.isLt)).s := by
    rw [toPreSlice_getElem]
    change q' ∈ (s.stepCompFam (deterministicPluginFamily σ) nba x i).sets p
    exact hstepEntry
  have hstepRank : ((s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[p.val]'
      (by rw [MComponent.toPreSlice_length]; exact p.isLt)).r
      = ((s.comps i).rank p).val := by
    rw [toPreSlice_getElem]
    simp only [RawState.stepCompFam,
      RawState.stepCompOf,
      deterministicPluginFamily,
      deterministicFamily,
      deterministicComponentRule, Fin.val_castLE]
  have hlen : p.val < (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length]
    have har : (s.relocCompFam (deterministicPluginFamily σ) nba x i).arity
        = (s.comps i).arity + 1 := by
      rw [det_relocCompFam_eq_standard]
      rfl
    rw [har]
    omega
  refine ⟨p, hlen, ?_, ?_⟩
  · simp only [detRelocPreSlice nba s x i]
    rw [List.getElem_append_left (by
      rw [List.length_map, MComponent.toPreSlice_length]
      simpa only [RawState.stepCompFam,
        RawState.stepCompOf,
        deterministicPluginFamily,
        deterministicFamily,
        deterministicComponentRule] using p.isLt)]
    rw [List.getElem_map]
    exact ⟨hstepEntryPs, fun hqW => hqW.2 hprt⟩
  · simp only [detRelocPreSlice nba s x i]
    rw [List.getElem_append_left (by
      rw [List.length_map, MComponent.toPreSlice_length]
      simpa only [RawState.stepCompFam,
        RawState.stepCompOf,
        deterministicPluginFamily,
        deterministicFamily,
        deterministicComponentRule] using p.isLt)]
    rw [List.getElem_map]
    rw [hstepRank]
    rcases Nat.lt_or_eq_of_le hple with hlt | heq
    · exact le_of_lt (hmono p pos hlt)
    · have hpq : p = pos := Fin.ext heq
      subst hpq
      exact le_rfl


/-- Relocation preserves position-monotone ranks in the deterministic family. -/
lemma det_relocCompFam_rankMono (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) (hmono : (s.comps i).RankMono) :
    (s.relocCompFam (deterministicPluginFamily σ) nba x i).RankMono := by
  rw [det_relocCompFam_eq_standard]
  refine standardRelocate_rankMono _ _ _ _ _ _ _ _ _ hmono ?_
  intro j
  have hrank := (s.comps i).rank j
  have hbound := s.stepPool_bound i
  have := hrank.isLt
  omega

/-- Position-monotone component ranks give a position-monotone pre-slice. -/
lemma MComponent.rankMono_toPreSlice (c : MComponent Q poolSize) (h : c.RankMono) :
    PreSliceRankMono c.toPreSlice := by
  intro i j hi hj hij
  rw [toPreSlice_getElem, toPreSlice_getElem]
  exact h ⟨i, by simpa [MComponent.toPreSlice_length] using hi⟩
    ⟨j, by simpa [MComponent.toPreSlice_length] using hj⟩ hij

/-- A nonempty entry whose position starts a rank-monotone block survives
    `prune` with exactly its own rank. -/
lemma prune_survivor_rank_eq_of_rankMono (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hmono : PreSliceRankMono ps) (i : ℕ) (hi : i < ps.length)
    (hne : (ps[i]'hi).s.Nonempty) :
    ∃ e ∈ (prune ps).slice, e.s = (ps[i]'hi).s ∧ e.r = (ps[i]'hi).r := by
  let h : PreEntry Q := ps[i]'hi
  have htr : ∀ j (hj : j < ps.length) (e : PreEntry Q), ps[j]'hj = e →
      i < j → ¬ e.s.Nonempty → h.r ≤ e.r := by
    intro j hj e he hij _hene
    rw [← he]
    exact le_of_lt (hmono i j hi hj hij)
  obtain ⟨e, he, hes, her⟩ :=
    prune_survivor_rank_ge ps i hi h rfl h.r hne le_rfl htr
  obtain ⟨e', he', he's, he'r⟩ :=
    nonempty_entry_survives_prune_rank_le ps h (List.getElem_mem hi) hne
  have hset : e'.s = e.s := by rw [he's, hes]
  obtain ⟨m, hm, hem⟩ := List.mem_iff_getElem.mp he
  obtain ⟨n, hn, hen⟩ := List.mem_iff_getElem.mp he'
  have hmn : m = n := prune_slice_set_injective ps hdisj m n hm hn (by
    rw [hem, hen, hset])
  have hrank_eq : e'.r = e.r := by
    have heq1 : (prune ps).slice[m]? = some e := by
      rw [List.getElem?_eq_getElem hm, hem]
    have heq2 : (prune ps).slice[n]? = some e' := by
      rw [List.getElem?_eq_getElem hn, hen]
    rw [← hmn] at heq2
    have hee : e = e' := Option.some.inj (heq1.symm.trans heq2)
    rw [hee]
  refine ⟨e', he', he's, ?_⟩
  have : e.r = h.r := le_antisymm (by simpa [hrank_eq] using he'r) her
  simpa [h] using hrank_eq.trans this

/-- `prune` preserves position-monotone ranks when the slice sets are
    pairwise disjoint. -/
lemma prune_slice_rankMono_of_rankMono (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (hmono : PreSliceRankMono ps) :
    PreSliceRankMono (prune ps).slice := by
  intro m n hm hn hmn
  have hne_m : ((prune ps).slice[m]'hm).s.Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem hm)
  have hne_n : ((prune ps).slice[n]'hn).s.Nonempty :=
    prune_keeps_nonempty ps _ (List.getElem_mem hn)
  obtain ⟨i, hi, his, hine⟩ := prune_slice_mem_s_of_nonempty ps m hm hne_m
  obtain ⟨j, hj, hjs, hjne⟩ := prune_slice_mem_s_of_nonempty ps n hn hne_n
  have hmi : m = ((ps.take i).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj i hi hine m hm his.symm
  have hnj : n = ((ps.take j).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj j hj hjne n hn hjs.symm
  have hij : i < j := by
    by_contra hnot
    have hji : j ≤ i := by omega
    have hle := filter_nonempty_position_mono ps j i hji
    omega
  obtain ⟨e_m, he_m, hes_m, her_m⟩ :=
    prune_survivor_rank_eq_of_rankMono ps hdisj hmono i hi hine
  obtain ⟨e_n, he_n, hes_n, her_n⟩ :=
    prune_survivor_rank_eq_of_rankMono ps hdisj hmono j hj hjne
  have hset_m : e_m.s = ((prune ps).slice[m]'hm).s := by
    rw [hes_m]; exact his
  have hset_n : e_n.s = ((prune ps).slice[n]'hn).s := by
    rw [hes_n]; exact hjs
  obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp he_m
  obtain ⟨b, hb, heb⟩ := List.mem_iff_getElem.mp he_n
  have ham : a = m := prune_slice_set_injective ps hdisj a m ha hm (by
    rw [hea, hset_m])
  have hbn : b = n := prune_slice_set_injective ps hdisj b n hb hn (by
    rw [heb, hset_n])
  have hrank_m : ((prune ps).slice[m]'hm).r = (ps[i]'hi).r := by
    have heq : (prune ps).slice[m]? = some e_m := by
      rw [← ham, List.getElem?_eq_getElem ha, hea]
    rw [List.getElem?_eq_getElem hm] at heq
    have := congrArg PreEntry.r (Option.some.inj heq)
    rw [this, her_m]
  have hrank_n : ((prune ps).slice[n]'hn).r = (ps[j]'hj).r := by
    have heq : (prune ps).slice[n]? = some e_n := by
      rw [← hbn, List.getElem?_eq_getElem hb, heb]
    rw [List.getElem?_eq_getElem hn] at heq
    have := congrArg PreEntry.r (Option.some.inj heq)
    rw [this, her_n]
  rw [hrank_m, hrank_n]
  exact hmono i j hi hj hij


/-- The pruned survivor carrying a tracked successor has rank at most the
    successor's source rank. -/
lemma detPruneRankLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    {q q' : Q} (pos : Fin (s.comps i).arity) (hmono : (s.comps i).RankMono)
    (hq : q ∈ (s.comps i).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    ∃ (l : Fin ((s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice).length),
      q' ∈ (((s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice).get l).s ∧
      (((s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice).get l).r
        ≤ ((s.comps i).rank pos).val := by
  obtain ⟨p, hp, hq'ps, hrps⟩ := detRelocPreSliceEntryRankLe nba s x i pos hmono hq htr hprt
  let ps := (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice
  have hmonoPs : PreSliceRankMono ps :=
    MComponent.rankMono_toPreSlice _ (det_relocCompFam_rankMono nba s x i hmono)
  have hne : (ps[p.val]'hp).s.Nonempty := ⟨q', hq'ps⟩
  obtain ⟨e, he, hes, her⟩ := prune_survivor_rank_eq_of_rankMono ps
    (toPreSlice_pairwise_disjoint _) hmonoPs p.val hp hne
  have hq'e : q' ∈ e.s := by rw [hes]; exact hq'ps
  have he_pr : e ∈ (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice := by
    simpa [ps, RawState.pruneCompFam] using he
  have her_le : e.r ≤ ((s.comps i).rank pos).val := by
    rw [her]; exact hrps
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he_pr
  refine ⟨⟨l, hl⟩, ?_, ?_⟩
  · rw [List.get_eq_getElem]
    rw [hle]
    exact hq'e
  · rw [List.get_eq_getElem]
    rw [hle]
    exact her_le

/-- The merged entry carrying a tracked successor has rank at most the
    successor's source rank. -/
lemma detPruneMergedRankLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q)
    {q q' : Q} (pos : Fin (s.comps i).arity) (hmono : (s.comps i).RankMono)
    (hq : q ∈ (s.comps i).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    ∃ (j : Fin (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length),
      q' ∈ ((s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get j).s ∧
      ((s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get j).r
        ≤ ((s.comps i).rank pos).val := by
  obtain ⟨p, hp, hq'ps, hrps⟩ := detRelocPreSliceEntryRankLe nba s x i pos hmono hq htr hprt
  let ps := (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice
  have hmonoPs : PreSliceRankMono ps :=
    MComponent.rankMono_toPreSlice _ (det_relocCompFam_rankMono nba s x i hmono)
  have hne : (ps[p.val]'hp).s.Nonempty := ⟨q', hq'ps⟩
  obtain ⟨e, he, hes, her⟩ := prune_survivor_rank_eq_of_rankMono ps
    (toPreSlice_pairwise_disjoint _) hmonoPs p.val hp hne
  have hq'e : q' ∈ e.s := by rw [hes]; exact hq'ps
  have he_pr : e ∈ (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice := by
    simpa [ps, RawState.pruneCompFam] using he
  have her_le : e.r ≤ ((s.comps i).rank pos).val := by
    rw [her]; exact hrps
  let pr := (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice
  have hm : 0 < pr.length := List.length_pos_of_mem he_pr
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he_pr
  let lf : Fin pr.length := ⟨l, hl⟩
  have hlef : pr[lf.val] = e := hle
  let σm : MergeSpec pr (s.mKFam (deterministicPluginFamily σ) nba x dec) :=
    σs.choose pr (s.mKFam (deterministicPluginFamily σ) nba x dec)
      (s.greenFam (deterministicPluginFamily σ) nba x dec) hm
  let slot : Fin (σm.grpMax + 1) := ⟨σm.grp lf, mergeSlotOf_lt_grpMax σm lf⟩
  have hmsEq : s.mergedFam (deterministicPluginFamily σ) nba x dec σs i
      = mergeSlice pr σm := by
    rw [RawState.mergedPosFam s (deterministicPluginFamily σ) nba x dec σs i hm]
  have hlenM : (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length
      = (mergeSlice pr σm).length := congrArg List.length hmsEq
  let jm : Fin (mergeSlice pr σm).length :=
    ⟨slot.val, by rw [mergeSlice_length]; exact slot.isLt⟩
  have hgetSlice : (mergeSlice pr σm).get jm = mergedEntry pr σm slot := by
    rw [List.get_eq_getElem]
    change (List.ofFn (mergedEntry pr σm))[jm.val] = mergedEntry pr σm slot
    rw [List.getElem_ofFn]
  let j : Fin (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length :=
    ⟨slot.val, by rw [hlenM]; exact jm.isLt⟩
  have hget : (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get j
      = mergedEntry pr σm slot := by
    simpa [hmsEq] using hgetSlice
  refine ⟨j, ?_, ?_⟩
  · rw [hget, mem_mergedEntry_s]
    exact ⟨lf, rfl, by simpa [hlef] using hq'e⟩
  · rw [hget]
    have hle_rank : (mergedEntry pr σm slot).r ≤ pr[lf].r :=
      mergedEntry_rank_le_of_grp' σm lf slot rfl
    have hle_e : pr[lf].r = e.r := by
      simpa [lf] using congrArg PreEntry.r hle
    rw [hle_e] at hle_rank
    exact hle_rank.trans her_le


/-- The merged entry containing a pruned survivor's state has rank at most that
    survivor's rank. -/
lemma detMergedLeOfPruned [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {e : PreEntry Q} {q' : Q}
    (he : e ∈ (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice)
    (hq' : q' ∈ e.s) :
    ∃ (j : Fin (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length),
      q' ∈ ((s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get j).s ∧
      ((s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get j).r ≤ e.r := by
  let pr := (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice
  have hm : 0 < pr.length := List.length_pos_of_mem he
  obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp he
  let lf : Fin pr.length := ⟨l, hl⟩
  let σm : MergeSpec pr (s.mKFam (deterministicPluginFamily σ) nba x dec) :=
    σs.choose pr (s.mKFam (deterministicPluginFamily σ) nba x dec)
      (s.greenFam (deterministicPluginFamily σ) nba x dec) hm
  let slot : Fin (σm.grpMax + 1) := ⟨σm.grp lf, mergeSlotOf_lt_grpMax σm lf⟩
  have hmsEq : s.mergedFam (deterministicPluginFamily σ) nba x dec σs i
      = mergeSlice pr σm := by
    rw [RawState.mergedPosFam s (deterministicPluginFamily σ) nba x dec σs i hm]
  have hlenM : (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length
      = (mergeSlice pr σm).length := congrArg List.length hmsEq
  let jm : Fin (mergeSlice pr σm).length :=
    ⟨slot.val, by rw [mergeSlice_length]; exact slot.isLt⟩
  have hgetSlice : (mergeSlice pr σm).get jm = mergedEntry pr σm slot := by
    rw [List.get_eq_getElem]
    change (List.ofFn (mergedEntry pr σm))[jm.val] = mergedEntry pr σm slot
    rw [List.getElem_ofFn]
  let j : Fin (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length :=
    ⟨slot.val, by rw [hlenM]; exact jm.isLt⟩
  have hget : (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get j
      = mergedEntry pr σm slot := by
    simpa [hmsEq] using hgetSlice
  refine ⟨j, ?_, ?_⟩
  · rw [hget, mem_mergedEntry_s]
    have hpr : pr[lf] = e := by simpa [lf] using hle
    exact ⟨lf, rfl, by rw [hpr]; exact hq'⟩
  · rw [hget]
    have hle_rank : (mergedEntry pr σm slot).r ≤ pr[lf].r :=
      mergedEntry_rank_le_of_grp' σm lf slot rfl
    have hle_e : pr[lf].r = e.r := by
      simpa [lf] using congrArg PreEntry.r hle
    rw [hle_e] at hle_rank
    exact hle_rank

/-- The final deterministic-tuple entry carrying a tracked successor has rank
    at most the successor's source rank. -/
lemma detFinalStepTrackedRankLe [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol) (i : Fin σ.m) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q)
    {q q' : Q} (pos : Fin (s.comps i).arity) (hmono : (s.comps i).RankMono)
    (hq : q ∈ (s.comps i).sets pos) (htr : nba.Tr q x q') (hprt : q' ∈ σ.prt i) :
    ∃ (j : Fin (((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).arity)),
      q' ∈ ((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).sets j ∧
      (((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).rank j).val
        ≤ ((s.comps i).rank pos).val := by
  obtain ⟨jm, hmem, hrank⟩ := detPruneMergedRankLe nba s x i dec σs pos hmono hq htr hprt
  have hnod : ((s.allRanksFam (deterministicPluginFamily σ) nba x dec σs)).Nodup :=
    RawState.allRanksFam_nodup (deterministicPluginFamily σ) nba s x dec σs
  let j : Fin (((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).arity) :=
    ⟨jm.val, by
      change jm.val < (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).length
      exact jm.isLt⟩
  refine ⟨j, ?_, ?_⟩
  · change q' ∈ ((s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get jm).s
    exact hmem
  · change (rankShift (s.allRanksFam (deterministicPluginFamily σ) nba x dec σs)
      ((s.mergedFam (deterministicPluginFamily σ) nba x dec σs i).get jm).r)
        ≤ ((s.comps i).rank pos).val
    exact (rankShift_le_self_of_nodup hnod _).trans hrank

/-- Deterministic transitions preserve position-monotone ranks. -/
lemma det_finalStep_rankMono [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hmono : (s.comps i).RankMono) :
    ((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).RankMono := by
  have hreloc := det_relocCompFam_rankMono nba s x i hmono
  have hrelocPs : PreSliceRankMono
      (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice :=
    MComponent.rankMono_toPreSlice _ hreloc
  have hprune : PreSliceRankMono
      (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice := by
    rw [RawState.pruneCompFam]
    exact prune_slice_rankMono_of_rankMono _
      (toPreSlice_pairwise_disjoint _) hrelocPs
  have hmerged : PreSliceRankMono
      (s.mergedFam (deterministicPluginFamily σ) nba x dec σs i) := by
    by_cases hm : 0 < (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice.length
    · rw [RawState.mergedPosFam s (deterministicPluginFamily σ) nba x dec σs i hm]
      exact mergeSlice_rankMono _ hprune
    · rw [RawState.mergedNegFam s (deterministicPluginFamily σ) nba x dec σs i hm]
      intro a b ha hb
      simp at ha
  exact finalCompCFam_rankMono (deterministicPluginFamily σ) nba s x dec σs i hmerged


/-- The rank-order invariant holds at every step of the deterministic run. -/
lemma det_run_RankMono [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m) :
    ∀ n, ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ)
        w n).comps i).RankMono := by
  intro n
  induction n with
  | zero =>
    have har : ((RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ).comps i).arity
        ≤ 1 := by simp [RawState.initFam]
    exact MComponent.rankMono_of_arity_le_one _ har
  | succ n ih =>
    have := det_finalStep_rankMono nba
      (RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
      (w n) dec σs i ih
    simpa only [RawState.runFam_succ] using this

/-- Along a tracked run, the deterministic-tuple rank attached to the run's
    state is non-increasing. -/
lemma detRunRankNonincrease [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∃ r : ℕ → ℕ,
      (∀ n, ∃ p : Fin (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps
            i).arity),
        u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps
            i).sets p ∧
        r n = (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps
            i).rank p).val) ∧
      ∀ n, r (n + 1) ≤ r n := by
  let S : ℕ → RawState Q σ := fun n =>
    RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n
  have hex : ∀ n, ∃ p : Fin ((S n).comps i).arity, u n ∈ ((S n).comps i).sets p :=
    fun n => (MComponent.mem_Qt (c := (S n).comps i)).mp (htrack n)
  let posOf : ∀ n, Fin ((S n).comps i).arity := fun n => Classical.choose (hex n)
  have hposOf : ∀ n, u n ∈ ((S n).comps i).sets (posOf n) :=
    fun n => Classical.choose_spec (hex n)
  let r : ℕ → ℕ := fun n => (((S n).comps i).rank (posOf n)).val
  refine ⟨r, fun n => ⟨posOf n, hposOf n, rfl⟩, ?_⟩
  intro n
  have hmono : ((S n).comps i).RankMono := by
    have := det_run_RankMono nba σ dec σs w i n
    simpa [S] using this
  obtain ⟨j, hmem, hrank⟩ := detFinalStepTrackedRankLe nba (S n) (w n) i dec σs
    (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1))
  have hjeq : j = posOf (n + 1) := by
    by_contra hne
    have hdisj := ((S (n + 1)).comps i).disjoint j (posOf (n + 1)) hne
    exact (Set.disjoint_left.mp hdisj hmem) (hposOf (n + 1))
  have hrank' : (((S (n + 1)).comps i).rank (posOf (n + 1))).val
      ≤ (((S n).comps i).rank (posOf n)).val := by
    simpa [hjeq, S] using hrank
  exact hrank'

/-- Along a tracked run, the deterministic-tuple rank attached to the run's
    state is eventually constant. -/
lemma detRunRankEventuallyConstant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∃ r : ℕ → ℕ, ∃ N : ℕ,
      (∀ n, ∃ p : Fin (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps
            i).arity),
        u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps
            i).sets p ∧
        r n = (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps
            i).rank p).val) ∧
      ∀ n ≥ N, r (n + 1) = r n := by
  obtain ⟨r, hr, hmono⟩ := detRunRankNonincrease nba dec σs w i htrack hrun hprt
  obtain ⟨N, hN⟩ := eventually_constant_of_nonincreasing r hmono
  exact ⟨r, N, hr, hN⟩

/-- The pruned-survivor rank attached to the tracked accepting successor is
    non-increasing along the deterministic run. -/
lemma detRunGreenRankNonincrease [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∃ q : ℕ → ℕ,
      (∀ n, ∃ e : PreEntry Q,
        e ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).pruneCompFam
            (deterministicPluginFamily σ) nba (w n) dec i).slice ∧
        u (n + 1) ∈ e.s ∧ q n = e.r) ∧
      ∀ n, q (n + 1) ≤ q n := by
  let S : ℕ → RawState Q σ := fun n =>
    RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n
  have hmem (n : ℕ) : u n ∈ ((S n).comps i).Qt := htrack n
  let posOf : ∀ n, Fin ((S n).comps i).arity := fun n =>
    Classical.choose ((MComponent.mem_Qt (c := (S n).comps i)).mp (hmem n))
  have hposOf : ∀ n, u n ∈ ((S n).comps i).sets (posOf n) := fun n =>
    Classical.choose_spec ((MComponent.mem_Qt (c := (S n).comps i)).mp (hmem n))
  have hexPr : ∀ n, ∃ e ∈ ((S n).pruneCompFam (deterministicPluginFamily σ) nba (w n) dec i).slice,
      u (n + 1) ∈ e.s := by
    intro n
    have hmono : ((S n).comps i).RankMono := by
      have := det_run_RankMono nba σ dec σs w i n
      simpa [S] using this
    obtain ⟨l, hmem', _hle⟩ := detPruneRankLe nba (S n) (w n) i dec
      (posOf n) hmono (hposOf n) (hrun n) (hprt (n + 1))
    exact ⟨_, List.get_mem _ l, hmem'⟩
  let eOf : ℕ → PreEntry Q := fun n => Classical.choose (hexPr n)
  have heOf : ∀ n,
      eOf n ∈ ((S n).pruneCompFam (deterministicPluginFamily σ) nba (w n) dec i).slice ∧
      u (n + 1) ∈ (eOf n).s := fun n => Classical.choose_spec (hexPr n)
  let q : ℕ → ℕ := fun n => (eOf n).r
  have huniq : ∀ n (e1 e2 : PreEntry Q),
      e1 ∈ ((S n).pruneCompFam (deterministicPluginFamily σ) nba (w n) dec i).slice →
      e2 ∈ ((S n).pruneCompFam (deterministicPluginFamily σ) nba (w n) dec i).slice →
      u (n + 1) ∈ e1.s → u (n + 1) ∈ e2.s → e1 = e2 := by
    intro n e1 e2 he1 he2 h1 h2
    have hdisj : ((S n).pruneCompFam (deterministicPluginFamily σ) nba (w n) dec i).slice.Pairwise
        (fun a b => Disjoint a.s b.s) :=
      prune_slice_pairwise_disjoint _
        (toPreSlice_pairwise_disjoint
          ((S n).relocCompFam (deterministicPluginFamily σ) nba (w n) i))
    by_contra hne
    obtain ⟨a, ha, h1'⟩ := List.mem_iff_getElem.mp he1
    obtain ⟨b, hb, h2'⟩ := List.mem_iff_getElem.mp he2
    have hab : a ≠ b := by
      intro hab
      apply hne
      subst hab
      exact h1'.symm.trans h2'
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · have hd := (List.pairwise_iff_getElem.mp hdisj) a b ha hb hlt
      exact (Set.disjoint_left.mp hd (h1' ▸ h1)) (h2' ▸ h2)
    · have hd := (List.pairwise_iff_getElem.mp hdisj) b a hb ha hlt
      exact (Set.disjoint_left.mp hd (h2' ▸ h2)) (h1' ▸ h1)
  refine ⟨q, fun n => ⟨eOf n, (heOf n).1, (heOf n).2, rfl⟩, ?_⟩
  intro n
  -- q (n+1) ≤ r (n+1)
  have hmono : ((S n).comps i).RankMono := by
    have := det_run_RankMono nba σ dec σs w i n
    simpa [S] using this
  have hmono' : ((S (n + 1)).comps i).RankMono := by
    have := det_run_RankMono nba σ dec σs w i (n + 1)
    simpa [S] using this
  obtain ⟨ln, hnmem, hnle⟩ := detPruneRankLe nba (S (n + 1)) (w (n + 1)) i dec
    (posOf (n + 1)) hmono' (hposOf (n + 1)) (hrun (n + 1)) (hprt (n + 2))
  have heq1 : eOf (n + 1) = ((S (n + 1)).pruneCompFam (deterministicPluginFamily σ) nba
      (w (n + 1)) dec i).slice.get ln :=
    huniq (n + 1) _ _ (heOf (n + 1)).1 (List.get_mem _ ln) (heOf (n + 1)).2 hnmem
  have hq1 : q (n + 1) ≤ (((S (n + 1)).comps i).rank (posOf (n + 1))).val := by
    rw [show q (n + 1) = _ from congrArg PreEntry.r heq1]
    exact hnle
  -- r (n+1) ≤ q n
  obtain ⟨j, hjmem, hjle⟩ := detMergedLeOfPruned nba (S n) (w n) i dec σs
    (heOf n).1 (heOf n).2
  have hfinalEq : (((S (n + 1)).comps i).rank (posOf (n + 1))).val
      = (rankShift ((S n).allRanksFam (deterministicPluginFamily σ) nba (w n) dec σs)
          (((S n).mergedFam (deterministicPluginFamily σ) nba (w n) dec σs i).get j).r) := by
    -- j and posOf(n+1) are the same final position
    have hfin : u (n + 1) ∈ ((S (n + 1)).comps i).sets (posOf (n + 1)) := hposOf (n + 1)
    let jpos : Fin ((S (n + 1)).comps i).arity := j
    have hfinj : u (n + 1) ∈ ((S (n + 1)).comps i).sets jpos := by
      change u (n + 1) ∈
        (((S n).mergedFam (deterministicPluginFamily σ) nba (w n) dec σs i).get j).s
      exact hjmem
    have hposEq : jpos = posOf (n + 1) := by
      by_contra hne
      have hd := ((S (n + 1)).comps i).disjoint jpos (posOf (n + 1)) hne
      exact (Set.disjoint_left.mp hd hfinj) hfin
    rw [← hposEq]
    rfl
  have hshift : (rankShift ((S n).allRanksFam (deterministicPluginFamily σ) nba (w n) dec σs)
      (((S n).mergedFam (deterministicPluginFamily σ) nba (w n) dec σs i).get j).r)
      ≤ (((S n).mergedFam (deterministicPluginFamily σ) nba (w n) dec σs i).get j).r :=
    rankShift_le_self_of_nodup
      (RawState.allRanksFam_nodup (deterministicPluginFamily σ) nba (S n) (w n) dec σs) _
  exact hq1.trans (by rw [hfinalEq]; exact hshift.trans hjle)



/-- Along a tracked run, the pruned-survivor green rank attached to the
    accepting successor is eventually constant. -/
lemma detRunGreenRankEventuallyConstant [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m) {u : ℕ → Q}
    (htrack : ∀ n, u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).Qt)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) :
    ∃ q : ℕ → ℕ, ∃ N : ℕ,
      (∀ n, ∃ e : PreEntry Q,
        e ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).pruneCompFam
            (deterministicPluginFamily σ) nba (w n) dec i).slice ∧
        u (n + 1) ∈ e.s ∧ q n = e.r) ∧
      ∀ n ≥ N, q (n + 1) = q n := by
  obtain ⟨q, hq, hmono⟩ := detRunGreenRankNonincrease nba dec σs w i htrack hrun hprt
  obtain ⟨N, hN⟩ := eventually_constant_of_nonincreasing q hmono
  exact ⟨q, N, hq, hN⟩

/-- The first rank is `0` at every step of the deterministic run. -/
lemma det_run_first_rank_zero [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1)
    (har : ∀ n, 0 < ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).arity) :
    ∀ n, (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).rank
        ⟨0, har n⟩).val = 0 := by
  intro n
  induction n with
  | zero =>
    have hi0 : i.val = 0 := by
      have := i.isLt
      omega
    simp [RawState.initFam, hi0]
  | succ n _ih =>
    have hmono := det_run_RankMono nba σ dec σs w i (n + 1)
    have har' : 0 < ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).finalCompCFam
          (deterministicPluginFamily σ) nba (w n) dec σs i).arity := by
      change 0 < (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).finalStepFam
          (deterministicPluginFamily σ) nba (w n) dec σs).comps i).arity
      simpa only [RawState.runFam_succ] using har (n + 1)
    have hrank := finalCompCFam_first_rank_zero (deterministicPluginFamily σ) nba
      (RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
      (w n) dec σs i hσ hmono har'
    change (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).finalCompCFam
        (deterministicPluginFamily σ) nba (w n) dec σs i).rank ⟨0, har'⟩).val = 0
    exact hrank

/-- Filtering after relabelling preserves the set component. -/
lemma filter_map_preEntry (ps : PreSlice Q) [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ((ps.map (fun e => (⟨e.s, e.r⟩ : PreEntry Q))).filter (·.s.Nonempty))
      = (ps.filter (·.s.Nonempty)).map (fun e => (⟨e.s, e.r⟩ : PreEntry Q)) := by
  classical
  rw [List.filter_map]
  rfl

/-- A slice whose first entry is empty has at most `length - 1` nonempty
    entries. -/
lemma filter_nonempty_length_le_pred_of_head_empty (ps : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] (h0 : 0 < ps.length)
    (hemp : ¬ (ps[0]'h0).s.Nonempty) :
    (ps.filter (·.s.Nonempty)).length ≤ ps.length - 1 := by
  classical
  have hdecomp : ps = ps[0]'h0 :: ps.drop 1 := by
    have := List.drop_eq_getElem_cons (i := 0) h0
    simpa using this
  rw [hdecomp]
  rw [List.filter_cons]
  simp only [hemp, decide_false, Bool.false_eq_true, ite_false]
  have hle := List.length_filter_le (fun e : PreEntry Q => e.s.Nonempty) (ps.drop 1)
  simpa using hle

/-- If the deterministic step's first entry is empty, the final arity strictly
    decreases. -/
lemma det_finalStep_arity_lt_of_head_empty [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (har : 0 < (s.comps i).arity)
    (hhead : ¬ ((s.comps i).reducedSucc nba ⟨0, har⟩ x).Nonempty) :
    ((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).arity
      < (s.comps i).arity := by
  have h1 := finalCompCFam_arity_le_prune (deterministicPluginFamily σ) nba s x dec σs i
  have hstepLen : (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length
      = (s.comps i).arity := by
    simp only [MComponent.toPreSlice_length,
      RawState.stepCompFam,
      RawState.stepCompOf,
      deterministicPluginFamily,
      deterministicFamily, deterministicComponentRule]
  have h0' : 0 < (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length := by
    rw [hstepLen]; exact har
  have hhead' : ¬ ((s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]'
      h0').s.Nonempty := by
    change ¬ (((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)).toPreSlice[0]'
        h0').s.Nonempty
    have h := detStep_getElem nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) 0 h0'
    rw [h]
    exact hhead
  have hfilter : ((s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.filter
      (·.s.Nonempty)).length ≤ (s.comps i).arity - 1 := by
    have := filter_nonempty_length_le_pred_of_head_empty
      (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice h0' hhead'
    rwa [hstepLen] at this
  have h2 : (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice.length
      = ((s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.filter
          (·.s.Nonempty)).length := by
    rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
      det_relocCompFam_toPreSlice nba s x i hprt]
    rw [List.filter_append, List.filter_map]
    simp [Function.comp_def]
  change (s.finalCompCFam (deterministicPluginFamily σ) nba x dec σs i).arity
      < (s.comps i).arity
  omega

/-- The pruned length is the number of nonempty deterministic step entries. -/
lemma det_prune_length_eq_step_filter [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice.length
      = ((s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.filter
          (·.s.Nonempty)).length := by
  rw [RawState.pruneCompFam, prune_slice_length_eq_filter,
    det_relocCompFam_toPreSlice nba s x i hprt]
  rw [List.filter_append, List.filter_map]
  simp [Function.comp_def]

/-- The deterministic final arity never increases. -/
lemma det_finalStep_arity_le [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    ((s.finalStepFam (deterministicPluginFamily σ) nba x dec σs).comps i).arity
      ≤ (s.comps i).arity := by
  have h1 := finalCompCFam_arity_le_prune (deterministicPluginFamily σ) nba s x dec σs i
  have hstepLen : (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length
      = (s.comps i).arity := by
    simp only [MComponent.toPreSlice_length,
      RawState.stepCompFam,
      RawState.stepCompOf,
      deterministicPluginFamily,
      deterministicFamily, deterministicComponentRule]
  have h2 := det_prune_length_eq_step_filter nba s x dec i hprt
  have h3 := List.length_filter_le (fun e : PreEntry Q => e.s.Nonempty)
    (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice
  change (s.finalCompCFam (deterministicPluginFamily σ) nba x dec σs i).arity
      ≤ (s.comps i).arity
  omega

/-- The deterministic run's first entry is eventually nonempty whenever its
    component arity stays positive. -/
lemma det_run_head_nonempty_eventual [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    ∃ N, ∀ n ≥ N, ∀ har₀ : 0 < ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).arity,
      (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ)
          w n).comps i).reducedSucc nba ⟨0, har₀⟩ (w n)).Nonempty := by
  let a : ℕ → ℕ := fun n =>
    ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).arity
  have ha : ∀ n, a (n + 1) ≤ a n := by
    intro n
    simpa [a, RawState.runFam_succ] using
      det_finalStep_arity_le nba
        (RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
        (w n) dec σs i hprt
  obtain ⟨N, hN⟩ := eventually_constant_of_nonincreasing a ha
  refine ⟨N, ?_⟩
  intro n hn har₀
  by_contra hhead
  have hlt := det_finalStep_arity_lt_of_head_empty nba
    (RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
    (w n) dec σs i hprt har₀ hhead
  have heq := hN n hn
  have hlt' : a (n + 1) < a n := by
    simpa [a, RawState.runFam_succ] using hlt
  omega

/-- The first relocated deterministic entry is the first reduced successor with
    the old first rank. -/
lemma det_reloc_head (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (har : 0 < (s.comps i).arity) :
    ∃ h0 : 0 < (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length,
      (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]'h0
        = (⟨(s.comps i).reducedSucc nba ⟨0, har⟩ x,
            ((s.comps i).rank ⟨0, har⟩).val⟩ : PreEntry Q) := by
  have hstepLen : (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length
      = (s.comps i).arity := by
    simp only [MComponent.toPreSlice_length,
      RawState.stepCompFam,
      RawState.stepCompOf,
      deterministicPluginFamily,
      deterministicFamily, deterministicComponentRule]
  have h0step : 0 < (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice.length := by
    rw [hstepLen]; exact har
  have hstep : (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]'h0step
      = (⟨(s.comps i).reducedSucc nba ⟨0, har⟩ x,
          ((s.comps i).rank ⟨0, har⟩).val⟩ : PreEntry Q) := by
    change ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
      (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)).toPreSlice[0]'
        h0step = (⟨(s.comps i).reducedSucc nba ⟨0, har⟩ x,
          ((s.comps i).rank ⟨0, har⟩).val⟩ : PreEntry Q)
    rw [detStep_getElem nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i) 0 h0step]
  have hsome : (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]? =
      some (⟨(s.comps i).reducedSucc nba ⟨0, har⟩ x,
        ((s.comps i).rank ⟨0, har⟩).val⟩ : PreEntry Q) := by
    rw [det_relocCompFam_toPreSlice nba s x i hprt,
      List.getElem?_append_left (by simp only [List.length_map, hstepLen]; omega),
      List.getElem?_map]
    have hstepSome : (s.stepCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]?
        = some (⟨(s.comps i).reducedSucc nba ⟨0, har⟩ x,
          ((s.comps i).rank ⟨0, har⟩).val⟩ : PreEntry Q) := by
      rw [List.getElem?_eq_getElem h0step, hstep]
    rw [hstepSome]
    rfl
  exact ⟨(List.getElem?_eq_some_iff.mp hsome).choose,
    (List.getElem?_eq_some_iff.mp hsome).choose_spec⟩

/-- If the first entry of a pairwise-disjoint slice is nonempty with rank `0`,
    the first pruned entry is nonempty with rank `0`. -/
lemma prune_slice_head_of_head_nonempty (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (h0 : 0 < ps.length) (hne : (ps[0]'h0).s.Nonempty) (hr : (ps[0]'h0).r = 0)
    (hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s)) :
    ∃ h : 0 < (prune ps).slice.length,
      ((prune ps).slice[0]'h).s = (ps[0]'h0).s ∧ ((prune ps).slice[0]'h).r = 0 := by
  obtain ⟨a, ha, has, ha0⟩ := prune_slice_getElem_of_nonempty ps 0 h0 hne
  have ha0' : a = 0 := by simpa using ha0
  obtain ⟨e', he', he's, he'r⟩ :=
    nonempty_entry_survives_prune_rank_le ps (ps[0]'h0) (List.getElem_mem h0) hne
  have hset : e'.s = ((prune ps).slice[a]'ha).s := by rw [he's, has]
  obtain ⟨b, hb, heb⟩ := List.mem_iff_getElem.mp he'
  have hba : b = a := prune_slice_set_injective ps hdisj b a hb ha (by
    rw [heb, hset])
  have her : e'.r = 0 := by omega
  refine ⟨by simpa [ha0'] using ha, ?_, ?_⟩
  · simpa [ha0'] using has
  · have hsome : (prune ps).slice[0]? = some e' := by
      rw [← ha0', ← hba, List.getElem?_eq_getElem hb, heb]
    have hsome0 : (prune ps).slice[0]? =
        some ((prune ps).slice[0]'(by simpa [ha0'] using ha)) :=
      List.getElem?_eq_getElem (by simpa [ha0'] using ha)
    have heq := Option.some.inj (hsome0.symm.trans hsome)
    rw [heq, her]

/-- The deterministic pruned first entry is nonempty with rank `0` whenever the
    old first entry has rank `0` and its reduced successor set is nonempty. -/
lemma det_prune_head_of_head [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (har : 0 < (s.comps i).arity)
    (hhead : ((s.comps i).reducedSucc nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    ∃ h0 : 0 < (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice.length,
      ((s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice[0]'h0).s.Nonempty ∧
      ((s.pruneCompFam (deterministicPluginFamily σ) nba x dec i).slice[0]'h0).r = 0 := by
  obtain ⟨hreloc0, hrelocHead⟩ := det_reloc_head nba s x i hprt har
  have hne : ((s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]'
      hreloc0).s.Nonempty := by
    rw [hrelocHead]
    exact hhead
  have hr : ((s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice[0]'
      hreloc0).r = 0 := by
    rw [hrelocHead]
    exact hr0
  obtain ⟨h0, hs, hr'⟩ := prune_slice_head_of_head_nonempty
    (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice hreloc0 hne hr
    (toPreSlice_pairwise_disjoint _)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [RawState.pruneCompFam] using h0
  · change ((prune (s.relocCompFam (deterministicPluginFamily σ) nba x i).toPreSlice).slice[0]'
      h0).s.Nonempty
    rw [hs]
    exact hne
  · simpa only [RawState.pruneCompFam] using hr'

/-- Rank `0` is green in the deterministic family whenever the first entry has
    rank `0` and a nonempty reduced successor. -/
lemma detGreen_zero_of_head [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hacc : nba.accept = Set.univ)
    (har : 0 < (s.comps i).arity)
    (hhead : ((s.comps i).reducedSucc nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    0 ∈ s.greenFam (deterministicPluginFamily σ) nba x dec := by
  obtain ⟨h0, hne, hr⟩ := det_prune_head_of_head nba s x dec i hprt har hhead hr0
  obtain ⟨q, hq⟩ := hne
  rw [RawState.greenFam_eq]
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change 0 ∈ ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).signals nba
    (s.pruneCompFam (deterministicPluginFamily σ) nba x dec i)).1
  simp only [deterministicComponentRule, Set.mem_ofPred_eq]
  exact ⟨_, List.getElem_mem h0, hr, q, hq, by rw [hacc]; exact Set.mem_univ q⟩

/-- Under the same hypotheses the faithful priority is `2`. -/
lemma detPrio_eq_two_of_head [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) (hacc : nba.accept = Set.univ)
    (har : 0 < (s.comps i).arity)
    (hhead : ((s.comps i).reducedSucc nba ⟨0, har⟩ x).Nonempty)
    (hr0 : ((s.comps i).rank ⟨0, har⟩).val = 0) :
    s.prioFamFaithful (deterministicPluginFamily σ) nba x dec = 2 :=
  RawState.prioFamFaithful_eq_two_of_green_zero _ _ _ _ _
    (detGreen_zero_of_head nba s x dec i hprt hacc har hhead hr0)

/-- The deterministic stepped tuple's union is the successor image of the old
    union. -/
lemma det_stepCompFam_Qt (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (i : Fin σ.m) :
    (s.stepCompFam (deterministicPluginFamily σ) nba x i).Qt
      = nba.setImage (s.comps i).Qt x := by
  change (⋃ j, MComponent.reducedSucc nba (s.comps i) j x)
    = nba.setImage (MComponent.Qt (s.comps i)) x
  rw [MComponent.reducedSucc_union_eq_image]

/-- With `prt = univ`, deterministic relocation preserves the tuple union. -/
lemma det_relocCompFam_Qt (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q)) :
    (s.relocCompFam (deterministicPluginFamily σ) nba x i).Qt
      = (s.stepCompFam (deterministicPluginFamily σ) nba x i).Qt := by
  rw [det_relocCompFam_eq_standard,
    standardRelocate_Qt, det_WiFam_eq_empty nba s x i (hprt i),
    det_SnewFam_eq_empty nba s x i hprt]
  simp

/-- Relocated states come from some tuple's stepped set (wrong states of one
    tuple move into another, still reachable from the step). -/
lemma det_relocCompFam_Qt_subset_stepUnion (nba : NA.Buchi Q Symbol) (s : RawState Q σ)
    (x : Symbol) (i : Fin σ.m) :
    (s.relocCompFam (deterministicPluginFamily σ) nba x i).Qt
      ⊆ ⋃ j, (s.stepCompFam (deterministicPluginFamily σ) nba x j).Qt := by
  rw [det_relocCompFam_eq_standard, standardRelocate_Qt]
  intro q hq
  rcases hq with hq | hq
  · exact Set.mem_iUnion.mpr ⟨i, hq.1⟩
  · have hwall : q ∈ s.WallFam (deterministicPluginFamily σ) nba x := hq.1.1
    rw [RawState.WallFam, RawState.WallOf] at hwall
    simp only [deterministicPluginFamily,
      emptyStoreRule,
      RawState.stepStoreFam,
      RawState.stepStoreOf,
      Set.empty_inter, Set.empty_union] at hwall
    obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hwall
    exact Set.mem_iUnion.mpr ⟨j, hqj.1⟩

/-- The deterministic run tracks every state of an infinite NBA run. -/
lemma det_run_mem_comps [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin σ.m)
    (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ n, u n ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i).Qt := by
  intro n
  induction n with
  | zero =>
    have hU : (nba.start ∩ σ.prt i) = nba.start := by rw [hprt i, Set.inter_univ]
    simpa [RawState.initFam, MComponent.Qt, hU] using hstart
  | succ n ih =>
    have hstep : u (n + 1) ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).stepCompFam
        (deterministicPluginFamily σ) nba (w n) i).Qt := by
      rw [det_stepCompFam_Qt]
      exact LTS.mem_setImage.mpr ⟨u n, ih, hrun n⟩
    have hreloc : ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).relocCompFam
        (deterministicPluginFamily σ) nba (w n) i).Qt =
        ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).stepCompFam
          (deterministicPluginFamily σ) nba (w n) i).Qt :=
      det_relocCompFam_Qt nba _ (w n) i hprt
    have hfinal : u (n + 1) ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).finalCompCFam
        (deterministicPluginFamily σ) nba (w n) dec σs i).Qt := by
      exact RawState.relocCompFam_Qt_subset_finalCompCFam
        (deterministicPluginFamily σ) nba _ (w n) dec σs i (by rwa [hreloc])
    rw [RawState.runFam_succ]
    exact hfinal

/-- **Deterministic completeness** on the all-accepting single-tuple class. -/
theorem deterministicDPA_accepts_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ)
    {u : ℕ → Q} (hstart : u 0 ∈ nba.start)
    (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ωAcceptor.Accepts (deterministicDPA nba σ dec σs) w := by
  have hmem := det_run_mem_comps nba σ dec σs w i hprt hstart hrun
  have hpos : ∀ n, 0 < ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ)
        w n).comps i).arity := by
    intro n
    exact MComponent.arity_pos_of_Qt_nonempty
      (c := ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).comps i))
      ⟨u n, hmem n⟩
  obtain ⟨N, hheadN⟩ := det_run_head_nonempty_eventual nba σ dec σs w i hprt
  have hprio : ∀ n, N ≤ n → (deterministicDPA nba σ dec σs).prioSeq w n = 2 := by
    intro n hn
    rw [deterministicDPA_prioSeq]
    exact detPrio_eq_two_of_head nba _ (w n) dec i hprt hacc (hpos n)
      (hheadN n hn (hpos n))
      (det_run_first_rank_zero nba σ dec σs w i hσ hpos n)
  have hev : ∀ᶠ n in Filter.atTop,
      (deterministicDPA nba σ dec σs).prioSeq w n = 2 :=
    Filter.eventually_atTop.mpr ⟨N, hprio⟩
  refine ⟨2, ⟨1, by omega⟩, hev.frequently, ?_⟩
  intro p hp hf
  rw [Filter.frequently_atTop] at hf
  obtain ⟨n, hn, hpn⟩ := hf N
  rw [hprio n hn] at hpn
  omega

/-- Every state in a deterministic run's managed tuple is reachable. -/
lemma det_run_comp_reach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) :
    ∀ n (i : Fin σ.m) (q : Q), q ∈ ((RawState.runFam (deterministicPluginFamily σ) nba
      dec σs (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ)
        w n).comps i).Qt → BreakpointReach.ReachAt nba w n q := by
  intro n
  induction n with
  | zero =>
    intro i q hq
    have hq' : q ∈ nba.start ∩ σ.prt i := by
      simpa [RawState.initFam, MComponent.Qt] using hq
    refine ⟨fun _ => q, hq'.1, ?_, rfl⟩
    intro k hk
    omega
  | succ n ih =>
    intro i q hq
    have hqreloc : q ∈ ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).relocCompFam
        (deterministicPluginFamily σ) nba (w n) i).Qt := by
      apply RawState.finalCompCFam_Qt_subset_relocCompFam
      rwa [RawState.runFam_succ] at hq
    obtain ⟨j, hqstep⟩ := Set.mem_iUnion.mp
      (det_relocCompFam_Qt_subset_stepUnion nba _ (w n) i hqreloc)
    rw [det_stepCompFam_Qt] at hqstep
    obtain ⟨p, hp, htr⟩ := LTS.mem_setImage.mp hqstep
    obtain ⟨u, hu0, hustep, hun⟩ := ih j p hp
    refine ⟨fun k => if k ≤ n then u k else q, hu0, ?_, ?_⟩
    · intro k hk
      by_cases hkn : k < n
      · have h1 : k ≤ n := le_of_lt hkn
        have h2 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
        simpa [h1, h2] using hustep k hkn
      · have hk_eq : k = n := by omega
        subst k
        have h1 : n ≤ n := le_rfl
        have h2 : ¬ n + 1 ≤ n := by omega
        simpa [h1, h2, hun] using htr
    · have h : ¬ n + 1 ≤ n := by omega
      simp [h]

/-- A nonempty green set at a deterministic run step yields a reachable state
    at the next time. -/
lemma det_greenFam_reach [Fintype Q] (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ)
    (hgreen : (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).greenFam
        (deterministicPluginFamily σ) nba (w n) dec)).Nonempty) :
    ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q := by
  obtain ⟨a, ha⟩ := hgreen
  rw [RawState.greenFam_eq] at ha
  simp only [Set.mem_iUnion] at ha
  obtain ⟨i', hi⟩ := ha
  change a ∈ ((deterministicComponentRule (Q := Q) (Symbol := Symbol)).signals nba
    ((RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).pruneCompFam
        (deterministicPluginFamily σ) nba (w n) dec i')).1 at hi
  simp only [deterministicComponentRule, Set.mem_ofPred_eq] at hi
  obtain ⟨e, he, _her, q, hq, _hacc⟩ := hi
  have hqreloc := RawState.pruneCompFam_entry_mem_reloc (deterministicPluginFamily σ) nba
    (RawState.runFam (deterministicPluginFamily σ) nba dec σs
      (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
    (w n) dec i' he hq
  obtain ⟨j, hqstep⟩ := Set.mem_iUnion.mp
    (det_relocCompFam_Qt_subset_stepUnion nba _ (w n) i' hqreloc)
  rw [det_stepCompFam_Qt] at hqstep
  obtain ⟨p, hp, htr⟩ := LTS.mem_setImage.mp hqstep
  obtain ⟨u, hu0, hustep, hun⟩ := det_run_comp_reach nba σ dec σs w n j p hp
  refine ⟨q, fun k => if k ≤ n then u k else q, hu0, ?_, ?_⟩
  · intro k hk
    by_cases hkn : k < n
    · have h1 : k ≤ n := le_of_lt hkn
      have h2 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
      simpa [h1, h2] using hustep k hkn
    · have hk_eq : k = n := by omega
      subst k
      have h1 : n ≤ n := le_rfl
      have h2 : ¬ n + 1 ≤ n := by omega
      simpa [h1, h2, hun] using htr
  · have h : ¬ n + 1 ≤ n := by omega
    simp [h]

/-- **Deterministic soundness** on the all-accepting single-tuple class. -/
theorem deterministicDPA_sound_of_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (hacc : nba.accept = Set.univ)
    (h : ωAcceptor.Accepts (deterministicDPA nba σ dec σs) w) :
    ωAcceptor.Accepts nba w := by
  obtain ⟨e, heven, hinf, _hmin⟩ := h
  have hgreenfreq : ∃ᶠ n in Filter.atTop,
      (((RawState.runFam (deterministicPluginFamily σ) nba dec σs
        (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n).greenFam
          (deterministicPluginFamily σ) nba (w n) dec)).Nonempty := by
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    obtain ⟨n, hn, hpn⟩ := hinf N
    refine ⟨n, hn, ?_⟩
    have hpn' : RawState.prioFamFaithful
        (RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
        (deterministicPluginFamily σ) nba (w n) dec = e := by
      rw [← deterministicDPA_prioSeq]
      exact hpn
    have heven' : Even (RawState.prioFamFaithful
        (RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
        (deterministicPluginFamily σ) nba (w n) dec) := by
      rw [hpn']
      exact heven
    exact Set.nonempty_of_mem
      ((RawState.even_prioFamFaithful_iff (deterministicPluginFamily σ) nba
        (RawState.runFam (deterministicPluginFamily σ) nba dec σs
          (RawState.initFam (emptyStoreRule (Q := Q) (Symbol := Symbol)) nba σ) w n)
        (w n) dec).mp heven')
  have hreachfreq : ∃ᶠ n in Filter.atTop,
      ∃ q : Q, BreakpointReach.ReachAt nba w (n + 1) q :=
    hgreenfreq.mono (fun n hn => det_greenFam_reach nba σ dec σs w n hn)
  have hreachfreq' : ∃ᶠ m in Filter.atTop, ∃ q : Q, BreakpointReach.ReachAt nba w m q := by
    rw [Filter.frequently_atTop] at hreachfreq ⊢
    intro N
    obtain ⟨n, hn, q, hq⟩ := hreachfreq (N + 1)
    exact ⟨n + 1, by omega, q, hq⟩
  obtain ⟨u, hu0, hustep⟩ :=
    BreakpointSound.exists_infinite_run_of_frequently_reach nba w hreachfreq'
  refine ⟨u, ⟨hu0, hustep⟩, ?_⟩
  exact Filter.Frequently.of_forall (fun n => by simp [hacc])

/-- **Deterministic language theorem** on the all-accepting single-tuple
    class, with no totality assumption. -/
theorem deterministicDPA_language_all_accept [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σ : ModularSetup Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin σ.m)
    (hσ : σ.m = 1) (hprt : ∀ j, σ.prt j = (Set.univ : Set Q))
    (hacc : nba.accept = Set.univ) :
    ωAcceptor.Accepts (deterministicDPA nba σ dec σs) w ↔ ωAcceptor.Accepts nba w := by
  constructor
  · exact deterministicDPA_sound_of_all_accept nba σ dec σs w hacc
  · rintro ⟨u, hu, _hinf⟩
    rcases hu with ⟨hstart, hrun⟩
    exact deterministicDPA_accepts_of_all_accept nba σ dec σs w i hσ hprt hacc hstart hrun

end LeanNbadet.Determinize
