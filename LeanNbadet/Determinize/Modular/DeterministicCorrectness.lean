/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness
public import LeanNbadet.Determinize.Modular.Transition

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


end LeanNbadet.Determinize
