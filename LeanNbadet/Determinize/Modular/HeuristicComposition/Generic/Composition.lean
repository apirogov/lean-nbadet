/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Engine
public import LeanNbadet.Determinize.Modular.Admissibility

/-!
# Generic heuristic family: good sets and regimes

Setup-generic good-set analysis and terminal-regime machinery for the
per-SCC heuristic family.
-/

@[expose] public section


namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata

variable {Q Symbol : Type*}


/-- Dec-generic `slice_source_count`. -/
lemma sliceSourceCountDec [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (q : ℕ) (hq : q < (prune ps).slice.length) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ (ps.get ⟨i, hi⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s
      ∧ ((ps.take i).filter (·.s.Nonempty)).length = q := by
  have hsets : (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
    have h := pruneWalk_sets_spec (Q := Q) ps none [] ⟨[], [], []⟩
    simpa only [prune, List.reverse_nil, List.nil_append, Option.toList_none,
      List.map_nil] using h
  have hlen : (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
    have := congrArg List.length hsets
    simpa only [List.length_map] using this
  have hq' : q < (ps.filter (·.s.Nonempty)).length := hlen ▸ hq
  have hget : ((prune ps).slice.get ⟨q, hq⟩).s
      = ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s := by
    have h1 : ((prune ps).slice.get ⟨q, hq⟩).s
        = ((prune ps).slice.map (·.s)).get ⟨q, by simpa only [List.length_map] using hq⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have h2 : ((ps.filter (·.s.Nonempty)).get ⟨q, hq'⟩).s
        = ((ps.filter (·.s.Nonempty)).map (·.s)).get
            ⟨q, by simpa only [List.length_map] using hq'⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map]
    have hmid := List.get_of_eq hsets
      ⟨q, by simpa only [List.length_map] using hq⟩
    exact h1.trans (hmid.trans h2.symm)
  obtain ⟨i, hi, hcount, hnes, hentry⟩ :=
    existsSourceOfFilterGetElemDec ps q hq'
  refine ⟨i, hi, hnes, ?_, hcount⟩
  rw [hentry]
  exact hget.symm

/-- Dec-generic `slice_rank_source_span`. -/
lemma sliceRankSourceSpanDec [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    (i : ℕ) (hi : i < ps.length)
    (hne : (ps.get ⟨i, hi⟩).s.Nonempty)
    (q : ℕ) (hq : q < (prune ps).slice.length)
    (hcount : ((ps.take i).filter (·.s.Nonempty)).length = q)
    (hsets : ((prune ps).slice.get ⟨q, hq⟩).s = (ps.get ⟨i, hi⟩).s) :
    ((prune ps).slice.get ⟨q, hq⟩).r = (ps.get ⟨i, hi⟩).r
    ∨ ∃ (j : ℕ) (hj : j < ps.length),
        i < j ∧ ¬ (ps.get ⟨j, hj⟩).s.Nonempty
        ∧ (ps.get ⟨j, hj⟩).r = ((prune ps).slice.get ⟨q, hq⟩).r
        ∧ ∀ (m : ℕ) (hm : m < ps.length), i < m → m < j →
            ¬ (ps.get ⟨m, hm⟩).s.Nonempty := by
  have hdec : ps = ps.take i ++ (ps.get ⟨i, hi⟩ :: ps.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) ps]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    simp only [List.cons_append, List.append_assoc]
    rfl
  obtain ⟨acc', hacc⟩ := Completeness.pruneWalk_append_cons_nonempty (ps.take i)
    (ps.get ⟨i, hi⟩) (ps.drop (i + 1)) none [] ⟨[], [], []⟩ hne
  set p : PreEntry Q → Bool := fun e => decide (¬ e.s.Nonempty) with hpdef
  have htak : (ps.drop (i + 1)).takeWhile p ++ (ps.drop (i + 1)).dropWhile p
      = ps.drop (i + 1) := List.takeWhile_append_dropWhile
  have hblock : ∀ e ∈ (ps.drop (i + 1)).takeWhile p, ¬ e.s.Nonempty := by
    intro e he
    have h1 : p e = true := Completeness.mem_takeWhile_eq_true he
    rw [hpdef] at h1
    exact decide_eq_true_iff.mp (by simpa using h1)
  have hrest : (ps.drop (i + 1)).dropWhile p = []
      ∨ ∃ (e : PreEntry Q) (rest' : PreSlice Q),
          (ps.drop (i + 1)).dropWhile p = e :: rest' ∧ e.s.Nonempty := by
    rcases hhead : (ps.drop (i + 1)).dropWhile p with _ | ⟨e, rest'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e, rest', rfl, ?_⟩
      have h1 := List.head?_dropWhile_not p (ps.drop (i + 1))
      rw [hhead] at h1
      simp only [List.head?_cons] at h1
      rw [hpdef] at h1
      change decide (¬ e.s.Nonempty) = false at h1
      exact not_not.mp (decide_eq_false_iff_not.mp h1)
  have hem := Completeness.pruneWalk_held_emission ((ps.drop (i + 1)).takeWhile p)
    ((ps.drop (i + 1)).dropWhile p) (ps.get ⟨i, hi⟩) acc' hblock hrest
  obtain ⟨e_out, hmem, hset, hrank⟩ := hem
  have hmem' : e_out ∈ (prune ps).slice := by
    change e_out ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse
    rw [hdec, hacc, ← htak]
    exact hmem
  obtain ⟨p₀, hp₀, hpe₀⟩ := List.mem_iff_getElem.mp hmem'
  have hseteq : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = ((prune ps).slice.get ⟨q, hq⟩).s := by
    have h1 : ((prune ps).slice.get ⟨p₀, hp₀⟩).s = e_out.s := congrArg (fun e => e.s) hpe₀
    rw [h1, hset, hsets]
  have hp₀q : p₀ = q := Completeness.prune_slice_pos_eq_of_set_eq ps hpw hp₀ hq hseteq
  have hqe : (prune ps).slice.get ⟨q, hq⟩ = e_out := by
    subst hp₀q
    exact hpe₀
  have hrankq : ((prune ps).slice.get ⟨q, hq⟩).r
      = List.minD (ps.get ⟨i, hi⟩).r
          ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse) := by
    rw [hqe]
    exact hrank
  have hmem_min : List.minD (ps.get ⟨i, hi⟩).r
      ((ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse)
      ∈ (ps.get ⟨i, hi⟩).r :: (((ps.drop (i + 1)).takeWhile p).map (·.r)).reverse :=
    List.minD_mem ..
  rcases List.mem_cons.mp hmem_min with heq | hmemr
  · exact Or.inl (by rw [hrankq, heq])
  · rw [List.mem_reverse] at hmemr
    obtain ⟨eb, heb, hebr⟩ := List.mem_map.mp hmemr
    obtain ⟨n, hn, hnget⟩ := List.mem_iff_getElem.mp heb
    have hblen : ((ps.drop (i + 1)).takeWhile p).length ≤ (ps.drop (i + 1)).length :=
      (List.takeWhile_sublist p).length_le
    have hnlen : n < (ps.drop (i + 1)).length := lt_of_lt_of_le hn hblen
    have hdropn : (ps.drop (i + 1))[n]'hnlen = eb :=
      (Completeness.takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hn).symm.trans hnget
    have hjlen : i + 1 + n < ps.length := by
      rw [List.length_drop] at hnlen
      omega
    have hpsn : ps.get ⟨i + 1 + n, hjlen⟩ = eb := by
      rw [List.get_eq_getElem]
      change ps[(i + 1) + n] = eb
      rw [List.getElem_drop']
      exact hdropn
    refine Or.inr ⟨i + 1 + n, hjlen, by omega, ?_, ?_, ?_⟩
    · rw [hpsn]
      exact hblock eb heb
    · rw [hpsn]
      exact hebr.trans hrankq.symm
    · intro m hm hmlt hmltj
      obtain ⟨m', rfl⟩ : ∃ m', m = i + 1 + m' := ⟨m - (i + 1), by omega⟩
      have hm'lt : m' < n := by omega
      have hm'block : m' < ((ps.drop (i + 1)).takeWhile p).length := lt_trans hm'lt hn
      have hdropm' : (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen)
          = ((ps.drop (i + 1)).takeWhile p)[m']'hm'block :=
        (Completeness.takeWhile_getElem_drop (l := ps.drop (i + 1)) (p := p) hm'block).symm
      have hpsm : ps[i + 1 + m']'hm
          = (ps.drop (i + 1))[m']'(lt_of_lt_of_le hm'block hblen) := by
        rw [List.getElem_drop']
      rw [List.get_eq_getElem]
      change ¬ (ps[(i + 1) + m']'hm).s.Nonempty
      rw [hpsm, hdropm']
      exact hblock _ (List.getElem_mem hm'block)


/-- **Fresh ranks in the standard relocated pre-slice exceed all earlier ranks.** -/
lemma heuristicStandardRelocRankLtOfFresh (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {a b : ℕ}
    (ha : a < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hb : b < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
    (hab : a < b)
    (hfresh : s.poolSize ≤ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[b]'hb).r) :
    ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[a]'ha).r
      < ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[b]'hb).r := by
  classical
  set ps := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  set st := (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice with hst
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hstLen : st.length = (s.comps i).arity * 2 := by
    rw [hst, MComponent.toPreSlice_length, harity]
  have hpsLen : ps.length = (s.comps i).arity * 2 + 1 := by
    have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
    rw [hps, hpre, List.length_append, List.length_map, MComponent.toPreSlice_length, harity]
    simp
  have hrelocRank : ∀ (m : ℕ) (hm2 : m < (s.comps i).arity * 2)
      (hpsm : m < ps.length) (hstm : m < st.length),
      (ps[m]'hpsm).r = (st[m]'hstm).r := by
    intro m hm2 hpsm hstm
    exact heuristicStandardRelocPreSliceRank nba s x i hstd m
      (by rw [harity]; exact hm2) hpsm
  have hEven : ∀ (q : Fin (s.comps i).arity) (hstq : 2 * (q : ℕ) < st.length),
      (st[2 * (q : ℕ)]'hstq).r = s.poolSize + s.offset i + (q : ℕ) := by
    intro q hstq
    exact heuristicStepPreSliceLeftRank nba s x i hstd q
  have hOdd : ∀ (q : Fin (s.comps i).arity) (hstq : 2 * (q : ℕ) + 1 < st.length),
      (st[2 * (q : ℕ) + 1]'hstq).r = ((s.comps i).rank q : ℕ) := by
    intro q hstq
    rw [getElem_congr_idx (by omega : 2 * (q : ℕ) + 1 = 1 + 2 * (q : ℕ)) hstq
      (by omega : 1 + 2 * (q : ℕ) < st.length)]
    exact heuristicStepPreSliceRightRank nba s x i hstd q
  have hbL : b < (s.comps i).arity * 2 ∨ b = (s.comps i).arity * 2 := by
    omega
  rcases hbL with hblt | hbeq
  · have hstb : b < st.length := by rw [hstLen]; exact hblt
    rcases Nat.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hb2 : b = 2 * q := by omega
      have hq_lt : q < (s.comps i).arity := by omega
      have hrb : (ps[b]'hb).r = s.poolSize + s.offset i + q := by
        rw [hrelocRank b (by omega) hb hstb]
        rw [getElem_congr_idx hb2 hstb (by rw [hstLen]; omega)]
        exact hEven ⟨q, hq_lt⟩ _
      rw [hrb]
      have haL : a < (s.comps i).arity * 2 := by omega
      have hsta : a < st.length := by rw [hstLen]; exact haL
      rcases Nat.even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩
      · have ha2 : a = 2 * p := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        have hra : (ps[a]'ha).r = s.poolSize + s.offset i + p := by
          rw [hrelocRank a (by omega) ha hsta]
          rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
          exact hEven ⟨p, hp_lt⟩ _
        rw [hra]
        omega
      · have ha2 : a = 2 * p + 1 := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        have hra : (ps[a]'ha).r = ((s.comps i).rank ⟨p, hp_lt⟩ : ℕ) := by
          rw [hrelocRank a (by omega) ha hsta]
          rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
          exact hOdd ⟨p, hp_lt⟩ _
        rw [hra]
        have hrank := (s.comps i).rank ⟨p, hp_lt⟩ |>.isLt
        omega
    · have hb2 : b = 2 * q + 1 := by omega
      have hq_lt : q < (s.comps i).arity := by omega
      have hrb : (ps[b]'hb).r = ((s.comps i).rank ⟨q, hq_lt⟩ : ℕ) := by
        rw [hrelocRank b (by omega) hb hstb]
        rw [getElem_congr_idx hb2 hstb (by rw [hstLen]; omega)]
        exact hOdd ⟨q, hq_lt⟩ _
      rw [hrb] at hfresh
      have hrank := (s.comps i).rank ⟨q, hq_lt⟩ |>.isLt
      omega
  · -- b is the Snew entry
    have hrb : (ps[b]'hb).r = s.stepPool + (i : ℕ) := by
      let snew : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + i.val⟩
      have hpre := heuristicStandardRelocPreSliceOfRule nba s x i hstd
      have hb' : b = st.length := by rw [hstLen]; exact hbeq
      have hsomeL : ps[b]? = some (ps[b]'hb) := List.getElem?_eq_getElem hb
      have hget? : ps[b]? = (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
          e.r⟩ : PreEntry Q)) ++ [snew])[b]? := congrArg (fun L => L[b]?) hpre
      have hindex : (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
          e.r⟩ : PreEntry Q)) ++ [snew])[b]?
          = (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
              e.r⟩ : PreEntry Q)) ++ [snew])[st.length]? := by rw [hb']
      rw [hget?, hindex] at hsomeL
      have hlast : (st.map (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i,
          e.r⟩ : PreEntry Q)) ++ [snew])[st.length]? = some snew := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hlast] at hsomeL
      have heq := Option.some.inj hsomeL
      rw [← heq]
    rw [hrb]
    change (ps[a]'ha).r < s.stepPool + (i : ℕ)
    have haL : a < (s.comps i).arity * 2 := by omega
    have hsta : a < st.length := by rw [hstLen]; exact haL
    have hra_lt : (ps[a]'ha).r < s.stepPool := by
      rw [hrelocRank a haL ha hsta]
      rcases Nat.even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩
      · have ha2 : a = 2 * p := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
        rw [hEven ⟨p, hp_lt⟩ _]
        omega
      · have ha2 : a = 2 * p + 1 := by omega
        have hp_lt : p < (s.comps i).arity := by omega
        rw [getElem_congr_idx ha2 hsta (by rw [hstLen]; omega)]
        rw [hOdd ⟨p, hp_lt⟩ _]
        have hrank := (s.comps i).rank ⟨p, hp_lt⟩ |>.isLt
        omega
    omega

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata

variable {Q Symbol : Type*}


/-- **Standard-rule green ranks are old (`< poolSize`).**  A fresh rank is
    either a left-child step rank or the `S_new` rank, and in the relocated
    pre-slice every earlier entry has a strictly smaller rank, so a fresh rank
    can never be the consolidated minimum of a group — hence never survives
    into the slice while also being at-empty (green). -/
lemma heuristicGreenRankLtPool [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    {r : ℕ} (hgreen : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green) :
    r < s.poolSize := by
  classical
  by_contra hcon
  push Not at hcon
  set ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice with hps
  have hgreen' : r ∈ (prune ps).green := by
    simpa only [hps, RawState.pruneCompFam] using hgreen
  have hdisj : ps.Pairwise (fun x y => Disjoint x.s y.s) := by
    rw [hps]
    exact toPreSlice_pairwise_disjoint _
  have hnod : (ps.map (·.r)).Nodup := by
    rw [hps]
    exact toPreSlice_ranks_nodup _
  have hinj : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length), a ≠ b →
      (ps[a]'ha).r ≠ (ps[b]'hb).r :=
    ranks_injective_of_map_nodup hnod
  have hg := (green_iff_in_slice_and_ranksAtEmpty ps (dec := dec) r).mp hgreen'
  have hr_slice : r ∈ (prune ps).slice.map (·.r) := hg.1
  have hr_empty : r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty := hg.2
  obtain ⟨e₀, he₀, her₀, hne₀⟩ := exists_empty_of_mem_ranksAtEmpty ps hr_empty
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he₀
  have hrj : (ps[j]'hj).r = r := by rw [hje]; exact her₀
  have hne_j : ¬ (ps[j]'hj).s.Nonempty := by rw [hje]; exact hne₀
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr_slice
  obtain ⟨u, hu, hue⟩ := List.mem_iff_getElem.mp he
  have hu_r : ((prune ps).slice[u]'hu).r = r := by rw [hue]; exact her
  have hu_rg : ((prune ps).slice.get ⟨u, hu⟩).r = r := by
    rw [List.get_eq_getElem]; exact hu_r
  obtain ⟨i₀, hi₀, hne_i₀, hsets, hcount⟩ := sliceSourceCountDec ps u hu
  have hem_le : ((prune ps).slice.get ⟨u, hu⟩).r ≤ (ps.get ⟨i₀, hi₀⟩).r := by
    obtain ⟨e', he', he's, he'r⟩ := nonempty_entry_survives_prune_rank_le ps
      (ps.get ⟨i₀, hi₀⟩) (List.get_mem _ _) hne_i₀
    obtain ⟨u', hu', hue'⟩ := List.mem_iff_getElem.mp he'
    have hseteq : ((prune ps).slice[u']'hu').s = ((prune ps).slice[u]'hu).s := by
      rw [hue', he's]
      simpa only [List.get_eq_getElem] using hsets
    have huu' : u' = u :=
      prune_slice_set_injective ps hdisj u' u hu' hu hseteq
    have hfin : (⟨u', hu'⟩ : Fin (prune ps).slice.length) = ⟨u, hu⟩ := Fin.ext huu'
    have h1 : ((prune ps).slice.get ⟨u, hu⟩).r = e'.r := by
      rw [← hfin]
      exact congrArg PreEntry.r hue'
    exact h1.symm ▸ he'r
  have hspan := sliceRankSourceSpanDec ps hdisj i₀ hi₀ hne_i₀ u hu hcount hsets.symm
  rcases hspan with heq | ⟨j', hj', hij', hj'emp, hj'r, hbetween⟩
  · have hsrc : (ps.get ⟨i₀, hi₀⟩).r = r := by
      rw [← heq]
      exact hu_rg
    have hsrc' : (ps[i₀]'hi₀).r = r := by
      simpa only [List.get_eq_getElem] using hsrc
    have hpos : i₀ = j := by
      by_contra hne
      exact hinj i₀ j hi₀ hj hne (hsrc'.trans hrj.symm)
    subst hpos
    exact hne_j hne_i₀
  · have hsrc_eq : (ps[j']'hj').r = r := by
      rw [show (ps[j']'hj').r = (ps.get ⟨j', hj'⟩).r from by rw [List.get_eq_getElem]]
      rw [hj'r, hu_rg]
    have hj'j : j' = j := by
      by_contra hne
      exact hinj j' j hj' hj hne (hsrc_eq.trans hrj.symm)
    subst hj'j
    have hfresh : s.poolSize ≤ (ps[j']'hj').r := by rw [hsrc_eq]; exact hcon
    have hlt := heuristicStandardRelocRankLtOfFresh nba s x i hstd hi₀ hj'
      hij' hfresh
    have hle := hem_le
    rw [hu_rg] at hle
    have hle' : r ≤ (ps[i₀]'hi₀).r := by
      simpa only [List.get_eq_getElem] using hle
    have hlt' : (ps[i₀]'hi₀).r < (ps[j']'hj').r := by
      simpa only [hps] using hlt
    omega

open Filter MacroState

/-- **The family good-pieces regime from `TailCompleteFam` (standard tuple).** -/
theorem heuristicRegimeOfTailCompleteFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (j r : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ t0, heuristicRegime nba dec σs w r t0 i := by
  classical
  have hprio_ge : ∀ᶠ n in atTop,
      2 * (r + 1) ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hprio_ge.and hT.2.1)
  obtain ⟨n0, hn0_green, hn0_ge⟩ :=
    (hT.2.2.1.and_eventually (Filter.eventually_atTop.2 ⟨max N 1, fun n hn => hn⟩)).exists
  have hn0N : N ≤ n0 := le_trans (le_max_left N 1) hn0_ge
  have hn0_1 : 1 ≤ n0 := le_trans (le_max_right N 1) hn0_ge
  have hex_base : ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1)).comps i).rank p).val = r := by
    let s := heuristicRun nba dec σs w n0
    let x := w n0
    have hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec :=
      le_mKFam_of_prioFamFaithful_ge nba s x dec (hN n0 hn0N).1
    have hno : ∀ v < r, v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
      intro v hv hmem
      exact absurd
        (RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem) (by omega)
    have hgreen : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green := by
      simpa only [s, x, heuristicRun, hstd, standardComponentRule] using hn0_green
    have hgreen_old : r < s.poolSize :=
      heuristicGreenRankLtPool nba s x dec i hstd hgreen
    have hpoolEq : s.poolSize = s.totalArity := by
      simpa only [s, heuristicRun] using
        runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n0
    have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba s x dec σs hpoolEq
      (le_of_lt hgreen_old) hk_le hno
    obtain ⟨e, he_mem, he_r, -⟩ :=
      heuristicExistsSliceEntryOfGreen nba s x dec i hgreen
    obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he_mem
    let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
      ⟨sl, hsl_idx⟩
    have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
      List.length_pos_iff_exists_mem.mpr ⟨e, he_mem⟩
    have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
      change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
      rw [hsl_eq]; exact he_r
    have hres := heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk_le hfrozen slF hsl_r
    rw [heuristicRun_succ]
    exact hres
  have hex : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w ((n0 + 1) + d)).comps i).arity,
      (((heuristicRun nba dec σs w ((n0 + 1) + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex_base
    | succ d ih =>
      have hN' : N ≤ (n0 + 1) + d := le_trans hn0N (by omega)
      have hNd := hN ((n0 + 1) + d) hN'
      have hk_le : r ≤ (heuristicRun nba dec σs w ((n0 + 1) + d)).mKFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hNd.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w ((n0 + 1) + d)).eventsFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec := by
        intro v hv hmem
        exact absurd
          (RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem) (by omega)
      obtain ⟨p, hp⟩ := ih
      have hpool : r < (heuristicRun nba dec σs w ((n0 + 1) + d)).poolSize := by
        rw [← hp]
        exact (((heuristicRun nba dec σs w ((n0 + 1) + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w ((n0 + 1) + d)).poolSize
          = (heuristicRun nba dec σs w ((n0 + 1) + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w ((n0 + 1) + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ _ dec σs hpoolEq
        (le_of_lt hpool) hk_le hno
      have hred : r ∉ ((heuristicRun nba dec σs w ((n0 + 1) + d)).pruneCompFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec i).red := by
        simpa only [heuristicRun, hstd, standardComponentRule] using hNd.2
      have hstep := heuristicExistsCompRankSuccOfStandard nba _ (w ((n0 + 1) + d)) dec σs i
        hstd ⟨p, hp⟩ hred hk_le hfrozen
      rw [show (n0 + 1) + (d + 1) = (n0 + 1) + d + 1 from by omega]
      rw [heuristicRun_succ]
      exact hstep
  have hper : ∀ n, n0 + 1 ≤ n → heuristicRegimeStep nba dec σs w r n i := by
    intro n hn
    have hidx : (n0 + 1) + (n - (n0 + 1)) = n := by omega
    have hNd := hN n (le_trans hn0N (by omega))
    have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec :=
      le_mKFam_of_prioFamFaithful_ge nba _ _ _ hNd.1
    have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      intro v hv hmem
      exact absurd
        (RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem) (by omega)
    obtain ⟨p, hp⟩ := hidx ▸ hex (n - (n0 + 1))
    have hpool : r < (heuristicRun nba dec σs w n).poolSize := by
      rw [← hp]
      exact (((heuristicRun nba dec σs w n).comps i).rank p).isLt
    have hrB : r < (heuristicRun nba dec σs w n).poolSize := hpool
    have hpoolEq : (heuristicRun nba dec σs w n).poolSize
        = (heuristicRun nba dec σs w n).totalArity := by
      simpa only [heuristicRun] using
        runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
    have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ _ dec σs hpoolEq
      (le_of_lt hpool) hk_le hno
    have hred : r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
      simpa only [heuristicRun, hstd, standardComponentRule] using hNd.2
    refine ⟨hk_le, le_of_lt hpool, hno, hred, hfrozen, ⟨p, hp⟩, ?_⟩
    have hsp : (heuristicRun nba dec σs w n).poolSize
        ≤ (heuristicRun nba dec σs w n).stepPool := by
      simpa only [heuristicRun] using
        runFam_poolSize_le_stepPool (heuristicFamily nba) nba dec σs w n
    omega
  have hgreeninf : ∃ᶠ n in atTop,
      r ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green := by
    simpa only [hstd, standardComponentRule, heuristicRun] using hT.2.2.1
  exact ⟨n0 + 1, hper, hgreeninf⟩


/-- Family cross-tuple DAG piece (nat positions). -/
def heuristicDagPieceXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity) :
    Set Q :=
  (s.comps i1).reducedSucc nba ⟨j, hj⟩ x
    ∩ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).sets ⟨j', hj'⟩

/-- Family cross-tuple run-DAG edge. -/
def heuristicDagEdgeXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity) :
    Prop :=
  (heuristicDagPieceXN nba dec σs s x i1 j hj i2 j' hj').Nonempty

/-- Marked family cross-tuple run-DAG edge: all edge states accepting. -/
def heuristicDagMarkedXN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity) :
    Prop :=
  heuristicDagPieceXN nba dec σs s x i1 j hj i2 j' hj' ⊆ nba.accept

/-- A bad path in tuple `i0`'s family run-DAG. -/
def heuristicBadFromSameN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin (extSetup nba).m) (j0 : ℕ) : Prop :=
  ∃ (v : ℕ → RawState Q (extSetup nba)) (x : ℕ → Symbol)
    (hv : ∀ n, v (n + 1)
      = (v n).finalStepFam (heuristicFamily nba) nba (x n) dec σs)
    (h0 : ∀ s, v s = heuristicRun nba dec σs w (t0 + s))
    (hx : ∀ s, x s = w (t0 + s))
    (j : ℕ → ℕ) (hj : ∀ s, j s < ((v s).comps i0).arity) (hj0 : j 0 = j0),
    (∀ s, heuristicDagEdgeXN nba dec σs (v s) (x s) i0 (j s) (hj s) i0 (j (s + 1))
        (by
          have h := hj (s + 1)
          rw [hv s] at h
          exact h))
    ∧ (∀ s, ¬ heuristicDagMarkedXN nba dec σs (v s) (x s) i0 (j s) (hj s) i0 (j (s + 1))
        (by
          have h := hj (s + 1)
          rw [hv s] at h
          exact h))

/-- Definitional one-step tail of a family bad path. -/
lemma heuristicBadFromSameN_tail [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 : ℕ) (i0 : Fin (extSetup nba).m) (j0 : ℕ)
    (h : heuristicBadFromSameN nba dec σs w t0 i0 j0) :
    ∃ j1, heuristicBadFromSameN nba dec σs w (t0 + 1) i0 j1 := by
  obtain ⟨v, x, hv, h0, hx, j, hj, hj0, hedge, hnm⟩ := h
  refine ⟨j 1, fun s => v (s + 1), fun s => x (s + 1), (fun n => hv (n + 1)),
    ?_, ?_, fun s => j (s + 1), fun s => hj (s + 1), rfl, ?_, ?_⟩
  · intro s
    exact (h0 (s + 1)).trans
      (congrArg (fun n => heuristicRun nba dec σs w n) (by omega))
  · intro s
    exact (hx (s + 1)).trans (congrArg w (by omega))
  · intro s
    exact hedge (s + 1)
  · intro s
    exact hnm (s + 1)

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*}


/-- Position of the rank-`k` set in the family run's tuple `i` at time `t`. -/
noncomputable def heuristicRankIdx [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    Fin ((heuristicRun nba dec σs w t).comps i).arity :=
  Classical.choose hk

lemma heuristicRankIdx_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    (((heuristicRun nba dec σs w t).comps i).rank
      (heuristicRankIdx nba dec σs w t i k hk)).val = k :=
  Classical.choose_spec hk

/-- `heuristicRankIdx` is independent of the existence witness. -/
lemma heuristicRankIdx_eq_of_heq [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicRankIdx nba dec σs w t i k hk1
      = heuristicRankIdx nba dec σs w t i k hk2 := by
  apply ((heuristicRun nba dec σs w t).comps i).rank_injective
  apply Fin.ext
  exact (heuristicRankIdx_spec nba dec σs w t i k hk1).trans
    (heuristicRankIdx_spec nba dec σs w t i k hk2).symm

/-- Candidate bad-left neighbours below the rank-`k` set. -/
noncomputable def heuristicGoodLeftCand [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Finset ℕ := by
  classical
  exact (Finset.range ((heuristicRun nba dec σs w t).comps i).arity).filter
    (fun j => if j < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ) then
        heuristicBadFromSameN nba dec σs w t i j
      else false)

/-- The maximal bad-path starting position below the rank-`k` set. -/
noncomputable def heuristicGoodLeft [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Option ℕ :=
  if h : (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty then
    some ((heuristicGoodLeftCand nba dec σs w t i k hk).max' h)
  else none

lemma heuristicGoodLeft_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l) :
    (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty
    ∧ l ∈ heuristicGoodLeftCand nba dec σs w t i k hk
    ∧ ∀ j ∈ heuristicGoodLeftCand nba dec σs w t i k hk, j ≤ l := by
  unfold heuristicGoodLeft at hl
  split at hl
  · rename_i h
    rw [Option.some.injEq] at hl
    subst hl
    exact ⟨h, Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
  · exact absurd hl (by simp)

lemma heuristicGoodLeft_lt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l) :
    l < (heuristicRankIdx nba dec σs w t i k hk : Fin _) := by
  have hmem := (heuristicGoodLeft_spec nba dec σs w t i k hk hl).2.1
  rw [heuristicGoodLeftCand, Finset.mem_filter] at hmem
  by_cases hl' : l < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · exact hl'
  · simp only [hl', Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

/-- The family good set on the `k`-cut. -/
def heuristicGoodSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) : Set Q :=
  {q | ∃ j : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (∀ l, heuristicGoodLeft nba dec σs w t i k hk = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (heuristicRankIdx nba dec σs w t i k hk : Fin _)
      ∧ q ∈ ((heuristicRun nba dec σs w t).comps i).sets j}

/-- `heuristicGoodSet` is independent of the rank-`k` existence witness. -/
lemma heuristicGoodSet_congr_hk [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk1 hk2 : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicGoodSet nba dec σs w t i k hk1
      = heuristicGoodSet nba dec σs w t i k hk2 := by
  unfold heuristicGoodSet
  rw [heuristicRankIdx_eq_of_heq nba dec σs w t i k hk1 hk2]

/-- The good set is non-empty: it contains the rank-`k` set. -/
lemma heuristicGoodSet_nonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hne : ∀ j, (((heuristicRun nba dec σs w t).comps i).sets j).Nonempty) :
    (heuristicGoodSet nba dec σs w t i k hk).Nonempty := by
  obtain ⟨q, hq⟩ := hne (heuristicRankIdx nba dec σs w t i k hk)
  exact ⟨q, heuristicRankIdx nba dec σs w t i k hk,
    fun l hl => heuristicGoodLeft_lt nba dec σs w t i k hk hl, le_rfl, hq⟩




/-- Shape of an entry of a split `MComponent.step` pre-slice. -/
lemma mcomponentStepEntryShape (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (e : PreEntry Q)
    (he : e ∈ (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).toPreSlice) :
    (∃ p : Fin c.arity, e.s = MComponent.leftChild nba c p x)
    ∨ (∃ p : Fin c.arity, e.s = MComponent.rightChild nba c p x) := by
  have hpf : (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).toPreSlice
      = List.ofFn (fun (j : Fin (c.arity * 2)) =>
          (⟨c.stepSet nba x j, (c.stepRank off poolSize' h j).val⟩ : PreEntry Q)) := rfl
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  rw [← hj]
  by_cases hb : (c.stepSplit j).2.val = 0
  · left
    refine ⟨(c.stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_left nba c x hb]
  · right
    refine ⟨(c.stepSplit j).1, ?_⟩
    rw [MComponent.stepSet_right nba c x hb]

/-- A split-step pre-slice entry carries a reduced successor of some position. -/
lemma mcomponentStepEntryMemReducedSucc (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (e : PreEntry Q)
    (he : e ∈ (MComponent.step (poolSize := poolSize) nba c x off poolSize' h).toPreSlice)
    {q : Q} (hq : q ∈ e.s) :
    ∃ p : Fin c.arity, q ∈ c.reducedSucc nba p x := by
  rcases mcomponentStepEntryShape nba c x off poolSize' h e he with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨p, by rw [hp] at hq; exact hq.1⟩
  · exact ⟨p, by rw [hp] at hq; exact hq.1⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- Shape of a deterministic-step entry: its set is a reduced successor. -/
lemma deterministicStepEntryShape (nba : NA.Buchi Q Symbol)
    (c : MComponent Q poolSize) (x : Symbol) (off poolSize' : ℕ)
    (h : poolSize + off + c.arity ≤ poolSize') (e : PreEntry Q)
    (he : e ∈ (deterministicComponentRule.step nba c x off poolSize' h).toPreSlice) :
    ∃ p : Fin c.arity, e.s = c.reducedSucc nba p x := by
  have hpf : (deterministicComponentRule.step nba c x off poolSize' h).toPreSlice
      = List.ofFn (fun (j : Fin c.arity) =>
          (⟨c.reducedSucc nba j x, (c.rank j).val⟩ : PreEntry Q)) := by
    simp only [deterministicComponentRule, MComponent.toPreSlice]
    rfl
  rw [hpf, List.mem_ofFn] at he
  obtain ⟨j, hj⟩ := he
  exact ⟨j, by rw [← hj]⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A family stepped pre-slice entry carries a reduced successor of some tuple
    position (all three rules). -/
lemma heuristicStepEntryMemReducedSucc (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (e : PreEntry Q) (he : e ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice)
    {q : Q} (hq : q ∈ e.s) :
    ∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x := by
  classical
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool hstepb := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
      simp only [standardComponentRule]
    have he' : e ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
        (s.offset i) s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he
    obtain ⟨p, hp⟩ := mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i)
      s.stepPool hstepb e he' hq
    exact ⟨i, p, hp⟩
  · have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool
            hstepb := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hdet]
    have he' : e ∈ (deterministicComponentRule.step nba (s.comps i) x (s.offset i)
        s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he
    obtain ⟨p, hp⟩ := deterministicStepEntryShape nba (s.comps i) x (s.offset i)
      s.stepPool hstepb e he'
    exact ⟨i, p, by rw [hp] at hq; exact hq⟩
  · have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
        = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
            s.stepPool hstepb := by
      rw [RawState.stepCompFam, RawState.stepCompOf, hbrk]
      simp only [acceptingBreakpointComponentRule]
    have he' : e ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
        (s.offset i) s.stepPool hstepb).toPreSlice := by
      rwa [hstepEq] at he
    obtain ⟨p, hp⟩ := mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i)
      s.stepPool hstepb e he' hq
    exact ⟨i, p, hp⟩

/-- A family stepped-tuple set carries a reduced successor. -/
lemma heuristicStepSetsMemReducedSucc (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (j : Fin (s.stepCompFam (heuristicFamily nba) nba x i).arity) {q : Q}
    (hq : q ∈ (s.stepCompFam (heuristicFamily nba) nba x i).sets j) :
    ∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x := by
  have hentry : (⟨(s.stepCompFam (heuristicFamily nba) nba x i).sets j,
      ((s.stepCompFam (heuristicFamily nba) nba x i).rank j).val⟩ : PreEntry Q)
      ∈ (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice := by
    rw [MComponent.toPreSlice]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact heuristicStepEntryMemReducedSucc nba s x i _ hentry hq

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A relocated family pre-slice entry either carries a reduced successor of
    some tuple position, or comes from the background store. -/
lemma heuristicRelocEntryMemReducedSuccOrStore (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (e : PreEntry Q) (he : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice)
    {q : Q} (hq : q ∈ e.s) :
    (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x)
    ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
  classical
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  have mapper : ∀ (e0 : PreEntry Q) (he0 : e0 ∈
      (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice), e = F e0 →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro e0 he0 heq
    have hq0 : q ∈ e0.s := by
      have hqF : q ∈ (F e0).s := by rw [← heq]; exact hq
      exact hqF.1
    exact Or.inl (heuristicStepEntryMemReducedSucc nba s x i e0 he0 hq0)
  have storeCase : ∀ {q : Q}, q ∈ s.stepStoreFam (heuristicFamily nba) nba x →
      ∃ q0 ∈ s.store, nba.Tr q0 x q := by
    intro q hq
    rw [RawState.stepStoreFam,
      RawState.stepStoreOf,
      admissibleStore,
      backgroundStoreRule_step] at hq
    obtain ⟨q0, hq0, htr⟩ := LTS.mem_setImage.mp hq.1
    exact ⟨q0, hq0, htr⟩
  have wallCase : ∀ {q : Q}, q ∈ s.WallFam (heuristicFamily nba) nba x →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro q hq
    rw [RawState.WallFam] at hq
    rcases hq with hstore | hWi
    · have hstore' : q ∈ s.stepStoreFam (heuristicFamily nba) nba x := by
        simpa [admissibleStore] using hstore.1
      exact Or.inr (storeCase hstore')
    · obtain ⟨i1, hi1⟩ := Set.mem_iUnion.mp hWi
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hi1.1
      exact Or.inl (heuristicStepSetsMemReducedSucc nba s x i1 p hp)
  have snewCase : ∀ {q : Q}, q ∈ s.SnewFam (heuristicFamily nba) nba x i →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro q hq
    exact wallCase hq.1.1
  have snewStoreCase : ∀ {q : Q},
      q ∈ s.SnewFam (heuristicFamily nba) nba x i
        ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) →
      (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
        q ∈ (s.comps i1).reducedSucc nba p x)
      ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
    intro q hq
    rcases hq with hq | hq
    · exact snewCase hq
    · exact Or.inr (storeCase hq.1)
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he
    rcases List.mem_append.mp he with hm | hs
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hm
      exact mapper e0 he0 heq.symm
    · simp only [List.mem_singleton] at hs
      have hq2 : q ∈ s.SnewFam (heuristicFamily nba) nba x i := by
        rw [hs] at hq; exact hq
      exact snewCase hq2
  · rw [heuristicDetRelocPreSlice nba s x i hdet] at he
    rcases List.mem_append.mp he with hm | hs
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hm
      exact mapper e0 he0 heq.symm
    · simp only [List.mem_singleton] at hs
      have hq2 : q ∈ s.SnewFam (heuristicFamily nba) nba x i := by
        rw [hs] at hq; exact hq
      exact snewCase hq2
  · by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
    · rw [heuristicToPreSliceOfEmpty nba s x i hbrk hQt] at he
      rcases List.mem_append.mp he with hm | hs
      · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hm
        exact mapper e0 he0 heq.symm
      · simp only [List.mem_singleton] at hs
        have hq2 : q ∈ s.SnewFam (heuristicFamily nba) nba x i
            ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i) := by
          rw [hs] at hq; exact hq
        exact snewStoreCase hq2
    · rw [heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt] at he
      obtain ⟨e0, he0, heq⟩ := List.mem_map.mp he
      exact mapper e0 he0 heq.symm

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A final-component set either carries a reduced successor of some tuple
    position, or comes from the background store. -/
lemma heuristicFinalSetMemReducedSuccOrStore [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j') :
    (∃ (i1 : Fin (extSetup nba).m) (p : Fin (s.comps i1).arity),
      q ∈ (s.comps i1).reducedSucc nba p x)
    ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  by_cases hm : 0 < sl.length
  · set σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
    have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
    have hmslen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice sl σm).length := by rw [hms]
    let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      ⟨(j' : ℕ), j'.isLt⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hmslen jg
    have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
        = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hq' : q ∈ ((mergeSlice sl σm).get jm).s := by
      have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j'
          = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
      rw [hset] at hq
      rw [hget] at hq
      exact hq
    obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σm jm hq')
    have hqa' : q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get a).s := by
      simpa only [sl, RawState.pruneCompFam] using hqa
    obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp
      (prune_slice_entry_s_subset (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice a hqa')
    exact heuristicRelocEntryMemReducedSuccOrStore nba s x i
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.get b)
      (List.get_mem _ _) hqb
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]
      rfl
    exact absurd j'.isLt (by omega)




attribute [local instance] Classical.propDecidable

/-- **Family `pred_split`:** a final-set state either has a same-tuple reduced
    predecessor, a cross-tuple one, or comes from the background store. -/
lemma heuristicPredSplit [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i2 : Fin (extSetup nba).m)
    (j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i2).arity) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i2).sets j') :
    (∃ p : Fin (s.comps i2).arity, q ∈ (s.comps i2).reducedSucc nba p x)
    ∨ (∃ (i1 : Fin (extSetup nba).m), i1 ≠ i2 ∧
        ∃ p : Fin (s.comps i1).arity, q ∈ (s.comps i1).reducedSucc nba p x)
    ∨ (∃ q0 ∈ s.store, nba.Tr q0 x q) := by
  rcases heuristicFinalSetMemReducedSuccOrStore nba s x dec σs i2 j' hq with
    ⟨i1, p, hp⟩ | hs
  · by_cases h : i1 = i2
    · subst h
      exact Or.inl ⟨p, hp⟩
    · exact Or.inr (Or.inl ⟨i1, h, p, hp⟩)
  · exact Or.inr (Or.inr hs)

/-- `heuristicGoodLeft` is a bad-path start. -/
lemma heuristicGoodLeft_bad [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l) :
    heuristicBadFromSameN nba dec σs w t i l := by
  have hmem := (heuristicGoodLeft_spec nba dec σs w t i k hk hl).2.1
  rw [heuristicGoodLeftCand, Finset.mem_filter] at hmem
  by_cases hlt : l < ((heuristicRankIdx nba dec σs w t i k hk : Fin _) : ℕ)
  · have := hmem.2
    simp only [hlt] at this
    exact this
  · simp only [hlt, Bool.false_eq_true] at hmem
    exact absurd hmem.2 (by simp)

lemma heuristicGoodLeft_mem_bounds [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) {l j : ℕ}
    (hl : heuristicGoodLeft nba dec σs w t i k hk = some l)
    (hj : j ∈ heuristicGoodLeftCand nba dec σs w t i k hk) : j ≤ l :=
  (heuristicGoodLeft_spec nba dec σs w t i k hk hl).2.2 j hj

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A merged-entry state appears in some final-component set. -/
lemma heuristicMemFinalCompOfMemMergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g).s) :
    ∃ j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity,
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j' := by
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).length := by
    rw [hms]
  have hg : (g : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hlen, mergeSlice_length]
    exact g.isLt
  let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := ⟨(g : ℕ), hg⟩
  let jm : Fin (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).length :=
    Fin.cast hlen jg
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).get jm := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_of_eq hms jg.isLt
  let j' : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity :=
    ⟨(g : ℕ), by
      change (g : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact hg⟩
  refine ⟨j', ?_⟩
  have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j'
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
  rw [hset, hget]
  have hjm : jm = ⟨(g : ℕ), by rw [mergeSlice_length]; exact g.isLt⟩ := Fin.ext rfl
  rw [hjm]
  have hget2 : (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm).get
      ⟨(g : ℕ), by rw [mergeSlice_length]; exact g.isLt⟩
      = mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g := by
    rw [List.get_eq_getElem, mergeSlice_getElem]
  rw [hget2]
  exact hq




/-- The slot carrying rank `r` in tuple `i'` at time `t`. -/
noncomputable def heuristicSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin (extSetup nba).m) (r : ℕ)
    (hr : r ∈ (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.map (·.r))) :
    Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.length) :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hr),
    by simpa [List.length_map] using (Classical.choose_spec (List.mem_iff_getElem.mp hr)).1⟩

/-- The slot's rank is `r`. -/
lemma heuristicSlot_spec [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin (extSetup nba).m) (r : ℕ)
    (hr : r ∈ (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.map (·.r))) :
    (((heuristicRun nba dec σs w t).pruneCompFam (heuristicFamily nba) nba (w t) dec i').slice.get
      (heuristicSlot nba dec σs w t i' r hr)).r = r := by
  have h := (Classical.choose_spec (List.mem_iff_getElem.mp hr)).2
  rw [List.getElem_map] at h
  rw [List.get_eq_getElem]
  exact h

/-- The rank-`r` carrier of tuple `i'` at time `t`. -/
noncomputable def heuristicRankSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i' : Fin (extSetup nba).m) (r : ℕ) : Set Q :=
  ⋃ e : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.length),
    if (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i').slice.get e).r = r
      then (((heuristicRun nba dec σs w t).pruneCompFam
        (heuristicFamily nba) nba (w t) dec i').slice.get e).s
      else ∅

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A non-red old rank of a family tuple survives in the pruned slice. -/
lemma heuristicExistsSliceEntryOfNred [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {k : ℕ}
    (hk_t : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = k)
    (hnred : k ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice, e.r = k := by
  classical
  obtain ⟨p, hp⟩ := hk_t
  have hmem := heuristicCompRankMemReloc nba s x i p
  rw [hp] at hmem
  have himg : k ∈ (pruneWalk (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      none [] ⟨[], [], []⟩).imgAlphaHat := by
    obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
    rw [← her]
    exact imgAlphaHat_mem_of_mem _ e he
  by_contra hcon
  apply hnred
  change k ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
    (dec := dec)).red
  rw [prune_red, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_iff]
  refine ⟨himg, ?_⟩
  intro hsl
  obtain ⟨e, he, her⟩ := List.mem_map.mp hsl
  exact hcon ⟨e, he, her⟩




/-- **The successor rank-`k` index is the merge group of the rank-`k` slot
(family).** -/
lemma heuristicRankIdxEqGrpKSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k) :
    ∃ (hg : (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec) hm).grp kSlot
        < ((heuristicRun nba dec σs w t).finalCompCFam
            (heuristicFamily nba) nba (w t) dec σs i).arity),
      heuristicRankIdx nba dec σs w (t + 1) i k hk'
        = ⟨(σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
              (heuristicFamily nba) nba (w t) dec i).slice
              ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
              ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec) hm).grp
            kSlot, hg⟩ := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hslot' : (sl.get kSlot).r = k := hslot
  have hgk_rank : (mergedEntry sl σm
      ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩).r = k :=
    mergedEntry_rank_eq_of_member σm hk_le kSlot (by
      rw [List.get_eq_getElem] at hslot'
      exact hslot')
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice sl σm).length := by rw [hms]
  have hgrpMax : (σm.grp kSlot : ℕ) < (mergeSlice sl σm).length := by
    rw [mergeSlice_length]
    exact Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)
  have hgK_merged : (σm.grp kSlot : ℕ)
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hlen]; exact hgrpMax
  have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
      ⟨(σm.grp kSlot : ℕ), hgK_merged⟩).r = k := by
    let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      ⟨(σm.grp kSlot : ℕ), hgK_merged⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
    have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
        = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hjm : jm = ⟨(σm.grp kSlot : ℕ), hgrpMax⟩ := Fin.ext rfl
    rw [hget, hjm, List.get_eq_getElem]
    rw [mergeSlice_getElem σm ⟨(σm.grp kSlot : ℕ),
      mergeSlotOf_lt_grpMax σm kSlot⟩ hgrpMax]
    exact hgk_rank
  have hgK_lt : (σm.grp kSlot : ℕ)
      < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
    change (σm.grp kSlot : ℕ)
      < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
    exact hgK_merged
  have hrank_g : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(σm.grp kSlot : ℕ), hgK_lt⟩).val = k := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(σm.grp kSlot : ℕ), hgK_merged⟩).r = k
    rw [hraw, hfrozen]
  refine ⟨hgK_lt, ?_⟩
  apply (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank_injective
  apply Fin.ext
  exact (show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      (heuristicRankIdx nba dec σs w (t + 1) i k hk')).val = k from by
    simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using
      heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm




/-- **Group order of the rank-`k` slot (family):** if the rank-`k` slot is
before the last slot, the successor rank-`k` index is below `grpMax`. -/
lemma heuristicRankIdxLtGrpMaxOfSlotLt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hlt : kSlot < ⟨((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length - 1, by have := hm; omega⟩) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  obtain ⟨hgK, hmr⟩ := heuristicRankIdxEqGrpKSlot nba dec σs w i hm hk_le hfrozen
    kSlot hslot hk'
  have hslotE : (sl[kSlot.val]'kSlot.isLt).r = k := by
    have h := hslot
    rw [List.get_eq_getElem] at h
    exact h
  have hlast_lt : (kSlot : ℕ) < sl.length - 1 := Fin.lt_def.mp hlt
  have hlast_bound : sl.length - 1 < sl.length := by have := hm; omega
  have hgrp := Completeness.MergeSpec.grp_lt_of_right σm hk_le hslotE
    ⟨sl.length - 1, hlast_bound⟩ hlast_lt
  rw [hmr]
  change (σm.grp kSlot : ℕ) < σm.grpMax
  simpa only [MergeSpec.grpMax] using hgrp

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 4000000 in
-- Large relocation/prune terms.
/-- **The rank-`k` slot is before the last slot when `S_new` is nonempty
(family standard rule).** -/
lemma heuristicKSlotLtLastOfSnewHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule) {k : ℕ}
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k))
    (hklt : k < s.stepPool + (i : ℕ))
    (hne : (s.SnewFam (heuristicFamily nba) nba x i).Nonempty) :
    kSlot < ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1, by
      have := kSlot.isLt; omega⟩ := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using heuristicStandardRelocPreSliceOfRule nba s x i hstd
  obtain ⟨q, hqS⟩ := hne
  have hhne : e.s.Nonempty := ⟨q, hqS⟩
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by have := kSlot.isLt; omega⟩
  have hlastval : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin).r
      = s.stepPool + (i : ℕ)) := by
    have h1 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := hlast?
    have h2 := List.getLast?_eq_getElem?
      (l := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice)
    have h3 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]? = some e := by
      rw [← h2]; exact h1
    have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
        = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h3; exact Option.some.inj h3
    rw [List.get_eq_getElem, h4]
  have hne_last : kSlot ≠ lastFin := by
    intro heq
    have h1 : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r
        = s.stepPool + (i : ℕ)) := by rw [heq]; exact hlastval
    rw [hslot] at h1; omega
  exact Fin.lt_def.mpr (by
    have hval : (kSlot : ℕ)
        ≠ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1 := by
      intro hv; exact hne_last (Fin.ext hv)
    exact lt_of_le_of_ne (Nat.le_pred_of_lt kSlot.isLt) hval)

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- A merged-entry state lies in the final-component set of the group slot. -/
lemma heuristicFinalCompSetsMergedEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (g : Fin ((σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax + 1)) {q : Q}
    (hq : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
      (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm) g).s) :
    ∃ (hg : (g : ℕ) < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets ⟨(g : ℕ), hg⟩ := by
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice sl σm).length := by rw [hms]
  have hgrpMax : (g : ℕ) < (mergeSlice sl σm).length := by
    rw [mergeSlice_length]; exact g.isLt
  have hg : (g : ℕ) < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
    change (g : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
    rw [hlen]; exact hgrpMax
  refine ⟨hg, ?_⟩
  let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨(g : ℕ), by rw [hlen]; exact hgrpMax⟩
  let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
      = (mergeSlice sl σm).get jm := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_of_eq hms jg.isLt
  have hjm : jm = ⟨(g : ℕ), hgrpMax⟩ := Fin.ext rfl
  have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets ⟨(g : ℕ), hg⟩
      = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
  rw [hset, hget, hjm, List.get_eq_getElem]
  rw [mergeSlice_getElem σm g hgrpMax]
  exact hq

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 4000000 in
-- Large relocation/prune/merge terms.
/-- **An `S_new` state lies in the last merge group (family standard rule).** -/
lemma heuristicSnewMemImpliesGrpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hne : (s.SnewFam (heuristicFamily nba) nba x i).Nonempty) {q : Q}
    (hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i)
    (j : Fin (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)
    (hqj : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j) :
    (j : ℕ) = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using heuristicStandardRelocPreSliceOfRule nba s x i hstd
  have hhne : e.s.Nonempty := by simpa only [e] using hne
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by have := hm; omega⟩
  have hlast_entry : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin)
      = e := by
    have h2 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]? = some e := by
      rw [← List.getLast?_eq_getElem?]; exact hlast?
    have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
        = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h2; exact Option.some.inj h2
    rw [List.get_eq_getElem, h4]
  have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'
      lastFin.isLt).s := by
    rw [List.get_eq_getElem] at hlast_entry
    exact hlast_entry ▸ hqSnew
  have hqmerged := Completeness.mem_mergedEntry_of_mem (l := lastFin) σm hqmem
  obtain ⟨hg, hq_comp⟩ := heuristicFinalCompSetsMergedEntry nba s x dec σs i hm
    ⟨σm.grp lastFin, mergeSlotOf_lt_grpMax σm lastFin⟩ hqmerged
  have hj_eq : j = ⟨(σm.grp lastFin : ℕ), hg⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j _ hne') hqj) hq_comp
  rw [hj_eq]
  change (σm.grp lastFin : ℕ) = σm.grpMax
  rfl

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 4000000 in
-- Large merge/rank terms.
/-- **The successor rank-`k` index is below `grpMax` when `S_new` is nonempty
(family).** -/
lemma heuristicRankIdxLtGrpMaxOfSnewHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (hne : ((heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i).Nonempty) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  have hlt := heuristicKSlotLtLastOfSnewHne nba (heuristicRun nba dec σs w t) (w t) dec i
    hstd kSlot hslot hklt hne
  exact heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen kSlot hslot hk' hlt

/-- **No good-set state is an `S_new` state (family standard rule).** -/
lemma heuristicGoodSetNotSnew [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (j : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hj : (j : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ))
    {q : Q}
    (hqj : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j) :
    q ∉ (heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i := by
  intro hqSnew
  have hne : ((heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i).Nonempty :=
    ⟨q, hqSnew⟩
  have hgrp := heuristicSnewMemImpliesGrpMax nba (heuristicRun nba dec σs w t) (w t) dec σs i
    hstd hm hne hqSnew j hqj
  have hlt := heuristicRankIdxLtGrpMaxOfSnewHne nba dec σs w i hstd hm hk_le hfrozen
    kSlot hslot hk' hklt hne
  omega




/-- **The rank-`k` right-child successor lands at rank `k` (family,
standard rule).** -/
lemma heuristicFinalCompRankEqKOfRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hk_pool : k ≤ (heuristicRun nba dec σs w n).poolSize)
    (hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity)
    (hj : (((heuristicRun nba dec σs w n).comps i).rank j).val = k)
    (q : Q) (hqr : q ∈ MComponent.rightChild nba
      ((heuristicRun nba dec σs w n).comps i) j (w n))
    (j' : Fin ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).sets j') :
    (((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).rank j').val = k := by
  classical
  let s := heuristicRun nba dec σs w n
  let x := w n
  have hjlt : (j : ℕ) < (s.comps i).arity := j.isLt
  have hk_le' : k ≤ s.mKFam (heuristicFamily nba) nba x dec := hk_le
  have hno' : ∀ v < k, v ∉ s.eventsFam (heuristicFamily nba) nba x dec := hno
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      change q ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).Qt
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (n + 1) (by simpa [heuristicRun] using hqQt)
  have hk_dom : k ≤ (s.pruneCompFam (heuristicFamily nba) nba x dec i).domRank := by
    refine Completeness.le_domRank_of_not_active_below (dec := dec)
      ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice) ?_ ?_
    · intro r hr hmem
      apply hno' r hr
      rw [RawState.eventsFam_eq, Set.mem_union]
      rcases hmem with hg | hrr
      · refine Or.inl ?_
        rw [RawState.greenFam_eq]
        exact Set.mem_iUnion.mpr ⟨i, by rw [hstd]; exact hg⟩
      · refine Or.inr ?_
        rw [RawState.redFam_eq]
        exact Set.mem_iUnion.mpr ⟨i, by rw [hstd]; exact hrr⟩
    · have hpoolEq : s.poolSize = s.totalArity := by
        simpa only [s, heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
      have hcardQ : s.totalArity ≤ Fintype.card Q := by
        simpa only [s, heuristicRun] using heuristicRun_totalArity_le_card nba dec σs w n hn
      have hk_pool' : k ≤ s.poolSize := hk_pool
      have hk_card : k ≤ Fintype.card Q := by
        rw [hpoolEq] at hk_pool'
        exact le_trans hk_pool' hcardQ
      omega
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity
      = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hstepLen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    omega
  have hrank : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hstepLen).r = k := by
    rw [heuristicStepPreSliceRightRank nba s x i hstd j]
    exact hj
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
    omega
  have hset := heuristicRelocSetRight nba s x i hstd j hpE
  let e : PreEntry Q := ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
    2 * (j : ℕ) + 1]'hpE)
  have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
    List.getElem_mem hpE
  have he_r : e.r = k := by
    have hstepArity : 2 * (j : ℕ) + 1
        < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]
      omega
    have hrelocRank := heuristicStandardRelocPreSliceRank nba s x i hstd
      (2 * (j : ℕ) + 1) hstepArity hpE
    change ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).r = k
    rw [hrelocRank]
    rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ))
      (by rw [MComponent.toPreSlice_length]; exact hstepArity) hstepLen]
    exact hrank
  have hq_e : q ∈ e.s := by
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hw; exact hw.2 hqprt
    change q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).s
    rw [hset]
    exact ⟨hqr, hqW⟩
  obtain ⟨e', he'_mem, he'_s, he'_le⟩ :=
    nonempty_entry_survives_prune_rank_le (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      e he_mem ⟨q, hq_e⟩ (dec := dec)
  have he'_mem' : e' ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice := he'_mem
  have he'_r : e'.r = k := by
    by_cases h : e'.r = k
    · exact h
    · exfalso
      have hdisj : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.Pairwise
          (fun a b => Disjoint a.s b.s) :=
        toPreSlice_pairwise_disjoint _
      have huni : ∀ e'' ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice,
          e''.s = e.s → e''.r = e.r :=
        fun e'' he'' hse => pairwise_disjoint_set_rank hdisj he'' he_mem hse (hse ▸ ⟨q, hq_e⟩)
      have hfloor := consolidated_green_floor
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec) e he_mem ⟨q, hq_e⟩ huni e' he'_mem he'_s (by rw [he_r]; exact h)
      have hk_e : k ≤ e'.r := le_trans hk_dom hfloor
      rw [he_r] at he'_le
      omega
  have hk_slice : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e', he'_mem', he'_r⟩
  let sl := heuristicSlot nba dec σs w n i k hk_slice
  have hsl_r : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl)).r = k :=
    heuristicSlot_spec nba dec σs w n i k hk_slice
  have hsl_r' : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[(sl : ℕ)]'sl.isLt)).r
      = k := by
    have h := hsl_r; rw [List.get_eq_getElem] at h; exact h
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e', he'_mem'⟩
  obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp he'_mem'
  have hidx' : (⟨idx, hidx⟩ : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
      = sl := by
    apply Fin.ext
    apply heuristicPrunedSliceRankInj nba s x dec i (n := idx) (m := (sl : ℕ)) hidx sl.isLt
    rw [hsl_r', show (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
      idx]'hidx)).r = k from by rw [hidx_eq, he'_r]]
  have hq_sl : q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl)).s := by
    have hge : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get sl = e' := by
      rw [← hidx']
      rw [List.get_eq_getElem, hidx_eq]
    rw [hge]; exact he'_s.symm ▸ hq_e
  let σg := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos
  have hjltM : (σg.grp sl : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
    rw [hms, mergeSlice_length]; exact Nat.lt_succ_of_le (σg.grp_le_grpMax sl)
  let jj : Fin ((s.mergedFam (heuristicFamily nba) nba x dec σs i).length) :=
    ⟨(σg.grp sl : ℕ), hjltM⟩
  have hgs : (σg.grp sl : ℕ) < σg.grpMax + 1 := Nat.lt_succ_of_le (σg.grp_le_grpMax sl)
  have hmerged : (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨(σg.grp sl : ℕ), hgs⟩).r = k :=
    mergedEntry_rank_eq_of_member σg hk_le' sl
      (by have h := hsl_r; rw [List.get_eq_getElem] at h; exact h)
  have hq_merged : q ∈ (mergedEntry (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg
      ⟨(σg.grp sl : ℕ), hgs⟩).s :=
    (mem_mergedEntry_s σg ⟨(σg.grp sl : ℕ), hgs⟩ q).mpr ⟨sl, rfl, hq_sl⟩
  have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).length := by
    rw [hms]
  let jm : Fin (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).length :=
    Fin.cast hlen jj
  have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jj
      = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).get jm := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    exact List.getElem_of_eq hms jj.isLt
  have hgrpMax : (σg.grp sl : ℕ)
      < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σg).length := by
    rw [mergeSlice_length]; exact hgs
  have hjm : jm = ⟨(σg.grp sl : ℕ), hgrpMax⟩ := by
    apply Fin.ext; rfl
  have hq_fc : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨(jj : ℕ), by
        change (jj : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        exact jj.isLt⟩ := by
    change q ∈ ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jj).s
    rw [hget, hjm, List.get_eq_getElem]
    rw [mergeSlice_getElem σg (j := ⟨(σg.grp sl : ℕ), hgs⟩) (hj := hgrpMax)]
    exact hq_merged
  have hrank_fc : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
      ⟨(jj : ℕ), by
        change (jj : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        exact jj.isLt⟩).val = k := by
    change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
      ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jj).r = k
    rw [hget, hjm, List.get_eq_getElem]
    rw [mergeSlice_getElem σg (j := ⟨(σg.grp sl : ℕ), hgs⟩) (hj := hgrpMax)]
    rw [hmerged, hfrozen]
  have hj'_eq : j' = ⟨(jj : ℕ), by
      change (jj : ℕ) < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact jj.isLt⟩ := by
    by_contra hne
    exact (Set.disjoint_left.mp
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j' _ hne) hqj') hq_fc
  rw [hj'_eq]
  exact hrank_fc




/-- A non-empty right child is not green (family standard rule). -/
lemma heuristicPruneNotGreenOfRightChildNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) {q : Q}
    (hq : q ∈ MComponent.rightChild nba (s.comps i) j x) (hqprt : q ∈ (extSetup nba).prt i) :
    ((s.comps i).rank j : ℕ) ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green := by
  classical
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
    have := j.isLt; omega
  let e : PreEntry Q := ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
    2 * (j : ℕ) + 1]'hpE)
  have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
    List.getElem_mem hpE
  have hset := heuristicRelocSetRight nba s x i hstd j hpE
  have hstepLen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  have hright : ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[
      1 + 2 * (j : ℕ)]'hstepLen).r = ((s.comps i).rank j : ℕ) :=
    heuristicStepPreSliceRightRank nba s x i hstd j
  have he_r : e.r = ((s.comps i).rank j : ℕ) := by
    have hstepArity : 2 * (j : ℕ) + 1
        < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
      rw [harity]
      have := j.isLt; omega
    have hrelocRank := heuristicStandardRelocPreSliceRank nba s x i hstd
      (2 * (j : ℕ) + 1) hstepArity hpE
    change ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).r = ((s.comps i).rank j : ℕ)
    rw [hrelocRank]
    rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ))
      (by rw [MComponent.toPreSlice_length]; exact hstepArity) hstepLen]
    exact hright
  have hne : e.s.Nonempty := by
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hw; exact hw.2 hqprt
    change ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
      2 * (j : ℕ) + 1]'hpE).s.Nonempty
    rw [hset]
    exact ⟨q, hq, hqW⟩
  have hnod : ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r)).Nodup :=
    toPreSlice_ranks_nodup _
  have h := not_green_of_nonempty_entry (dec := dec)
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice e he_mem hne hnod he_r
  simpa only [RawState.pruneCompFam] using h

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- An unmarked family DAG edge carries a non-accepting reduced successor. -/
lemma heuristicExistsNaccSpecN [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (i1 : Fin (extSetup nba).m) (j : ℕ) (hj : j < (s.comps i1).arity)
    (i2 : Fin (extSetup nba).m) (j' : ℕ)
    (hj' : j' < ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).arity)
    (hedge : heuristicDagEdgeXN nba dec σs s x i1 j hj i2 j' hj')
    (hnm : ¬ heuristicDagMarkedXN nba dec σs s x i1 j hj i2 j' hj') :
    ∃ q, q ∈ (s.comps i1).reducedSucc nba ⟨j, hj⟩ x
      ∧ q ∈ ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i2).sets ⟨j', hj'⟩
      ∧ q ∉ nba.accept := by
  classical
  obtain ⟨q, hq⟩ := hedge
  by_cases hacc : q ∈ nba.accept
  · by_contra hcon
    push Not at hcon
    exact hnm fun q' hq' => hcon q' hq'.1 hq'.2
  · exact ⟨q, hq.1, hq.2, hacc⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 8000000 in
-- Large run/merge terms.
/-- **The family rank-`k` lineage step** (standard rule): an unmarked edge out
of the rank-`k` set lands on the rank-`k` set at the next level and keeps `k`
from being green. -/
lemma heuristicKLineageStepOfRightChild [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (hk_le : k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hk_pool : k ≤ (heuristicRun nba dec σs w n).poolSize)
    (hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity)
    (hj : (((heuristicRun nba dec σs w n).comps i).rank j).val = k)
    (q : Q)
    (hqr : q ∈ MComponent.rightChild nba ((heuristicRun nba dec σs w n).comps i) j (w n))
    (j' : Fin ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w n).finalCompCFam
      (heuristicFamily nba) nba (w n) dec σs i).sets j') :
    (((heuristicRun nba dec σs w n).finalCompCFam
        (heuristicFamily nba) nba (w n) dec σs i).rank j').val = k
    ∧ k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green := by
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (n + 1) (by simpa [heuristicRun] using hqQt)
  refine ⟨heuristicFinalCompRankEqKOfRightChild nba dec σs w n hn hk_le hfrozen hk_pool
    hno i hstd j hj q hqr j' hqj', ?_⟩
  rw [← hj]
  exact heuristicPruneNotGreenOfRightChildNonempty nba (heuristicRun nba dec σs w n) (w n)
    dec i hstd j hqr hqprt

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 8000000 in
-- Large run/merge terms.
/-- **A rank-`k` node starts no bad path (family standard rule).** -/
lemma heuristicNotBadFromSameNOfRankEqK [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (ht0 : 0 < t0) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : ∀ n ≥ t0,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green)
    (j0 : ℕ) (hj0 : j0 < ((heuristicRun nba dec σs w t0).comps i).arity)
    (hj0rank : (((heuristicRun nba dec σs w t0).comps i).rank ⟨j0, hj0⟩).val = k) :
    ¬ heuristicBadFromSameN nba dec σs w t0 i j0 := by
  classical
  rintro ⟨v, x, hv, h0, hx, j, hj, hj0eq, hedge, hnm⟩
  have hv_eq : v = fun s => heuristicRun nba dec σs w (t0 + s) :=
    funext (fun s => by simpa [heuristicRun] using h0 s)
  have hx_eq : x = fun s => w (t0 + s) := funext hx
  subst hv_eq
  subst hx_eq
  subst hj0eq
  have hstep : ∀ s, (((heuristicRun nba dec σs w (t0 + s)).comps i).rank
      ⟨j s, hj s⟩).val = k →
      (((heuristicRun nba dec σs w (t0 + s + 1)).comps i).rank
        ⟨j (s + 1), hj (s + 1)⟩).val = k
      ∧ k ∉ ((heuristicRun nba dec σs w (t0 + s)).pruneCompFam
          (heuristicFamily nba) nba (w (t0 + s)) dec i).green := by
    intro s ih
    obtain ⟨q, hqred, hqfc, hqna⟩ :=
      heuristicExistsNaccSpecN nba dec σs (heuristicRun nba dec σs w (t0 + s))
        (w (t0 + s)) i (j s) (hj s) i (j (s + 1)) (hj (s + 1))
        (by simpa using hedge s) (by simpa using hnm s)
    have hqr : q ∈ MComponent.rightChild nba
        ((heuristicRun nba dec σs w (t0 + s)).comps i) ⟨j s, hj s⟩ (w (t0 + s)) :=
      ⟨hqred, hqna⟩
    obtain ⟨hreg1, hreg2, hreg3, hfrozen⟩ := hreg (t0 + s) (by omega)
    let j1 : Fin (((heuristicRun nba dec σs w (t0 + s)).finalCompCFam
        (heuristicFamily nba) nba (w (t0 + s)) dec σs i).arity) :=
      ⟨j (s + 1), by
        have h := hj (s + 1)
        simp only at h
        rw [show t0 + (s + 1) = (t0 + s) + 1 from by omega] at h
        rw [heuristicRun_succ] at h
        exact h⟩
    have hres := heuristicKLineageStepOfRightChild nba dec σs w (t0 + s) (by omega)
      hreg1 hfrozen hreg2 hreg3 i hstd ⟨j s, hj s⟩ ih q hqr j1 hqfc
    refine ⟨?_, hres.2⟩
    have hnext := hres.1
    change (((heuristicRun nba dec σs w (t0 + s)).finalCompCFam
      (heuristicFamily nba) nba (w (t0 + s)) dec σs i).rank j1).val = k
    exact hnext
  have hrank : ∀ s, (((heuristicRun nba dec σs w (t0 + s)).comps i).rank
      ⟨j s, hj s⟩).val = k := by
    intro s
    induction s with
    | zero => simpa using hj0rank
    | succ s ih =>
      exact (hstep s ih).1
  have hng : ∀ s, k ∉ ((heuristicRun nba dec σs w (t0 + s)).pruneCompFam
      (heuristicFamily nba) nba (w (t0 + s)) dec i).green := fun s => (hstep s (hrank s)).2
  obtain ⟨n, hgn, hnge⟩ :=
    (hgreen.and_eventually (Filter.eventually_atTop.mpr ⟨t0, fun n hn => hn⟩)).exists
  exact hng (n - t0) (by
    rw [show t0 + (n - t0) = n from by omega]
    exact hgn)




/-- **A successor set index is a merge-group index (family).** -/
lemma heuristicFinalCompSetsEqGrp [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (u : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)) {q : Q}
    (hqmem : q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s))
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity))
    (hqj' : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j') :
    ∃ (hg : (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp u
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity),
      j' = ⟨(σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
          (s.mKFam (heuristicFamily nba) nba x dec)
          (s.greenFam (heuristicFamily nba) nba x dec) hm).grp u, hg⟩ := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hq' := Completeness.mem_mergedEntry_of_mem σm hqmem
  obtain ⟨hg0, hq_comp0⟩ := heuristicFinalCompSetsMergedEntry nba s x dec σs i hm
    ⟨σm.grp u, mergeSlotOf_lt_grpMax σm u⟩ hq'
  refine ⟨hg0, ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp
    ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j'
      ⟨σm.grp u, hg0⟩ hne) hqj') hq_comp0

/-- **A reduced successor has a child pre-position and a pruned slot
(standard rule).** -/
lemma heuristicChildSlotOfStandard [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) {q : Q} (hqprt : q ∈ (extSetup nba).prt i)
    (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    ∃ (pE : ℕ) (hpE : pE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (u : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)),
      (pE = 2 * (j : ℕ) ∨ pE = 2 * (j : ℕ) + 1)
      ∧ q ∈ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s)
      ∧ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s
          = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[pE]'hpE).s) := by
  classical
  have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
    intro hW
    exact hW.2 hqprt
  by_cases hacc : q ∈ nba.accept
  · have hleft : q ∈ MComponent.leftChild nba (s.comps i) j x := ⟨hq, hacc⟩
    have hlen : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
      simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
        RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
      have := j.isLt
      omega
    have hset := heuristicRelocSetLeft nba s x i hstd j hlen
    have hqE : q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ)]'hlen).s := by
      rw [hset]
      exact ⟨hleft, hqW⟩
    obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
      (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (2 * (j : ℕ)) hlen ⟨q, hqE⟩
    refine ⟨2 * (j : ℕ), hlen, ⟨u, hu⟩, Or.inl rfl, ?_, ?_⟩
    · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s
      rw [List.get_eq_getElem, huset]
      exact hqE
    · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s = _
      rw [List.get_eq_getElem]
      exact huset
  · have hright : q ∈ MComponent.rightChild nba (s.comps i) j x := ⟨hq, hacc⟩
    have hlen : 2 * (j : ℕ) + 1
        < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
      rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
      simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
        RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
      have := j.isLt
      omega
    have hset := heuristicRelocSetRight nba s x i hstd j hlen
    have hqE : q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[
        2 * (j : ℕ) + 1]'hlen).s := by
      rw [hset]
      exact ⟨hright, hqW⟩
    obtain ⟨u, hu, huset, -⟩ := prune_slice_getElem_of_nonempty
      (dec := dec) (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (2 * (j : ℕ) + 1) hlen ⟨q, hqE⟩
    refine ⟨2 * (j : ℕ) + 1, hlen, ⟨u, hu⟩, Or.inr rfl, ?_, ?_⟩
    · change q ∈ ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s
      rw [List.get_eq_getElem, huset]
      exact hqE
    · change ((prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
        (dec := dec)).slice.get ⟨u, hu⟩).s = _
      rw [List.get_eq_getElem]
      exact huset

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- The left-child entry of the relocated pre-slice is accepting (family). -/
lemma heuristicRelocLeftChildSubsetAccept (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity)
    (hpE : 2 * (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length) :
    (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[2 * (j : ℕ)]'hpE).s
      ⊆ nba.accept) := by
  rw [heuristicRelocSetLeft nba s x i hstd j hpE]
  intro y hy
  exact hy.1.2

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 4000000 in
-- Large relocation/rank terms.
/-- The relocated pre-slice position of the rank-`k` right child (family). -/
lemma heuristicRelocRightChildRankK (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j : Fin (s.comps i).arity) :
    ∃ (p_k : ℕ) (hp_k : p_k < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      p_k = 2 * (j : ℕ) + 1
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).r
          = ((s.comps i).rank j).val) := by
  classical
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hpE : 2 * (j : ℕ) + 1
      < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd]
    simp only [List.length_append, List.length_map, MComponent.toPreSlice_length,
      RawState.stepCompFam, RawState.stepCompOf, hstd, standardComponentRule, MComponent.step]
    have := j.isLt; omega
  refine ⟨2 * (j : ℕ) + 1, hpE, rfl, ?_⟩
  have hstepArity : 2 * (j : ℕ) + 1
      < (s.stepCompFam (heuristicFamily nba) nba x i).arity := by
    rw [harity]
    have := j.isLt; omega
  have hrelocRank := heuristicStandardRelocPreSliceRank nba s x i hstd
    (2 * (j : ℕ) + 1) hstepArity hpE
  rw [hrelocRank]
  have hstepLen : 1 + 2 * (j : ℕ)
      < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [MComponent.toPreSlice_length, harity]
    have := j.isLt; omega
  rw [getElem_congr_idx (by omega : 2 * (j : ℕ) + 1 = 1 + 2 * (j : ℕ))
    (by rw [MComponent.toPreSlice_length]; exact hstepArity) hstepLen]
  exact heuristicStepPreSliceRightRank nba s x i hstd j




/-- **The k-slot's source sits at or before the rank-`k` pre-position.** -/
lemma heuristicKSlotSourceLe [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k) :
    ∃ (i : ℕ) (hi : i < ps.length),
      (ps.get ⟨i, hi⟩).s.Nonempty
      ∧ i ≤ p_k
      ∧ kSlot = ((ps.take i).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := sliceSourceCountDec ps kSlot hq
  have hsrc := sliceRankSourceSpanDec ps hpw i hi hne_i kSlot hq hcount hsets.symm
  rcases hsrc with hrr | ⟨j, hj, hij, _, hrj, -⟩
  · have hri : (ps.get ⟨i, hi⟩).r = k := hrr.symm.trans hslot
    have hik : i = p_k := huniq i p_k hi hp_k (by rw [hri, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩
  · have hjk : j = p_k := huniq j p_k hj hp_k (by rw [hrj, hslot, hrank_k])
    exact ⟨i, hi, hne_i, by omega, hcount.symm⟩

set_option maxHeartbeats 4000000 in
-- Large prune/filter terms.
/-- **The k-slot is at least the prune-position of any nonempty entry left of
the rank-`k` pre-position.** -/
lemma heuristicCountLeKSlotOfNonemptyLt [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {g : ℕ} (hg : g < ps.length) (hne_g : (ps.get ⟨g, hg⟩).s.Nonempty)
    (hgp : g < p_k) :
    ((ps.take g).filter (·.s.Nonempty)).length ≤ kSlot := by
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := sliceSourceCountDec ps kSlot hq
  have hspan := sliceRankSourceSpanDec ps hpw i hi hne_i kSlot hq hcount hsets.symm
  have hgi : g ≤ i := by
    by_contra hcon
    push Not at hcon
    rcases hspan with h | ⟨j, hj, hij, hemp, hrj, hbetween⟩
    · have hik : (ps.get ⟨i, hi⟩).r = k := by rw [← h, hslot]
      have : i = p_k := huniq i p_k hi hp_k (hik.trans hrank_k.symm)
      omega
    · have hjk : j = p_k := huniq j p_k hj hp_k (hrj.trans (hslot.trans hrank_k.symm))
      exact hbetween g hg hcon (by omega) hne_g
  rcases lt_or_eq_of_le hgi with hlt | heq
  · have hlt' := filter_nonempty_position_lt ps g i hg hi hlt hne_g
    rw [hcount] at hlt'
    exact le_of_lt hlt'
  · rw [heq, hcount]




/-- A bad-left candidate yields a `some` good-left neighbour at least as
large. -/
lemma heuristicGoodLeftSomeOfMemCand [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    {j : ℕ} (hj : j ∈ heuristicGoodLeftCand nba dec σs w t i k hk) :
    ∃ l', heuristicGoodLeft nba dec σs w t i k hk = some l' ∧ j ≤ l' := by
  have hne : (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty := ⟨j, hj⟩
  set l' := (heuristicGoodLeftCand nba dec σs w t i k hk).max' hne with hl'
  have hl : heuristicGoodLeft nba dec σs w t i k hk = some l' := by
    unfold heuristicGoodLeft
    rw [dite_eq_left hne]
  exact ⟨l', hl, heuristicGoodLeft_mem_bounds nba dec σs w t i k hk hl hj⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large run/prune/merge terms.
set_option linter.style.haveILetI false in
-- reason: the local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Left-side no-entry (family standard rule):** a successor entering the
pruned slice from a position at or left of the bad-left boundary stays at or
left of the next bad-left boundary. -/
theorem heuristicLeftNoEntry [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (_hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    {l : ℕ} (hl : heuristicGoodLeft nba dec σs w t i k hk_t = some l)
    (j : Fin ((heuristicRun nba dec σs w t).comps i).arity) (hjle : (j : ℕ) ≤ l)
    {q : Q} (hq : q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hreg1 : ∀ n ≥ t + 1,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green) :
    ∃ l', heuristicGoodLeft nba dec σs w (t + 1) i k hk_t1 = some l'
      ∧ (j' : ℕ) ≤ l' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i hk_t (by simpa only [s, x] using hnred)
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_of_mem he
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt : (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    kSlot.isLt
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
    change (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length
    exact hkSl_lt
  have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
    exact hslot
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using
      toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  -- q's slot
  obtain ⟨pE_q, hpE_q, u_q, hpE_q_eq, hq_slot_q, huset_q⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd j hqprt hq
  have hpE_q_lt : pE_q < ps.length := by simpa only [ps] using hpE_q
  have hne_q : (ps[pE_q]'hpE_q_lt).s.Nonempty := ⟨q, huset_q ▸ hq_slot_q⟩
  have hqmem_q : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u_q).s := by
    simpa only [ps] using hq_slot_q
  obtain ⟨hg_q, hj'_eq⟩ :=
    heuristicFinalCompSetsEqGrp nba s x dec σs i hm u_q hqmem_q j' hqj'
  have hj'_le_grp : (j' : ℕ) ≤ (sp.grp u_q : ℕ) := by
    rw [hj'_eq]
  -- destruct the bad path from l and canonicalise
  have hl_bad : heuristicBadFromSameN nba dec σs w t i l :=
    heuristicGoodLeft_bad nba dec σs w t i k hk_t hl
  obtain ⟨v, xx, hv, h0, hx, jj, hj, hj0, hedge, hnm⟩ := hl_bad
  have hv_eq : v = fun r => heuristicRun nba dec σs w (t + r) :=
    funext (fun r => by simpa [heuristicRun] using h0 r)
  have hx_eq : xx = fun r => w (t + r) := funext hx
  subst hv_eq
  subst hx_eq
  have hj0' : jj 0 = l := hj0
  have hjle' : (j : ℕ) ≤ jj 0 := hj0'.symm ▸ hjle
  have hl_lt : jj 0 < (s.comps i).arity := by
    have h3 := heuristicGoodLeft_lt nba dec σs w t i k hk_t hl
    have h4 : l < ((heuristicRun nba dec σs w t).comps i).arity :=
      lt_trans h3 (heuristicRankIdx nba dec σs w t i k hk_t).isLt
    have h5 : jj 0 < ((heuristicRun nba dec σs w t).comps i).arity := by rw [hj0']; exact h4
    simpa only [s] using h5
  obtain ⟨q_l, hq_l_red, hq_l_fc, hq_l_na⟩ :=
    heuristicExistsNaccSpecN nba dec σs (heuristicRun nba dec σs w t) (w t)
      i (jj 0) (hj 0) i (jj 1) (hj 1) (by simpa [Nat.add_zero] using hedge 0)
      (by simpa [Nat.add_zero] using hnm 0)
  have hq_l_red_l : q_l ∈ (s.comps i).reducedSucc nba ⟨jj 0, hl_lt⟩ (w t) :=
    (by simpa only [s, x] using hq_l_red)
  have hq_l_prt : q_l ∈ (extSetup nba).prt i := by
    have hqQt : q_l ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨⟨jj 1, hj 1⟩, hq_l_fc⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨pE_l, hpE_l, u_l, hpE_l_eq, hq_l_slot, huset_l⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd ⟨jj 0, hl_lt⟩ hq_l_prt hq_l_red_l
  have hpE_l_lt : pE_l < ps.length := by simpa only [ps] using hpE_l
  have hne_l : (ps[pE_l]'hpE_l_lt).s.Nonempty := ⟨q_l, huset_l ▸ hq_l_slot⟩
  have hpE_l_right : pE_l = 2 * (jj 0) + 1 := by
    rcases hpE_l_eq with h | h
    · exfalso
      have hpE_num : 2 * (jj 0) < ps.length := h ▸ hpE_l_lt
      have hentry : ps[pE_l]'hpE_l_lt = ps[2 * (jj 0)]'hpE_num :=
        getElem_congr_idx h hpE_l_lt hpE_num
      have hq : q_l ∈ (ps[2 * (jj 0)]'hpE_num).s := hentry ▸ (huset_l ▸ hq_l_slot)
      exact hq_l_na (heuristicRelocLeftChildSubsetAccept nba s x i hstd ⟨jj 0, hl_lt⟩ hpE_num hq)
    · exact h
  have hu_le : (u_q : ℕ) ≤ (u_l : ℕ) := by
    have hpE_q_le : pE_q ≤ pE_l := by
      rw [hpE_l_right]; rcases hpE_q_eq with h | h <;> omega
    exact prune_slot_le_of_le ps hdisj hpE_q_lt hpE_l_lt hpE_q_le hne_q hne_l
      u_q.isLt u_l.isLt huset_q huset_l
  have hgrp_le : sp.grp u_q ≤ sp.grp u_l := sp.mono u_q u_l hu_le
  have hq_l_fc' : q_l ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      ⟨jj 1, hj 1⟩ := hq_l_fc
  have hq_l_mem : q_l ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u_l).s := by
    simpa only [ps] using hq_l_slot
  obtain ⟨hg_l, hj1_eq⟩ :=
    heuristicFinalCompSetsEqGrp nba s x dec σs i hm u_l hq_l_mem ⟨jj 1, hj 1⟩ hq_l_fc'
  have hj'_le_j1 : (j' : ℕ) ≤ jj 1 := by
    have h1 : (j' : ℕ) = (sp.grp u_q : ℕ) := by rw [hj'_eq]
    have h2 : (jj 1 : ℕ) = (sp.grp u_l : ℕ) := by
      have := congrArg Fin.val hj1_eq
      simpa using this
    omega
  -- u_l ≤ kSlot
  have hu_l_le_k : (u_l : ℕ) ≤ (kSlot : ℕ) := by
    obtain ⟨p_k, hp_k, hp_k_eq, hrank_k⟩ :=
      heuristicRelocRightChildRankK nba s x i hstd
        (heuristicRankIdx nba dec σs w t i k hk_t)
    have hp_k_lt : p_k < ps.length := by simpa only [ps] using hp_k
    have hp_k_num : p_k = 2 * ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ) + 1 :=
      hp_k_eq
    have huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
        (ps[a]'ha).r = (ps[b]'hb).r → a = b := by
      intro a b ha hb hab
      have ha' : a < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
        simpa only [ps, MComponent.toPreSlice_length] using ha
      have hb' : b < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
        simpa only [ps, MComponent.toPreSlice_length] using hb
      have e1 : (ps[a]'ha).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨a, ha'⟩).val := by
        simp only [ps]; rw [toPreSlice_getElem]
      have e2 : (ps[b]'hb).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
          ⟨b, hb'⟩).val := by
        simp only [ps]; rw [toPreSlice_getElem]
      rw [e1, e2] at hab
      exact congrArg Fin.val
        ((s.relocCompFam (heuristicFamily nba) nba x i).rank_injective (Fin.ext hab))
    have hlt : pE_l < p_k := by
      rw [hpE_l_right, hp_k_num]
      have hle : (jj 0) < (heuristicRankIdx nba dec σs w t i k hk_t : Fin _) :=
        hj0'.symm ▸ heuristicGoodLeft_lt nba dec σs w t i k hk_t hl
      omega
    have hrank_k' : ((ps.get ⟨p_k, hp_k_lt⟩)).r = k := by
      rw [show ((ps.get ⟨p_k, hp_k_lt⟩)).r
          = ((s.comps i).rank (heuristicRankIdx nba dec σs w t i k hk_t)).val from hrank_k]
      exact heuristicRankIdx_spec nba dec σs w t i k hk_t
    have hle_slot := heuristicCountLeKSlotOfNonemptyLt ps hdisj p_k hp_k_lt hrank_k' huniq
      (kSlot : ℕ) hkSl_lt' hslot' (g := pE_l) hpE_l_lt hne_l hlt
    have hu_l_count : (u_l : ℕ) = ((ps.take pE_l).filter (·.s.Nonempty)).length :=
      prune_slice_slot_eq_filter_count ps hdisj pE_l hpE_l_lt hne_l u_l u_l.isLt huset_l
    rw [hu_l_count]
    exact hle_slot
  have hj1_le_mr : (jj 1 : ℕ) ≤
      (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ) := by
    have h1 : (jj 1 : ℕ) = (sp.grp u_l : ℕ) := by
      have := congrArg Fin.val hj1_eq
      simpa using this
    let hres := heuristicRankIdxEqGrpKSlot nba dec σs w i hm hk_le hfrozen kSlot hslot hk_t1
    have h2 : (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ) = (sp.grp kSlot : ℕ) := by
      have := congrArg Fin.val hres.choose_spec
      simpa using this
    rw [h1, h2]
    exact sp.mono u_l kSlot hu_l_le_k
  have htail : heuristicBadFromSameN nba dec σs w (t + 1) i (jj 1) := by
    refine ⟨fun r => heuristicRun nba dec σs w (t + (r + 1)), fun r => w (t + (r + 1)),
      fun r => rfl, fun r => ?_, fun r => ?_, fun r => jj (r + 1), fun r => hj (r + 1),
      rfl, ?_, ?_⟩
    · exact congrArg (fun n => heuristicRun nba dec σs w n) (by omega)
    · exact congrArg w (by omega)
    · intro r; exact hedge (r + 1)
    · intro r; exact hnm (r + 1)
  by_cases hj1lt : (jj 1 : ℕ) < (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ)
  · have hcand : jj 1 ∈ heuristicGoodLeftCand nba dec σs w (t + 1) i k hk_t1 := by
      rw [heuristicGoodLeftCand, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have := (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1).isLt; omega
      · rw [ite_eq_left hj1lt]; exact htail
    obtain ⟨l', hl', hle⟩ :=
      heuristicGoodLeftSomeOfMemCand nba dec σs w (t + 1) i k hk_t1 hcand
    exact ⟨l', hl', le_trans hj'_le_j1 hle⟩
  · exfalso
    have hj1eq : (jj 1 : ℕ)
        = (heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 : ℕ) := by omega
    have hj0rank : (((heuristicRun nba dec σs w (t + 1)).comps i).rank
        ⟨jj 1, hj 1⟩).val = k := by
      have hspec := heuristicRankIdx_spec nba dec σs w (t + 1) i k hk_t1
      have hfin : (⟨jj 1, hj 1⟩ : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity)
          = heuristicRankIdx nba dec σs w (t + 1) i k hk_t1 := by
        apply Fin.ext; simpa using hj1eq
      rw [hfin]; exact hspec
    exact heuristicNotBadFromSameNOfRankEqK nba dec σs w (by omega) i hstd hreg1 hgreen1
      (jj 1) (hj 1) hj0rank htail




/-- **A nonempty entry strictly right of the rank-`k` pre-position survives the
prune strictly right of the k-slot (dec-generic).** -/
lemma heuristicKSlotLtCountOfRight [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun a b => Disjoint a.s b.s))
    {k : ℕ} (p_k : ℕ) (hp_k : p_k < ps.length)
    (hrank_k : (ps.get ⟨p_k, hp_k⟩).r = k)
    (huniq : ∀ (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length),
      (ps.get ⟨a, ha⟩).r = (ps.get ⟨b, hb⟩).r → a = b)
    (kSlot : ℕ) (hq : kSlot < (prune ps).slice.length)
    (hslot : ((prune ps).slice.get ⟨kSlot, hq⟩).r = k)
    {pE : ℕ} (hpE : pE < ps.length) (hgt : p_k < pE) :
    kSlot < ((ps.take pE).filter (·.s.Nonempty)).length := by
  obtain ⟨i, hi, hne_i, hile, hcount⟩ :=
    heuristicKSlotSourceLe ps hpw p_k hp_k hrank_k huniq kSlot hq hslot
  have hlt := filter_nonempty_position_lt ps i pE hi hpE (by omega) hne_i
  omega

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large run/prune/merge terms.
set_option linter.style.haveILetI false in
-- reason: the local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Right-side no-entry (family standard rule):** a successor of a position
strictly right of the rank-`k` position lands strictly right of the rank-`k`
position at the next level. -/
theorem heuristicRightCore [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (_hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (rIdx : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hrIdx : (((heuristicRun nba dec σs w t).comps i).rank rIdx).val = k)
    (j : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hj : (rIdx : ℕ) < (j : ℕ))
    {q : Q} (hq : q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k) :
    heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨a, ha, haeq, harank⟩ :=
    heuristicRelocRightChildRankK nba s x i hstd rIdx
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using
      toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have huniq : ∀ (u v : ℕ) (hu : u < ps.length) (hv : v < ps.length),
      (ps[u]'hu).r = (ps[v]'hv).r → u = v := by
    intro u v hu hv huv
    have hu' : u < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hu
    have hv' : v < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hv
    have e1 : (ps[u]'hu).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
        ⟨u, hu'⟩).val := by
      simp only [ps]; rw [toPreSlice_getElem]
    have e2 : (ps[v]'hv).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
        ⟨v, hv'⟩).val := by
      simp only [ps]; rw [toPreSlice_getElem]
    rw [e1, e2] at huv
    exact congrArg Fin.val
      ((s.relocCompFam (heuristicFamily nba) nba x i).rank_injective (Fin.ext huv))
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i ⟨rIdx, hrIdx⟩ (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt : (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    kSlot.isLt
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hkSl_lt
  have hk_le' : k ≤ s.mKFam (heuristicFamily nba) nba x dec := by
    simpa only [s, x] using hk_le
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have core : ∀ (pE : ℕ) (hpE : pE < ps.length), a < pE →
      q ∈ (ps[pE]'hpE).s →
        heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
    intro pE hpE hgt hqE
    have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
      change (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length
      exact hkSl_lt
    have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
      change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
        ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
      exact hslot
    have harank' : (ps.get ⟨a, ha⟩).r = k := by
      rw [show (ps.get ⟨a, ha⟩).r = ((s.comps i).rank rIdx).val from harank, hrIdx]
    have hcount : (kSlot : ℕ) < ((ps.take pE).filter (·.s.Nonempty)).length :=
      heuristicKSlotLtCountOfRight ps hdisj a (by simpa only [ps] using ha)
        harank' huniq (kSlot : ℕ) hkSl_lt' hslot' hpE hgt
    obtain ⟨u, hu, huset, hucount⟩ := prune_slice_getElem_of_nonempty ps pE hpE ⟨q, hqE⟩
    have hklt_u : (kSlot : ℕ) < u := by omega
    have hq_ps : q ∈ ((prune ps).slice[u]'hu).s := by rw [huset]; exact hqE
    have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[u]'hu).s := by
      simpa only [ps, RawState.pruneCompFam] using hq_ps
    have hq' := Completeness.mem_mergedEntry_of_mem (l := ⟨u, hu⟩) sp hqmem
    have hgrp : sp.grp kSlot < sp.grp ⟨u, hu⟩ :=
      Completeness.MergeSpec.grp_lt_of_right sp hk_le' hslot ⟨u, hu⟩ hklt_u
    obtain ⟨hgU, hq_comp⟩ :=
      heuristicFinalCompSetsMergedEntry nba s x dec σs i hpos
        ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hq'
    have hj'_eq : j' = ⟨(sp.grp ⟨u, hu⟩ : ℕ), hgU⟩ := by
      by_contra hne
      exact (Set.disjoint_left.mp
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j' _ hne) hqj') hq_comp
    have hgrpMax : (sp.grp kSlot : ℕ)
        < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length := by
      rw [mergeSlice_length]
      exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot)
    have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length := by
      rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos]
    have hgK_merged : (sp.grp kSlot : ℕ)
        < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
      rw [hlen]; exact hgrpMax
    have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(sp.grp kSlot : ℕ), hgK_merged⟩).r = k := by
      let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
        ⟨(sp.grp kSlot : ℕ), hgK_merged⟩
      let jm : Fin (mergeSlice
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length :=
        Fin.cast hlen jg
      have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
          = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).get jm := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_of_eq
          (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos) jg.isLt
      have hjm : jm = ⟨(sp.grp kSlot : ℕ), hgrpMax⟩ := by
        apply Fin.ext; rfl
      rw [hget, hjm, List.get_eq_getElem]
      rw [mergeSlice_getElem sp (j := ⟨(sp.grp kSlot : ℕ),
        mergeSlotOf_lt_grpMax sp kSlot⟩) (hj := hgrpMax)]
      have hsl : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k := hslot
      rw [List.get_eq_getElem] at hsl
      exact mergedEntry_rank_eq_of_member sp hk_le' kSlot hsl
    have hgK_lt : (sp.grp kSlot : ℕ)
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
      change (sp.grp kSlot : ℕ)
        < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact hgK_merged
    have hrank_g : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        ⟨(sp.grp kSlot : ℕ), hgK_lt⟩).val = k := by
      change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
          ⟨(sp.grp kSlot : ℕ), hgK_merged⟩).r = k
      rw [hraw, hfrozen]
    have hmr_eq : heuristicRankIdx nba dec σs w (t + 1) i k hk'
        = ⟨(sp.grp kSlot : ℕ), hgK_lt⟩ := by
      apply (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank_injective
      apply Fin.ext
      exact (show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicRankIdx nba dec σs w (t + 1) i k hk')).val = k from by
        simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using
          heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm
    rw [hj'_eq, hmr_eq]
    exact Fin.lt_def.mpr hgrp
  obtain ⟨pE, hpE, u, hpEeq, hq_slot, huset⟩ :=
    heuristicChildSlotOfStandard nba s x dec i hstd j hqprt hq
  have hpE_lt : pE < ps.length := by simpa only [ps] using hpE
  have hqE : q ∈ (ps[pE]'hpE_lt).s := huset ▸ hq_slot
  refine core pE hpE_lt ?_ hqE
  have ha2 : a = 2 * (rIdx : ℕ) + 1 := haeq
  rcases hpEeq with h | h
  · rw [h, ha2]; omega
  · rw [h, ha2]; omega




/-- A non-`S_new` state of a final-component set has a same-tuple reduced
successor (family standard rule). -/
lemma heuristicMemReducedSuccSameOfMemFinalComp [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j')
    (hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i) :
    ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  by_cases hm : 0 < sl.length
  · set σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
      (s.greenFam (heuristicFamily nba) nba x dec) hm
    have hms := RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hm
    have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice sl σm).length := by rw [hms]
    let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
      ⟨(j' : ℕ), j'.isLt⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
    have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
        = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hq' : q ∈ ((mergeSlice sl σm).get jm).s := by
      have hset : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j'
          = ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg).s := rfl
      rw [hset] at hq
      rw [hget] at hq
      exact hq
    obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σm jm hq')
    obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp
      (prune_slice_entry_s_subset (dec := dec)
        (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice a hqa)
    let e : PreEntry Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.get b
    have he_mem : e ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice :=
      List.get_mem _ _
    have hq_e : q ∈ e.s := hqb
    rw [heuristicStandardRelocPreSliceOfRule nba s x i hstd] at he_mem
    rcases List.mem_append.mp he_mem with hmapped | hsnew
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hmapped
      have hq0 : q ∈ e0.s := by
        rw [← heq] at hq_e
        exact hq_e.1
      have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
        simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
      have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
          = MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i)
              s.stepPool hstepb := by
        rw [RawState.stepCompFam, RawState.stepCompOf, hstd]
        simp only [standardComponentRule]
      have he0' : e0 ∈ (MComponent.step (poolSize := s.poolSize) nba (s.comps i) x
          (s.offset i) s.stepPool hstepb).toPreSlice := by
        rwa [hstepEq] at he0
      exact mcomponentStepEntryMemReducedSucc nba (s.comps i) x (s.offset i) s.stepPool
        hstepb e0 he0' hq0
    · simp only [List.mem_singleton] at hsnew
      have hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i := by
        have h := hsnew ▸ hq_e
        simpa using h
      exact absurd hqSnew hnotSnew
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam (heuristicFamily nba) nba x dec σs i = [] := by
      unfold RawState.mergedFam RawState.mergedOf
      exact dite_eq_right hm
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [hms]; rfl
    exact absurd j'.isLt (by omega)

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large run/prune/merge/good-set terms.
/-- **`mGoodPred` analogue (family standard rule):** a state of the good set at
`t+1` has a predecessor in the good set at `t` connected by a run edge. -/
theorem heuristicGoodPred [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hreg1 : ∀ n ≥ t + 1,
      k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
      ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
      ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec)
      ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
          (heuristicFamily nba) nba (w n) dec σs) k = k)
    (hgreen1 : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).green)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    {q : Q}
    (hq : q ∈ heuristicGoodSet nba dec σs w (t + 1) i k hk_t1) :
    ∃ (j : Fin ((heuristicRun nba dec σs w t).comps i).arity) (p : Q),
      p ∈ ((heuristicRun nba dec σs w t).comps i).sets j
      ∧ p ∈ heuristicGoodSet nba dec σs w t i k hk_t
      ∧ nba.Tr p (w t) q
      ∧ q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t) := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  obtain ⟨j', hcond', hj'r, hqj'⟩ := hq
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length := by
    by_contra h
    have hnil : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    have har : (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity = 0 := by
      change (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = 0
      rw [show s.mergedFam (heuristicFamily nba) nba x dec σs i = []
        from by unfold RawState.mergedFam RawState.mergedOf; exact dite_eq_right h]
      rfl
    exact Fin.elim0 (har ▸ j')
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i (by simpa only [s, x] using hk_t)
      (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i :=
    heuristicGoodSetNotSnew nba dec σs w i hstd (by simpa only [s, x] using hm)
      (by simpa only [s, x] using hk_le) (by simpa only [s, x] using hfrozen)
      (by simpa only [s, x] using kSlot) (by simpa only [s, x] using hslot)
      (by simpa only [s, x] using hk_t1) (by simpa only [s, x] using hklt)
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using j')
      (by simpa only [s, x] using hj'r)
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
  obtain ⟨p, hqred⟩ :=
    heuristicMemReducedSuccSameOfMemFinalComp nba s x dec σs i hstd j'
      (by simpa only [s, x, heuristicRun_succ, RawState.finalStepFam,
          RawState.finalStepOf] using hqj')
      (by simpa only [s, x] using hnotSnew)
  obtain ⟨r, hrj, htr⟩ := LTS.mem_setImage.mp hqred.1
  refine ⟨p, r, ?_, ⟨p, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hrj
  · intro l hl
    by_contra hle
    push Not at hle
    obtain ⟨l', hl', hle'⟩ :=
      heuristicLeftNoEntry nba dec σs w i hstd hk_le hk_pool hno hnred hfrozen hk_t
        hk_t1 hl p hle hqred j' hqj' hreg1 hgreen1
    exact absurd (hcond' l' hl') (not_lt.mpr hle')
  · by_contra hcon
    push Not at hcon
    exact absurd
      (heuristicRightCore nba dec σs w i hstd hk_le hk_pool hno hnred hfrozen
        (heuristicRankIdx nba dec σs w t i k hk_t)
        (heuristicRankIdx_spec nba dec σs w t i k hk_t) p hcon hqred j' hqj' hk_t1)
      (not_lt.mpr hj'r)
  · exact hrj
  · exact htr
  · exact hqred




/-- A family unmarked run of length `S` starting at level `t` in tuple `i`. -/
def heuristicUnmarkedRun [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t S : ℕ) (i : Fin (extSetup nba).m) (p : ℕ → ℕ) : Prop :=
  ∃ (hp : ∀ r ≤ S, p r < ((heuristicRun nba dec σs w (t + r)).comps i).arity),
    (∀ r (hr : r < S), heuristicDagEdgeXN nba dec σs
        (heuristicRun nba dec σs w (t + r)) (w (t + r)) i (p r) (hp r (Nat.le_of_lt hr))
        i (p (r + 1)) (by
          have h := hp (r + 1) (by omega)
          rwa [show t + (r + 1) = (t + r) + 1 from rfl] at h))
    ∧ (∀ r (hr : r < S), ¬ heuristicDagMarkedXN nba dec σs
        (heuristicRun nba dec σs w (t + r)) (w (t + r)) i (p r) (hp r (Nat.le_of_lt hr))
        i (p (r + 1)) (by
          have h := hp (r + 1) (by omega)
          rwa [show t + (r + 1) = (t + r) + 1 from rfl] at h))

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large good-set/regime terms.
/-- **Good-pieces path half (family standard rule):** every state of the good
set at `t+S` is reached from a good-set state at `t` by an accepting segment. -/
theorem heuristicGoodReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRegime nba dec σs w k t0 i) {t S : ℕ} (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k)
    (hS : ∀ (p : ℕ → ℕ),
      p 0 ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) →
      (∀ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l → l < p 0) →
      ¬ heuristicUnmarkedRun nba dec σs w t S i p)
    {q : Q}
    (hq : q ∈ heuristicGoodSet nba dec σs w (t + S) i k
      ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1)) :
    ∃ (p : Q), p ∈ heuristicGoodSet nba dec σs w t i k hk_t ∧
      ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
        (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
        ∃ r < S, qs (r + 1) ∈ nba.accept := by
  classical
  let hkAt : ∀ r, ∃ p : Fin ((heuristicRun nba dec σs w (t + r)).comps i).arity,
      (((heuristicRun nba dec σs w (t + r)).comps i).rank p).val = k :=
    fun r => (hreg.1 (t + r) (by omega)).2.2.2.2.2.1
  let G : ℕ → Set Q := fun r => heuristicGoodSet nba dec σs w (t + r) i k (hkAt r)
  let RR : ℕ → Q → Q → Prop := fun r p q' =>
    ∃ j : Fin ((heuristicRun nba dec σs w (t + r)).comps i).arity,
      p ∈ ((heuristicRun nba dec σs w (t + r)).comps i).sets j
      ∧ q' ∈ ((heuristicRun nba dec σs w (t + r)).comps i).reducedSucc nba j (w (t + r))
      ∧ nba.Tr p (w (t + r)) q'
  have hR : ∀ r q', q' ∈ G (r + 1) → ∃ p ∈ G r, RR r p q' := by
    intro r q' hq'
    obtain ⟨hk, hk_pool, hno, hnred, hfrozen, -, hklt⟩ := hreg.1 (t + r) (by omega)
    have hk_t1 := hkAt (r + 1)
    have hreg1 : ∀ n ≥ (t + r) + 1,
        k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
        ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
            (heuristicFamily nba) nba (w n) dec)
        ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
            (heuristicFamily nba) nba (w n) dec σs) k = k := by
      intro n hn
      obtain ⟨a, b, c, -, d, -, -⟩ := hreg.1 n (by omega)
      exact ⟨a, b, c, d⟩
    obtain ⟨j, p, hpS, hpG, htr, hred⟩ :=
      heuristicGoodPred nba dec σs w i hstd hk hk_pool hno hnred hfrozen (hkAt r) hk_t1
        hreg1 hreg.2 hklt (by exact hq')
    exact ⟨p, hpG, j, hpS, hred, htr⟩
  obtain ⟨pf, hpf0, hpfS, hpfIP⟩ :=
    ancestor G RR hR S q (by simpa only [G] using hq) 0 (by omega)
  have hspec : ∀ r, r ≤ S → ∃ j : Fin ((heuristicRun nba dec σs w (t + r)).comps i).arity,
      (∀ l, heuristicGoodLeft nba dec σs w (t + r) i k (hkAt r) = some l → l < (j : ℕ))
      ∧ (j : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + r) i k (hkAt r) : ℕ)
      ∧ pf r ∈ ((heuristicRun nba dec σs w (t + r)).comps i).sets j := by
    intro r hr
    exact hpfIP.inS r (by omega) hr
  choose pos hpos using hspec
  let Qpos : ℕ → ℕ := fun r => if hr : r ≤ S then (pos r hr : ℕ) else 0
  have hQpos : ∀ r (hr : r ≤ S), Qpos r = (pos r hr : ℕ) := by
    intro r hr
    simp only [Qpos]
    rw [dite_eq_left hr]
  refine ⟨pf 0, ?_, pf, rfl, hpfS, ?_, ?_⟩
  · rw [heuristicGoodSet_congr_hk nba dec σs w t i k hk_t (hkAt 0)]
    exact hpf0
  · intro r hr
    exact (hpfIP.step r (by omega) hr).choose_spec.2.2
  · by_contra hnoacc
    push Not at hnoacc
    have hbound : ∀ r ≤ S, Qpos r < ((heuristicRun nba dec σs w (t + r)).comps i).arity := by
      intro r hr
      rw [hQpos r hr]
      exact (pos r hr).isLt
    have hpath : heuristicUnmarkedRun nba dec σs w t S i Qpos := by
      refine ⟨hbound, ?_, ?_⟩
      · intro r hr
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((heuristicRun nba dec σs w (t + r)).comps i).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        refine ⟨pf (r + 1), ?_, ?_⟩
        · simpa only [hQpos r (by omega), huniq] using
            (hpfIP.step r (by omega) hr).choose_spec.2.1
        · change pf (r + 1) ∈ ((heuristicRun nba dec σs w (t + r + 1)).comps i).sets
            ⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩
          rw [show (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
                Fin ((heuristicRun nba dec σs w (t + r + 1)).comps i).arity)
              = pos (r + 1) (by omega) from Fin.ext (hQpos (r + 1) (by omega))]
          exact (hpos (r + 1) (by omega)).2.2
      · intro r hr hmarked
        have huniq : pos r (by omega) = (hpfIP.step r (by omega) hr).choose := by
          by_contra hneq
          exact (Set.disjoint_left.mp (((heuristicRun nba dec σs w (t + r)).comps i).disjoint
            (pos r (by omega)) (hpfIP.step r (by omega) hr).choose hneq)
            (hpos r (by omega)).2.2)
            ((hpfIP.step r (by omega) hr).choose_spec.1)
        refine hnoacc r hr (hmarked ?_)
        refine ⟨?_, ?_⟩
        · simpa only [hQpos r (by omega), huniq] using
            (hpfIP.step r (by omega) hr).choose_spec.2.1
        · change pf (r + 1) ∈ ((heuristicRun nba dec σs w (t + r + 1)).comps i).sets
            ⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩
          rw [show (⟨Qpos (r + 1), hbound (r + 1) (by omega)⟩ :
                Fin ((heuristicRun nba dec σs w (t + r + 1)).comps i).arity)
              = pos (r + 1) (by omega) from Fin.ext (hQpos (r + 1) (by omega))]
          exact (hpos (r + 1) (by omega)).2.2
    refine hS Qpos ?_ ?_ hpath
    · rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).2.1
    · intro l hl
      rw [hQpos 0 (by omega)]
      exact (hpos 0 (by omega)).1 l hl




/-- Family run-DAG prefix reachability, indexed by the level offset `s`. -/
inductive heuristicMReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin (extSetup nba).m)
    (P : (s : ℕ) → Fin ((heuristicRun nba dec σs w (t0 + s)).comps i).arity → Prop) :
    ℕ → ℕ → Prop
  | zero (hb : j₀ < ((heuristicRun nba dec σs w t0).comps i).arity)
      (hr : P 0 ⟨j₀, hb⟩) :
      heuristicMReach nba dec σs w t0 j₀ i P 0 j₀
  | step {s j j'} (h : heuristicMReach nba dec σs w t0 j₀ i P s j)
      (hb : j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity)
      (hr : P s ⟨j, hb⟩)
      (hb' : j' < ((heuristicRun nba dec σs w (t0 + (s + 1))).comps i).arity)
      (hr' : P (s + 1) ⟨j', hb'⟩)
      (hedge : heuristicDagEdgeXN nba dec σs (heuristicRun nba dec σs w (t0 + s))
        (w (t0 + s)) i j hb i j' hb')
      (hnm : ¬ heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w (t0 + s))
        (w (t0 + s)) i j hb i j' hb') :
      heuristicMReach nba dec σs w t0 j₀ i P (s + 1) j'

/-- Family unmarked reachability (`P` trivial). -/
abbrev heuristicUReach [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 j₀ : ℕ) (i : Fin (extSetup nba).m) : ℕ → ℕ → Prop :=
  heuristicMReach nba dec σs w t0 j₀ i (fun _ _ => True)

lemma heuristicUReach.bound [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin (extSetup nba).m}
    (h : heuristicUReach nba dec σs w t0 j₀ i s j) :
    j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity := by
  induction h with
  | zero hb _ => exact hb
  | step _ _ _ hb' _ _ _ => exact hb'

lemma heuristicUReach.start [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 j₀ s j : ℕ} {i : Fin (extSetup nba).m}
    (h : heuristicUReach nba dec σs w t0 j₀ i s j) (h0 : s = 0) : j = j₀ := by
  subst h0; cases h with | zero => rfl

/-- A family unmarked edge from level `L` to `L+1`. -/
def heuristicBadRel [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t0 s : ℕ) (i : Fin (extSetup nba).m) (j j' : ℕ) : Prop :=
  ∃ (hb : j < ((heuristicRun nba dec σs w (t0 + s)).comps i).arity)
    (hb' : j' < ((heuristicRun nba dec σs w (t0 + (s + 1))).comps i).arity),
    heuristicDagEdgeXN nba dec σs (heuristicRun nba dec σs w (t0 + s)) (w (t0 + s))
      i j hb i j' hb'
    ∧ ¬ heuristicDagMarkedXN nba dec σs (heuristicRun nba dec σs w (t0 + s)) (w (t0 + s))
        i j hb i j' hb'

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- `heuristicGoodLeft = none` iff there is no bad-left candidate. -/
lemma heuristicGoodLeft_none_iff [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (k : ℕ)
    (hk : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    heuristicGoodLeft nba dec σs w t i k hk = none
      ↔ heuristicGoodLeftCand nba dec σs w t i k hk = ∅ := by
  unfold heuristicGoodLeft
  by_cases h : (heuristicGoodLeftCand nba dec σs w t i k hk).Nonempty
  · rw [dite_eq_left h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h (by simp [hc])⟩
  · rw [dite_eq_right h]
    exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => rfl⟩

set_option maxHeartbeats 16000000 in
-- Large good-set/regime/König terms.
set_option linter.style.haveILetI false in
-- reason: the local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **The uniform unmarked bound (family standard rule).** -/
theorem heuristicUnmarkedLengthBound [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t0 t k : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRegime nba dec σs w k t0 i)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    ∃ S, ∀ (p : ℕ → ℕ),
      p 0 ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) →
      (∀ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l → l < p 0) →
      ¬ heuristicUnmarkedRun nba dec σs w t S i p := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  by_contra hcon
  push Not at hcon
  set S : ℕ → Set ℕ := fun s => {j | ∃ j₀ : ℕ,
    j₀ ≤ (heuristicRankIdx nba dec σs w t i k hk_t : ℕ) ∧
    (∀ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l → l < j₀) ∧
    heuristicUReach nba dec σs w t j₀ i s j} with hSdef
  have hS : ∀ s, (S s).Nonempty := by
    intro s
    obtain ⟨p, hp0r, hp0l, hunm⟩ := hcon s
    obtain ⟨hp, heds, hnms⟩ := hunm
    have hbuild : ∀ s' ≤ s, heuristicUReach nba dec σs w t (p 0) i s' (p s') := by
      intro s'
      induction s' with
      | zero => intro _; exact heuristicMReach.zero (hp 0 (by omega)) trivial
      | succ s' ih =>
        intro hs'
        exact heuristicMReach.step (ih (by omega)) (hp s' (by omega)) trivial
          (hp (s' + 1) (by omega)) trivial (heds s' (by omega)) (hnms s' (by omega))
    exact ⟨p s, p 0, hp0r, hp0l, hbuild s le_rfl⟩
  have hSfin : ∀ s, (S s).Finite := by
    intro s
    refine Set.Finite.subset (Finset.finite_toSet
      (Finset.range (((heuristicRun nba dec σs w (t + s)).comps i).arity + 1))) ?_
    rintro j ⟨j₀, -, -, h⟩
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_lt (heuristicUReach.bound nba dec σs w h))
  have hR : ∀ s j', j' ∈ S (s + 1) → ∃ j ∈ S s,
      heuristicBadRel nba dec σs w t s i j j' := by
    rintro s j' ⟨j₀, hj₀r, hj₀l, hreach⟩
    cases hreach with
    | step h hb hr hb' hr' hedge hnm =>
      exact ⟨_, ⟨j₀, hj₀r, hj₀l, h⟩, hb, hb', hedge, hnm⟩
  obtain ⟨f, hfS, hfR⟩ :=
    konig_finite S (fun s j j' => heuristicBadRel nba dec σs w t s i j j')
      hS hSfin hR
  obtain ⟨j₀, hj₀r, hj₀l, h0reach⟩ := hfS 0
  have hf0 : f 0 = j₀ := heuristicUReach.start nba dec σs w h0reach rfl
  have hbad : heuristicBadFromSameN nba dec σs w t i (f 0) := by
    refine ⟨(fun r => heuristicRun nba dec σs w (t + r)),
          (fun r => w (t + r)), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
          f, ?_, rfl, ?_, ?_⟩
    · intro r
      obtain ⟨_, _, _, hreach⟩ := hfS r
      exact heuristicUReach.bound nba dec σs w hreach
    · intro r
      exact (hfR r).choose_spec.choose_spec.1
    · intro r
      exact (hfR r).choose_spec.choose_spec.2
  rcases lt_trichotomy (f 0) ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ) with
    hlt | heq | hgt
  · have hmem : f 0 ∈ heuristicGoodLeftCand nba dec σs w t i k hk_t := by
      rw [heuristicGoodLeftCand, Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_trans hlt (heuristicRankIdx nba dec σs w t i k hk_t).isLt, ?_⟩
      rw [ite_eq_left hlt]
      exact hbad
    obtain ⟨l, hl⟩ : ∃ l, heuristicGoodLeft nba dec σs w t i k hk_t = some l := by
      cases hgl : heuristicGoodLeft nba dec σs w t i k hk_t with
      | none =>
        rw [heuristicGoodLeft_none_iff nba dec σs w t i k hk_t] at hgl
        exact absurd hmem (by rw [hgl]; simp)
      | some l => exact ⟨l, rfl⟩
    have hle := heuristicGoodLeft_mem_bounds nba dec σs w t i k hk_t hl hmem
    rw [hf0] at hle
    exact absurd hle (not_le.mpr (hj₀l l hl))
  · rw [heq] at hbad
    have hregNot : ∀ n ≥ t,
        k ≤ (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∧ k ≤ (heuristicRun nba dec σs w n).poolSize
        ∧ (∀ v < k, v ∉ (heuristicRun nba dec σs w n).eventsFam
            (heuristicFamily nba) nba (w n) dec)
        ∧ rankShift ((heuristicRun nba dec σs w n).allRanksFam
            (heuristicFamily nba) nba (w n) dec σs) k = k := by
      intro n hn
      obtain ⟨a, b, c, -, d, -, -⟩ := hreg.1 n (le_trans ht hn)
      exact ⟨a, b, c, d⟩
    exact heuristicNotBadFromSameNOfRankEqK nba dec σs w ht0 i hstd hregNot hreg.2
      ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ)
      (heuristicRankIdx nba dec σs w t i k hk_t).isLt
      (heuristicRankIdx_spec nba dec σs w t i k hk_t) hbad
  · rw [hf0] at hgt
    exact absurd hj₀r (not_le.mpr hgt)

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large good-set/regime terms.
/-- **Good-pieces reachability (family standard rule):** there is a positive
length `S` such that every good-set state at `t+S` is reachable by an accepting
segment from a good-set state at `t`. -/
theorem heuristicGoodpieces [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {k t0 : ℕ} (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hreg : heuristicRegime nba dec σs w k t0 i) {t : ℕ} (ht0 : 0 < t) (ht : t0 ≤ t)
    (hk_t : ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
      (((heuristicRun nba dec σs w t).comps i).rank p).val = k) :
    ∃ S, 0 < S ∧
      ∀ q ∈ heuristicGoodSet nba dec σs w (t + S) i k
          ((hreg.1 (t + S) (by omega)).2.2.2.2.2.1),
        ∃ (p : Q), p ∈ heuristicGoodSet nba dec σs w t i k hk_t ∧
          ∃ (qs : ℕ → Q), qs 0 = p ∧ qs S = q ∧
            (∀ r < S, nba.Tr (qs r) (w (t + r)) (qs (r + 1))) ∧
            ∃ r < S, qs (r + 1) ∈ nba.accept := by
  obtain ⟨S, hS⟩ := heuristicUnmarkedLengthBound nba dec σs w ht0 ht i hstd hreg hk_t
  have hSpos : 0 < S := by
    by_contra hcon
    push Not at hcon
    have hzero : S = 0 := by omega
    subst hzero
    refine hS (fun _ => ((heuristicRankIdx nba dec σs w t i k hk_t : Fin _) : ℕ))
      le_rfl (fun l hl => heuristicGoodLeft_lt nba dec σs w t i k hk_t hl) ?_
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have : r = 0 := by omega
      subst this
      simpa only [Nat.add_zero] using (heuristicRankIdx nba dec σs w t i k hk_t).isLt
    · intro r hr; omega
    · intro r hr; omega
  exact ⟨S, hSpos, fun q hq => heuristicGoodReach nba dec σs w i hstd hreg ht hk_t hS hq⟩




/-- Every state of a family tuple's set at time `n` is reachable from the NBA
start by a length-`n` run prefix. -/
lemma heuristicReachFromStartOfQs [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) {q : Q} {i : Fin (extSetup nba).m}
    {j : Fin ((heuristicRun nba dec σs w n).comps i).arity}
    (hq : q ∈ ((heuristicRun nba dec σs w n).comps i).sets j) :
    ∃ p ∈ nba.start, ∃ qs : ℕ → Q, qs 0 = p ∧ qs n = q ∧
      ∀ r < n, nba.Tr (qs r) (w r) (qs (r + 1)) := by
  have htracked : q ∈ (heuristicRun nba dec σs w n).Tracked := by
    rw [RawState.mem_tracked]
    exact Or.inr ⟨i, Set.mem_iUnion.mpr ⟨j, hq⟩⟩
  obtain ⟨u, hu0, hustep, hun⟩ := heuristicTrackedRunReach nba dec σs w n htracked
  exact ⟨u 0, hu0, u, rfl, hun, hustep⟩


/-- Every managed set of the family run is nonempty after the first step. -/
lemma heuristicRunCompsSetsNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (hn : 0 < n) (i : Fin (extSetup nba).m)
    (j : Fin ((heuristicRun nba dec σs w n).comps i).arity) :
    (((heuristicRun nba dec σs w n).comps i).sets j).Nonempty := by
  cases n with
  | zero => omega
  | succ m =>
    exact finalCompCFamSetsNonempty nba (heuristicRun nba dec σs w m) (w m) dec σs i j

theorem heuristicTailCompleteTransferFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (j r : ℕ) (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept := by
  classical
  obtain ⟨t0, hreg⟩ := heuristicRegimeOfTailCompleteFam nba dec σs w i j r hstd hT
  let i0 : ℕ := t0 + 1
  have hi0pos : 0 < i0 := by omega
  have hi0ge : t0 ≤ i0 := by omega
  have hkAt : ∀ (t : ℕ), t0 ≤ t →
      ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
        (((heuristicRun nba dec σs w t).comps i).rank p).val = r :=
    fun t ht => (hreg.1 t ht).2.2.2.2.2.1
  let ckLen : (t : ℕ) → 0 < t → t0 ≤ t → ℕ :=
    fun t ht0 ht => (heuristicGoodpieces nba dec σs w i hstd hreg ht0 ht (hkAt t ht)).choose
  have ckLen_pos : ∀ (t : ℕ) (ht0 : 0 < t) (ht : t0 ≤ t), 0 < ckLen t ht0 ht :=
    fun t ht0 ht =>
      (Classical.choose_spec
        (heuristicGoodpieces nba dec σs w i hstd hreg ht0 ht (hkAt t ht))).1
  have ckLen_spec : ∀ (t : ℕ) (ht0 : 0 < t) (ht : t0 ≤ t) {q : Q},
      q ∈ heuristicGoodSet nba dec σs w (t + ckLen t ht0 ht) i r
          ((hreg.1 (t + ckLen t ht0 ht) (by omega)).2.2.2.2.2.1) →
      ∃ (p : Q), p ∈ heuristicGoodSet nba dec σs w t i r (hkAt t ht) ∧
        Completeness.RunSegAcc nba w t (ckLen t ht0 ht) p q :=
    fun t ht0 ht q hq =>
      (Classical.choose_spec
        (heuristicGoodpieces nba dec σs w i hstd hreg ht0 ht (hkAt t ht))).2 q hq
  let tsAux : ℕ → {t : ℕ // t0 ≤ t ∧ 0 < t} :=
    Nat.rec ⟨i0, ⟨hi0ge, hi0pos⟩⟩ (fun _ t =>
      ⟨t.1 + ckLen t.1 t.2.2 t.2.1, by
        refine ⟨le_trans t.2.1 (Nat.le_add_right _ _), ?_⟩
        exact lt_of_lt_of_le t.2.2 (Nat.le_add_right _ _)⟩)
  let ts : ℕ → ℕ := fun jj => (tsAux jj).1
  have ts_zero : ts 0 = i0 := rfl
  have ts_ge : ∀ jj, t0 ≤ ts jj := fun jj => (tsAux jj).2.1
  have ts_pos : ∀ jj, 0 < ts jj := fun jj => (tsAux jj).2.2
  have ts_succ : ∀ jj, ts (jj + 1) = ts jj + ckLen (ts jj) (ts_pos jj) (ts_ge jj) :=
    fun jj => rfl
  have ts_mono : ∀ jj, ts jj < ts (jj + 1) := by
    intro jj; rw [ts_succ]; have := ckLen_pos (ts jj) (ts_pos jj) (ts_ge jj); omega
  have ts_le : ∀ jj, jj ≤ ts jj := by
    intro jj; induction jj with
    | zero => exact Nat.zero_le _
    | succ jj ih => rw [ts_succ]; have := ckLen_pos (ts jj) (ts_pos jj) (ts_ge jj); omega
  have ts_mono_le : ∀ a b, a ≤ b → ts a ≤ ts b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (ts_mono _))
  let G : ℕ → Set Q := fun jj => if jj = 0 then nba.start
    else heuristicGoodSet nba dec σs w (ts (jj - 1)) i r (hkAt (ts (jj - 1)) (ts_ge (jj - 1)))
  let RR : ℕ → Q → Q → Prop := fun jj p q => if jj = 0
    then Completeness.RunSeg nba w 0 i0 p q ∧ p ∈ nba.start
    else Completeness.RunSegAcc nba w (ts (jj - 1))
      (ckLen (ts (jj - 1)) (ts_pos (jj - 1)) (ts_ge (jj - 1))) p q
  have hG0 : G 0 = nba.start := by dsimp only [G]; rw [ite_eq_left rfl]
  have hGsucc : ∀ jj, G (jj + 1) = heuristicGoodSet nba dec σs w (ts jj) i r
      (hkAt (ts jj) (ts_ge jj)) := by
    intro jj; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [G]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have hRR0 : ∀ p q, RR 0 p q ↔ Completeness.RunSeg nba w 0 i0 p q ∧ p ∈ nba.start := by
    intro p q; dsimp only [RR]; rw [ite_eq_left rfl]
  have hRRsucc : ∀ jj p q, RR (jj + 1) p q ↔ Completeness.RunSegAcc nba w (ts jj)
      (ckLen (ts jj) (ts_pos jj) (ts_ge jj)) p q := by
    intro jj p q; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [RR]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have hS : ∀ jj, (G jj).Nonempty := by
    intro jj
    rcases jj with _ | jj'
    · rw [hG0]; exact hne
    · rw [hGsucc jj']
      exact heuristicGoodSet_nonempty nba dec σs w (ts jj') i r _
        (fun jj2 => heuristicRunCompsSetsNonempty nba dec σs w (ts jj') (ts_pos jj') i jj2)
  have : Finite Q := Finite.of_fintype Q
  have hSfin : ∀ jj, (G jj).Finite := fun jj => (G jj).toFinite
  have hR : ∀ jj q', q' ∈ G (jj + 1) → ∃ p ∈ G jj, RR jj p q' := by
    intro jj q' hq'
    rw [hGsucc jj] at hq'
    rcases jj with _ | jj'
    · obtain ⟨j0, -, -, hset⟩ := hq'
      obtain ⟨p, hpstart, qs, hqs0, hqst, hqsrun⟩ :=
        heuristicReachFromStartOfQs nba dec σs w (ts 0) (i := i) hset
      refine ⟨p, by rw [hG0]; exact hpstart, (hRR0 p q').mpr ⟨?_, hpstart⟩⟩
      exact ⟨qs, hqs0, by simpa only [ts_zero] using hqst, fun m hm => by
        simpa only [Nat.zero_add, ts_zero] using hqsrun m (by simpa only [ts_zero] using hm)⟩
    · obtain ⟨p, hpG, hseg⟩ := ckLen_spec (ts jj') (ts_pos jj') (ts_ge jj') hq'
      exact ⟨p, by rw [hGsucc jj']; exact hpG, (hRRsucc jj' p q').mpr hseg⟩
  obtain ⟨f, hfS, hfR⟩ := konig_finite G RR hS hSfin hR
  obtain ⟨⟨segFun0, hseg0_0, hseg0_len, hseg0_exec⟩, hseg0_start⟩ :=
    (hRR0 (f 0) (f 1)).mp (hfR 0)
  have hfR' : ∀ jj, Completeness.RunSegAcc nba w (ts jj) (ckLen (ts jj) (ts_pos jj) (ts_ge jj))
      (f (jj + 1)) (f (jj + 2)) :=
    fun jj => (hRRsucc jj (f (jj + 1)) (f (jj + 2))).mp (hfR (jj + 1))
  choose segFun hsegFun_0 hsegFun_len hsegFun_exec hsegFun_acc using hfR'
  let sg : ℕ → ℕ → Q := fun jj m => if jj = 0 then segFun0 m else segFun (jj - 1) (m - ts (jj - 1))
  have sg_zero : ∀ m, sg 0 m = segFun0 m := by intro m; dsimp only [sg]; rw [ite_eq_left rfl]
  have sg_succ : ∀ jj m, sg (jj + 1) m = segFun jj (m - ts jj) := by
    intro jj m; have hjm : (jj + 1) - 1 = jj := by omega
    dsimp only [sg]; rw [ite_eq_right (by omega : ¬ (jj + 1 = 0)), hjm]
  have sg_exec0 : ∀ m < i0, nba.Tr (sg 0 m) (w m) (sg 0 (m + 1)) := by
    intro m hm; simpa only [sg_zero, Nat.zero_add] using hseg0_exec m hm
  have sg_exec : ∀ jj m, ts jj ≤ m → m < ts (jj + 1) →
      nba.Tr (sg (jj + 1) m) (w m) (sg (jj + 1) (m + 1)) := by
    intro jj m hbase htop
    have hlt : m - ts jj < ckLen (ts jj) (ts_pos jj) (ts_ge jj) := by have := ts_succ jj; omega
    have hex := hsegFun_exec jj (m - ts jj) hlt
    rw [sg_succ jj m, sg_succ jj (m + 1)]
    rw [show ts jj + (m - ts jj) = m from by omega] at hex
    rw [show m - ts jj + 1 = m + 1 - ts jj from by omega] at hex
    exact hex
  have sg_bdry0 : sg 0 (ts 0) = sg 1 (ts 0) := by
    rw [sg_zero, sg_succ 0 (ts 0), show ts 0 - ts 0 = 0 from by omega, hsegFun_0 0,
      ts_zero, hseg0_len]
  have ts_unbdd : ∀ n, ∃ jj, n ≤ ts jj := fun n => ⟨n, ts_le n⟩
  let segIdx : ℕ → ℕ := fun n => Nat.find (ts_unbdd n)
  have hidx_spec : ∀ n, n ≤ ts (segIdx n) := fun n => Nat.find_spec (ts_unbdd n)
  have hidx_le : ∀ n jj, n ≤ ts jj → segIdx n ≤ jj := fun n jj hj => Nat.find_min' (ts_unbdd n) hj
  have segIdx_eq : ∀ n jj, segIdx n = jj ↔ n ≤ ts jj ∧ (jj = 0 ∨ ts (jj - 1) < n) := by
    intro n jj
    constructor
    · intro h
      refine ⟨by rw [← h]; exact hidx_spec n, ?_⟩
      rcases jj with _ | jj'
      · exact Or.inl rfl
      · refine Or.inr ?_
        by_contra hcon; push Not at hcon
        have hle : segIdx n ≤ jj' := hidx_le n jj' hcon
        have hmono := ts_mono_le (segIdx n) jj' hle
        rw [h] at hmono; omega
    · rintro ⟨hj, rfl | hjlt⟩
      · apply Nat.le_zero.mp; exact hidx_le n 0 hj
      · apply le_antisymm
        · exact hidx_le n jj hj
        · by_contra hcon; push Not at hcon
          have hle : segIdx n ≤ jj - 1 := Nat.le_pred_of_lt hcon
          have hmono := ts_mono_le (segIdx n) (jj - 1) hle
          have hsp := hidx_spec n
          omega
  have sg_bdry_at : ∀ jj, 1 ≤ jj → sg jj (ts jj) = sg (jj + 1) (ts jj) := by
    intro jj hj
    rcases jj with _ | jj'
    · omega
    · rw [sg_succ jj' (ts (jj' + 1)), sg_succ (jj' + 1) (ts (jj' + 1))]
      rw [show ts (jj' + 1) - ts jj' = ckLen (ts jj') (ts_pos jj') (ts_ge jj')
        from by have := ts_succ jj'; omega]
      rw [hsegFun_len jj', show ts (jj' + 1) - ts (jj' + 1) = 0 from by omega, hsegFun_0 (jj' + 1)]
  let run : ℕ → Q := fun n => sg (segIdx n) n
  have hrun0 : run 0 = segFun0 0 := by
    have hidx0 : segIdx 0 = 0 := by
      apply Nat.le_zero.mp; exact hidx_le 0 0 (by rw [ts_zero]; exact Nat.zero_le _)
    rw [show run 0 = sg (segIdx 0) 0 from rfl, hidx0, sg_zero]
  have hrun_trans : ∀ n, nba.Tr (run n) (w n) (run (n + 1)) := by
    intro n
    set m := segIdx n with hm
    obtain ⟨hnj, hcase⟩ := (segIdx_eq n m).mp hm.symm
    by_cases hnext : n + 1 ≤ ts m
    · have hidx1 : segIdx (n + 1) = m := by
        refine (segIdx_eq (n + 1) m).mpr ⟨hnext, ?_⟩
        rcases hcase with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hnj hnext hidx1
        have hnlt : n < i0 := by rw [ts_zero] at hnj hnext; omega
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact sg_exec0 n hnlt
      · have hpos : 1 ≤ m := by
          by_contra hcon; push Not at hcon
          have hsp := hidx_spec n; rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt; omega
        have hbase : ts (m - 1) ≤ n := le_of_lt hlt
        have hjj : m - 1 + 1 = m := by omega
        have htop : n < ts (m - 1 + 1) := by
          rw [hjj]; exact lt_of_lt_of_le (Nat.lt_succ_self n) hnext
        have hs := sg_exec (m - 1) n hbase htop
        rw [hjj] at hs
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1]
        exact hs
    · push Not at hnext
      have hjeq : n = ts m := by omega
      have hidx1 : segIdx (n + 1) = m + 1 := by
        refine (segIdx_eq (n + 1) (m + 1)).mpr ⟨by have := ts_mono m; omega, ?_⟩
        exact Or.inr (by rw [show m + 1 - 1 = m from by omega]; omega)
      rcases hcase with h0 | hlt
      · rw [h0] at hjeq hidx1
        have hs := sg_exec 0 (ts 0) le_rfl (ts_mono 0)
        rw [show run n = sg (segIdx n) n from rfl, ← hm, h0,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry0]
        exact hs
      · have hpos : 1 ≤ m := by
          by_contra hcon; push Not at hcon
          have hsp := hidx_spec n; rw [← hm] at hsp
          rw [show m = 0 from by omega] at hsp hlt
          rw [show (0 : ℕ) - 1 = 0 from rfl] at hlt; omega
        have hs := sg_exec m (ts m) le_rfl (ts_mono m)
        rw [show run n = sg (segIdx n) n from rfl, ← hm,
          show run (n + 1) = sg (segIdx (n + 1)) (n + 1) from rfl, hidx1, hjeq, sg_bdry_at m hpos]
        exact hs
  have hfreq : ∀ jj, ∃ a, ts jj < a ∧ a ≤ ts (jj + 1) ∧ sg (jj + 1) a ∈ nba.accept := by
    intro jj
    obtain ⟨rr, hr, hacc⟩ := hsegFun_acc jj
    refine ⟨ts jj + (rr + 1), by omega, ?_, ?_⟩
    · have := ts_succ jj; omega
    · rw [sg_succ jj (ts jj + (rr + 1)), show ts jj + (rr + 1) - ts jj = rr + 1 from by omega]
      exact hacc
  refine ⟨run, ⟨?_, ?_⟩, ?_⟩
  · change (run 0 : Q) ∈ nba.start
    rw [hrun0, hseg0_0]; exact hseg0_start
  · intro n; exact hrun_trans n
  · rw [frequently_atTop]
    intro N
    obtain ⟨a, hgt, hle, hacc⟩ := hfreq N
    refine ⟨a, by have := ts_le N; omega, ?_⟩
    have hidx1 : segIdx a = N + 1 := by
      refine (segIdx_eq a (N + 1)).mpr ⟨hle, Or.inr ?_⟩
      rw [show N + 1 - 1 = N from by omega]; exact hgt
    change (run a : Q) ∈ nba.accept
    rw [show run a = sg (segIdx a) a from rfl, hidx1]
    exact hacc




/-- Every rule's red signal is the component prune's red set. -/
lemma heuristicSignalRedEq (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (i : Fin (extSetup nba).m) (pr : PruneResult Q) :
    (((heuristicFamily nba).component.ruleOf i).signals nba pr).2 = pr.red := by
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [hstd, standardComponentRule]
  · rw [hdet, deterministicComponentRule]
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule]

/-- Every rule's green signal rank lies in the pruned slice. -/
lemma heuristicSignalGreenMemSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [hstd, standardComponentRule] at h
    exact ((green_iff_in_slice_and_ranksAtEmpty _ r).mp h).1
  · rw [hdet, deterministicComponentRule] at h
    obtain ⟨e, he, her, -⟩ := h
    exact List.mem_map.mpr ⟨e, he, her⟩
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule] at h
    obtain ⟨e, he, her, -⟩ := h
    exact List.mem_map.mpr ⟨e, he, her⟩

/-- A pruned-slice rank is the rank of a relocated component position. -/
lemma heuristicSliceRankRelocRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)) :
    ∃ k : Fin (s.relocCompFam (heuristicFamily nba) nba x i).arity,
      ((s.relocCompFam (heuristicFamily nba) nba x i).rank k).val = r := by
  have hmem : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    exact prune_slice_ranks_subset _ r h
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A family event rank bounds the emitted priority. -/
lemma heuristicPrioFamLeOfMemEvents [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ s.eventsFam (heuristicFamily nba) nba x dec) :
    s.prioFamFaithful (heuristicFamily nba) nba x dec ≤ 2 * (r + 1) := by
  have hk := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec h
  unfold RawState.prioFamFaithful
  dsimp only
  by_cases hg : s.mKFam (heuristicFamily nba) nba x dec
      ∈ s.greenFam (heuristicFamily nba) nba x dec
  · rw [ite_eq_left hg]
    omega
  · rw [ite_eq_right hg]
    omega

/-- Same-tuple green/red disjointness (family). -/
lemma heuristicPruneNotMemGreenOfMemRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
  not_mem_green_of_mem_red (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice h

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}



/-- A red rank of a component's prune is the rank of one of its positions. -/
lemma heuristicPruneRedRankOf [Fintype Q] (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).red) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ (pruneWalk c.toPreSlice none [] ⟨[], [], []⟩).imgAlphaHat := by
    rw [MComponent.mPrune, prune_red, Set.mem_ofPred_eq] at hr
    exact (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry c.toPreSlice r hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A green rank of a component's prune is the rank of one of its positions. -/
lemma heuristicPruneGreenRankOf [Fintype Q] (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).green) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ c.toPreSlice.map (·.r) := by
    rw [MComponent.mPrune, prune_green, Set.mem_ofPred_eq] at hr
    exact prune_slice_ranks_subset c.toPreSlice r (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- Cross-tuple green/red disjointness (family). -/
lemma heuristicPruneNotGreenOfRedOfNe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {i j : Fin (extSetup nba).m}
    (hij : i ≠ j) {r : ℕ}
    (hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec j).green := by
  intro hgreen
  obtain ⟨a, ha⟩ := heuristicPruneRedRankOf (s.relocCompFam (heuristicFamily nba) nba x i) hred
  obtain ⟨b, hb⟩ := heuristicPruneGreenRankOf (s.relocCompFam (heuristicFamily nba) nba x j) hgreen
  have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank a
      = (s.relocCompFam (heuristicFamily nba) nba x j).rank b := by
    apply Fin.ext
    omega
  exact (Set.disjoint_left.mp
    (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (fun i j hij => s.rank_disjoint i j hij)) i j hij))
    (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
open MacroState
variable {Q Symbol : Type*}


set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Eventual non-red from the minimal-priority condition (family):** if no
priority below `2*(k+1)` occurs infinitely often, then rank `k` is eventually
not red in tuple `i`. -/
lemma heuristicRedFinOfNoSmaller [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {i : Fin (extSetup nba).m} {k : ℕ} (_hkpos : 0 < k)
    (hno : ∀ p < 2 * (k + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∀ᶠ n in atTop,
      k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
  classical
  have hno_small : ∀ s < k, ¬ ∃ᶠ n in atTop,
      s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
    intro s hsk hf
    have hshort : ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
          < 2 * (k + 1) := by
      refine hf.mono ?_
      intro n hn
      have hle := heuristicPrioFamLeOfMemEvents nba (heuristicRun nba dec σs w n) (w n) dec hn
      omega
    have hge := eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop,
      ∀ s, s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec
        → k ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec) →
        ∀ᶠ n in atTop, ∀ s < m,
          s ∉ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop,
            m ∉ (heuristicRun nba dec σs w n).eventsFam
              (heuristicFamily nba) nba (w n) dec :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key k hno_small).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * k + 1 := by
    refine (hfreq.and_eventually hno_active).mono ?_
    intro n hn
    obtain ⟨hred, hna⟩ := hn
    have hmem : k ∈ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      rw [RawState.eventsFam_eq, Set.mem_union]
      refine Or.inr ?_
      rw [RawState.redFam_eq]
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rwa [heuristicSignalRedEq nba i]
    have hmkeq : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        = k := by
      unfold RawState.mKFam
      rw [dite_eq_left (show ((heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec).Nonempty from ⟨k, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k, hmem⟩ (fun b hb => hna b hb))
    have hnotg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∉ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      rw [hmkeq]
      intro hg
      rw [RawState.greenFam_eq, Set.mem_iUnion] at hg
      obtain ⟨j, hj⟩ := hg
      have hslice_j := heuristicSignalGreenMemSlice nba
        (heuristicRun nba dec σs w n) (w n) dec j hj
      by_cases hji : j = i
      · rw [hji] at hslice_j
        have hred' : k ∈ (prune ((heuristicRun nba dec σs w n).relocCompFam
            (heuristicFamily nba) nba (w n) i).toPreSlice (dec := dec)).red := hred
        exact ((red_iff ((heuristicRun nba dec σs w n).relocCompFam
          (heuristicFamily nba) nba (w n) i).toPreSlice k).mp hred').2 hslice_j
      · obtain ⟨a, ha⟩ := heuristicSliceRankRelocRank nba
          (heuristicRun nba dec σs w n) (w n) dec j hslice_j
        obtain ⟨b, hb⟩ := heuristicPruneRedRankOf
          ((heuristicRun nba dec σs w n).relocCompFam (heuristicFamily nba) nba (w n) i) hred
        have heq : ((heuristicRun nba dec σs w n).relocCompFam
              (heuristicFamily nba) nba (w n) i).rank b
            = ((heuristicRun nba dec σs w n).relocCompFam
              (heuristicFamily nba) nba (w n) j).rank a := by
          apply Fin.ext
          omega
        exact (Set.disjoint_left.mp
          (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba
            (heuristicRun nba dec σs w n) (w n)
            (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba
              (heuristicRun nba dec σs w n) (w n)
              (fun i j hij => (heuristicRun nba dec σs w n).rank_disjoint i j hij))
            i j (Ne.symm hji)))
          (Set.mem_range.mpr ⟨b, heq⟩) (Set.mem_range.mpr ⟨a, rfl⟩)
    rw [RawState.prioFamFaithful, ite_eq_right hnotg, hmkeq]
  exact hno (2 * k + 1) (by omega) hodd




/-- Totality and a nonempty start make the family run's tracked set nonempty at
every level. -/
lemma heuristicRunTrackedNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, (heuristicRun nba dec σs w n).Tracked.Nonempty := by
  intro n
  induction n with
  | zero =>
    obtain ⟨q, hq⟩ := hne
    refine ⟨q, ?_⟩
    rw [heuristicRun_zero, admissibleStore,
      RawState.initFam_tracked nba (extSetup nba) (Set.univ : Set Q)]
    exact hq
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', htr⟩ := htotal q (w n)
    exact ⟨q', heuristicTrackedStep nba (heuristicRun nba dec σs w n) (w n) dec σs hq htr⟩




/-- Frequent existence over a finite index set yields a frequently-occurring
index (pigeonhole). -/
lemma heuristicExistsFrequentlyOfFinset {ι : Type*} (s : Finset ι)
    {p : ι → ℕ → Prop}
    (h : ∃ᶠ n in atTop, ∃ i ∈ s, p i n) :
    ∃ i ∈ s, ∃ᶠ n in atTop, p i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨n, hn⟩ := h.exists
    simp at hn
  | insert a t ha ih =>
    have h' : ∃ᶠ n in atTop, p a n ∨ (∃ i ∈ t, p i n) :=
      h.mono fun n hn => by
        obtain ⟨i, hi, hpi⟩ := hn
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact Or.inl hpi
        · exact Or.inr ⟨i, hit, hpi⟩
    rcases Filter.frequently_or_distrib.mp h' with ha' | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
    · obtain ⟨i, hi, hf⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hf⟩

set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Completeness analysis, positive green rank (family):** if the dominating
rank `k > 0` is green infinitely often and no smaller priority is infinitely
often emitted, then `TailCompleteFam` holds for some tuple at rank `k`. -/
theorem heuristicTailCompleteOfGreenPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {k : ℕ} (hkpos : 0 < k)
    (hgreen_io : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k ∧
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec)
    (hno : ∀ p < 2 * (k + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∃ (i : Fin (extSetup nba).m) (j : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j k := by
  classical
  have hfreq : ∃ᶠ n in atTop, ∃ i : Fin (extSetup nba).m,
      k ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1 := by
    refine hgreen_io.mono ?_
    rintro n ⟨-, hg⟩
    rw [RawState.greenFam_eq, Set.mem_iUnion] at hg
    exact hg
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreq
  have hred := heuristicRedFinOfNoSmaller nba dec σs w hkpos hno (i := i)
  have hprio : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * k + 2 := by
    refine hgreen_io.mono ?_
    rintro n ⟨hmk, hg⟩
    rw [RawState.prioFamFaithful, ite_eq_left (hmk ▸ hg), hmk]
  have hred' : ∀ᶠ n in atTop,
      k ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 := by
    refine hred.mono ?_
    intro n hn
    rwa [heuristicSignalRedEq nba i]
  have htracked := heuristicRunTrackedNonempty nba dec σs w hne htotal
  exact ⟨i, 0, fun n _ => htracked n, hred', hi, hprio, hno⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Completeness analysis, green rank `0` (family):** if rank `0` is green
infinitely often in tuple `i`, red only finitely often there, and no priority
below `2` occurs infinitely often, then `TailCompleteFam` holds at rank `0`. -/
theorem heuristicTailCompleteOfGreenZeroOfSettled [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (i : Fin (extSetup nba).m)
    (hgreen_i : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1)
    (hred : ∀ᶠ n in atTop,
      0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2)
    (hno : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∃ j : ℕ, TailCompleteFam (heuristicFamily nba) nba dec σs w i j 0 := by
  classical
  have hgreen' : ∃ᶠ n in atTop,
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1 :=
    hgreen_i.mono (fun _ hn => hn.2)
  have hprio : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * (0 + 1) := by
    refine hgreen_i.mono ?_
    rintro n ⟨hmk, hg⟩
    have hmg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      rw [hmk]
      exact Set.mem_iUnion.mpr ⟨i, hg⟩
    rw [RawState.prioFamFaithful, ite_eq_left hmg, hmk]
  have htracked := heuristicRunTrackedNonempty nba dec σs w hne htotal
  exact ⟨0, fun n _ => htracked n, hred, hgreen', hprio, hno⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large run/priority terms.
/-- **Completeness analysis (family):** DPA acceptance yields a
`TailCompleteFam` witness, given the rank-`0` red-finiteness obligation. -/
theorem heuristicTailCompleteOfAccepts [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts
      (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w)
    (hzero_red : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop,
        0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).2) :
    ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r := by
  classical
  obtain ⟨e, heven, hefreq, hemin⟩ := hacc
  obtain ⟨r, hr⟩ := heven
  subst hr
  have hfreq : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * r := by
    exact hefreq.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun, two_mul] using hn)
  have hrpos : 0 < r := by
    by_contra h
    push Not at h
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨n, hn⟩ := hfreq.exists
    have hge : 1 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec := by
      unfold RawState.prioFamFaithful
      dsimp only
      split <;> omega
    omega
  have hgreen_io : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = r - 1 ∧
      (r - 1) ∈ (heuristicRun nba dec σs w n).greenFam
        (heuristicFamily nba) nba (w n) dec := by
    refine hfreq.mono ?_
    intro n hn
    by_cases hg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec
    · rw [RawState.prioFamFaithful, ite_eq_left hg] at hn
      have hk : (heuristicRun nba dec σs w n).mKFam
          (heuristicFamily nba) nba (w n) dec = r - 1 := by omega
      exact ⟨hk, hk ▸ hg⟩
    · rw [RawState.prioFamFaithful, ite_eq_right hg] at hn
      omega
  have hno : ∀ p < 2 * ((r - 1) + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p := by
    intro p hp hf
    apply hemin p (by omega)
    exact hf.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun] using hn)
  by_cases hr1 : r = 1
  · subst hr1
    have hgreen_io0 : ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
        0 ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      simpa using hgreen_io
    have hfreqG : ∃ᶠ n in atTop, ∃ i : Fin (extSetup nba).m,
        (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1 := by
      refine hgreen_io0.mono ?_
      rintro n ⟨hmk, hg⟩
      rw [RawState.greenFam_eq, Set.mem_iUnion] at hg
      obtain ⟨i, hi⟩ := hg
      exact ⟨i, hmk, hi⟩
    obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreqG
    have hred := hzero_red i (hi.mono (fun _ hn => hn.2))
    have hno2 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec = p := by
      simpa using hno
    obtain ⟨j, hT⟩ := heuristicTailCompleteOfGreenZeroOfSettled nba dec σs w hne htotal i
      hi hred hno2
    exact ⟨i, j, 0, hT⟩
  · have hkpos : 0 < r - 1 := by omega
    obtain ⟨i, j, hT⟩ :=
      heuristicTailCompleteOfGreenPos nba dec σs w hne htotal hkpos hgreen_io hno
    exact ⟨i, j, r - 1, hT⟩




set_option maxHeartbeats 8000000 in
-- Large relocation/prune terms.
set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Rank `0` is not red under the settled-tuple hypothesis (family standard
rule).** -/
lemma heuristicStandardZeroNotRedOfSettled [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (harS : 0 < (s.comps i).arity)
    (hΔ : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ (extSetup nba).prt i).Nonempty)
    (hpool : s.poolSize + s.offset i ≠ 0) :
    0 ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
  classical
  letI : ∀ (q : Set Q), Decidable q.Nonempty := dec
  let step := (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have harity : (s.stepCompFam (heuristicFamily nba) nba x i).arity = (s.comps i).arity * 2 := by
    rw [RawState.stepCompFam, RawState.stepCompOf, hstd]; rfl
  have hstep0len : 0 < step.length := by
    dsimp only [step]; rw [MComponent.toPreSlice_length, harity]; omega
  have hstep1len : 1 < step.length := by
    dsimp only [step]; rw [MComponent.toPreSlice_length, harity]; omega
  have hstep0 : step[0]'hstep0len
      = (⟨(s.comps i).leftChild nba ⟨0, harS⟩ x, s.poolSize + s.offset i⟩ : PreEntry Q) := by
    have h := step_entry_even nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      (⟨0, harS⟩ : Fin (s.comps i).arity)
    simpa only [step,
      RawState.stepCompFam,
      RawState.stepCompOf,
      hstd,
      standardComponentRule,
      Nat.add_zero] using h
  have hstep1 : step[1]'hstep1len
      = (⟨(s.comps i).rightChild nba ⟨0, harS⟩ x, ((s.comps i).rank ⟨0, harS⟩).val⟩ :
        PreEntry Q) := by
    have h := step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool
      (by simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i)
      (⟨0, harS⟩ : Fin (s.comps i).arity)
    simpa only [step,
      RawState.stepCompFam,
      RawState.stepCompOf,
      hstd,
      standardComponentRule] using h
  let s0 := step[0]'hstep0len
  let s1 := step[1]'hstep1len
  have hdec : step = s0 :: s1 :: step.drop 2 := by
    dsimp only [s0, s1]
    conv_lhs => rw [← List.drop_zero (l := step)]
    rw [List.drop_eq_getElem_cons hstep0len, List.drop_eq_getElem_cons hstep1len]
  have hps : ps = F s0 :: F s1
      :: ((step.drop 2).map F ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
          s.stepPool + (i : ℕ)⟩ : PreEntry Q)]) := by
    have hpre : ps = step.map F ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i,
        s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
      simpa only [ps, step, F] using heuristicStandardRelocPreSliceOfRule nba s x i hstd
    rw [hpre, hdec]
    rfl
  have hs0eq : s0 = (⟨(s.comps i).leftChild nba ⟨0, harS⟩ x,
      s.poolSize + s.offset i⟩ : PreEntry Q) := hstep0
  have hs1eq : s1 = (⟨(s.comps i).rightChild nba ⟨0, harS⟩ x,
      ((s.comps i).rank ⟨0, harS⟩).val⟩ : PreEntry Q) := hstep1
  have he0r : (F s0).r ≠ 0 := by
    change s0.r ≠ 0
    rw [hs0eq]; exact hpool
  have hne : (F s0).s.Nonempty ∨ (F s1).s.Nonempty := by
    have hget0 : (F s0).s
        = (s.comps i).leftChild nba ⟨0, harS⟩ x \ s.WiFam (heuristicFamily nba) nba x i := by
      change (s0.s \ s.WiFam (heuristicFamily nba) nba x i) = _
      rw [hs0eq]
    have hget1 : (F s1).s
        = (s.comps i).rightChild nba ⟨0, harS⟩ x \ s.WiFam (heuristicFamily nba) nba x i := by
      change (s1.s \ s.WiFam (heuristicFamily nba) nba x i) = _
      rw [hs1eq]
    rw [hget0, hget1]
    obtain ⟨q, hqred, hqprt⟩ := hΔ
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hqprt
    have hun : (s.comps i).reducedSucc nba ⟨0, harS⟩ x
        = (s.comps i).leftChild nba ⟨0, harS⟩ x
          ∪ (s.comps i).rightChild nba ⟨0, harS⟩ x := by
      rw [MComponent.leftChild, MComponent.rightChild]
      exact (Set.inter_union_sdiff _ _).symm
    rw [hun] at hqred
    rw [Set.mem_union] at hqred
    rcases hqred with hL | hR
    · exact Or.inl ⟨q, hL, hqW⟩
    · exact Or.inr ⟨q, hR, hqW⟩
  rw [show s.pruneCompFam (heuristicFamily nba) nba x dec i = prune ps (dec := dec) from rfl, hps]
  exact prune_zero_not_red_of_two_head _ _ _ he0r hne

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- Family settled-tuple condition at step `n`. -/
def heuristicSettledAt [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (n : ℕ) : Prop :=
  ∃ (h : 0 < ((heuristicRun nba dec σs w n).comps i).arity),
    (((heuristicRun nba dec σs w n).comps i).reducedSucc nba ⟨0, h⟩ (w n)
        ∩ (extSetup nba).prt i).Nonempty ∧
    (heuristicRun nba dec σs w n).poolSize
      + (heuristicRun nba dec σs w n).offset i ≠ 0

/-- **`hzero_red` from eventual settledness (family standard rule).** -/
lemma heuristicZeroRedOfEventuallySettledStandard [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (h : ∀ᶠ n in atTop, heuristicSettledAt nba dec σs w i n) :
    ∀ᶠ n in atTop,
      0 ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
  refine h.mono ?_
  rintro n ⟨har, hΔ, hpool⟩
  exact heuristicStandardZeroNotRedOfSettled nba (heuristicRun nba dec σs w n) (w n)
    dec i hstd har hΔ hpool




/-- **Family language theorem with the per-rule transfers exposed.**  The
standard-rule transfer is discharged; the deterministic and breakpoint
transfers and the rank-`0` red-finiteness obligation remain explicit. -/
theorem heuristicDPAFam_language_of_ruleTransfers [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hzero_red : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop,
        0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).2)
    (hdet : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      (heuristicFamily nba).component.ruleOf i = deterministicComponentRule →
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w)
    (hbrk : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      (extSetup nba).prt i ⊆ nba.accept →
      (heuristicFamily nba).component.ruleOf i
        = acceptingBreakpointComponentRule ((extSetup nba).prt i) →
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_analyses nba dec σs w
    (fun hacc => by
      obtain ⟨u, ⟨hstart, hrun⟩, hinf⟩ := hacc
      exact heuristicSoundAnalysisAll nba dec σs w hstart hrun hinf)
    (fun hacc => heuristicTailCompleteOfAccepts nba dec σs w hne htotal hacc hzero_red)
    (fun i j r hT => by
      rcases admissibleRuleCases nba i with hstd | hdetr | ⟨hacc, hbrk'⟩
      · exact heuristicTailCompleteTransferFam nba dec σs w hne i hstd j r hT
      · exact hdet i j r hdetr hT
      · exact hbrk i j r hacc hbrk' hT)




set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Rank `0` is not red under the settled-tuple hypothesis (family
deterministic rule).** -/
lemma heuristicDetZeroNotRedOfSettled [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (harS : 0 < (s.comps i).arity)
    (hΔ : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ (extSetup nba).prt i).Nonempty) :
    0 ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
  classical
  letI : ∀ (q : Set Q), Decidable q.Nonempty := dec
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let detC : MComponent Q s.stepPool :=
    (deterministicComponentRule (Q := Q) (Symbol := Symbol)).step nba
      (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstep : s.stepCompFam (heuristicFamily nba) nba x i = detC := by
    simp only [detC, RawState.stepCompFam, RawState.stepCompOf, hdet]
  have hpre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice = detC.toPreSlice :=
    congrArg MComponent.toPreSlice hstep
  let step := detC.toPreSlice
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hstep0len : 0 < step.length := by
    dsimp only [step, detC]
    simp only [deterministicComponentRule, MComponent.toPreSlice_length]
    exact harS
  have hstep0 : step[0]'hstep0len
      = (⟨(s.comps i).reducedSucc nba ⟨0, harS⟩ x,
          ((s.comps i).rank ⟨0, harS⟩).val⟩ : PreEntry Q) := by
    dsimp only [step, detC]
    exact detStep_entry nba (s.comps i) x (s.offset i) s.stepPool hstepb
      (⟨0, harS⟩ : Fin (s.comps i).arity)
  let s0 := step[0]'hstep0len
  have hs0 : s0 = (⟨(s.comps i).reducedSucc nba ⟨0, harS⟩ x,
      ((s.comps i).rank ⟨0, harS⟩).val⟩ : PreEntry Q) := hstep0
  have hdec : detC.toPreSlice = s0 :: detC.toPreSlice.drop 1 := by
    conv_lhs => rw [← List.drop_zero (l := detC.toPreSlice)]
    rw [List.drop_eq_getElem_cons hstep0len]
  have hmap : detC.toPreSlice.map F = F s0 :: (detC.toPreSlice.drop 1).map F := by
    calc detC.toPreSlice.map F
        = (s0 :: detC.toPreSlice.drop 1).map F := by
          conv_lhs => rw [hdec]
      _ = F s0 :: (detC.toPreSlice.drop 1).map F := rfl
  have hps : ps = F s0 :: ((detC.toPreSlice.drop 1).map F
      ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩ : PreEntry Q)]) := by
    have hpre' : ps = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
      simpa only [ps, F] using heuristicDetRelocPreSlice nba s x i hdet
    rw [hpre', hpre, hmap]
    rfl
  have he0_ne : (F s0).s.Nonempty := by
    obtain ⟨q, hqred, hqprt⟩ := hΔ
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hqprt
    change (s0.s \ s.WiFam (heuristicFamily nba) nba x i).Nonempty
    rw [hs0]
    exact ⟨q, hqred, hqW⟩
  by_cases he0r : (F s0).r = 0
  · have hmem : 0 ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
      have hFmem : F s0 ∈ ps := by
        rw [hps]; exact List.mem_cons_self ..
      obtain ⟨e', he', he's, he'r⟩ :=
        nonempty_entry_survives_prune_rank_le ps (F s0) hFmem he0_ne (dec := dec)
      refine List.mem_map.mpr ⟨e', ?_, ?_⟩
      · simpa only [ps, RawState.pruneCompFam] using he'
      · rw [he0r] at he'r
        omega
    intro hred
    have hred' : 0 ∈ (prune ps (dec := dec)).red := hred
    exact ((red_iff ps 0).mp hred').2 hmem
  · rw [show s.pruneCompFam (heuristicFamily nba) nba x dec i
        = prune ps (dec := dec) from rfl]
    cases hdrop : detC.toPreSlice.drop 1 with
    | nil =>
      rw [hps, hdrop]
      simp only [List.map_nil, List.nil_append]
      exact prune_zero_not_red_of_two_head _ _ _ he0r (Or.inl he0_ne)
    | cons e1 rest =>
      rw [hps, hdrop]
      simp only [List.map_cons]
      exact prune_zero_not_red_of_two_head _ _ _ he0r (Or.inl he0_ne)




set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `dec` to match `pruneCompFam`.
/-- **Rank `0` is not red under the settled-tuple hypothesis (family
breakpoint rule).** -/
lemma heuristicBreakpointZeroNotRedOfSettled [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hbrk : (heuristicFamily nba).component.ruleOf i
      = acceptingBreakpointComponentRule ((extSetup nba).prt i))
    (harS : 0 < (s.comps i).arity)
    (hΔ : ((s.comps i).reducedSucc nba ⟨0, harS⟩ x ∩ (extSetup nba).prt i).Nonempty)
    (hpool : s.poolSize + s.offset i ≠ 0) :
    0 ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red := by
  classical
  letI : ∀ (q : Set Q), Decidable q.Nonempty := dec
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  let stepC : MComponent Q s.stepPool :=
    MComponent.step (poolSize := s.poolSize) nba (s.comps i) x (s.offset i) s.stepPool hstepb
  have hstep : s.stepCompFam (heuristicFamily nba) nba x i = stepC := by
    simp only [stepC,
      RawState.stepCompFam,
      RawState.stepCompOf,
      hbrk,
      acceptingBreakpointComponentRule]
  have hpre : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice = stepC.toPreSlice :=
    congrArg MComponent.toPreSlice hstep
  let step := stepC.toPreSlice
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have harity : stepC.arity = (s.comps i).arity * 2 := rfl
  have hstep2len : 2 ≤ step.length := by
    dsimp only [step]; rw [MComponent.toPreSlice_length, harity]
    have := harS; omega
  have hstep0len : 0 < step.length := by omega
  have hstep1len : 1 < step.length := by omega
  have hstep0 : step[0]'hstep0len
      = (⟨(s.comps i).leftChild nba ⟨0, harS⟩ x,
          s.poolSize + s.offset i⟩ : PreEntry Q) := by
    dsimp only [step]
    exact step_entry_even nba (s.comps i) x (s.offset i) s.stepPool hstepb
      (⟨0, harS⟩ : Fin (s.comps i).arity)
  have hstep1 : step[1]'hstep1len
      = (⟨(s.comps i).rightChild nba ⟨0, harS⟩ x,
          ((s.comps i).rank ⟨0, harS⟩).val⟩ : PreEntry Q) := by
    dsimp only [step]
    exact step_entry_odd nba (s.comps i) x (s.offset i) s.stepPool hstepb
      (⟨0, harS⟩ : Fin (s.comps i).arity)
  let s0 := step[0]'hstep0len
  let s1 := step[1]'hstep1len
  have hs0 : s0 = (⟨(s.comps i).leftChild nba ⟨0, harS⟩ x,
      s.poolSize + s.offset i⟩ : PreEntry Q) := hstep0
  have hs1 : s1 = (⟨(s.comps i).rightChild nba ⟨0, harS⟩ x,
      ((s.comps i).rank ⟨0, harS⟩).val⟩ : PreEntry Q) := hstep1
  have hdec : step = s0 :: s1 :: step.drop 2 := by
    dsimp only [s0, s1]
    conv_lhs => rw [← List.drop_zero (l := step)]
    rw [List.drop_eq_getElem_cons hstep0len, List.drop_eq_getElem_cons hstep1len]
  have hmap : step.map F = F s0 :: F s1 :: (step.drop 2).map F := by
    calc step.map F = (s0 :: s1 :: step.drop 2).map F := by
          conv_lhs => rw [hdec]
      _ = F s0 :: F s1 :: (step.drop 2).map F := rfl
  have he0r : (F s0).r ≠ 0 := by
    change s0.r ≠ 0
    rw [hs0]; exact hpool
  have hne : (F s0).s.Nonempty ∨ (F s1).s.Nonempty := by
    have hget0 : (F s0).s
        = (s.comps i).leftChild nba ⟨0, harS⟩ x \ s.WiFam (heuristicFamily nba) nba x i := by
      change (s0.s \ s.WiFam (heuristicFamily nba) nba x i) = _
      rw [hs0]
    have hget1 : (F s1).s
        = (s.comps i).rightChild nba ⟨0, harS⟩ x \ s.WiFam (heuristicFamily nba) nba x i := by
      change (s1.s \ s.WiFam (heuristicFamily nba) nba x i) = _
      rw [hs1]
    rw [hget0, hget1]
    obtain ⟨q, hqred, hqprt⟩ := hΔ
    have hqW : q ∉ s.WiFam (heuristicFamily nba) nba x i := by
      intro hW; exact hW.2 hqprt
    have hun : (s.comps i).reducedSucc nba ⟨0, harS⟩ x
        = (s.comps i).leftChild nba ⟨0, harS⟩ x
          ∪ (s.comps i).rightChild nba ⟨0, harS⟩ x := by
      rw [MComponent.leftChild, MComponent.rightChild]
      exact (Set.inter_union_sdiff _ _).symm
    rw [hun] at hqred
    rw [Set.mem_union] at hqred
    rcases hqred with hL | hR
    · exact Or.inl ⟨q, hL, hqW⟩
    · exact Or.inr ⟨q, hR, hqW⟩
  by_cases hQt : (s.stepCompFam (heuristicFamily nba) nba x i).Qt = ∅
  · -- empty Qt: ps = mapped ++ [Snew ∪ store ∩ prt]
    have hpreE := heuristicToPreSliceOfEmpty nba s x i hbrk hQt
    have hps : ps = F s0 :: F s1 :: ((step.drop 2).map F
        ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i
              ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
            s.stepPool + (i : ℕ)⟩ : PreEntry Q)]) := by
      have hpreE' : ps = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F
          ++ [(⟨s.SnewFam (heuristicFamily nba) nba x i
                ∪ (s.stepStoreFam (heuristicFamily nba) nba x ∩ (extSetup nba).prt i),
              s.stepPool + (i : ℕ)⟩ : PreEntry Q)] := by
        simpa only [ps, F] using hpreE
      rw [hpreE', hpre, hmap]
      rfl
    rw [show s.pruneCompFam (heuristicFamily nba) nba x dec i = prune ps (dec := dec) from rfl,
      hps]
    exact prune_zero_not_red_of_two_head _ _ _ he0r hne
  · -- nonempty Qt: ps = removeWrong (mapped)
    have hpreN := heuristicBreakpointToPreSliceOfNonempty nba s x i hbrk hQt
    have hps : ps = F s0 :: F s1 :: (step.drop 2).map F := by
      have hpreN' : ps = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F := by
        simpa only [ps, F] using hpreN
      rw [hpreN', hpre, hmap]
    rw [show s.pruneCompFam (heuristicFamily nba) nba x dec i = prune ps (dec := dec) from rfl,
      hps]
    exact prune_zero_not_red_of_two_head _ _ _ he0r hne




/-- **`hzero_red` from eventual settledness (all family rules).** -/
lemma heuristicZeroRedOfEventuallySettled [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (h : ∀ᶠ n in atTop, heuristicSettledAt nba dec σs w i n) :
    ∀ᶠ n in atTop,
      0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 := by
  refine h.mono ?_
  rintro n ⟨har, hΔ, hpool⟩
  rw [heuristicSignalRedEq nba i]
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · exact heuristicStandardZeroNotRedOfSettled nba (heuristicRun nba dec σs w n) (w n)
      dec i hstd har hΔ hpool
  · exact heuristicDetZeroNotRedOfSettled nba (heuristicRun nba dec σs w n) (w n)
      dec i hdet har hΔ
  · exact heuristicBreakpointZeroNotRedOfSettled nba (heuristicRun nba dec σs w n) (w n)
      dec i hbrk har hΔ hpool

set_option maxHeartbeats 16000000 in
-- Large run/priority terms.
/-- **Completeness analysis from eventual settledness (family):** DPA
acceptance yields `TailCompleteFam`, with the rank-`0` red-finiteness
obligation discharged by eventual settledness of the green-`0` tuples. -/
theorem heuristicTailCompleteOfAcceptsOfSettled [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts
      (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w)
    (hsettled : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop, heuristicSettledAt nba dec σs w i n) :
    ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r :=
  heuristicTailCompleteOfAccepts nba dec σs w hne htotal hacc
    (fun i hgi => heuristicZeroRedOfEventuallySettled nba dec σs w i (hsettled i hgi))

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- **Family language theorem with settledness and the per-rule transfers.** -/
theorem heuristicDPAFam_language_of_settled [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hsettled : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop, heuristicSettledAt nba dec σs w i n)
    (hdet : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      (heuristicFamily nba).component.ruleOf i = deterministicComponentRule →
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w)
    (hbrk : ∀ (i : Fin (extSetup nba).m) (j r : ℕ),
      (extSetup nba).prt i ⊆ nba.accept →
      (heuristicFamily nba).component.ruleOf i
        = acceptingBreakpointComponentRule ((extSetup nba).prt i) →
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r →
        ωAcceptor.Accepts nba w) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w :=
  heuristicDPAFam_language_of_ruleTransfers nba dec σs w hne htotal
    (fun i hgi => heuristicZeroRedOfEventuallySettled nba dec σs w i (hsettled i hgi))
    hdet hbrk

end LeanNbadet.Determinize.GenericHeuristic
