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





end LeanNbadet.Determinize.GenericHeuristic
