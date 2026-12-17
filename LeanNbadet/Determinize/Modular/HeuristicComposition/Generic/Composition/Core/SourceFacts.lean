/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.ChildSlot
public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.RunAnalysis
public import LeanNbadet.Determinize.Modular.Admissibility

/-!
# Generic heuristic family: source, run stabilization, and DAG facts

Source-position counting and rank-span facts, fresh-rank and green-rank
bounds, terminal run-stabilization transfer from the completeness condition, and the standard-rule
bad-path DAG definitions.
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

/-- **The family good-pieces run-stabilization condition from `CompletenessConditionFam`
    (standard tuple).** -/
theorem heuristicRunStabilizationOfCompletenessConditionFam [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (j r : ℕ)
    (hstd : (heuristicFamily nba).component.ruleOf i = standardComponentRule)
    (hT : CompletenessConditionFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ t0, heuristicRunStabilization nba dec σs w r t0 i := by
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
    have hk_le : r ≤ s.dominantRankFam (heuristicFamily nba) nba x dec :=
      le_dominantRankFam_of_prioFamFaithful_ge nba s x dec (hN n0 hn0N).1
    have hno : ∀ v < r, v ∉ s.eventsFam (heuristicFamily nba) nba x dec := by
      intro v hv hmem
      exact absurd
        (RawState.dominantRankFam_le_of_mem_events (heuristicFamily nba) nba s x dec hmem) (by
            omega)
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
      have hk_le : r ≤ (heuristicRun nba dec σs w ((n0 + 1) + d)).dominantRankFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec :=
        le_dominantRankFam_of_prioFamFaithful_ge nba _ _ _ hNd.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w ((n0 + 1) + d)).eventsFam
          (heuristicFamily nba) nba (w ((n0 + 1) + d)) dec := by
        intro v hv hmem
        exact absurd
          (RawState.dominantRankFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem) (by
              omega)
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
  have hper : ∀ n, n0 + 1 ≤ n → heuristicRunStabilizationStep nba dec σs w r n i := by
    intro n hn
    have hidx : (n0 + 1) + (n - (n0 + 1)) = n := by omega
    have hNd := hN n (le_trans hn0N (by omega))
    have hk_le : r ≤ (heuristicRun nba dec σs w n).dominantRankFam
        (heuristicFamily nba) nba (w n) dec :=
      le_dominantRankFam_of_prioFamFaithful_ge nba _ _ _ hNd.1
    have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      intro v hv hmem
      exact absurd
        (RawState.dominantRankFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem) (by
            omega)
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
noncomputable def heuristicDagPieceXN [Fintype Q] (nba : NA.Buchi Q Symbol)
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

end LeanNbadet.Determinize.GenericHeuristic
