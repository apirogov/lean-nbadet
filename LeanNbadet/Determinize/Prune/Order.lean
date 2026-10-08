/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Survivors

/-!
# `prune` preserves the order of surviving entries

## Contents
- The between-slot floor (`prune_slice_rank_ge_between`,
  `prune_slice_rank_ge_between_slots`) and the surviving-`.s` sequence facts
  (`prune_slice_map_s_eq_filter_nonempty`, `prune_slice_s_order`).
- The G-phase geometry (`last_nonempty_before`, `lc_rc_survivor_positions_adjacent`,
  `rc_pos_monotone`, `consolidated_green_floor`).

Thesis: prune's order and G-phase geometry (det:402–429, 1479–1496).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical

attribute [local instance] Classical.propDecidable

/-! ## `prune` preserves the order of surviving entries (`.s` sequence) -/

/-- **Between-slot floor (generic):** if `ps[a]` and `ps[b]` are nonempty with
    `a < b`, every entry of `ps` strictly between `a` and `b` has rank `≥ B`,
    and `m` is a pruned-slice slot strictly between the survivor-slots of
    `ps[a]` and `ps[b]` (i.e. between `#(nonempty in ps.take a)` and
    `#(nonempty in ps.take b)`), then `pr[m].r ≥ B`.

    *Proof:* `pr[m]` carries the survivor of some `ps[j]` with `a < j < b`
    (position translation via the filtered-s-sequence equality and set
    injectivity). The survivor of `ps[j]` is the held entry emitted at the
    first nonempty index `jstar` after `j` (which exists and is `≤ b` since
    `ps[b]` is nonempty); its consolidated rank is `minD (ps[j].r :: T')`
    where `T'` collects the ranks of the empty entries in `(j, jstar)` — all
    inside `(a, b)`, hence `≥ B`; and `ps[j].r ≥ B` by `hB_win`. Both bounds
    feed `List.minD_ge`. -/
lemma prune_slice_rank_ge_between (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (B : ℕ) (a b : ℕ) (_ha : a < ps.length) (hb : b < ps.length) (_hab : a < b)
    (hne_b : (ps[b]'hb).s.Nonempty)
    (hB_win : ∀ (j : ℕ), a < j → j < b → ∀ hj : j < ps.length, B ≤ (ps[j]'hj).r)
    (i₀ : ℕ) (hi₀_lo : a < i₀) (hi₀_hi : i₀ < b)
    (hi₀ : i₀ < ps.length)
    (hne_i₀ : (ps[i₀]'hi₀).s.Nonempty)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hm_s : ((prune ps).slice[m]'hm).s = (ps[i₀]'hi₀).s) :
    B ≤ ((prune ps).slice[m]'hm).r := by
  have hB_i₀ : B ≤ (ps[i₀]'hi₀).r := hB_win i₀ hi₀_lo hi₀_hi hi₀
  -- the first nonempty index jstar after i₀ (exists since ps[b] is nonempty)
  obtain ⟨jstar, hjstar_lo, hjstar_hi, hjstar_ne, hjstar_min⟩ :=
    exists_first_nonempty_after ps (b - i₀) i₀ b
      (by omega) (by omega) hb hne_b
  obtain ⟨hjstar_len, hne_jstar⟩ := hjstar_ne
  -- list splits
  have hsplit1 : ps = ps.take i₀ ++ [ps[i₀]'hi₀] ++ ps.drop (i₀+1) := by
    have h1 : ps.take (i₀+1) = ps.take i₀ ++ [ps[i₀]'hi₀] := by
      rw [List.take_add_one]; simp [hi₀]
    have h2 : ps.take (i₀+1) ++ ps.drop (i₀+1) = ps := List.take_append_drop (i₀+1) ps
    conv_lhs => rw [← h2, h1]
  have hsplit2 : ps.drop (i₀+1) =
      (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) := by
    have h4 : ps.drop jstar = [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) := by
      have h1b : ps.take (jstar+1) ++ ps.drop (jstar+1) = ps := List.take_append_drop (jstar+1) ps
      rw [List.take_add_one] at h1b
      rw [show ps[jstar]? = some (ps[jstar]'hjstar_len) from by simp [hjstar_len],
        Option.toList_some] at h1b
      rw [List.append_assoc] at h1b
      have h3b : ps.take jstar ++ ps.drop jstar = ps := List.take_append_drop jstar ps
      have h4b : ps.take jstar ++ ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) =
          ps.take jstar ++ ps.drop jstar := h1b.trans h3b.symm
      exact List.append_right_injective _ h4b.symm
    calc ps.drop (i₀+1)
        = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ (ps.drop (i₀+1)).drop (jstar - (i₀+1)) :=
          (List.take_append_drop (jstar - (i₀+1)) (ps.drop (i₀+1))).symm
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ ps.drop jstar := by
            rw [List.drop_drop, show (i₀+1) + (jstar - (i₀+1)) = jstar from by omega]
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) :=
          by
            rw [h4]
      _ = (ps.drop (i₀+1)).take (jstar - (i₀+1)) ++ [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1) :=
            (List.append_assoc _ _ _).symm
  -- walk chain: split at the snoc ps[i₀], walk the empties, emit at ps[jstar]
  obtain ⟨acc₁, hwalk1⟩ := pruneWalk_snoc_split (as := ps.take i₀) (e := ps[i₀]'hi₀)
    (b := ps.drop (i₀+1)) none [] ⟨[], [], []⟩ hne_i₀
  have hwalk1' : pruneWalk ps none [] ⟨[], [], []⟩ =
      pruneWalk (ps.drop (i₀+1)) (some (ps[i₀]'hi₀)) [] acc₁ := by
    conv_lhs => rw [hsplit1]
    exact hwalk1
  obtain ⟨T', acc₁', hwalk2, hT'bound, hT'pres⟩ :=
    pruneWalk_empties (em := (ps.drop (i₀+1)).take (jstar - (i₀+1)))
      (b := [ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (h := ps[i₀]'hi₀) [] acc₁
      (by
        intro g hg
        obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hg
        have hlen_drop : (ps.drop (i₀+1)).length = ps.length - (i₀+1) := List.length_drop
        have hlen_em : t < (ps.drop (i₀+1)).length := by
          have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
            List.take_sublist _ _
          exact Nat.lt_of_lt_of_le ht hsub.length_le
        have hk : (i₀+1) + t < ps.length := by
          have hle : t ≤ (ps.drop (i₀+1)).length := Nat.le_of_lt hlen_em
          have h2 := hlen_drop
          omega
        have hlt_jstar : (i₀+1) + t < jstar := by
          have h1 : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).length
              = min (jstar - (i₀+1)) (ps.drop (i₀+1)).length := List.length_take
          have h2 := hlen_em
          have h3 := hjstar_lo
          omega
        have hg_ps : g = ps[(i₀+1) + t]'hk := by
          rw [← hget, List.getElem_take, List.getElem_drop]
        rw [hg_ps]
        exact hjstar_min ((i₀+1) + t) (by omega) hlt_jstar hk)
  have hwalk2' : pruneWalk (ps.drop (i₀+1)) (some (ps[i₀]'hi₀)) [] acc₁ =
      pruneWalk ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (some (ps[i₀]'hi₀)) T' acc₁' := by
    conv_lhs => rw [hsplit2, List.append_assoc]
    exact hwalk2
  rw [List.cons_append] at hwalk2
  have hstep3 : pruneWalk ([ps[jstar]'hjstar_len] ++ ps.drop (jstar+1)) (some (ps[i₀]'hi₀)) T' acc₁'
      =
      pruneWalk (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) []
        {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r
            :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat}
            :=
    pruneWalk_cons_held_eq (f := ps[jstar]'hjstar_len) (rest := ps.drop (jstar+1))
      (h := ps[i₀]'hi₀) T' acc₁' hne_jstar
  -- the emitted entry's rank ≥ B
  have hT'_le : ∀ y ∈ T', B ≤ y := by
    intro y hy
    rcases hT'bound y hy with hmem | horg
    · exact absurd hmem (by simp)
    · obtain ⟨g, hg_mem, hg_r⟩ := horg
      obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hg_mem
      have hlen_drop : (ps.drop (i₀+1)).length = ps.length - (i₀+1) := List.length_drop
      have hk : (i₀+1) + t < ps.length := by
        have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
          List.take_sublist _ _
        have hlt : t < (ps.drop (i₀+1)).length := Nat.lt_of_lt_of_le ht hsub.length_le
        have h2 := hlen_drop
        omega
      have hlt_jstar : (i₀+1) + t < jstar := by
        have hsub : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).Sublist (ps.drop (i₀+1)) :=
          List.take_sublist _ _
        have h1 : ((ps.drop (i₀+1)).take (jstar - (i₀+1))).length
            = min (jstar - (i₀+1)) (ps.drop (i₀+1)).length := List.length_take
        have h2 := ht
        have h3 := hjstar_lo
        omega
      have hg_ps : g = ps[(i₀+1) + t]'hk := by
        rw [← hget, List.getElem_take, List.getElem_drop]
      rw [← hg_r, hg_ps]
      exact hB_win ((i₀+1) + t) (by omega) (by omega) (by omega)
  have hminD : B ≤ List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T') := by
    refine List.minD_ge ((ps[i₀]'hi₀).r :: T') (ps[i₀]'hi₀).r hB_i₀ ?_
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyT
    · exact hB_i₀
    · exact hT'_le y hyT
  -- the emitted entry lives in the final pruned slice, at slot m
  have hout : pruneWalk ps none [] ⟨[], [], []⟩ =
      pruneWalk (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) []
        {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r
            :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat}
            :=
    hwalk1'.trans (hwalk2'.trans hstep3)
  set acc'' :=
      {acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r
          :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat}
          with hacc''
  let hE : PreEntry Q := PreEntry.mk (ps[i₀]'hi₀).s
      (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T'))
  have hE_mem_acc : hE ∈
      ({acc₁' with sliceRev := PreEntry.mk (ps[i₀]'hi₀).s (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r
      :: T')) :: acc₁'.sliceRev, imgAlphaHat := (ps[jstar]'hjstar_len).r :: acc₁'.imgAlphaHat} :
      PruneWalkResult Q).sliceRev := by
    change hE ∈ PreEntry.mk (ps[i₀]'hi₀).s
        (List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T')) :: acc₁'.sliceRev
    exact List.mem_cons_self
  have hE_mem_final : hE ∈ (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev := by
    rw [hout]
    exact pruneWalk_preserve (ps.drop (jstar+1)) (some (ps[jstar]'hjstar_len)) [] acc'' hE
      hE_mem_acc
  -- pr.slice = sliceRev.reverse; e* ∈ pr.slice at some index idx = m
  have hpr_slice : (prune ps).slice =
      (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse := rfl
  obtain ⟨idx, hidx, hidx_get⟩ :=
    List.mem_iff_getElem.mp
      (List.mem_reverse.mpr hE_mem_final)
  have hidx_s : ((prune ps).slice[idx]'hidx).s = (ps[i₀]'hi₀).s := by
    have h1 : ((prune ps).slice[idx]'hidx : PreEntry Q) = hE := hidx_get
    rw [h1]
  have hidx_eq : idx = m :=
    prune_slice_set_injective ps hdisj_ps idx m hidx hm (hidx_s.trans hm_s.symm)
  subst hidx_eq
  calc B ≤ List.minD (ps[i₀]'hi₀).r ((ps[i₀]'hi₀).r :: T') := hminD
    _ = ((prune ps).slice[idx]'hidx).r := by
        rw [show ((prune ps).slice[idx]'hidx : PreEntry Q) = hE from hidx_get]

/-- The `.s` sequence produced by `pruneWalk` equals the accumulator's `.s`
    sequence, then the held entry's `.s`, then the remaining list's `.s`
    sequence filtered to non-emptiness. This is the order-preservation engine:
    surviving entries appear in their original relative order. -/
lemma pruneWalk_s_rev_reverse_eq_append (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) :
    ((pruneWalk l held tr ac).sliceRev.reverse.map (·.s))
      = ac.sliceRev.reverse.map (·.s)
        ++ (held.toList.map (·.s))
        ++ (l.filter (·.s.Nonempty)).map (·.s) :=
  (pruneWalk_sets_spec l held tr ac).trans (List.append_assoc _ _ _).symm
/-- **The pruned slice's `.s` sequence is the filtered input's `.s` sequence:**
    every non-empty entry survives, in order. -/
lemma prune_slice_map_s_eq_filter_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] :
    (prune ps).slice.map (·.s) = (ps.filter (·.s.Nonempty)).map (·.s) := by
  change ((pruneWalk ps none [] ⟨[], [], []⟩).sliceRev).reverse.map (·.s) = _
  rw [pruneWalk_s_rev_reverse_eq_append ps none [] ⟨[], [], []⟩]
  simp [Option.toList_none]

/-- Position of a non-empty element inside the filtered list (getElem? form to
    avoid dependent index rewrites): element `l[i]` (non-empty) sits at position
    `#(non-empty among l[0..i))`. -/
lemma filter_getElem?_of_nonempty (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < l.length) (hne : (l[i]'hi).s.Nonempty) :
    (l.filter (·.s.Nonempty))[((l.take i).filter (·.s.Nonempty)).length]? = some (l[i]'hi) := by
  have hne' : decide (l[i]'hi).s.Nonempty = true := decide_eq_true_iff.mpr hne
  have h_decomp : l = l.take i ++ [l[i]'hi] ++ l.drop (i + 1) := by
    have h2 : l[i]'hi :: l.drop (i + 1) = l.drop i := List.getElem_cons_drop hi
    have h3 : [l[i]'hi] ++ l.drop (i + 1) = l[i]'hi :: l.drop (i + 1) := rfl
    have h4 : l.take i ++ [l[i]'hi] ++ l.drop (i + 1) = l := by
      rw [List.append_assoc, h3, h2, List.take_append_drop]
    rw [h4]
  have h_sing : [l[i]'hi].filter (·.s.Nonempty) = [l[i]'hi] := by
    simp only [List.filter_cons, List.filter_nil, ite_eq_left hne']
  have h_filter : l.filter (·.s.Nonempty)
      = (l.take i).filter (·.s.Nonempty) ++ [l[i]'hi] ++ (l.drop (i + 1)).filter (·.s.Nonempty) :=
          by
    conv_lhs => rw [h_decomp]
    rw [List.filter_append, List.filter_append, h_sing]
  rw [h_filter, List.append_assoc, List.getElem?_append]
  have hlt : ¬ ((l.take i).filter (·.s.Nonempty)).length <
      ((l.take i).filter (·.s.Nonempty)).length := lt_irrefl _
  rw [ite_eq_right hlt]
  have hsub : ((l.take i).filter (·.s.Nonempty)).length -
      ((l.take i).filter (·.s.Nonempty)).length = 0 := Nat.sub_self _
  rw [hsub]
  simp

/-- The filtered-position is strictly monotone: if `i < j` are both non-empty,
    the position of `l[i]` in `l.filter (·.s.Nonempty)` is strictly less than
    the position of `l[j]`. -/
lemma filter_nonempty_position_lt (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < l.length) (_hj : j < l.length) (hij : i < j)
    (hne_i : (l[i]'hi).s.Nonempty) :
    ((l.take i).filter (·.s.Nonempty)).length < ((l.take j).filter (·.s.Nonempty)).length := by
  -- take (i+1) = take i ++ [l[i]], so filter length grows by 1; take (i+1) <+ take j.
  have h_take : l.take (i + 1) = l.take i ++ [l[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h_sing : [l[i]'hi].filter (·.s.Nonempty) = [l[i]'hi] := by
    have hne' : decide (l[i]'hi).s.Nonempty = true := decide_eq_true_iff.mpr hne_i
    simp only [List.filter_cons, List.filter_nil, ite_eq_left hne']
  have h1 : ((l.take (i + 1)).filter (·.s.Nonempty)).length
      = ((l.take i).filter (·.s.Nonempty)).length + 1 := by
    rw [h_take, List.filter_append, h_sing, List.length_append]
    simp
  have h2 : List.Sublist ((l.take (i + 1)).filter (·.s.Nonempty)) ((l.take j).filter (·.s.Nonempty))
      := by
    have hsub : List.Sublist (l.take (i + 1)) (l.take j) := by
      have htk : l.take (i + 1) = (l.take j).take (i + 1) := by
        rw [List.take_take]
        congr 1
        omega
      rw [htk]
      exact List.take_sublist (i + 1) (l.take j)
    exact hsub.filter _
  have h3 := h2.length_le
  omega

/-- The surviving entry in the pruned slice corresponding to a non-empty input
    element `ps[i]`: it sits at position `#(non-empty among ps[0..i))`. -/
lemma prune_slice_getElem_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i : ℕ) (hi : i < ps.length) (hne : (ps[i]'hi).s.Nonempty) :
    ∃ (a : ℕ) (ha : a < (prune ps).slice.length),
      ((prune ps).slice[a]'ha).s = (ps[i]'hi).s ∧
      a = ((ps.take i).filter (·.s.Nonempty)).length := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hgm := filter_getElem?_of_nonempty ps i hi hne
  -- (slice.map s)[a]? = some (ps[i].s) where a = filter-position
  have h_a? : ((prune ps).slice.map (·.s))[((ps.take i).filter (·.s.Nonempty)).length]?
      = some (ps[i]'hi).s := by
    rw [hmap, List.getElem?_map, hgm]
    rfl
  -- numeric bound
  have h_lt : ((ps.take i).filter (·.s.Nonempty)).length < (prune ps).slice.length := by
    by_contra hcon
    push Not at hcon
    have hlm : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length := by simp
    have hnone : ((prune ps).slice.map (·.s))[((ps.take i).filter (·.s.Nonempty)).length]?
        = none := by
      rw [List.getElem?_eq_none_iff]
      omega
    rw [hnone] at h_a?
    simp at h_a?
  refine ⟨_, h_lt, ?_, rfl⟩
  -- value identification
  have h1 := h_a?
  have h_len_map : ((ps.take i).filter (·.s.Nonempty)).length
      < ((prune ps).slice.map (·.s)).length := by
    have hlm : ((prune ps).slice.map (·.s)).length = (prune ps).slice.length := by simp
    omega
  rw [List.getElem?_eq_getElem h_len_map] at h1
  have hinj := Option.some.inj h1
  simpa using hinj

/-- A pruned-slice slot carrying the set of a nonempty entry `ps[j]` is exactly
    the survivor-slot `#(nonempty in ps.take j)`. -/
lemma prune_slice_slot_eq_filter_count (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (j : ℕ) (hj : j < ps.length) (hne : (ps[j]'hj).s.Nonempty)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hm_s : ((prune ps).slice[m]'hm).s = (ps[j]'hj).s) :
    m = ((ps.take j).filter (·.s.Nonempty)).length := by
  obtain ⟨a, ha, ha_s, rfl_a⟩ := prune_slice_getElem_of_nonempty ps j hj hne
  have hsame : ((prune ps).slice[m]'hm).s = ((prune ps).slice[a]'ha).s := by
    rw [hm_s, ha_s]
  have : m = a := prune_slice_set_injective ps hdisj_ps m a hm ha hsame
  rw [this]; exact rfl_a

/-- A nonempty pruned-slice slot's set comes from some nonempty entry of `ps`. -/
lemma prune_slice_mem_s_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (_hne : ((prune ps).slice[m]'hm).s.Nonempty) :
    ∃ (j : ℕ) (hj : j < ps.length),
      (ps[j]'hj).s = ((prune ps).slice[m]'hm).s ∧ (ps[j]'hj).s.Nonempty := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have hmem : ((prune ps).slice[m]'hm).s ∈
      ((prune ps).slice.map (·.s)) :=
    List.mem_map.mpr ⟨(prune ps).slice[m]'hm, List.mem_iff_getElem.mpr ⟨m, hm, rfl⟩, rfl⟩
  rw [hmap] at hmem
  obtain ⟨e, he_mem, he_s⟩ := List.mem_map.mp hmem
  have he_filt := (List.mem_filter.mp he_mem).2
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he_mem).1
  refine ⟨j, hj, ?_, ?_⟩
  · rw [hje]; exact he_s
  · rw [hje]; exact decide_eq_true_iff.mp he_filt

/-- **Between-slot floor (packaged):** if `ps[a]` and `ps[b]` are nonempty with
    `a < b`, every entry of `ps` strictly between them has rank `≥ B`, and `m`
    is a pruned-slice slot strictly between the survivor-slots of `ps[a]` and
    `ps[b]`, then `pr[m].r ≥ B`. -/
lemma prune_slice_rank_ge_between_slots (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (hdisj_ps : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (B : ℕ) (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length) (hab : a < b)
    (hne_b : (ps[b]'hb).s.Nonempty)
    (hB_win : ∀ (j : ℕ), a < j → j < b → ∀ hj : j < ps.length, B ≤ (ps[j]'hj).r)
    (m : ℕ) (hm : m < (prune ps).slice.length)
    (hgt : ((ps.take a).filter (·.s.Nonempty)).length < m)
    (hlt : m < ((ps.take b).filter (·.s.Nonempty)).length) :
    B ≤ ((prune ps).slice[m]'hm).r := by
  have hne_m : ((prune ps).slice[m]'hm).s.Nonempty :=
    prune_keeps_nonempty ps ((prune ps).slice[m]'hm) (List.getElem_mem hm)
  obtain ⟨j, hj, hjs, hjne⟩ := prune_slice_mem_s_of_nonempty ps m hm hne_m
  have hm_count : m = ((ps.take j).filter (·.s.Nonempty)).length :=
    prune_slice_slot_eq_filter_count ps hdisj_ps j hj hjne m hm hjs.symm
  have hj_gt : a < j := by
    by_contra hcon
    push Not at hcon
    have hmono := filter_nonempty_position_mono ps j a (Nat.le_of_lt_succ (by omega))
    omega
  have hj_lt : j < b := by
    by_contra hcon
    push Not at hcon
    have hmono := filter_nonempty_position_mono ps b j hcon
    omega
  exact prune_slice_rank_ge_between ps hdisj_ps B a b ha hb hab hne_b hB_win j
    hj_gt hj_lt hj hjne m hm (by rw [hjs])

/-! ### M4.4c G-phase helpers (extracted once; consumed by both step proofs) -/

/-- **The last nonempty entry before a target (the absorber idiom, deduped):**
    with a nonempty entry at `base`, there is a LAST nonempty entry at some
    `iM ∈ [base, target)`, and everything strictly between `iM` and `target`
    is empty.  The four absorber sites of the ≥k seam (the two `Nat.find`
    dances at the boundary cruxes, and the head comparisons) instantiate
    this. -/
lemma last_nonempty_before (ps : PreSlice Q)
    (base target : ℕ) (hbase : base < target) (htgt : target < ps.length)
    (hb : base < ps.length) (hbs : (ps[base]'hb).s.Nonempty) :
    ∃ (iM : ℕ) (hiM : iM < ps.length),
      base ≤ iM ∧ iM < target ∧ (ps[iM]'hiM).s.Nonempty ∧
      ∀ (i' : ℕ), iM < i' → i' < target → ∀ (x : PreEntry Q),
      ps[i']? = some x → ¬ x.s.Nonempty := by
  classical
  have hP_vac : ∀ i' : ℕ, target ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    fun i' hn hi' x hx => absurd hi' (by omega)
  have hex_p : ∃ n : ℕ, ∀ i' : ℕ, n ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    ⟨target, hP_vac⟩
  have hfind_spec : ∀ i' : ℕ, Nat.find hex_p ≤ i' → i' < target →
      ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty :=
    Nat.find_spec hex_p
  have hfind_le : Nat.find hex_p ≤ target := Nat.find_min' hex_p hP_vac
  have hfind_gt : base < Nat.find hex_p := by
    by_contra hle
    have hle' : Nat.find hex_p ≤ base := by omega
    have hspec := hfind_spec base hle' hbase
    exact hspec _ (List.getElem?_eq_getElem hb) hbs
  let iM := Nat.find hex_p - 1
  have hiM_N : iM < target := by omega
  have hiM_ge : base ≤ iM := by omega
  have hiM_len : iM < ps.length := by omega
  have hiM_some : ∃ x : PreEntry Q, ps[iM]? = some x ∧ x.s.Nonempty := by
    by_contra hempty2
    push Not at hempty2
    have hpm : ∀ i' : ℕ, iM ≤ i' → i' < target →
        ∀ (x : PreEntry Q), ps[i']? = some x → ¬ x.s.Nonempty := by
      intro i' hi1 hi2 x hx
      rcases Nat.lt_or_ge i' (Nat.find hex_p) with hlt | hge
      · have hii : i' = iM := by omega
        subst hii
        intro hne
        exact hne.ne_empty (hempty2 x hx)
      · exact hfind_spec i' hge hi2 x hx
    have hle' : iM < Nat.find hex_p := by omega
    have hnot := Nat.find_min hex_p hle' hpm
    omega
  obtain ⟨x, hx_some, hxs⟩ := hiM_some
  have hx_get : ps[iM]'hiM_len = x := by
    have h1 : ps[iM]? = some (ps[iM]'hiM_len) := List.getElem?_eq_getElem hiM_len
    rw [h1] at hx_some
    exact Option.some.inj hx_some
  have hxs_get : (ps[iM]'hiM_len).s.Nonempty := by rw [hx_get]; exact hxs
  refine ⟨iM, hiM_len, hiM_ge, hiM_N, hxs_get, ?_⟩
  intro i' hi1 hi2 x hx
  exact hfind_spec i' (by omega) hi2 x hx

/-- **The pruned-survivor position of a nonempty step entry (the LC/RC-case
    opening idiom, deduped):** a nonempty step entry survives the prune at
    some pruned position with the same set and a rank `≤` the original. -/
lemma pruned_survivor_of_nonempty (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (E : PreEntry Q) (hE : E ∈ ps) (hE_ne : E.s.Nonempty) :
    ∃ (u : ℕ) (hu : u < (prune ps).slice.length),
      ((prune ps).slice[u]'hu).s = E.s ∧ ((prune ps).slice[u]'hu).r ≤ E.r := by
  obtain ⟨e, hemem, hes, her⟩ := nonempty_entry_survives_prune_rank_le ps E hE hE_ne
  obtain ⟨u, hu, hu_eq⟩ := List.mem_iff_getElem.mp hemem
  exact ⟨u, hu, by rw [hu_eq]; exact hes, by rw [hu_eq]; exact her⟩

/-- **The consolidated-into-green floor (deduped):** if the step's `e₀`-set
    entry has a unique original rank and its pruned image `e₁` has a DIFFERENT
    rank, then `e₁` was consolidated, its rank is green, hence
    `≥ (prune ps).domRank` — no room hypothesis. -/
lemma consolidated_green_floor (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (e₀ : PreEntry Q) (he₀ : e₀ ∈ ps) (hne₀ : e₀.s.Nonempty)
    (huni : ∀ e' ∈ ps, e'.s = e₀.s → e'.r = e₀.r)
    (e₁ : PreEntry Q) (he₁ : e₁ ∈ (prune ps).slice) (hs₁ : e₁.s = e₀.s)
    (hdiff : e₁.r ≠ e₀.r) :
    (prune ps).domRank ≤ e₁.r := by
  have h_in_empty : e₁.r ∈ (pruneWalk ps none [] ⟨[], [], []⟩).ranksAtEmpty :=
    consolidated_lt_original_in_ranksAtEmpty ps e₀ he₀ hne₀ huni e₁.r
      ⟨e₁, he₁, hs₁, rfl⟩ hdiff
  have h_r_in_slice : e₁.r ∈ (prune ps).slice.map (·.r) :=
    List.mem_map.mpr ⟨e₁, he₁, rfl⟩
  have h_green : e₁.r ∈ (prune ps).green :=
    (green_iff_in_slice_and_ranksAtEmpty ps e₁.r).mpr ⟨h_r_in_slice, h_in_empty⟩
  exact domRank_le_of_green ps e₁.r h_green

/-- **LC(p)/RC(p) survivor positions are adjacent (M4.4c G2):** with both
    children nonempty, their entries' pruned positions differ by one — L(p)
    sits at step-index `2p`, R(p) at `2p+1`, and L(p)'s nonemptiness steps
    the filter count. -/
lemma lc_rc_survivor_positions_adjacent {poolSize : ℕ}
    [Fintype Q] (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) (p : Fin c.arity)
    (h_lc_ne : (leftChild nba c p x).Nonempty) (h_rc_ne : (rightChild nba c p x).Nonempty)
    (u_lc u_rc : ℕ)
    (hu_lc_mem : u_lc < (prune (step nba c x)).slice.length)
    (hu_rc_mem : u_rc < (prune (step nba c x)).slice.length)
    (hu_lc_s : ((prune (step nba c x)).slice[u_lc]'hu_lc_mem).s = leftChild nba c p x)
    (hu_rc_s : ((prune (step nba c x)).slice[u_rc]'hu_rc_mem).s = rightChild nba c p x) :
    u_rc = u_lc + 1 := by
  let ps := step nba c x
  have hdisj := step_pairwise_disjoint nba c x
  have hinj := prune_slice_set_injective ps hdisj
  have hp2 : 2 * (p:ℕ) < ps.length := by rw [step_length nba c x]; omega
  have hp21 : 2 * (p:ℕ)+1 < ps.length := by rw [step_length nba c x]; omega
  have h_ps_2p : (ps[2 * (p:ℕ)]'hp2) = ⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ := by
    obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_leftChild nba c x p)
    exact hget
  have h_ps_2p1 : (ps[2 * (p:ℕ)+1]'hp21) = ⟨rightChild nba c p x, (c.rank p : ℕ)⟩ := by
    obtain ⟨_hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x p)
    exact hget
  have h_lc_ps : (ps[2 * (p:ℕ)]'hp2).s.Nonempty := by rw [h_ps_2p]; exact h_lc_ne
  have h_rc_ps : (ps[2 * (p:ℕ)+1]'hp21).s.Nonempty := by rw [h_ps_2p1]; exact h_rc_ne
  obtain ⟨a_lc, ha_lc, ha_lc_s, ha_lc_eq⟩ := prune_slice_getElem_of_nonempty ps _ hp2 h_lc_ps
  obtain ⟨a_rc, ha_rc, ha_rc_s, ha_rc_eq⟩ := prune_slice_getElem_of_nonempty ps _ hp21 h_rc_ps
  have ha_lc_s' : ((prune ps).slice[a_lc]'ha_lc).s = leftChild nba c p x := by
    rw [ha_lc_s, h_ps_2p]
  have ha_rc_s' : ((prune ps).slice[a_rc]'ha_rc).s = rightChild nba c p x := by
    rw [ha_rc_s, h_ps_2p1]
  have h_alc : a_lc = u_lc := hinj a_lc u_lc ha_lc hu_lc_mem (ha_lc_s'.trans hu_lc_s.symm)
  have h_arc : a_rc = u_rc := hinj a_rc u_rc ha_rc hu_rc_mem (ha_rc_s'.trans hu_rc_s.symm)
  have h_take : ps.take (2 * (p:ℕ)+1) = ps.take (2 * (p:ℕ)) ++ [ps[2 * (p:ℕ)]'hp2] := by
    rw [List.take_add_one,
      show (ps[2 * (p:ℕ)]? = some (ps[2 * (p:ℕ)]'hp2)) from List.getElem?_eq_getElem _]
    simp
  have h_count : ((ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty)).length =
      ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)).length + 1 := by
    have h1 : (ps.take (2 * (p:ℕ)+1)).filter (·.s.Nonempty) =
        ((ps.take (2 * (p:ℕ))).filter (·.s.Nonempty)) ++
          ([ps[2 * (p:ℕ)]'hp2].filter (·.s.Nonempty)) := by
      rw [h_take, List.filter_append]
    rw [h1, List.length_append]
    have h2 : ([ps[2 * (p:ℕ)]'hp2].filter (·.s.Nonempty)).length = 1 := by
      have h_dec : decide ((ps[2 * (p:ℕ)]'hp2).s.Nonempty) = true :=
        decide_eq_true_iff.mpr h_lc_ps
      simp [h_dec]
    rw [h2]
  rw [← h_arc, ← h_alc, ha_rc_eq, ha_lc_eq, h_count]

/-- **Position uniqueness by set (M4.4c G8'):** in a set-pairwise-disjoint
    slice with nonempty entries, two positions carrying the same set coincide
    (their entries would otherwise be disjoint yet equal and nonempty).  The
    position-level form the σ C-cases consume on the merged-normalized
    slice. -/
lemma slice_set_injective (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (hne : ∀ (i : ℕ) (hi : i < ps.length), (ps[i]'hi).s.Nonempty)
    (a b : ℕ) (ha : a < ps.length) (hb : b < ps.length)
    (h : (ps[a]'ha).s = (ps[b]'hb).s) : a = b := by
  by_contra hne_ab
  rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
  · have h_pair := List.pairwise_iff_get.mp hpw ⟨a, ha⟩ ⟨b, hb⟩ hlt
    simp only [List.get_eq_getElem] at h_pair
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [h, Set.inter_self] at h_inter
    exact absurd h_inter (hne b hb).ne_empty
  · have h_pair := List.pairwise_iff_get.mp hpw ⟨b, hb⟩ ⟨a, ha⟩ hgt
    simp only [List.get_eq_getElem] at h_pair
    have h_inter := Set.disjoint_iff_inter_eq_empty.mp h_pair
    rw [← h, Set.inter_self] at h_inter
    exact absurd h_inter (hne a ha).ne_empty

/-- **Entry uniqueness by set (M4.4c G8):** in a set-pairwise-disjoint slice,
    two nonempty-set entries with the same set are the same entry (else their
    sets would be disjoint yet equal and nonempty).  The `step_profile_mono`
    sites used three inline copies of this dance. -/
lemma pairwise_set_entry_eq
    (ps : PreSlice Q)
    (hpw : ps.Pairwise (fun x y => Disjoint x.s y.s))
    (e₁ e₂ : PreEntry Q) (he₁ : e₁ ∈ ps) (he₂ : e₂ ∈ ps)
    (hne : e₁.s.Nonempty) (hset : e₁.s = e₂.s) : e₁ = e₂ := by
  obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp he₁
  obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp he₂
  have hget₁' : List.get ps ⟨i₁, hi₁⟩ = e₁ := by rw [List.get_eq_getElem]; exact hget₁
  have hget₂' : List.get ps ⟨i₂, hi₂⟩ = e₂ := by rw [List.get_eq_getElem]; exact hget₂
  have h_idx_eq : i₁ = i₂ := by
    by_contra hne_idx
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hlt
      rw [hget₁', hget₂'] at h_pair
      have h2 : Disjoint e₁.s e₂.s := h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
      rw [← hset, Set.inter_self] at h_inter
      exact absurd h_inter hne.ne_empty
    · have h_pair := List.pairwise_iff_get.mp hpw ⟨i₂, hi₂⟩ ⟨i₁, hi₁⟩ hgt
      rw [hget₂', hget₁'] at h_pair
      have h2 : Disjoint e₂.s e₁.s := h_pair
      have h_inter := Set.disjoint_iff_inter_eq_empty.mp h2
      rw [← hset, Set.inter_self] at h_inter
      exact absurd h_inter hne.ne_empty
  subst h_idx_eq
  exact hget₁'.symm.trans hget₂'


/-- **Order preservation (`W11`):** the surviving entries' relative order in the
    pruned slice matches their order in the input. -/
lemma prune_slice_s_order (ps : PreSlice Q)
    [Fintype Q]
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length) (hij : i < j)
    (hne_i : (ps[i]'hi).s.Nonempty) (hne_j : (ps[j]'hj).s.Nonempty) :
    ∃ (a b : ℕ) (ha : a < (prune ps).slice.length) (hb : b < (prune ps).slice.length),
      ((prune ps).slice[a]'ha).s = (ps[i]'hi).s ∧
      ((prune ps).slice[b]'hb).s = (ps[j]'hj).s ∧
      a < b := by
  obtain ⟨a, ha, ha_s, rfl_a⟩ := prune_slice_getElem_of_nonempty ps i hi hne_i
  obtain ⟨b, hb, hb_s, rfl_b⟩ := prune_slice_getElem_of_nonempty ps j hj hne_j
  have hlt : a < b := by
    rw [rfl_a, rfl_b]
    exact filter_nonempty_position_lt ps i j hi hj hij hne_i
  exact ⟨a, b, ha, hb, ha_s, hb_s, hlt⟩


/-- **Right-child slice positions are order-preserving:** for two `< k`-rank
    positions `j₁ < j₂`, their surviving right-child entries appear in the
    pruned slice in the same order. Uses `prune_slice_s_order` on the step
    indices `2*j₁+1 < 2*j₂+1` and set-position uniqueness
    (`prune_slice_set_injective`). -/
lemma rc_pos_monotone {poolSize : ℕ}
    [Fintype Q]
    (nba : NA.Buchi Q Symbol) (c : Component Q poolSize) (x : Symbol)
    (k : ℕ)
    (hdom : k ≤ (prune (step nba c x)).domRank)
    (j₁ j₂ : Fin c.arity) (hj₁ : (c.rank j₁ : ℕ) < k) (hj₂ : (c.rank j₂ : ℕ) < k)
    (hjj : (j₁ : ℕ) < (j₂ : ℕ))
    (i₁ : ℕ) (hi₁ : i₁ < (prune (step nba c x)).slice.length)
    (hg₁ : ((prune (step nba c x)).slice.get ⟨i₁, hi₁⟩).s = rightChild nba c j₁ x)
    (i₂ : ℕ) (hi₂ : i₂ < (prune (step nba c x)).slice.length)
    (hg₂ : ((prune (step nba c x)).slice.get ⟨i₂, hi₂⟩).s = rightChild nba c j₂ x) :
    i₁ < i₂ := by
  have hne₁ : (rightChild nba c j₁ x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c j₁ x, (c.rank j₁ : ℕ)⟩
      (rightChild_rank_is_original nba c j₁ x) (hj₁.trans_le hdom)
  have hne₂ : (rightChild nba c j₂ x).Nonempty :=
    nonempty_of_rank_lt_domRank (step nba c x) ⟨rightChild nba c j₂ x, (c.rank j₂ : ℕ)⟩
      (rightChild_rank_is_original nba c j₂ x) (hj₂.trans_le hdom)
  have hpos₁ : 2 * (j₁:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hpos₂ : 2 * (j₂:ℕ)+1 < (step nba c x).length := by
    rw [step_length nba c x]; omega
  have hs₁ : ((step nba c x)[2 * (j₁:ℕ)+1]'hpos₁).s = rightChild nba c j₁ x := by
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₁)
    have hval : (step nba c x)[2 * (j₁:ℕ)+1]'hpos₁ =
        ⟨rightChild nba c j₁ x, (c.rank j₁ : ℕ)⟩ := hget
    rw [hval]
  have hs₂ : ((step nba c x)[2 * (j₂:ℕ)+1]'hpos₂).s = rightChild nba c j₂ x := by
    obtain ⟨hb, hget⟩ := List.getElem?_eq_some_iff.mp (step_getElem?_rightChild nba c x j₂)
    have hval : (step nba c x)[2 * (j₂:ℕ)+1]'hpos₂ =
        ⟨rightChild nba c j₂ x, (c.rank j₂ : ℕ)⟩ := hget
    rw [hval]
  obtain ⟨a, b, ha, hb, ha_s, hb_s, hab⟩ :=
    prune_slice_s_order (step nba c x) (2 * (j₁:ℕ)+1) (2 * (j₂:ℕ)+1) hpos₁ hpos₂ (by omega)
      (by rw [hs₁]; exact hne₁) (by rw [hs₂]; exact hne₂)
  have hra : ((prune (step nba c x)).slice[a]'ha).s = rightChild nba c j₁ x :=
    ha_s.trans hs₁
  have hrb : ((prune (step nba c x)).slice[b]'hb).s = rightChild nba c j₂ x :=
    hb_s.trans hs₂
  have hg₁' : ((prune (step nba c x)).slice[i₁]'hi₁).s = rightChild nba c j₁ x := hg₁
  have hg₂' : ((prune (step nba c x)).slice[i₂]'hi₂).s = rightChild nba c j₂ x := hg₂
  have ha_eq : a = i₁ :=
    prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x)
      a i₁ ha hi₁ (hra.trans hg₁'.symm)
  have hb_eq : b = i₂ :=
    prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x)
      b i₂ hb hi₂ (hrb.trans hg₂'.symm)
  omega



end classical

end LeanNbadet.Determinize
