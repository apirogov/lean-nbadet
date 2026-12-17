/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Absorption

/-!
# Rank-`0` red analysis for the rejecting buffer

`zeroMemRedImpPrefixEmpty` gives the exact rank-`0` red criterion at the
pre-slice level: if `0` is red, the entry of rank `0` is empty and every entry
to its left is empty.  Consequently, a red rank-`0` event in a modular tuple
`i` means that the relocated pre-slice has an all-empty prefix ending at the
rank-`0` entry; in particular no state of the corresponding parent entries has
a successor inside `prt i`.

The refuted unranked rejecting-buffer counterexample (the former `hzero_red`
obligation fails for `activeSCCSetup` with the identity merge) is machine-checked
in `LeanNbadetTests/ZeroRedBufferRegression.lean`.  Keeping the rejecting states
in a *ranked* tuple (`extSetup`, which is `SCCPreserving`) avoids that failure.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q : Type*}

/-- **Rank-`0` red criterion (prefix form).** If `0` is red in the prune of a
pre-slice, then the entry of rank `0` is empty and all entries to its left are
empty.  Equivalently: a non-empty entry to the left of the (empty) rank-`0`
entry would have absorbed rank `0` and turned it green. -/
lemma zeroMemRedImpPrefixEmpty [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    {ps : PreSlice Q} (h : 0 ∈ (prune ps).red) :
    ∃ p : Fin ps.length, (ps.get p).r = 0 ∧ (ps.get p).s = ∅ ∧
      ∀ i : Fin ps.length, i.val < p.val → (ps.get i).s = ∅ := by
  classical
  have hred0 : 0 ∈ (prune ps).red := h
  rw [red_iff] at h
  obtain ⟨hhat, hnotmem⟩ := h
  have hnot : 0 ∉ (prune ps).slice.map (·.r) := hnotmem
  obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry ps 0 hhat
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp he
  have hpr : (ps.get p).r = 0 := by rw [hp]; exact her
  have hpempty : (ps.get p).s = ∅ := by
    by_contra hne
    have hne' : (ps.get p).s.Nonempty := Set.ne_empty_iff_nonempty.mp hne
    obtain ⟨e', he', -, hle⟩ := nonempty_entry_survives_prune_rank_le ps (ps.get p)
      (List.get_mem _ _) hne'
    exact hnot (List.mem_map.mpr ⟨e', he', by omega⟩)
  refine ⟨p, hpr, hpempty, ?_⟩
  intro i hi
  by_contra hne
  have hne' : (ps.get i).s.Nonempty := Set.ne_empty_iff_nonempty.mp hne
  have hmem : ps.get i ∈ ps.take p.val := by
    rw [List.mem_take_iff_getElem]
    exact ⟨i.val, by simp only [Nat.lt_min, i.isLt, hi, and_self], by simp⟩
  have hsplit : ps = ps.take p.val ++ ps.get p :: ps.drop (p.val + 1) := by
    conv_lhs => rw [← List.take_append_drop p.val ps]
    rw [List.drop_eq_getElem_cons p.isLt]
    rfl
  have hred : 0 ∉ (prune (ps.take p.val ++ ps.get p :: ps.drop (p.val + 1))).red :=
    prune_zero_not_red_of_prefix (ps.take p.val) (ps.drop (p.val + 1)) (ps.get p) hpr
      ⟨ps.get i, hmem, hne'⟩
  rw [← hsplit] at hred
  exact hred hred0

end LeanNbadet.Determinize
