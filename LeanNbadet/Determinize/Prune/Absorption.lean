/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Prune.Order

/-!
# Rank absorption

## Contents
- A later empty entry's rank is dominated by a surviving entry to its left
  (`pruneWalk_trailing_absorbed`, `pruneWalk_absorb_after_nonempty`,
  `pruneWalk_absorb_of_later_empty`, det:1476–1478).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

section classical

attribute [local instance] Classical.propDecidable

/-! ## Rank absorption: a later empty's rank is dominated by a surviving entry -/
/-- **Trailing absorption:** if `r ∈ tr` while a non-empty `h` is held, then
    eventually an emitted entry has rank `≤ r` (namely, `h`'s consolidated
    rank `min(h.r :: tr) ≤ r`). -/
lemma pruneWalk_trailing_absorbed (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q) (r : ℕ)
    (hr : r ∈ tr) :
    ∃ x ∈ (pruneWalk l (some h) tr ac).sliceRev.reverse, x.r ≤ r := by
  induction l generalizing h tr ac with
  | nil =>
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, by simp, ?_⟩
    exact List.minD_le_of_mem h.r (h.r :: tr) r (List.mem_cons_of_mem _ hr)
  | cons e rest ih =>
    simp only [pruneWalk]
    by_cases he : e.s.Nonempty
    · rw [ite_eq_left he]
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, ?_, ?_⟩
      · have hsub :=
          sliceRev_subset_pruneWalk rest (some e) []
              { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r
              :: ac.imgAlphaHat }
        exact List.mem_reverse.mpr (hsub (List.mem_cons_self))
      · exact List.minD_le_of_mem h.r (h.r :: tr) r (List.mem_cons_of_mem _ hr)
    · rw [ite_eq_right he]
      exact ih h (e.r :: tr)
          { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }
          (List.mem_cons_of_mem _ hr)

/-- **Absorption with a held non-empty entry:** walking `l` holding a non-empty
    entry, any empty `e_b ∈ l` gets its rank dominated by a surviving entry. -/
lemma pruneWalk_absorb_after_nonempty (l : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (h : PreEntry Q) (tr : List ℕ) (ac : PruneWalkResult Q) (e_b : PreEntry Q)
    (hne_h : h.s.Nonempty) (hne_b : ¬ e_b.s.Nonempty) (heb : e_b ∈ l) :
    ∃ x ∈ (pruneWalk l (some h) tr ac).sliceRev.reverse, x.r ≤ e_b.r := by
  induction l generalizing h tr ac with
  | nil =>
    exact absurd heb (by simp)
  | cons e rest ih =>
    rcases List.mem_cons.mp heb with rfl | htl
    · -- e = e_b (empty): absorbed into trailing; held stays h.
      simp only [pruneWalk]
      rw [ite_eq_right hne_b]
      exact pruneWalk_trailing_absorbed rest h (e_b.r :: tr)
        { ac with ranksAtEmpty := e_b.r :: ac.ranksAtEmpty, imgAlphaHat := e_b.r :: ac.imgAlphaHat }
        e_b.r (List.mem_cons_self)
    · -- e_b ∈ rest: walk one step, then recurse.
      simp only [pruneWalk]
      by_cases he : e.s.Nonempty
      · rw [ite_eq_left he]
        exact ih e []
            { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := e.r ::
            ac.imgAlphaHat } he htl
      · rw [ite_eq_right he]
        exact ih h (e.r :: tr)
            { ac with ranksAtEmpty := e.r :: ac.ranksAtEmpty, imgAlphaHat := e.r :: ac.imgAlphaHat }
            hne_h htl

/-- **Absorption with a non-empty entry to the left (red-rank elimination):**
    walking `front ++ e_b :: back` where `front` contains a non-empty entry,
    the empty `e_b`'s rank is dominated by some surviving entry. This is the
    key fact that closes the red case: a non-empty entry to the left of an
    empty one forces the empty's rank to be absorbed (never purely red). -/
lemma pruneWalk_absorb_of_later_empty (front back : PreSlice Q)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (held : Option (PreEntry Q)) (tr : List ℕ) (ac : PruneWalkResult Q) (e_b : PreEntry Q)
    (hne_b : ¬ e_b.s.Nonempty)
    (hfront : ∃ x ∈ front, x.s.Nonempty) :
    ∃ x ∈ (pruneWalk (front ++ e_b :: back) held tr ac).sliceRev.reverse, x.r ≤ e_b.r := by
  induction front generalizing held tr ac with
  | nil =>
    obtain ⟨x, hx, -⟩ := hfront
    exact absurd hx (by simp)
  | cons f rest ih =>
    simp only [List.cons_append, pruneWalk]
    by_cases hf : f.s.Nonempty
    · rw [ite_eq_left hf]
      cases held with
      | none =>
        exact pruneWalk_absorb_after_nonempty (rest ++ e_b :: back) f []
          { ac with imgAlphaHat := f.r :: ac.imgAlphaHat } e_b hf hne_b
          (List.mem_append_right _ (List.mem_cons_self))
      | some h =>
        exact pruneWalk_absorb_after_nonempty (rest ++ e_b :: back) f []
          { ac with sliceRev := ⟨h.s, (h.r :: tr).minD h.r⟩ :: ac.sliceRev, imgAlphaHat := f.r ::
              ac.imgAlphaHat }
          e_b hf hne_b (List.mem_append_right _ (List.mem_cons_self))
    · rw [ite_eq_right hf]
      have hfront' : ∃ x ∈ rest, x.s.Nonempty := by
        obtain ⟨x, hx, hxne⟩ := hfront
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd hxne hf
        · exact ⟨x, h', hxne⟩
      exact ih held (f.r :: tr)
        { ac with ranksAtEmpty := f.r :: ac.ranksAtEmpty, imgAlphaHat := f.r :: ac.imgAlphaHat }
        hfront'

/-- **Rank-`0` red elimination (prefix form):** if the pre-slice splits as
    `front ++ e₀ :: back` with `e₀.r = 0` and a non-empty entry somewhere in
    `front`, then rank `0` is not red.  The minimum rank is either the entry
    `e₀` itself (surviving) or absorbed into a surviving entry to its left
    (`pruneWalk_absorb_of_later_empty`).  This is the reusable core of the base
    `zero_not_red`, stated for an arbitrary pre-slice rather than the concrete
    `step` shape. -/
lemma prune_zero_not_red_of_prefix (front back : PreSlice Q) (e0 : PreEntry Q)
    [Fintype Q] [dec : ∀ (s : Set Q), Decidable s.Nonempty]
    (he0 : e0.r = 0) (hfront : ∃ x ∈ front, x.s.Nonempty) :
    0 ∉ (prune (front ++ e0 :: back)).red := by
  intro hred
  rw [prune_red, Set.mem_ofPred_eq] at hred
  obtain ⟨-, hdec⟩ := List.mem_filter.mp hred
  have hnot : 0 ∉ (prune (front ++ e0 :: back)).slice.map (·.r) :=
    of_decide_eq_true hdec
  have hsurv : ∃ x ∈ (prune (front ++ e0 :: back)).slice, x.r = 0 := by
    by_cases hne : e0.s.Nonempty
    · obtain ⟨e', he', -, hle⟩ :=
        nonempty_entry_survives_prune_rank_le (front ++ e0 :: back) e0
          (List.mem_append_right _ (List.mem_cons_self)) hne
      exact ⟨e', he', by omega⟩
    · obtain ⟨x, hx, hle⟩ :=
        pruneWalk_absorb_of_later_empty front back none [] ⟨[], [], []⟩ e0 hne hfront
      exact ⟨x, by rwa [prune_slice], by omega⟩
  obtain ⟨x, hx, hxr⟩ := hsurv
  exact hnot (List.mem_map.mpr ⟨x, hx, hxr⟩)

end classical

end LeanNbadet.Determinize
