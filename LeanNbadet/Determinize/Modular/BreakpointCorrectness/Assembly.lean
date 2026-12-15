/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Infrastructure
public import LeanNbadet.Determinize.Modular.BreakpointCorrectness.Soundness
public import LeanNbadet.Determinize.Modular.FamilyBounds

/-!
# Breakpoint assembly: merge, priorities, and DPA language

The final merge/priority/DPA layer of the accepting-breakpoint correctness
proof.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*}

namespace MergeSpec

end MergeSpec

/-- The pruned slice length is the number of nonempty pre-slice entries. -/
lemma prune_slice_length_eq_filter (ps : PreSlice Q) [Fintype Q]
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    (prune ps).slice.length = (ps.filter (·.s.Nonempty)).length := by
  have hmap := prune_slice_map_s_eq_filter_nonempty ps
  have := congrArg List.length hmap
  simpa using this

/-- A nonincreasing natural sequence has only finitely many strict drops. -/
lemma eventually_constant_of_nonincreasing (a : ℕ → ℕ)
    (ha : ∀ n, a (n + 1) ≤ a n) :
    ∃ N, ∀ n ≥ N, a (n + 1) = a n := by
  classical
  suffices ∀ m, ∀ a : ℕ → ℕ, a 0 ≤ m →
      (∀ n, a (n + 1) ≤ a n) → ∃ N, ∀ n ≥ N, a (n + 1) = a n from
    this (a 0) a le_rfl ha
  intro m
  induction m with
  | zero =>
    intro a ha0 ha
    refine ⟨0, ?_⟩
    intro n _
    have hle0 : ∀ k, a k ≤ a 0 := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_trans (ha k) ih
    have h0 : a n = 0 := Nat.eq_zero_of_le_zero (by
      have := hle0 n
      omega)
    have := ha n
    omega
  | succ m ih =>
    intro a ha0 ha
    by_cases hdrop : ∃ n, a (n + 1) < a n
    · let n0 := Nat.find hdrop
      have hn0 : a (n0 + 1) < a n0 := Nat.find_spec hdrop
      have hbefore : ∀ k < n0, a (k + 1) = a k := by
        intro k hk
        have hnot : ¬ a (k + 1) < a k := Nat.find_min hdrop hk
        exact le_antisymm (ha k) (Nat.le_of_not_gt hnot)
      have hle0 : a n0 ≤ a 0 := by
        induction n0 with
        | zero => exact le_rfl
        | succ k ih => exact le_trans (ha k) ih
      have hlt : a (n0 + 1) < a 0 := lt_of_lt_of_le hn0 hle0
      have ha' : ∀ n, a (n0 + 1 + (n + 1)) ≤ a (n0 + 1 + n) := by
        intro n
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha (n0 + 1 + n)
      have hbound : a (n0 + 1) ≤ m := by omega
      obtain ⟨N', hN'⟩ := ih (fun n => a (n0 + 1 + n)) hbound ha'
      refine ⟨n0 + 1 + N', ?_⟩
      intro n hn
      by_cases hkn : n < n0
      · exact hbefore n hkn
      · have hnk : n = n0 + 1 + (n - (n0 + 1)) := by omega
        have hN := hN' (n - (n0 + 1)) (by omega)
        rw [hnk]
        simpa only [Nat.add_assoc] using hN
    · refine ⟨0, ?_⟩
      intro n _
      exact le_antisymm (ha n) (Nat.le_of_not_gt (fun hlt => hdrop ⟨n, hlt⟩))

namespace MComponent

/-- Ranks follow the tuple position order.  This is the invariant needed to
    ensure that the first position carries the minimum rank. -/
def RankMono (c : MComponent Q poolSize) : Prop :=
  ∀ i j : Fin c.arity, (i : ℕ) < (j : ℕ) → (c.rank i).val < (c.rank j).val

lemma rankMono_of_arity_le_one (c : MComponent Q poolSize) (h : c.arity ≤ 1) :
    c.RankMono := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  omega

end MComponent

/-- Position-monotone ranks in a pre-slice. -/
def PreSliceRankMono (ps : PreSlice Q) : Prop :=
  ∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length),
    i < j → (ps[i]'hi).r < (ps[j]'hj).r

/-- `mergeSlice` preserves position-monotone ranks. -/
lemma mergeSlice_rankMono {ps : PreSlice Q} {k : ℕ} (σ : MergeSpec ps k)
    (h : PreSliceRankMono ps) : PreSliceRankMono (mergeSlice ps σ) := by
  intro j l hj hl hjl
  rw [mergeSlice_getElem σ ⟨j, by simpa [mergeSlice_length] using hj⟩ hj,
    mergeSlice_getElem σ ⟨l, by simpa [mergeSlice_length] using hl⟩ hl]
  obtain ⟨i, hi_grp, hi_rank⟩ := mergedEntry_rank_mem σ
    ⟨j, by simpa [mergeSlice_length] using hj⟩
  obtain ⟨k', hk_grp, hk_rank⟩ := mergedEntry_rank_mem σ
    ⟨l, by simpa [mergeSlice_length] using hl⟩
  have hik : (i : ℕ) < k' := by
    by_contra hnot
    have hle : (k' : ℕ) ≤ i := by omega
    have hmono := σ.mono k' i hle
    have hlj : (⟨l, by simpa [mergeSlice_length] using hl⟩ : Fin (σ.grpMax + 1)).val
        ≤ (⟨j, by simpa [mergeSlice_length] using hj⟩ : Fin (σ.grpMax + 1)).val := by
      simpa [hk_grp, hi_grp] using hmono
    have hlj' : l ≤ j := by simpa using hlj
    omega
  have hlt := h i k' i.isLt k'.isLt hik
  rw [hi_rank, hk_rank]
  exact hlt

/-- `finalCompCFam` preserves position-monotone ranks when the merged slice
    ranks are position-monotone. -/
lemma finalCompCFam_rankMono [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) (i : Fin σ.m)
    (h : PreSliceRankMono (s.mergedFam p nba x dec σs i)) :
    (s.finalCompCFam p nba x dec σs i).RankMono := by
  intro a b hab
  change (rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get a).r)
    < (rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get b).r)
  exact rankShift_lt_of_lt_of_mem
    (RawState.memAllRanksGetFam s p nba x dec σs i a)
    (h a.val b.val a.isLt b.isLt hab)

/-- A held nonempty entry survives the rest of the prune walk with rank at
    least `B`, provided its own rank and every trailing empty rank are at least
    `B`. -/
lemma pruneWalk_held_rank_ge (back : PreSlice Q) (h : PreEntry Q) (B : ℕ)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] :
    ∀ (tr : List ℕ) (acc : PruneWalkResult Q), h.s.Nonempty → B ≤ h.r →
      (∀ x ∈ tr, B ≤ x) →
      (∀ j (hj : j < back.length) (e : PreEntry Q), back[j]'hj = e →
        ¬ e.s.Nonempty → B ≤ e.r) →
      ∃ e' ∈ (pruneWalk back (some h) tr acc).sliceRev,
        e'.s = h.s ∧ B ≤ e'.r := by
  induction back with
  | nil =>
    intro tr acc hne hB htr hback
    simp only [pruneWalk]
    refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, List.mem_cons_self, rfl, ?_⟩
    have hall : ∀ x ∈ (h.r :: tr), B ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hB
      · exact htr x hx
    exact hall _ (List.minD_mem (d := h.r) (x := h.r) tr)
  | cons hd tl ih =>
    intro tr acc hne hB htr hback
    by_cases hhd : hd.s.Nonempty
    · simp only [pruneWalk, ↓ite_eq_left hhd]
      let acc' : PruneWalkResult Q :=
        { acc with sliceRev := (⟨h.s, (h.r :: tr).minD h.r⟩ : PreEntry Q) :: acc.sliceRev,
                   imgAlphaHat := hd.r :: acc.imgAlphaHat }
      have hmemacc : (⟨h.s, (h.r :: tr).minD h.r⟩ : PreEntry Q) ∈ acc'.sliceRev :=
        List.mem_cons_self
      have hpers : (⟨h.s, (h.r :: tr).minD h.r⟩ : PreEntry Q) ∈
          (pruneWalk tl (some hd) [] acc').sliceRev :=
        sliceRev_subset_pruneWalk tl (some hd) [] acc' hmemacc
      refine ⟨⟨h.s, (h.r :: tr).minD h.r⟩, hpers, rfl, ?_⟩
      have hall : ∀ x ∈ (h.r :: tr), B ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hB
        · exact htr x hx
      exact hall _ (List.minD_mem (d := h.r) (x := h.r) tr)
    · simp only [pruneWalk, ↓ite_eq_right hhd]
      have hhead : B ≤ hd.r := hback 0 (by simp) hd rfl hhd
      exact ih (hd.r :: tr) _ hne hB (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hhead
        · exact htr x hx)
        (by
          intro j hj e heq he
          exact hback (j + 1) (by simpa using hj) e (by simpa using heq) he)

/-- The prune walk eventually holds a given nonempty entry with empty trailing
    list, regardless of what precedes it. -/
lemma pruneWalk_reaches_held (front : PreSlice Q) (h : PreEntry Q) (back : PreSlice Q)
    [dec : ∀ s : Set Q, Decidable s.Nonempty] (hne : h.s.Nonempty) :
    ∀ (held : Option (PreEntry Q)) (tr : List ℕ) (acc : PruneWalkResult Q),
      ∃ acc' : PruneWalkResult Q,
        pruneWalk (front ++ h :: back) held tr acc = pruneWalk back (some h) [] acc' := by
  induction front with
  | nil =>
    intro held tr acc
    cases held with
    | none =>
      refine ⟨{ acc with imgAlphaHat := h.r :: acc.imgAlphaHat }, ?_⟩
      simp only [List.nil_append, pruneWalk, hne, ↓ite_eq_left]
    | some hp =>
      let acc' : PruneWalkResult Q :=
        { acc with
          sliceRev := (⟨hp.s, (hp.r :: tr).minD hp.r⟩ : PreEntry Q) :: acc.sliceRev
          imgAlphaHat := h.r :: acc.imgAlphaHat }
      refine ⟨acc', ?_⟩
      simp only [List.nil_append, pruneWalk, hne, ↓ite_eq_left]
      rfl
  | cons e front ih =>
    intro held tr acc
    by_cases he : e.s.Nonempty
    · simp only [List.cons_append, pruneWalk, ↓ite_eq_left he]
      cases held with
      | none =>
        exact ih (some e) [] { acc with imgAlphaHat := e.r :: acc.imgAlphaHat }
      | some hp =>
        let acc' : PruneWalkResult Q :=
          { acc with
            sliceRev := (⟨hp.s, (hp.r :: tr).minD hp.r⟩ : PreEntry Q) :: acc.sliceRev
            imgAlphaHat := e.r :: acc.imgAlphaHat }
        exact ih (some e) [] acc'
    · simp only [List.cons_append, pruneWalk, ↓ite_eq_right he]
      let acc' : PruneWalkResult Q :=
        { acc with ranksAtEmpty := e.r :: acc.ranksAtEmpty,
                   imgAlphaHat := e.r :: acc.imgAlphaHat }
      exact ih held (e.r :: tr) acc'

/-- A survivor from a nonempty entry `h` at position `i` has rank at least `B`
    if `B` bounds `h.r` and all empty entries after `i`. -/
lemma prune_survivor_rank_ge (ps : PreSlice Q) (i : ℕ) (hi : i < ps.length)
    (h : PreEntry Q) (heq : ps[i]'hi = h) (B : ℕ)
    [Fintype Q] [dec : ∀ s : Set Q, Decidable s.Nonempty]
    (hne : h.s.Nonempty) (hB : B ≤ h.r)
    (htr : ∀ j (hj : j < ps.length) (e : PreEntry Q), ps[j]'hj = e →
      i < j → ¬ e.s.Nonempty → B ≤ e.r) :
    ∃ e' ∈ (prune ps).slice, e'.s = h.s ∧ B ≤ e'.r := by
  have hsplit : ps = ps.take i ++ h :: ps.drop (i + 1) := by
    nth_rewrite 1 [← List.take_append_drop i ps]
    rw [List.drop_eq_getElem_cons hi, heq]
  obtain ⟨acc', hwalk⟩ := pruneWalk_reaches_held (ps.take i) h (ps.drop (i + 1))
    hne none [] ⟨[], [], []⟩
  have hwalk' : pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)
      = pruneWalk (ps.drop (i + 1)) (some h) [] acc' := by
    nth_rewrite 1 [hsplit]
    exact hwalk
  have hback : ∀ j (hj : j < (ps.drop (i + 1)).length) (e : PreEntry Q),
      (ps.drop (i + 1))[j]'hj = e → ¬ e.s.Nonempty → B ≤ e.r := by
    intro j hj e he hjne
    have hjlen : i + 1 + j < ps.length := by
      have := hj
      rw [List.length_drop] at this
      omega
    have hget : ps[i + 1 + j]'hjlen = e := by
      have := he
      rw [List.getElem_drop] at this
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact htr (i + 1 + j) hjlen e hget (by omega) hjne
  obtain ⟨e', he', hes, her⟩ :=
    pruneWalk_held_rank_ge (ps.drop (i + 1)) h B [] acc' hne hB (by simp) hback
  refine ⟨e', ?_, hes, her⟩
  change e' ∈ (pruneWalk ps none [] (⟨[], [], []⟩ : PruneWalkResult Q)).sliceRev.reverse
  rw [hwalk', List.mem_reverse]
  exact he'

namespace MComponent

lemma stepSplit_two_mul (c : MComponent Q poolSize) (j : Fin c.arity) :
    c.stepSplit ⟨2 * (j : ℕ), by omega⟩ = (j, (0 : Fin 2)) := by
  simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat]

lemma stepSplit_two_mul_add_one (c : MComponent Q poolSize) (j : Fin c.arity) :
    c.stepSplit ⟨2 * (j : ℕ) + 1, by omega⟩ = (j, (1 : Fin 2)) := by
  have hdiv : (2 * (j : ℕ) + 1) / 2 = (j : ℕ) := by
    rw [Nat.mul_add_div (by norm_num) (j : ℕ) 1]
    simp
  have hmod : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
  apply Prod.ext
  · apply Fin.ext
    simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat, hdiv]
  · apply Fin.ext
    simp [MComponent.stepSplit, finProdFinEquiv, Fin.divNat, Fin.modNat, hmod]

end MComponent

lemma step_entry_even (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) :
    (c.step nba x off poolSize' h).toPreSlice[2 * (j : ℕ)]'(by
      simp only [MComponent.toPreSlice_length, MComponent.step]; omega)
      = (⟨c.leftChild nba j x, poolSize + off + (j : ℕ)⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  simp only [MComponent.step, MComponent.stepSet, MComponent.stepRank,
    MComponent.stepSplit_two_mul, Fin.val_zero, ite_true]

lemma step_entry_odd (nba : NA.Buchi Q Symbol) (c : MComponent Q poolSize)
    (x : Symbol) (off poolSize' : ℕ) (h : poolSize + off + c.arity ≤ poolSize')
    (j : Fin c.arity) :
    (c.step nba x off poolSize' h).toPreSlice[2 * (j : ℕ) + 1]'(by
      simp only [MComponent.toPreSlice_length, MComponent.step]; omega)
      = (⟨c.rightChild nba j x, (c.rank j).val⟩ : PreEntry Q) := by
  rw [toPreSlice_getElem]
  simp [MComponent.step, MComponent.stepSet, MComponent.stepRank,
    MComponent.stepSplit_two_mul_add_one]

end LeanNbadet.Determinize
