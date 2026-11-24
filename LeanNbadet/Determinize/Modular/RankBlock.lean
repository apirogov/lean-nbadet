/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.PluginFamily

/-!
# Rank blocks

A tuple's ranks occupy a reserved half-open interval of the shared rank pool.
These predicates are the decomposed rank-disjointness interface: step ranks
either inherit an old block rank or use a fresh rank from the tuple's reserved
step block, and relocation only preserves old ranks or appends the tuple's
fresh `stepPool + i` rank.
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata

variable {Q Symbol : Type*} {poolSize : ℕ}

/-- The step transition preserves global rank-set disjointness. -/
lemma stepCompFam_rank_disjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.comps i).rankSet (s.comps j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompFam p nba x i).rankSet
        (s.stepCompFam p nba x j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have bound_i : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have bound_j : s.poolSize + s.offset j + (s.comps j).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound j
  have hi := (p.component.ruleOf i).step_rank_old_or_fresh nba (s.comps i) x
    (s.offset i) s.stepPool bound_i a
  have hj := (p.component.ruleOf j).step_rank_old_or_fresh nba (s.comps j) x
    (s.offset j) s.stepPool bound_j b
  have hi' : ((s.stepCompFam p nba x i).rank a).val ∈
      Set.range (fun k : Fin (s.comps i).arity => ((s.comps i).rank k).val) ∨
        (s.poolSize + s.offset i ≤ ((s.stepCompFam p nba x i).rank a).val ∧
          ((s.stepCompFam p nba x i).rank a).val
            < s.poolSize + s.offset i + (s.comps i).arity) := by
    simpa [RawState.stepCompFam] using hi
  have hj' : ((s.stepCompFam p nba x j).rank b).val ∈
      Set.range (fun k : Fin (s.comps j).arity => ((s.comps j).rank k).val) ∨
        (s.poolSize + s.offset j ≤ ((s.stepCompFam p nba x j).rank b).val ∧
          ((s.stepCompFam p nba x j).rank b).val
            < s.poolSize + s.offset j + (s.comps j).arity) := by
    simpa [RawState.stepCompFam] using hj
  rw [show ((s.stepCompFam p nba x i).rank a).val = (r : ℕ) from congrArg Fin.val ha] at hi'
  rw [show ((s.stepCompFam p nba x j).rank b).val = (r : ℕ) from congrArg Fin.val hb] at hj'
  rcases hi' with hi_old | hi_fresh
  · rcases hj' with hj_old | hj_fresh
    · obtain ⟨a', ha'⟩ := hi_old
      obtain ⟨b', hb'⟩ := hj_old
      have heq : (s.comps i).rank a' = (s.comps j).rank b' := Fin.ext (ha'.trans hb'.symm)
      exact (Set.disjoint_left.mp (hdisj i j hij) ⟨a', rfl⟩) ⟨b', heq.symm⟩
    · have hrank_i : (r : ℕ) < s.poolSize := by
        obtain ⟨a', ha'⟩ := hi_old
        rw [← ha']
        exact (s.comps i).rank a' |>.isLt
      omega
  · rcases hj' with hj_old | hj_fresh
    · have hrank_j : (r : ℕ) < s.poolSize := by
        obtain ⟨b', hb'⟩ := hj_old
        rw [← hb']
        exact (s.comps j).rank b' |>.isLt
      omega
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hgap := rawOffsetNatOf_add_arity_le_of_lt (s.comps) hlt
        have hoffi : s.offset i = rawOffsetNatOf (s.comps) i.val (Nat.le_of_lt i.isLt) := rfl
        have hoffj : s.offset j = rawOffsetNatOf (s.comps) j.val (Nat.le_of_lt j.isLt) := rfl
        omega
      · have hgap := rawOffsetNatOf_add_arity_le_of_lt (s.comps) hgt
        have hoffi : s.offset i = rawOffsetNatOf (s.comps) i.val (Nat.le_of_lt i.isLt) := rfl
        have hoffj : s.offset j = rawOffsetNatOf (s.comps) j.val (Nat.le_of_lt j.isLt) := rfl
        omega

end LeanNbadet.Determinize
