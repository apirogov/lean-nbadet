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

/-- Relocation preserves global rank-set disjointness of stepped tuples. -/
lemma relocCompFam_rank_disjoint (p : PluginFamily Q Symbol σ) (nba : NA.Buchi Q Symbol)
    (s : RawState Q σ) (x : Symbol)
    (hdisj : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.stepCompFam p nba x i).rankSet
        (s.stepCompFam p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompFam p nba x i).rankSet
        (s.relocCompFam p nba x j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hi := (p.component.ruleOf i).relocateStore_rank_old_or_fresh
    (s.stepCompFam p nba x i) (s.WiFam p nba x i) (s.SnewFam p nba x i)
    (s.stepStoreFam p nba x) (s.stepPool + i.val) (s.stepPool + σ.m)
    (by have := i.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) a
  have hj := (p.component.ruleOf j).relocateStore_rank_old_or_fresh
    (s.stepCompFam p nba x j) (s.WiFam p nba x j) (s.SnewFam p nba x j)
    (s.stepStoreFam p nba x) (s.stepPool + j.val) (s.stepPool + σ.m)
    (by have := j.isLt; omega) (by omega) (by omega)
    (by
      rw [RawState.SnewFam]
      exact Set.disjoint_left.mpr (fun q hq hq' => hq.2 hq')) b
  have hi' : ((s.relocCompFam p nba x i).rank a).val ∈
      Set.range (fun k : Fin (s.stepCompFam p nba x i).arity =>
        ((s.stepCompFam p nba x i).rank k).val) ∨
        ((s.relocCompFam p nba x i).rank a).val = s.stepPool + i.val := by
    simpa [RawState.relocCompFam, RawState.relocCompStoreFam] using hi
  have hj' : ((s.relocCompFam p nba x j).rank b).val ∈
      Set.range (fun k : Fin (s.stepCompFam p nba x j).arity =>
        ((s.stepCompFam p nba x j).rank k).val) ∨
        ((s.relocCompFam p nba x j).rank b).val = s.stepPool + j.val := by
    simpa [RawState.relocCompFam, RawState.relocCompStoreFam] using hj
  rw [show ((s.relocCompFam p nba x i).rank a).val = (r : ℕ) from congrArg Fin.val ha] at hi'
  rw [show ((s.relocCompFam p nba x j).rank b).val = (r : ℕ) from congrArg Fin.val hb] at hj'
  rcases hi' with hi_old | hi_fresh
  · rcases hj' with hj_old | hj_fresh
    · obtain ⟨a', ha'⟩ := hi_old
      obtain ⟨b', hb'⟩ := hj_old
      have heq : (s.stepCompFam p nba x i).rank a' =
          (s.stepCompFam p nba x j).rank b' := Fin.ext (ha'.trans hb'.symm)
      exact (Set.disjoint_left.mp (hdisj i j hij) ⟨a', rfl⟩) ⟨b', heq.symm⟩
    · have hlt : (r : ℕ) < s.stepPool := by
        obtain ⟨a', ha'⟩ := hi_old
        rw [← ha']
        exact (s.stepCompFam p nba x i).rank a' |>.isLt
      omega
  · rcases hj' with hj_old | hj_fresh
    · have hlt : (r : ℕ) < s.stepPool := by
        obtain ⟨b', hb'⟩ := hj_old
        rw [← hb']
        exact (s.stepCompFam p nba x j).rank b' |>.isLt
      omega
    · have hvals : s.stepPool + i.val = s.stepPool + j.val := by omega
      exact hij (Fin.ext (by omega))

/-- A family merged rank comes from the relocated component's rank set. -/
lemma mergedFam_rank_mem_reloc [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (s.mergedFam p nba x dec σs i).length) :
    ∃ k : Fin ((s.relocCompFam p nba x i).arity),
      ((s.relocCompFam p nba x i).rank k).val
        = ((s.mergedFam p nba x dec σs i).get j).r := by
  have hm1 : ((s.mergedFam p nba x dec σs i).get j).r
      ∈ (s.pruneCompFam p nba x dec i).slice.map (·.r) :=
    RawState.mergedRanksSubsetFam s p nba x dec σs i _
      (List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩)
  have hm2 : ((s.mergedFam p nba x dec σs i).get j).r
      ∈ ((s.relocCompFam p nba x i).toPreSlice.map (·.r)) :=
    prune_slice_ranks_subset _ (dec := dec) _ hm1
  rw [List.mem_map] at hm2
  obtain ⟨e, he, her⟩ := hm2
  rw [MComponent.toPreSlice, List.mem_ofFn] at he
  obtain ⟨k, rfl⟩ := he
  exact ⟨k, her⟩

/-- Final reranking preserves rank-set disjointness. -/
lemma finalCompCFam_rank_disjoint [Fintype Q] (p : PluginFamily Q Symbol σ)
    (nba : NA.Buchi Q Symbol) (s : RawState Q σ) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (hreloc : ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.relocCompFam p nba x i).rankSet
        (s.relocCompFam p nba x j).rankSet) :
    ∀ i j : Fin σ.m, i ≠ j →
      Disjoint (s.finalCompCFam p nba x dec σs i).rankSet
        (s.finalCompCFam p nba x dec σs j).rankSet := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro r hri hrj
  simp only [MComponent.rankSet, Set.mem_range] at hri hrj
  obtain ⟨a, ha⟩ := hri
  obtain ⟨b, hb⟩ := hrj
  have hma := RawState.memAllRanksGetFam s p nba x dec σs i a
  have hmb := RawState.memAllRanksGetFam s p nba x dec σs j b
  have hval : rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get a).r
      = rankShift (s.allRanksFam p nba x dec σs)
        ((s.mergedFam p nba x dec σs j).get b).r := by
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    exact h1.trans h2.symm
  have hraw := rankShift_inj_of_mem hma hmb hval
  obtain ⟨ka, hka⟩ := mergedFam_rank_mem_reloc p nba s x dec σs i a
  obtain ⟨kb, hkb⟩ := mergedFam_rank_mem_reloc p nba s x dec σs j b
  have heq : (s.relocCompFam p nba x i).rank ka
      = (s.relocCompFam p nba x j).rank kb := Fin.ext (hka.trans (hraw.trans hkb.symm))
  exact (Set.disjoint_left.mp (hreloc i j hij) ⟨ka, rfl⟩) ⟨kb, heq.symm⟩

end LeanNbadet.Determinize
