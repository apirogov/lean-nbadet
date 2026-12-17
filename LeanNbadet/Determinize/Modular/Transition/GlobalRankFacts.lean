/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition.Core

/-!
# Global rank facts for the modular transition

Order reflection, density, monotonicity, and duplicate-freeness facts for the
global dense rank pool `allRanks` used by the modular transition analysis.
-/

@[expose] public section

namespace LeanNbadet.Determinize

section GlobalRankFacts

open Set Cslib Automata
open MacroState Filter

attribute [local instance] Classical.propDecidable

variable {Q Symbol : Type*} {σ : ModularSetup Q} [Fintype Q]

/-- **`rankShift` reflects order on present ranks.**  For `r, r'` in `ranks`,
    the shifted indices compare exactly as the raw ranks do. -/
lemma rankShift_lt_iff_of_mem {ranks : List ℕ} {r r' : ℕ}
    (hr : r ∈ ranks) (hr' : r' ∈ ranks) :
    rankShift ranks r < rankShift ranks r' ↔ r < r' := by
  constructor
  · intro h
    by_contra hnot
    rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
    · exact absurd h (not_lt.mpr (le_of_lt (rankShift_lt_of_lt_of_mem hr' hlt)))
    · subst heq; exact absurd h (lt_irrefl _)
  · intro h
    exact rankShift_lt_of_lt_of_mem hr h

/-- **`finalComp`'s ranks compare as the merged slices' raw ranks.**  On the
    global-dense ranking `rankShift (allRanks …)`, the rank of entry `j` is
    below that of entry `k` iff the underlying merged rank is. -/
lemma finalComp_rank_lt_iff (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) {j k : Fin (finalComp nba s x dec σs i).arity} :
    (finalComp nba s x dec σs i).rank j < (finalComp nba s x dec σs i).rank k ↔
      ((mergedSlices nba s x dec σs i).get j).r
        < ((mergedSlices nba s x dec σs i).get k).r := by
  have hj := mem_allRanks_get nba s x dec σs i j
  have hk := mem_allRanks_get nba s x dec σs i k
  constructor
  · intro h
    rw [Fin.lt_def, finalComp_rank_val, finalComp_rank_val] at h
    exact (rankShift_lt_iff_of_mem hj hk).mp h
  · intro h
    rw [Fin.lt_def, finalComp_rank_val, finalComp_rank_val]
    exact (rankShift_lt_iff_of_mem hj hk).mpr h
namespace MacroState

end MacroState
/-- A `Nodup` list has at most `r` elements below `r` (`Fin r` injection). -/
lemma length_filter_lt_le {l : List ℕ} (hnod : l.Nodup) (r : ℕ) :
    (l.filter (fun x => decide (x < r))).length ≤ r := by
  let f := l.filter (fun x => decide (x < r))
  have hf_nod : f.Nodup := List.filter_sublist.nodup hnod
  have hinj : Function.Injective
      (fun i : Fin f.length =>
        (⟨f[i], by
          exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2⟩ : Fin r)) := by
    intro i j hij
    have hval : f[i] = f[j] := congrArg Fin.val hij
    exact Fin.ext ((hf_nod.getElem_inj).mp hval)
  have h := Fintype.card_le_of_injective
    (fun i : Fin f.length =>
      (⟨f[i], of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2⟩ : Fin r)) hinj
  simpa [Fintype.card_fin] using h


/-- **`rankShift` never exceeds the raw rank** on a `Nodup` list (the key
    inequality for `hψ_rank`: a dense rank bounds the count of smaller ranks). -/
lemma rankShift_le_self_of_nodup {ranks : List ℕ} (hnod : ranks.Nodup) (r : ℕ) :
    rankShift ranks r ≤ r := by
  unfold rankShift
  exact length_filter_lt_le hnod r

/-- **`allRanks` is duplicate-free.** -/
lemma allRanks_nodup (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) :
    (allRanks nba s x dec σs).Nodup := by
  rw [allRanks, List.nodup_flatten]
  constructor
  · intro l hl
    rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact mergedSlices_ranks_nodup nba s x dec σs i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < σ.m := by simpa using hi
    have hj' : j < σ.m := by simpa using hj
    obtain ⟨ii, rfl⟩ : ∃ ii : Fin σ.m, (ii : ℕ) = i := ⟨⟨i, hi'⟩, rfl⟩
    obtain ⟨jj, rfl⟩ : ∃ jj : Fin σ.m, (jj : ℕ) = j := ⟨⟨j, hj'⟩, rfl⟩
    rw [List.disjoint_left]
    intro r hr_i hr_j
    -- `hr_i : r ∈ (mergedSlices ii).map r`
    have hri : r ∈ ((mergedSlices nba s x dec σs ii).map (·.r)) := by
      simpa only [List.getElem_ofFn] using hr_i
    have hrj : r ∈ ((mergedSlices nba s x dec σs jj).map (·.r)) := by
      simpa only [List.getElem_ofFn] using hr_j
    obtain ⟨ei, hei, heri⟩ := List.mem_map.mp hri
    obtain ⟨ki, hki, hkieq⟩ := List.mem_iff_getElem.mp hei
    obtain ⟨pi, hpi⟩ := merged_rank_mem_reloc nba s x dec σs ii ⟨ki, hki⟩
    obtain ⟨ej, hej, herj⟩ := List.mem_map.mp hrj
    obtain ⟨kj, hkj, hkjeq⟩ := List.mem_iff_getElem.mp hej
    obtain ⟨pj, hpj⟩ := merged_rank_mem_reloc nba s x dec σs jj ⟨kj, hkj⟩
    have hrank_i : (((mReloc nba s x).comps ii).rank pi).val = r := by
      rw [hpi, List.get_eq_getElem, hkieq]; exact heri
    have hrank_j : (((mReloc nba s x).comps jj).rank pj).val = r := by
      rw [hpj, List.get_eq_getElem, hkjeq]; exact herj
    have hne : ii ≠ jj := fun h => by rw [h] at hij; exact lt_irrefl _ hij
    have heq : ((mReloc nba s x).comps ii).rank pi = ((mReloc nba s x).comps jj).rank pj :=
      Fin.ext (hrank_i.trans hrank_j.symm)
    exact (Set.disjoint_left.mp ((mReloc nba s x).rank_disjoint ii jj hne)
      ⟨pi, heq⟩ ⟨pj, rfl⟩)


/-- **A global rank shifted by `allRanks` never exceeds its raw value** (the
    global pool is duplicate-free, so fewer than `r` ranks lie below `r`).  This
    is the core inequality behind `hψ_rank`. -/
lemma rankShift_allRanks_le (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (r : ℕ) :
    rankShift (allRanks nba s x dec σs) r ≤ r :=
  rankShift_le_self_of_nodup (allRanks_nodup nba s x dec σs) r
/-- **Density fixes a global rank:** if every `v < r` is a present rank and the
    pool is duplicate-free, then `rankShift (allRanks) r = r` (used for the
    `≥ k` seam cases: a group rank `≥ k` stays `≥ k` after the global rerank). -/
lemma rankShift_allRanks_eq_of_density (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {r : ℕ}
    (hdense : ∀ v : ℕ, v < r → v ∈ allRanks nba s x dec σs) :
    rankShift (allRanks nba s x dec σs) r = r :=
  rankShift_eq_of_density hdense (allRanks_nodup nba s x dec σs)

omit [Fintype Q] in
/-- **`rankShift` is monotone in the raw rank.** -/
lemma rankShift_mono {ranks : List ℕ} {a b : ℕ} (hab : a ≤ b) :
    rankShift ranks a ≤ rankShift ranks b := by
  unfold rankShift
  exact filter_length_mono (fun x hx => by
    rw [decide_eq_true_eq] at hx ⊢; omega) ranks

/-- **Density lower bound:** if all ranks `< k` are present and `k ≤ x`, then
    `k ≤ rankShift (allRanks) x` (used by the seam `≥ k` cases). -/
lemma rankShift_allRanks_ge_of_ge (nba : NA.Buchi Q Symbol) {σ : ModularSetup Q}
    (s : MacroState Q σ) (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) {k xv : ℕ}
    (hdense : ∀ v : ℕ, v < k → v ∈ allRanks nba s x dec σs) (hx : k ≤ xv) :
    k ≤ rankShift (allRanks nba s x dec σs) xv := by
  have hk : rankShift (allRanks nba s x dec σs) k = k :=
    rankShift_allRanks_eq_of_density nba s x dec σs hdense
  have hmono : rankShift (allRanks nba s x dec σs) k
      ≤ rankShift (allRanks nba s x dec σs) xv := rankShift_mono hx
  omega

end GlobalRankFacts

end LeanNbadet.Determinize
