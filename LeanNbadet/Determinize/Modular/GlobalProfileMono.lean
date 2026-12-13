/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.Transition
public import LeanNbadet.Determinize.Modular.RankProfile
public import LeanNbadet.Determinize.Modular.TerminalRegime

/-!
# Global-dense profile monotonicity (M5 Layer 3, soundness)

The modular soundness analysis uses the **global** rank order
(`finalComp.rank = rankShift (allRanks …)`, a total order over all tuples).
This module ports the base profile engine (`Correctness/Soundness/ProfileMono`)
to that scale.  The first bricks collect the rank-order facts of
`rankShift (allRanks)` and `finalComp`.

Thesis references: `opt:250–251` (global rank order), `det:1444–1532` (the
`lem:nba_to_dpa` step analysis).
-/

@[expose] public section

namespace LeanNbadet.Determinize

open Set Cslib Automata
open LeanNbadet.Determinize.Soundness MacroState Filter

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

omit [Fintype Q] in
/-- **Global-dense `profileAtGlobal` stabilizes:** given per-step `profileLEk k`
    monotonicity of the global profile from `M` on, its `k`-cut is eventually
    constant (generic `profile_stabilizes` + `profileAtGlobal_hbounded`).  This
    is the global Step 2; it consumes the global Step 1 conclusion. -/
lemma profileAtGlobal_stabilizes (nba : NA.Buchi Q Symbol) (σ : ModularSetup Q)
    [Fintype Q] (σs : MergeStrategy Q) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (w : ωSequence Symbol) (u : ℕ → Q) (i : Fin σ.m)
    (hstart : u 0 ∈ nba.start) (hrun : ∀ n, nba.Tr (u n) (w n) (u (n + 1)))
    (hprt : ∀ n, u n ∈ σ.prt i) (k M : ℕ)
    (hstep : ∀ n, M ≤ n →
      profileLEk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1))
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)) :
    ∃ i₀, ∀ n ≥ i₀,
      profileEqk k (profileAtGlobal nba σ σs dec w u i hstart hrun hprt n)
        (profileAtGlobal nba σ σs dec w u i hstart hrun hprt (n + 1)) := by
  obtain ⟨bound, hbounded⟩ :=
    profileAtGlobal_hbounded nba σ σs dec w u i hstart hrun hprt k
  exact profile_stabilizes_of_eventually
    (fun n => profileAtGlobal nba σ σs dec w u i hstart hrun hprt n) k M bound
    (fun n hn => hstep n hn) hbounded


/-- **`finalComp`'s ranks are below the global pool size** (`rankShift` image
    length). -/
lemma finalComp_rank_lt_pool (nba : NA.Buchi Q Symbol) (s : MacroState Q σ)
    (x : Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin σ.m) (j : Fin (finalComp nba s x dec σs i).arity) :
    ((finalComp nba s x dec σs i).rank j).val < mPool nba s x dec σs := by
  rw [finalComp_rank_val]
  exact rankShift_lt_length (mem_allRanks_get nba s x dec σs i j)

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

/-- `hpsi` re-typed at `hcomp.arity`. -/
noncomputable def hpsiH {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (j : Fin c.arity) :
    Fin (hcomp nba c x σ).arity :=
  ⟨(hpsi nba c x σ k hdom j).val, by
    rw [hcomp_arity_eq]
    exact (hpsi nba c x σ k hdom j).isLt⟩

@[simp] lemma hpsiH_val {poolSize : ℕ} (nba : NA.Buchi Q Symbol)
    (c : Component Q poolSize) (x : Symbol) {t : ℕ}
    (σ : MergeSpec (prune (step nba c x)).slice t)
    (k : ℕ) (hdom : k ≤ (prune (step nba c x)).domRank) (j : Fin c.arity) :
    (hpsiH nba c x σ k hdom j).val = (hpsi nba c x σ k hdom j).val := rfl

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

end LeanNbadet.Determinize
