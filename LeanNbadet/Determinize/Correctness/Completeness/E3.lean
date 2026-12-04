/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Correctness.Completeness.E2Transition
public import LeanNbadet.Determinize.Correctness.Completeness.E3σ

/-!
# Completeness E3 — identity-merge compatibility layer

The base pipeline is the identity-merge instance of the σ-general pipeline.
This file keeps the base-only `green_lt_poolSize` bound, converts a base
`Regime` to the identity-merge `Regimeσ`, and derives the base
`exists_accepting_run` from the σ-general finale in `E3σ`.
-/

@[expose] public section

open Set Cslib Automata Filter ωAcceptor

namespace LeanNbadet.Determinize.Completeness

open LeanNbadet.Determinize.Exec
open LeanNbadet.Determinize.Soundness
open LeanNbadet.Determinize.Packaging

variable {Q Symbol : Type*}

attribute [local instance] Classical.propDecidable

/-- **Green ranks are below the pool size** (a fresh left-child rank is never
    green): with the D6 *distinct* fresh ranks, the rank `poolSize + p` occurs
    only at position `2p`; a consolidation absorbing it would also absorb the
    adjacent right child (rank `< poolSize`), lowering the minimum. -/
lemma green_lt_poolSize [Fintype Q] (nba : NA.Buchi Q Symbol) {poolSize : ℕ}
    (c : Component Q poolSize) (x : Symbol) {r : ℕ}
    (hr : r ∈ (prune (step nba c x)).green) : r < poolSize := by
  by_contra hcon
  push Not at hcon
  -- step ranks are pairwise distinct
  have huniq : ∀ (a b : ℕ) (ha : a < (step nba c x).length) (hb : b < (step nba c x).length),
      ((step nba c x)[a]'ha).r = ((step nba c x)[b]'hb).r → a = b := by
    intro a b ha hb hab
    have hpair := List.pairwise_iff_getElem.mp
      (show ((step nba c x).map (·.r)).Pairwise (· ≠ ·) from step_ranks_nodup_gen nba c x)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair a b (by rw [List.length_map]; exact ha) (by rw [List.length_map]; exact hb)
        hlt (by rw [List.getElem_map, List.getElem_map]; exact hab)
    · exact hpair b a (by rw [List.length_map]; exact hb) (by rw [List.length_map]; exact ha)
        hgt (by rw [List.getElem_map, List.getElem_map]; exact hab.symm)
  obtain ⟨hr_slice, hr_empty⟩ := (green_iff_in_slice_and_ranksAtEmpty (step nba c x) r).mp hr
  -- an EMPTY step entry of rank r
  obtain ⟨e₀, he₀, her₀, hne₀⟩ := exists_empty_of_mem_ranksAtEmpty (step nba c x) hr_empty
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he₀
  have hrj : ((step nba c x)[j]'hj).r = r := by rw [hje]; exact her₀
  have hne_j : ¬ ((step nba c x)[j]'hj).s.Nonempty := by rw [hje]; exact hne₀
  -- `r ≥ poolSize` forces the empty entry to be a left child with r = poolSize + p
  obtain ⟨p, hp_shape⟩ : ∃ p : Fin c.arity,
      ((step nba c x)[j]'hj) = (⟨leftChild nba c p x, poolSize + (p : ℕ)⟩ : PreEntry Q) := by
    rcases step_entry_shape nba c x ((step nba c x)[j]'hj) (List.getElem_mem hj) with
      h | ⟨q, hq⟩
    · exact h
    · exfalso
      have hrq : ((step nba c x)[j]'hj).r = (c.rank q : ℕ) := by rw [hq]
      have := (c.rank q).isLt
      omega
  have hjp : j = 2 * (p : ℕ) := by
    have h2p : 2 * (p : ℕ) < (step nba c x).length := by
      rw [step_length]
      have := p.isLt
      omega
    have hentry := step_entry_leftChild nba c x p h2p
    exact huniq j (2 * (p : ℕ)) hj h2p (by rw [hp_shape, hentry])
  -- a pruned-slice entry of rank r and its nonempty source
  obtain ⟨e, he, her⟩ := List.mem_map.mp hr_slice
  obtain ⟨u, hu, hue⟩ := List.mem_iff_getElem.mp he
  have hu_r : ((prune (step nba c x)).slice[u]'hu).r = r := by rw [hue]; exact her
  have hu_rg : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r = r := by
    rw [List.get_eq_getElem]; exact hu_r
  obtain ⟨i, hi, hne_i, hsets, hcount⟩ := slice_source_count (step nba c x) u hu
  -- emission rank ≤ source rank
  have hem_le : ((prune (step nba c x)).slice[u]'hu).r ≤ ((step nba c x)[i]'hi).r := by
    obtain ⟨e', he', he's, he'r⟩ := nonempty_entry_survives_prune_rank_le (step nba c x)
      ((step nba c x).get ⟨i, hi⟩) (List.get_mem _ _) hne_i
    obtain ⟨u', hu', hue'⟩ := List.mem_iff_getElem.mp he'
    have hseteq : ((prune (step nba c x)).slice[u']'hu').s
        = ((prune (step nba c x)).slice[u]'hu).s := by
      rw [hue', he's]
      simpa only [List.get_eq_getElem] using hsets
    have huu' : u' = u :=
      prune_slice_set_injective (step nba c x) (step_pairwise_disjoint nba c x) u' u hu' hu hseteq
    have hfin : (⟨u', hu'⟩ : Fin (prune (step nba c x)).slice.length) = ⟨u, hu⟩ :=
      Fin.ext huu'
    have h1 : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r = e'.r := by
      rw [← hfin]
      exact congrArg PreEntry.r hue'
    change ((prune (step nba c x)).slice.get ⟨u, hu⟩).r ≤ ((step nba c x)[i]'hi).r
    exact h1.symm ▸ he'r
  -- the span analysis
  have hspan := slice_rank_source_span (step nba c x) (step_pairwise_disjoint nba c x)
    i hi hne_i u hu hcount hsets.symm
  rcases hspan with h | ⟨j', hj', hij', hj'emp, hj'r, hbetween⟩
  · have hsrc : ((step nba c x)[i]'hi).r = r := by
      have h1 : ((prune (step nba c x)).slice.get ⟨u, hu⟩).r
          = ((step nba c x).get ⟨i, hi⟩).r := h
      rw [List.get_eq_getElem] at h1
      exact h1.symm.trans hu_r
    have hij : i = j := huniq i j hi hj (hsrc.trans hrj.symm)
    subst hij
    exact hne_j hne_i
  · have hj'j : j' = j := huniq j' j hj' hj ((hj'r.trans hu_rg).trans hrj.symm)
    have hsrc_ge : poolSize + (p : ℕ) ≤ ((step nba c x)[i]'hi).r := by
      have h1 := hem_le
      have h3 : poolSize + (p : ℕ) = r := by
        rw [hp_shape] at hrj
        exact hrj
      omega
    obtain ⟨q, hq_shape⟩ : ∃ q : Fin c.arity,
        ((step nba c x)[i]'hi) = (⟨leftChild nba c q x, poolSize + (q : ℕ)⟩ : PreEntry Q) := by
      rcases step_entry_shape nba c x ((step nba c x)[i]'hi) (List.getElem_mem hi) with
        h | ⟨q, hq⟩
      · exact h
      · exfalso
        have hrq : ((step nba c x)[i]'hi).r = (c.rank q : ℕ) := by rw [hq]
        have := (c.rank q).isLt
        omega
    have hq_ge : (p : ℕ) ≤ (q : ℕ) := by
      have h1 : ((step nba c x)[i]'hi).r = poolSize + (q : ℕ) := by rw [hq_shape]
      omega
    have hi2q : i = 2 * (q : ℕ) := by
      have h2q : 2 * (q : ℕ) < (step nba c x).length := by
        rw [step_length]
        have := q.isLt
        omega
      have hentry := step_entry_leftChild nba c x q h2q
      exact huniq i (2 * (q : ℕ)) hi h2q (by rw [hq_shape, hentry])
    omega


/-- Regard a base-pipeline regime as the identity-merge σ-regime. -/
theorem Regime.toRegimeσ [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) :
    Regimeσ nba (identityMergeStrategy Q) hne htotal w k i₀ where
  hi₀ := R.hi₀
  hlt i hi := by
    simpa only [pipeSeq, pipeSeqσ] using R.hlt i hi
  hk_card := R.hk_card
  hno_small i hi r hr := by
    simpa only [pipeSeq, pipeSeqσ] using R.hno_small i hi r hr
  hk_nred i hi := by
    simpa only [pipeSeq, pipeSeqσ] using R.hk_nred i hi
  hgreen := by
    simpa only [pipeSeq, pipeSeqσ] using R.hgreen

/-- **The checkpoint-DAG König construction** (thesis det:1916–1951): with the
    `goodpieces` checkpoint times, König's lemma over the run segments yields
    an accepting run of the NBA.  This is the identity-merge instance of the
    σ-general construction `exists_accepting_runσ`. -/
theorem exists_accepting_run [Fintype Q] (nba : NA.Buchi Q Symbol)
    (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (w : Cslib.ωSequence Symbol) {k i₀ : ℕ}
    (R : Regime nba hne htotal w k i₀) :
    ∃ ss : Cslib.ωSequence Q, nba.Run w ss ∧ ∃ᶠ n in atTop, ss n ∈ nba.accept :=
  exists_accepting_runσ nba (identityMergeStrategy Q) hne htotal w
    (R.toRegimeσ nba hne htotal w)


end LeanNbadet.Determinize.Completeness
