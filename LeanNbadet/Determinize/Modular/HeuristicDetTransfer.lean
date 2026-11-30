/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicBreakpointTransfer

/-!
# Deterministic-tuple transfer for the heuristic family

Rank bounds and nonemptiness propagation for the completeness transfer of
deterministic-SCC tuples (`deterministicComponentRule`), together with the
rule-generic rank bound used by both the deterministic and the accepting
breakpoint transfers.
-/

@[expose] public section

namespace LeanNbadet.Determinize
open Set Cslib Automata Filter
variable {Q Symbol : Type*}

set_option maxHeartbeats 8000000 in
-- Large merge/rank terms.
/-- **A pruned-slice entry of rank `R` yields a final component rank at most
`R`** (rule-generic): its merge group has rank at most `R`, and normalization
only decreases ranks. -/
lemma heuristicFinalCompExistsRankLeOfSliceEntry [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {R : ℕ} {e : PreEntry Q}
    (he : e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice)
    (her : e.r = R) :
    ∃ K ≤ R, ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val = K := by
  classical
  let p := heuristicFamily nba
  have hm : 0 < (s.pruneCompFam p nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  let σm := σs.choose (s.pruneCompFam p nba x dec i).slice
    (s.mKFam p nba x dec) (s.greenFam p nba x dec) hm
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let kSlot : Fin (s.pruneCompFam p nba x dec i).slice.length := ⟨sl, hsl_idx⟩
  let g : Fin (σm.grpMax + 1) :=
    ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩
  have har : (s.mergedFam p nba x dec σs i).length = σm.grpMax + 1 :=
    finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  let j : Fin (s.mergedFam p nba x dec σs i).length :=
    ⟨g.val, by rw [har]; exact g.isLt⟩
  have hmr := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm j g.isLt
  have hslot : ((s.pruneCompFam p nba x dec i).slice[kSlot]'kSlot.isLt).r = R := by
    change ((s.pruneCompFam p nba x dec i).slice[sl]'hsl_idx).r = R
    rw [hsl_eq, her]
  have hle : (mergedEntry (s.pruneCompFam p nba x dec i).slice σm g).r ≤ R := by
    have h := mergedEntry_rank_le_of_grp' σm kSlot g rfl
    rw [hslot] at h
    exact h
  refine ⟨rankShift (s.allRanksFam p nba x dec σs)
      ((s.mergedFam p nba x dec σs i).get j).r, ?_, ⟨j, rfl⟩⟩
  calc rankShift (s.allRanksFam p nba x dec σs)
        ((s.mergedFam p nba x dec σs i).get j).r
      ≤ ((s.mergedFam p nba x dec σs i).get j).r :=
        rankShift_le_self_of_nodup (RawState.allRanksFam_nodup p nba s x dec σs) _
    _ = (mergedEntry (s.pruneCompFam p nba x dec i).slice σm g).r := by
        have hge : (⟨(j : ℕ), g.isLt⟩ : Fin (σm.grpMax + 1)) = g := Fin.ext rfl
        exact hmr.trans (by rw [hge])
    _ ≤ R := hle


set_option maxHeartbeats 16000000 in
-- Large run/rank terms.
/-- **Nonemptiness propagation with a bounded rank (rule-generic).**  If at
time `N` the tuple has a component rank `K ≤ r`, and from `N` on the priority
is at least `2 * (r + 1)` and `r` is never red, then at every later time the
tuple has a component rank at most `r` (in particular its track set is
nonempty). -/
lemma heuristicCompsRankLeFrom [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (r N : ℕ)
    (hT' : ∀ n ≥ N,
      2 * (r + 1) ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec
      ∧ r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red)
    (hbase : ∃ K ≤ r, ∃ p : Fin ((heuristicRun nba dec σs w N).comps i).arity,
      (((heuristicRun nba dec σs w N).comps i).rank p).val = K) :
    ∀ n ≥ N, ∃ K ≤ r, ∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = K := by
  classical
  have hexAll : ∀ d, ∃ K ≤ r, ∃ p : Fin ((heuristicRun nba dec σs w (N + d)).comps i).arity,
      (((heuristicRun nba dec σs w (N + d)).comps i).rank p).val = K := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d hd =>
      have hd' := hd
      obtain ⟨K, hKle, p, hp⟩ := hd'
      have hstep := hT' (N + d) (by omega)
      have hnred : K ∉ ((heuristicRun nba dec σs w (N + d)).pruneCompFam
          (heuristicFamily nba) nba (w (N + d)) dec i).red := by
        intro hred
        have hev : K ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
            ((heuristicRun nba dec σs w (N + d)).pruneCompFam
              (heuristicFamily nba) nba (w (N + d)) dec i)).2 := by
          rwa [heuristicSignalRedEq nba i]
        have hmk_le := heuristicMKLeOfTupleEvent nba _ (w (N + d)) dec i (Or.inr hev)
        by_cases hKr : K = r
        · exact hstep.2 (hKr ▸ hred)
        · have hlt : (heuristicRun nba dec σs w (N + d)).mKFam
              (heuristicFamily nba) nba (w (N + d)) dec < r := by omega
          have hprio_lt := heuristicPrioLtOfMKLt nba _ (w (N + d)) dec hlt
          have hge := hstep.1
          omega
      have hreloc := heuristicCompRankMemReloc nba _ (w (N + d)) i p
      rw [hp] at hreloc
      have hslice := heuristicNotRedMemSliceOfRank nba _ (w (N + d)) dec i hreloc hnred
      obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
      obtain ⟨K', hK'le, p', hp'⟩ :=
        heuristicFinalCompExistsRankLeOfSliceEntry nba _ (w (N + d)) dec σs i he her
      refine ⟨K', by omega, ?_⟩
      rw [show N + (d + 1) = (N + d) + 1 from by omega, heuristicRun_succ]
      exact ⟨p', hp'⟩
  intro n hn
  have hsum : N + (n - N) = n := by omega
  rw [← hsum]
  exact hexAll (n - N)

set_option maxHeartbeats 8000000 in
-- Large deterministic-signal terms.
/-- **Green slice entry for the deterministic rule:** a green rank of a
deterministic tuple has a nonempty pruned-slice entry of that rank containing
an accepting state. -/
lemma heuristicDetExistsSliceEntryOfGreen [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    {r : ℕ}
    (hg : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    ∃ e ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice,
      e.r = r ∧ ∃ q ∈ e.s, q ∈ nba.accept := by
  rw [hdet, deterministicComponentRule] at hg
  simpa only [Set.mem_ofPred_eq] using hg

set_option maxHeartbeats 16000000 in
-- Large run/green terms.
/-- **A deterministic green step yields a bounded next rank and an accepting
tracked state.** -/
lemma heuristicDetGreenNext [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (n : ℕ) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    {r : ℕ}
    (hg : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i)).1) :
    (∃ K ≤ r, ∃ p : Fin ((heuristicRun nba dec σs w (n + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n + 1)).comps i).rank p).val = K)
    ∧ ∃ q ∈ ((heuristicRun nba dec σs w (n + 1)).comps i).Qt, q ∈ nba.accept := by
  obtain ⟨e, he, her, q, hq, hqacc⟩ :=
    heuristicDetExistsSliceEntryOfGreen nba _ (w n) dec i hdet hg
  have hrank := heuristicFinalCompExistsRankLeOfSliceEntry nba _ (w n) dec σs i he her
  obtain ⟨K, hKle, p, hp⟩ := hrank
  have hqreloc := heuristicPruneEntryMemRelocQt nba _ (w n) dec i he hq
  have hqfinal := RawState.relocCompFam_Qt_subset_finalCompCFam
    (heuristicFamily nba) nba _ (w n) dec σs i hqreloc
  exact ⟨⟨K, hKle, p, hp⟩, ⟨q, hqfinal, hqacc⟩⟩


end LeanNbadet.Determinize
