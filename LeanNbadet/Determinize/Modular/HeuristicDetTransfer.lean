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

/-- Every state in an iterated tracked-set image lies on a run from one state of
its initial set. -/
lemma memIterImageSeqExistsSingleton (nba : NA.Buchi Q Symbol)
    (D S : Set Q) (w : ℕ → Symbol) (n : ℕ) {q : Q}
    (hq : q ∈ iterImageSeq nba D S w n) :
    ∃ s ∈ S, q ∈ iterImageSeq nba D {s} w n := by
  induction n generalizing q with
  | zero =>
      exact ⟨q, hq, by simp only [iterImageSeq, Set.mem_singleton_iff]⟩
  | succ n ih =>
      have himg : q ∈ nba.setImage (iterImageSeq nba D S w n) (w n) := hq.1
      obtain ⟨p, hp, htr⟩ := LTS.mem_setImage.mp himg
      obtain ⟨s, hs, hp'⟩ := ih hp
      refine ⟨s, hs, ?_⟩
      exact ⟨LTS.mem_setImage.mpr ⟨p, hp', htr⟩, hq.2⟩

/-- A run inside a deterministic region agrees with every finite tracked path
from the same initial state. -/
lemma eqOfMemIterImageSeqSingleton (nba : NA.Buchi Q Symbol)
    {D : Set Q} (hD : DeterministicOnIn nba D) {s : Q}
    (w : ℕ → Symbol) {u : ℕ → Q} (hu0 : u 0 = s)
    (huD : ∀ n, u n ∈ D) (hurun : ∀ n, nba.Tr (u n) (w n) (u (n + 1))) :
    ∀ (n : ℕ) {q : Q}, q ∈ iterImageSeq nba D {s} w n → u n = q := by
  intro n
  induction n with
  | zero =>
      intro q hq
      have hqs : q = s := by simpa only [iterImageSeq, Set.mem_singleton_iff] using hq
      exact hu0.trans hqs.symm
  | succ n ih =>
      intro q hq
      have himg : q ∈ nba.setImage (iterImageSeq nba D {s} w n) (w n) := hq.1
      obtain ⟨p, hp, htr⟩ := LTS.mem_setImage.mp himg
      have hup : u n = p := ih hp
      apply hD (u n) (huD n) (w n) (u (n + 1)) q (huD (n + 1)) hq.2 (hurun n)
      simpa only [hup] using htr

/-- **Deterministic tracked-set/König extraction.**  If the iterated successor
sets of one initial set contain accepting states infinitely often, then one run
from that set stays in the deterministic region and is accepting. -/
theorem existsAcceptingRunOfIterImageSeq [Finite Q]
    (nba : NA.Buchi Q Symbol) {D S : Set Q}
    (hD : DeterministicOnIn nba D) (hS : S ⊆ D) (w : ℕ → Symbol)
    (hfreq : ∃ᶠ n in atTop,
      (iterImageSeq nba D S w n ∩ nba.accept).Nonempty) :
    ∃ u : ℕ → Q, u 0 ∈ S ∧ (∀ n, u n ∈ D) ∧
      (∀ n, nba.Tr (u n) (w n) (u (n + 1))) ∧
      ∃ᶠ n in atTop, u n ∈ nba.accept := by
  classical
  have hfreq' : ∃ᶠ n in atTop, ∃ s ∈ S,
      (iterImageSeq nba D {s} w n ∩ nba.accept).Nonempty := by
    refine hfreq.mono ?_
    rintro n ⟨q, hq, hqacc⟩
    obtain ⟨s, hs, hq'⟩ := memIterImageSeqExistsSingleton nba D S w n hq
    exact ⟨s, hs, q, hq', hqacc⟩
  obtain ⟨s, hs, hfreq_s⟩ := (Set.toFinite S).frequently_exists.mp hfreq'
  have htruncate : ∀ m n : ℕ, n ≤ m →
      (iterImageSeq nba D {s} w m).Nonempty →
        (iterImageSeq nba D {s} w n).Nonempty := by
    intro m
    induction m with
    | zero =>
        intro n hn hne
        have hn0 : n = 0 := by omega
        simpa only [hn0] using hne
    | succ m ih =>
        intro n hn hne
        by_cases hnm : n = m + 1
        · simpa only [hnm] using hne
        · apply ih n (by omega)
          obtain ⟨q, hq⟩ := hne
          have himg : q ∈ nba.setImage (iterImageSeq nba D {s} w m) (w m) := hq.1
          obtain ⟨p, hp, -⟩ := LTS.mem_setImage.mp himg
          exact ⟨p, hp⟩
  have hne : ∀ n, (iterImageSeq nba D {s} w n).Nonempty := by
    intro n
    obtain ⟨m, hnm, q, hq, -⟩ := (Filter.frequently_atTop.mp hfreq_s) n
    exact htruncate m n hnm ⟨q, hq⟩
  have hsD : ({s} : Set Q) ⊆ D := Set.singleton_subset_iff.mpr (hS hs)
  obtain ⟨u, hu0s, huD, hurun⟩ :=
    exists_run_of_iterImageSeq_nonempty nba hsD w hne
  have hu0 : u 0 = s := by simpa only [Set.mem_singleton_iff] using hu0s
  refine ⟨u, by simpa only [hu0] using hs, huD, hurun, ?_⟩
  refine hfreq_s.mono ?_
  rintro n ⟨q, hq, hqacc⟩
  rw [eqOfMemIterImageSeqSingleton nba hD w hu0 huD hurun n hq]
  exact hqacc

set_option maxHeartbeats 8000000 in
-- Large run/merge terms.
/-- A state in the pruned rank-`k` slot belongs to the successor rank-`k` set
when that rank is dominant and frozen. -/
lemma heuristicMemRankIdxSuccOfMemSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam
      (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k)
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    {q : Q}
    (hq : q ∈ (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).s) :
    q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).sets
      (heuristicRankIdx nba dec σs w (t + 1) i k hk') := by
  classical
  let s := heuristicRun nba dec σs w t
  let x := w t
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  have hqmerged := Completeness.mem_mergedEntry_of_mem (l := kSlot) σm hq
  obtain ⟨hg, hqcomp⟩ := heuristicFinalCompSetsMergedEntry nba s x dec σs i hm
    ⟨σm.grp kSlot, mergeSlotOf_lt_grpMax σm kSlot⟩ hqmerged
  obtain ⟨hg', hidx⟩ := heuristicRankIdxEqGrpKSlot nba dec σs w i hm hk_le
    hfrozen kSlot hslot hk'
  have hgoal : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets
      (heuristicRankIdx nba dec σs w (t + 1) i k hk') := by
    rw [hidx]
    exact hqcomp
  simpa only [heuristicRun_succ, RawState.finalStepFam] using hgoal

/-- The union of component sets carrying rank `r`.  Component ranks are
injective, so this is the unique rank-`r` carrier without choosing a witness. -/
def heuristicCompRankSet [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (t : ℕ) (i : Fin (extSetup nba).m) (r : ℕ) : Set Q :=
  {q | ∃ p : Fin ((heuristicRun nba dec σs w t).comps i).arity,
    (((heuristicRun nba dec σs w t).comps i).rank p).val = r ∧
      q ∈ ((heuristicRun nba dec σs w t).comps i).sets p}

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


set_option maxHeartbeats 8000000 in
-- Large relocation/merge terms.
/-- **Rank persistence for every rule:** a component rank `r` that is present,
not red, below the dominating rank, and frozen survives to the next component. -/
lemma heuristicExistsCompRankSucc [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {r : ℕ}
    (hex : ∃ p : Fin (s.comps i).arity, ((s.comps i).rank p).val = r)
    (hred : r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (hfrozen : rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r = r) :
    ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val = r := by
  classical
  obtain ⟨j, hj⟩ := hex
  have hreloc := heuristicCompRankMemReloc nba s x i j
  rw [hj] at hreloc
  have hslice := heuristicNotRedMemSliceOfRank nba s x dec i hreloc hred
  obtain ⟨e, he, her⟩ := List.mem_map.mp hslice
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    ⟨sl, hsl_idx⟩
  have hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get slF).r = r := by
    change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq]; exact her
  exact heuristicFinalCompExistsRankOfSlice nba s x dec σs i hm hk_le hfrozen slF hsl_r

set_option maxHeartbeats 16000000 in
-- Large regime/run terms.
/-- **Regime from one old-rank witness (rule-generic).** -/
lemma heuristicRegimeFromExists [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) (r n0 : ℕ)
    (hT' : ∀ n ≥ n0,
      2 * (r + 1) ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec
      ∧ r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red)
    (hex : ∃ p : Fin ((heuristicRun nba dec σs w n0).comps i).arity,
      (((heuristicRun nba dec σs w n0).comps i).rank p).val = r) :
    ∀ n ≥ n0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hexAll : ∀ d, ∃ p : Fin ((heuristicRun nba dec σs w (n0 + d)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + d)).comps i).rank p).val = r := by
    intro d
    induction d with
    | zero => simpa using hex
    | succ d hd =>
      have hd' := hd
      obtain ⟨p, hp⟩ := hd'
      have hstep := hT' (n0 + d) (by omega)
      have hk_le : r ≤ (heuristicRun nba dec σs w (n0 + d)).mKFam
          (heuristicFamily nba) nba (w (n0 + d)) dec :=
        le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
      have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w (n0 + d)).eventsFam
          (heuristicFamily nba) nba (w (n0 + d)) dec := by
        intro v hv hmem
        have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
        omega
      have hk_pool : r ≤ (heuristicRun nba dec σs w (n0 + d)).poolSize := by
        rw [← hp]
        exact le_of_lt (((heuristicRun nba dec σs w (n0 + d)).comps i).rank p).isLt
      have hpoolEq : (heuristicRun nba dec σs w (n0 + d)).poolSize
          = (heuristicRun nba dec σs w (n0 + d)).totalArity := by
        simpa only [heuristicRun] using
          runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w (n0 + d)
      have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w (n0 + d)) dec σs
        hpoolEq hk_pool hk_le hno
      have hsucc := heuristicExistsCompRankSucc nba _ (w (n0 + d)) dec σs i
        hd hstep.2 hk_le hfrozen
      rw [show n0 + (d + 1) = (n0 + d) + 1 from by omega, heuristicRun_succ]
      exact hsucc
  intro n hn
  have hsum : n0 + (n - n0) = n := by omega
  have hexn : ∃ p : Fin ((heuristicRun nba dec σs w n).comps i).arity,
      (((heuristicRun nba dec σs w n).comps i).rank p).val = r := by
    rw [← hsum]
    exact hexAll (n - n0)
  have hexn' := hexn
  obtain ⟨p, hp⟩ := hexn'
  have hstep := hT' n hn
  have hk_le : r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ hstep.1
  have hno : ∀ v < r, v ∉ (heuristicRun nba dec σs w n).eventsFam
      (heuristicFamily nba) nba (w n) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hk_pool : r ≤ (heuristicRun nba dec σs w n).poolSize := by
    rw [← hp]
    exact le_of_lt (((heuristicRun nba dec σs w n).comps i).rank p).isLt
  have hpoolEq : (heuristicRun nba dec σs w n).poolSize
      = (heuristicRun nba dec σs w n).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n
  have hfrozen := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n) dec σs
    hpoolEq hk_pool hk_le hno
  have hklt : r < (heuristicRun nba dec σs w n).stepPool + (i : ℕ) := by
    have hbound := (heuristicRun nba dec σs w n).stepPool_bound i
    omega
  exact ⟨hk_le, hk_pool, hno, hstep.2, hfrozen, hexn, hklt⟩

set_option maxHeartbeats 16000000 in
-- Large regime/run terms.
/-- **Old-rank deterministic regime.**  If the important rank `r` of a
deterministic tuple is an old component rank at arbitrarily late green steps,
the family regime holds from some time on. -/
theorem heuristicDetRegimeOfTailCompleteFamOld [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hgreen_old : ∀ T : ℕ, ∃ n ≥ T,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ r < (heuristicRun nba dec σs w n).poolSize) :
    ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * (r + 1) ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  obtain ⟨n0, hn0T, hg0, hlt0⟩ := hgreen_old T
  have hk_le0 : r ≤ (heuristicRun nba dec σs w n0).mKFam
      (heuristicFamily nba) nba (w n0) dec :=
    le_mKFam_of_prioFamFaithful_ge nba _ _ _ (hT' n0 hn0T).1
  have hno0 : ∀ v < r, v ∉ (heuristicRun nba dec σs w n0).eventsFam
      (heuristicFamily nba) nba (w n0) dec := by
    intro v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    omega
  have hpoolEq0 : (heuristicRun nba dec σs w n0).poolSize
      = (heuristicRun nba dec σs w n0).totalArity := by
    simpa only [heuristicRun] using
      runFam_poolSize_eq_totalArity (heuristicFamily nba) nba dec σs w n0
  have hfrozen0 := heuristicRankShiftAllRanksEqOfNoEvents nba _ (w n0) dec σs
    hpoolEq0 (le_of_lt hlt0) hk_le0 hno0
  obtain ⟨e, he, her, -⟩ := heuristicDetExistsSliceEntryOfGreen nba _ (w n0) dec i hdet hg0
  obtain ⟨sl, hsl_idx, hsl_eq⟩ := List.mem_iff_getElem.mp he
  let slF : Fin ((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.length := ⟨sl, hsl_idx⟩
  have hm : 0 < ((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hsl_r : (((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice.get slF).r = r := by
    change (((heuristicRun nba dec σs w n0).pruneCompFam
      (heuristicFamily nba) nba (w n0) dec i).slice[sl]'hsl_idx).r = r
    rw [hsl_eq, her]
  have hex_succ := heuristicFinalCompExistsRankOfSlice nba _ (w n0) dec σs i
    hm hk_le0 hfrozen0 slF hsl_r
  have hex0 : ∃ p : Fin ((heuristicRun nba dec σs w (n0 + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n0 + 1)).comps i).rank p).val = r := by
    rw [heuristicRun_succ]
    exact hex_succ
  exact ⟨n0 + 1, heuristicRegimeFromExists nba dec σs w i r (n0 + 1)
    (fun n hn => hT' n (by omega)) hex0⟩




set_option maxHeartbeats 8000000 in
-- Large relocation/prune/merge terms.
/-- **`S_new` states land in the last merge group** (deterministic rule): the
relocated pre-slice ends with the `S_new` entry of fresh rank
`stepPool + i`. -/
lemma heuristicDetSnewMemImpliesGrpMax [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    {q : Q}
    (hqSnew : q ∈ s.SnewFam (heuristicFamily nba) nba x i)
    (j : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity))
    (hqj : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j) :
    (j : ℕ) = (σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
        (s.mKFam (heuristicFamily nba) nba x dec)
        (s.greenFam (heuristicFamily nba) nba x dec) hm).grpMax := by
  classical
  let sl := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
  let σm := σs.choose sl (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using detRelocPreSliceOfRule (heuristicFamily nba) nba s x i hdet
  have hhne : e.s.Nonempty := ⟨q, hqSnew⟩
  have hhead := pruneWalk_append_singleton_head front e hhne none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by have := hm; omega⟩
  have hlast_entry : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin)
      = e := by
    have h2 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[
        lastFin.val]? = some e := by
      rw [← List.getLast?_eq_getElem?]; exact hlast?
    have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
        = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h2; exact Option.some.inj h2
    rw [List.get_eq_getElem, h4]
  have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'
      lastFin.isLt).s := by
    rw [List.get_eq_getElem] at hlast_entry
    exact hlast_entry ▸ hqSnew
  have hqmerged := Completeness.mem_mergedEntry_of_mem (l := lastFin) σm hqmem
  obtain ⟨hg, hq_comp⟩ := heuristicFinalCompSetsMergedEntry nba s x dec σs i hm
    ⟨σm.grp lastFin, mergeSlotOf_lt_grpMax σm lastFin⟩ hqmerged
  have hj_eq : j = ⟨(σm.grp lastFin : ℕ), hg⟩ := by
    by_contra hne'
    exact (Set.disjoint_left.mp
      ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j _ hne') hqj) hq_comp
  rw [hj_eq]
  change (σm.grp lastFin : ℕ) = σm.grpMax
  rfl

set_option maxHeartbeats 8000000 in
-- Large relocation/prune terms.
/-- **The rank-`k` slot is before the last slot when the deterministic
`S_new` entry is nonempty.** -/
lemma heuristicDetKSlotLtLastOfLastHne [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    {k : ℕ}
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k))
    (hklt : k < s.stepPool + (i : ℕ))
    (hne : (s.SnewFam (heuristicFamily nba) nba x i).Nonempty) :
    kSlot < ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1, by
      have := kSlot.isLt; omega⟩ := by
  classical
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  let e : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  let front : PreSlice Q := ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice).map
    (fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q))
  have hps : ps = front ++ [e] := by
    simpa only [ps, front, e] using detRelocPreSliceOfRule (heuristicFamily nba) nba s x i hdet
  obtain ⟨q, hqS⟩ := hne
  have hhne' : e.s.Nonempty := ⟨q, hqS⟩
  have hhead := pruneWalk_append_singleton_head front e hhne' none [] ⟨[], [], []⟩
  have hlast? : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := by
    change (pruneWalk ps none [] ⟨[], [], []⟩).sliceRev.reverse.getLast? = some e
    rw [List.getLast?_reverse, hps, hhead]
  set lastFin : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length) :=
    ⟨(s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1,
      by have := kSlot.isLt; omega⟩
  have hlastval : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get lastFin).r
      = s.stepPool + (i : ℕ)) := by
    have h1 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.getLast? = some e := hlast?
    have h2 := List.getLast?_eq_getElem?
      (l := (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice)
    have h3 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]? = some e := by
      rw [← h2]; exact h1
    have h4 : (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[lastFin.val]'lastFin.isLt
        = e := by
      have := List.getElem?_eq_getElem lastFin.isLt
      rw [this] at h3; exact Option.some.inj h3
    rw [List.get_eq_getElem, h4]
  have hne_last : kSlot ≠ lastFin := by
    intro heq
    have h1 : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r
        = s.stepPool + (i : ℕ)) := by rw [heq]; exact hlastval
    rw [hslot] at h1; omega
  exact Fin.lt_def.mpr (by
    have hval : (kSlot : ℕ)
        ≠ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length - 1 := by
      intro hv; exact hne_last (Fin.ext hv)
    exact lt_of_le_of_ne (Nat.le_pred_of_lt kSlot.isLt) hval)


set_option maxHeartbeats 8000000 in
-- Large rank/merge terms.
/-- **The successor rank-`k` index is below `grpMax` when the deterministic
`S_new` entry is nonempty.** -/
lemma heuristicDetRankIdxLtGrpMaxOfLastHne [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) {t k : ℕ}
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (hne : ((heuristicRun nba dec σs w t).SnewFam
      (heuristicFamily nba) nba (w t) i).Nonempty) :
    (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ)
      < (σs.choose ((heuristicRun nba dec σs w t).pruneCompFam
          (heuristicFamily nba) nba (w t) dec i).slice
          ((heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
          ((heuristicRun nba dec σs w t).greenFam (heuristicFamily nba) nba (w t) dec)
          hm).grpMax := by
  have hlast := heuristicDetKSlotLtLastOfLastHne nba
    (heuristicRun nba dec σs w t) (w t) dec i hdet kSlot hslot hklt hne
  exact heuristicRankIdxLtGrpMaxOfSlotLt nba dec σs w i hm hk_le hfrozen kSlot hslot hk' hlast

set_option maxHeartbeats 16000000 in
-- Large run/good-set terms.
/-- **No good-set state is an `S_new` state (deterministic rule).** -/
lemma heuristicDetGoodSetNotSnew [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (kSlot : Fin (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length))
    (hslot : ((((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = k))
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k)
    (hklt : k < (heuristicRun nba dec σs w t).stepPool + (i : ℕ))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hj' : (j' : ℕ) ≤ (heuristicRankIdx nba dec σs w (t + 1) i k hk' : ℕ))
    {q : Q}
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j') :
    q ∉ (heuristicRun nba dec σs w t).SnewFam (heuristicFamily nba) nba (w t) i := by
  intro hqSnew
  have hne : ((heuristicRun nba dec σs w t).SnewFam
    (heuristicFamily nba) nba (w t) i).Nonempty := ⟨q, hqSnew⟩
  have hlt := heuristicDetRankIdxLtGrpMaxOfLastHne nba dec σs w i hdet hm hk_le hfrozen
    kSlot hslot hk' hklt hne
  have hgrp := heuristicDetSnewMemImpliesGrpMax nba
    (heuristicRun nba dec σs w t) (w t) dec σs i hdet hm hqSnew j' hqj'
  rw [← hgrp] at hlt
  omega




set_option maxHeartbeats 8000000 in
-- Large relocation/prune/merge terms.
/-- A non-`S_new` state of a final-component set has a same-tuple reduced
successor (deterministic rule). -/
lemma heuristicDetMemReducedSuccSameOfMemFinalComp [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (j' : Fin ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity)) {q : Q}
    (hq : q ∈ (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).sets j')
    (hnotSnew : q ∉ s.SnewFam (heuristicFamily nba) nba x i) :
    ∃ p : Fin (s.comps i).arity, q ∈ (s.comps i).reducedSucc nba p x := by
  classical
  let p := heuristicFamily nba
  let sl := (s.pruneCompFam p nba x dec i).slice
  by_cases hm : 0 < sl.length
  · set σm := σs.choose sl (s.mKFam p nba x dec) (s.greenFam p nba x dec) hm
    have hms := RawState.mergedPosFam s p nba x dec σs i hm
    have hlen : (s.mergedFam p nba x dec σs i).length = (mergeSlice sl σm).length := by rw [hms]
    let jg : Fin (s.mergedFam p nba x dec σs i).length := ⟨(j' : ℕ), j'.isLt⟩
    let jm : Fin (mergeSlice sl σm).length := Fin.cast hlen jg
    have hget : (s.mergedFam p nba x dec σs i).get jg = (mergeSlice sl σm).get jm := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_of_eq hms jg.isLt
    have hq' : q ∈ ((mergeSlice sl σm).get jm).s := by
      have hset : (s.finalCompCFam p nba x dec σs i).sets j'
          = ((s.mergedFam p nba x dec σs i).get jg).s := rfl
      rw [hset] at hq
      rw [hget] at hq
      exact hq
    obtain ⟨a, hqa⟩ := Set.mem_iUnion.mp (mergeSlice_entry_s_subset σm jm hq')
    obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp
      (prune_slice_entry_s_subset (dec := dec)
        (s.relocCompFam p nba x i).toPreSlice a hqa)
    let e : PreEntry Q := (s.relocCompFam p nba x i).toPreSlice.get b
    have he_mem : e ∈ (s.relocCompFam p nba x i).toPreSlice := List.get_mem _ _
    have hq_e : q ∈ e.s := hqb
    let front : PreSlice Q := ((s.stepCompFam p nba x i).toPreSlice).map
      (fun e => (⟨e.s \ s.WiFam p nba x i, e.r⟩ : PreEntry Q))
    let last : PreEntry Q := ⟨s.SnewFam p nba x i, s.stepPool + (i : ℕ)⟩
    have hps : (s.relocCompFam p nba x i).toPreSlice = front ++ [last] := by
      simpa only [front, last] using detRelocPreSliceOfRule p nba s x i hdet
    have he_cases : e ∈ front ∨ e = last := by
      rw [hps] at he_mem
      rcases List.mem_append.mp he_mem with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    rcases he_cases with hef | hel
    · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hef
      have hq0 : q ∈ e0.s := by
        rw [← heq] at hq_e
        exact hq_e.1
      have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
        simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
      have hstepEq : s.stepCompFam p nba x i
          = deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := by
        simp only [RawState.stepCompFam, p, hdet]
      rw [hstepEq] at he0
      obtain ⟨pp, hpp⟩ := deterministicStepEntryShape nba (s.comps i) x (s.offset i) s.stepPool
        hstepb e0 he0
      exact ⟨pp, by rw [hpp] at hq0; exact hq0⟩
    · exfalso
      rw [hel] at hq_e
      exact hnotSnew hq_e
  · have hnil : sl = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hm)
    have hms : s.mergedFam p nba x dec σs i = [] := by
      unfold RawState.mergedFam
      exact dite_eq_right hm
    have har : (s.finalCompCFam p nba x dec σs i).arity = 0 := by
      change (s.mergedFam p nba x dec σs i).length = 0
      rw [hms]; rfl
    exact Fin.elim0 (har ▸ j')




set_option maxHeartbeats 8000000 in
-- Large relocation terms.
/-- The relocated pre-slice position of a component position `j` (deterministic
rule): position and rank are preserved. -/
lemma heuristicDetRelocRankKPosition [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (j : Fin (s.comps i).arity) :
    ∃ (p_k : ℕ) (hp_k : p_k < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      p_k = (j : ℕ)
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).r
          = ((s.comps i).rank j).val)
      ∧ (((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[p_k]'hp_k).s
          = (s.comps i).reducedSucc nba j x
            \ s.WiFam (heuristicFamily nba) nba x i) := by
  classical
  have hstepb : s.poolSize + s.offset i + (s.comps i).arity ≤ s.stepPool := by
    simpa [RawState.offset, RawState.rawOffsetNat] using s.stepPool_bound i
  have hstepEq : s.stepCompFam (heuristicFamily nba) nba x i
      = deterministicComponentRule.step nba (s.comps i) x (s.offset i) s.stepPool hstepb := by
    simp only [RawState.stepCompFam, hdet]
  have hstep_len : (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length
      = (s.comps i).arity := by
    rw [MComponent.toPreSlice_length, hstepEq]
    simp only [deterministicComponentRule]
  have hlen : (j : ℕ) < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [detRelocPreSliceOfRule (heuristicFamily nba) nba s x i hdet, List.length_append,
      List.length_map, hstep_len]
    have := j.isLt
    simp only [List.length_cons, List.length_nil]
    omega
  let F : PreEntry Q → PreEntry Q :=
    fun e => (⟨e.s \ s.WiFam (heuristicFamily nba) nba x i, e.r⟩ : PreEntry Q)
  let last : PreEntry Q := ⟨s.SnewFam (heuristicFamily nba) nba x i, s.stepPool + (i : ℕ)⟩
  have hpre : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      = (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F ++ [last] := by
    simpa only [F, last] using detRelocPreSliceOfRule (heuristicFamily nba) nba s x i hdet
  have hlen2 : (j : ℕ)
      < ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F).length := by
    rw [List.length_map, hstep_len]
    exact j.isLt
  have hlen3 : (j : ℕ) < (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.length := by
    rw [hstep_len]
    exact j.isLt
  have hget : (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hlen
      = F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hlen3) := by
    rw [List.getElem_of_eq hpre hlen]
    rw [List.getElem_append_left
      (as := (s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice.map F)
      (bs := [last]) hlen2]
    rw [List.getElem_map]
  have hentry : F ((s.stepCompFam (heuristicFamily nba) nba x i).toPreSlice[(j : ℕ)]'hlen3)
      = (⟨(s.comps i).reducedSucc nba j x \ s.WiFam (heuristicFamily nba) nba x i,
          ((s.comps i).rank j).val⟩ : PreEntry Q) := by
    rw [List.getElem_of_eq (congrArg MComponent.toPreSlice hstepEq) hlen3]
    simp only [F, deterministicComponentRule, MComponent.toPreSlice, List.getElem_ofFn,
      Fin.val_castLE, Fin.eta]
  refine ⟨j, hlen, rfl, ?_, ?_⟩
  · rw [hget, hentry]
  · rw [hget, hentry]

set_option maxHeartbeats 8000000 in
-- Large relocation terms.
/-- A reduced successor of position `j` lies in the relocated pre-slice at
position `j` (deterministic rule). -/
lemma heuristicDetChildSlot [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (j : Fin (s.comps i).arity) {q : Q}
    (hqprt : q ∈ (extSetup nba).prt i)
    (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    ∃ (pE : ℕ) (hpE : pE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length),
      pE = (j : ℕ) ∧ q ∈ ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[pE]'hpE).s := by
  obtain ⟨pk, hpk, hpk_eq, hrank, hset⟩ :=
    heuristicDetRelocRankKPosition nba s x i hdet j
  refine ⟨pk, hpk, hpk_eq, ?_⟩
  rw [hset]
  exact ⟨hq, fun hW => hW.2 hqprt⟩




set_option maxHeartbeats 16000000 in
-- Large run/prune/merge terms.
set_option linter.style.haveILetI false in
-- reason: local `Decidable` instance must be `dec` to match `pruneCompFam`.
theorem heuristicDetRightCore [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t k : ℕ} (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hk_le : k ≤ (heuristicRun nba dec σs w t).mKFam (heuristicFamily nba) nba (w t) dec)
    (_hk_pool : k ≤ (heuristicRun nba dec σs w t).poolSize)
    (_hno : ∀ v < k, v ∉ (heuristicRun nba dec σs w t).eventsFam
      (heuristicFamily nba) nba (w t) dec)
    (hnred : k ∉ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).red)
    (hfrozen : rankShift ((heuristicRun nba dec σs w t).allRanksFam
      (heuristicFamily nba) nba (w t) dec σs) k = k)
    (rIdx : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hrIdx : (((heuristicRun nba dec σs w t).comps i).rank rIdx).val = k)
    (j : Fin ((heuristicRun nba dec σs w t).comps i).arity)
    (hj : (rIdx : ℕ) < (j : ℕ))
    {q : Q} (hq : q ∈ ((heuristicRun nba dec σs w t).comps i).reducedSucc nba j (w t))
    (j' : Fin ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).arity)
    (hqj' : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j')
    (hk' : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = k) :
    heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
  classical
  letI : ∀ (s : Set Q), Decidable s.Nonempty := dec
  let s := heuristicRun nba dec σs w t
  let x := w t
  let ps : PreSlice Q := (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
  have hqprt : q ∈ (extSetup nba).prt i := by
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt := by
      rw [heuristicRun_succ]
      exact Set.mem_iUnion.mpr ⟨j', hqj'⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) (by simpa [heuristicRun] using hqQt)
  obtain ⟨a, ha, haeq, harank, -⟩ :=
    heuristicDetRelocRankKPosition nba s x i hdet rIdx
  have hdisj : ps.Pairwise (fun a b => Disjoint a.s b.s) := by
    simpa only [ps] using
      toPreSlice_pairwise_disjoint (s.relocCompFam (heuristicFamily nba) nba x i)
  have huniq : ∀ (u v : ℕ) (hu : u < ps.length) (hv : v < ps.length),
      (ps[u]'hu).r = (ps[v]'hv).r → u = v := by
    intro u v hu hv huv
    have hu' : u < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hu
    have hv' : v < (s.relocCompFam (heuristicFamily nba) nba x i).arity := by
      simpa only [ps, MComponent.toPreSlice_length] using hv
    have e1 : (ps[u]'hu).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
        ⟨u, hu'⟩).val := by
      simp only [ps]; rw [toPreSlice_getElem]
    have e2 : (ps[v]'hv).r = ((s.relocCompFam (heuristicFamily nba) nba x i).rank
        ⟨v, hv'⟩).val := by
      simp only [ps]; rw [toPreSlice_getElem]
    rw [e1, e2] at huv
    exact congrArg Fin.val
      ((s.relocCompFam (heuristicFamily nba) nba x i).rank_injective (Fin.ext huv))
  obtain ⟨e, he, her⟩ :=
    heuristicExistsSliceEntryOfNred nba s x dec i ⟨rIdx, hrIdx⟩ (by simpa only [s, x] using hnred)
  have hk_mem : k ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hkSl_lt : (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    kSlot.isLt
  have hslot : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
      ⟨(kSlot : ℕ), hkSl_lt⟩).r = k := by
    simpa only [s, x] using
      heuristicSlot_spec nba dec σs w t i k (by simpa only [s, x] using hk_mem)
  have hpos : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) hkSl_lt
  have hk_le' : k ≤ s.mKFam (heuristicFamily nba) nba x dec := by
    simpa only [s, x] using hk_le
  let sp := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hpos
  have core : ∀ (pE : ℕ) (hpE : pE < ps.length), a < pE →
      q ∈ (ps[pE]'hpE).s →
        heuristicRankIdx nba dec σs w (t + 1) i k hk' < j' := by
    intro pE hpE hgt hqE
    have hkSl_lt' : (kSlot : ℕ) < (prune ps).slice.length := by
      change (kSlot : ℕ) < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length
      exact hkSl_lt
    have hslot' : ((prune ps).slice.get ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k := by
      change ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get
        ⟨(kSlot : ℕ), hkSl_lt'⟩).r = k
      exact hslot
    have harank' : (ps.get ⟨a, ha⟩).r = k := by
      rw [show (ps.get ⟨a, ha⟩).r = ((s.comps i).rank rIdx).val from harank, hrIdx]
    have hcount : (kSlot : ℕ) < ((ps.take pE).filter (·.s.Nonempty)).length :=
      heuristicKSlotLtCountOfRight ps hdisj a (by simpa only [ps] using ha)
        harank' huniq (kSlot : ℕ) hkSl_lt' hslot' hpE hgt
    obtain ⟨u, hu, huset, hucount⟩ := prune_slice_getElem_of_nonempty ps pE hpE ⟨q, hqE⟩
    have hklt_u : (kSlot : ℕ) < u := by omega
    have hq_ps : q ∈ ((prune ps).slice[u]'hu).s := by rw [huset]; exact hqE
    have hqmem : q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice[u]'hu).s := by
      simpa only [ps, RawState.pruneCompFam] using hq_ps
    have hq' := Completeness.mem_mergedEntry_of_mem (l := ⟨u, hu⟩) sp hqmem
    have hgrp : sp.grp kSlot < sp.grp ⟨u, hu⟩ :=
      Completeness.MergeSpec.grp_lt_of_right sp hk_le' hslot ⟨u, hu⟩ hklt_u
    obtain ⟨hgU, hq_comp⟩ :=
      heuristicFinalCompSetsMergedEntry nba s x dec σs i hpos
        ⟨sp.grp ⟨u, hu⟩, mergeSlotOf_lt_grpMax sp ⟨u, hu⟩⟩ hq'
    have hj'_eq : j' = ⟨(sp.grp ⟨u, hu⟩ : ℕ), hgU⟩ := by
      by_contra hne
      exact (Set.disjoint_left.mp
        ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).disjoint j' _ hne) hqj') hq_comp
    have hgrpMax : (sp.grp kSlot : ℕ)
        < (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length := by
      rw [mergeSlice_length]
      exact Nat.lt_succ_of_le (sp.grp_le_grpMax kSlot)
    have hlen : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
        = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length := by
      rw [RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos]
    have hgK_merged : (sp.grp kSlot : ℕ)
        < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length := by
      rw [hlen]; exact hgrpMax
    have hraw : ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
        ⟨(sp.grp kSlot : ℕ), hgK_merged⟩).r = k := by
      let jg : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
        ⟨(sp.grp kSlot : ℕ), hgK_merged⟩
      let jm : Fin (mergeSlice
        (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).length :=
        Fin.cast hlen jg
      have hget : (s.mergedFam (heuristicFamily nba) nba x dec σs i).get jg
          = (mergeSlice (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice sp).get jm := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_of_eq
          (RawState.mergedPosFam s (heuristicFamily nba) nba x dec σs i hpos) jg.isLt
      have hjm : jm = ⟨(sp.grp kSlot : ℕ), hgrpMax⟩ := by
        apply Fin.ext; rfl
      rw [hget, hjm, List.get_eq_getElem]
      rw [mergeSlice_getElem sp (j := ⟨(sp.grp kSlot : ℕ),
        mergeSlotOf_lt_grpMax sp kSlot⟩) (hj := hgrpMax)]
      have hsl : ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = k := hslot
      rw [List.get_eq_getElem] at hsl
      exact mergedEntry_rank_eq_of_member sp hk_le' kSlot hsl
    have hgK_lt : (sp.grp kSlot : ℕ)
        < (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).arity := by
      change (sp.grp kSlot : ℕ)
        < (s.mergedFam (heuristicFamily nba) nba x dec σs i).length
      exact hgK_merged
    have hrank_g : ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
        ⟨(sp.grp kSlot : ℕ), hgK_lt⟩).val = k := by
      change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
        ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get
          ⟨(sp.grp kSlot : ℕ), hgK_merged⟩).r = k
      rw [hraw, hfrozen]
    have hmr_eq : heuristicRankIdx nba dec σs w (t + 1) i k hk'
        = ⟨(sp.grp kSlot : ℕ), hgK_lt⟩ := by
      apply (s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank_injective
      apply Fin.ext
      exact (show ((s.finalCompCFam (heuristicFamily nba) nba x dec σs i).rank
          (heuristicRankIdx nba dec σs w (t + 1) i k hk')).val = k from by
        simpa only [s, x, heuristicRun_succ, RawState.finalStepFam] using
          heuristicRankIdx_spec nba dec σs w (t + 1) i k hk').trans hrank_g.symm
    rw [hj'_eq, hmr_eq]
    exact Fin.lt_def.mpr hgrp
  obtain ⟨pE, hpE, hpEeq, hq_slot⟩ := heuristicDetChildSlot nba s x i hdet j hqprt hq
  have hpE_lt : pE < ps.length := by simpa only [ps] using hpE
  have hqE : q ∈ (ps[pE]'hpE_lt).s := hq_slot
  refine core pE hpE_lt ?_ hqE
  have ha2 : a = (rIdx : ℕ) := haeq
  rw [hpEeq, ha2]
  exact hj




set_option maxHeartbeats 8000000 in
-- Large relocation/prune terms.
/-- A reduced successor of position `j` has a pruned-slice slot with the same
set (deterministic rule), in the form used by the no-entry arguments. -/
lemma heuristicDetChildSlotPruned [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (j : Fin (s.comps i).arity) {q : Q}
    (hqprt : q ∈ (extSetup nba).prt i)
    (hq : q ∈ (s.comps i).reducedSucc nba j x) :
    ∃ (pE : ℕ) (hpE : pE < (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.length)
      (u : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)),
      pE = (j : ℕ)
      ∧ q ∈ ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s
      ∧ (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get u).s
          = ((s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice[pE]'hpE).s) := by
  obtain ⟨pE, hpE, hpEeq, hqE⟩ := heuristicDetChildSlot nba s x i hdet j hqprt hq
  obtain ⟨a, ha, hset, -⟩ := prune_slice_getElem_of_nonempty
    (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice pE hpE ⟨q, hqE⟩
  refine ⟨pE, hpE, ⟨a, ha⟩, hpEeq, ?_, hset⟩
  simp only [RawState.pruneCompFam, List.get_eq_getElem, hset]
  exact hqE


set_option maxHeartbeats 16000000 in
-- Large run/prune/merge terms.
/-- **Predecessor closure of a deterministic rank carrier.** -/
theorem heuristicDetCompRankSetPred [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {t r : ℕ} (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hreg : heuristicRegimeStep nba dec σs w r t i)
    (hreg1 : heuristicRegimeStep nba dec σs w r (t + 1) i)
    {q : Q} (hq : q ∈ heuristicCompRankSet nba dec σs w (t + 1) i r) :
    ∃ p ∈ heuristicCompRankSet nba dec σs w t i r, nba.Tr p (w t) q := by
  classical
  obtain ⟨hk_le, hk_pool, hno, hnred, hfrozen, hk_t, hklt⟩ := hreg
  have hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (t + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (t + 1)).comps i).rank p).val = r :=
    hreg1.2.2.2.2.2.1
  obtain ⟨j', hj'r, hqj'⟩ := hq
  have hj'eq : j' = heuristicRankIdx nba dec σs w (t + 1) i r hk_t1 := by
    apply ((heuristicRun nba dec σs w (t + 1)).comps i).rank_injective
    apply Fin.ext
    exact hj'r.trans (heuristicRankIdx_spec nba dec σs w (t + 1) i r hk_t1).symm
  obtain ⟨e, he, her⟩ := heuristicExistsSliceEntryOfNred nba
    (heuristicRun nba dec σs w t) (w t) dec i hk_t hnred
  have hm : 0 < ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  have hk_mem : r ∈ ((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.map (·.r) :=
    List.mem_map.mpr ⟨e, he, her⟩
  let kSlot := heuristicSlot nba dec σs w t i r hk_mem
  have hslot : (((heuristicRun nba dec σs w t).pruneCompFam
      (heuristicFamily nba) nba (w t) dec i).slice.get kSlot).r = r :=
    heuristicSlot_spec nba dec σs w t i r hk_mem
  have hqj'fc : q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets j' := by
    simpa only [heuristicRun_succ, RawState.finalStepFam] using hqj'
  have hnotSnew : q ∉ (heuristicRun nba dec σs w t).SnewFam
      (heuristicFamily nba) nba (w t) i :=
    heuristicDetGoodSetNotSnew nba dec σs w i hdet hm hk_le hfrozen kSlot hslot
      hk_t1 hklt j' (by rw [hj'eq]) hqj'fc
  obtain ⟨p, hqred⟩ := heuristicDetMemReducedSuccSameOfMemFinalComp nba
    (heuristicRun nba dec σs w t) (w t) dec σs i hdet j' hqj'fc hnotSnew
  obtain ⟨p0, hp0, htr⟩ := LTS.mem_setImage.mp hqred.1
  have hright : ((heuristicRankIdx nba dec σs w t i r hk_t : Fin _) : ℕ) ≤ (p : ℕ) := by
    by_contra hcon
    have hlt : (p : ℕ) < ((heuristicRankIdx nba dec σs w t i r hk_t : Fin _) : ℕ) := by
      omega
    have hqQt : q ∈ ((heuristicRun nba dec σs w (t + 1)).comps i).Qt :=
      Set.mem_iUnion.mpr ⟨j', hqj'⟩
    have hqprt : q ∈ (extSetup nba).prt i :=
      heuristicRunCompsQtSubsetPrt nba dec σs w i (t + 1) hqQt
    have hmono : ((heuristicRun nba dec σs w t).comps i).RankMono :=
      detRunRankMonoOfRule (heuristicFamily nba) nba dec σs w i hdet t
    obtain ⟨m, hqm, hmr⟩ := detFinalStepTrackedRankLeOfRule (heuristicFamily nba) nba
      (heuristicRun nba dec σs w t) (w t) i hdet dec σs p hmono hp0 htr hqprt
    change q ∈ ((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).sets m at hqm
    change (((heuristicRun nba dec σs w t).finalCompCFam
      (heuristicFamily nba) nba (w t) dec σs i).rank m).val ≤
        (((heuristicRun nba dec σs w t).comps i).rank p).val at hmr
    have hmeq : m = j' := by
      by_contra hne
      have hd := ((heuristicRun nba dec σs w t).finalCompCFam
        (heuristicFamily nba) nba (w t) dec σs i).disjoint m j' hne
      exact (Set.disjoint_left.mp hd hqm) hqj'fc
    have hj'rfc : (((heuristicRun nba dec σs w t).finalCompCFam
        (heuristicFamily nba) nba (w t) dec σs i).rank j').val = r := by
      simpa only [heuristicRun_succ, RawState.finalStepFam] using hj'r
    rw [hmeq, hj'rfc] at hmr
    have hprank := hmono p (heuristicRankIdx nba dec σs w t i r hk_t) hlt
    rw [heuristicRankIdx_spec nba dec σs w t i r hk_t] at hprank
    omega
  have hleft : (p : ℕ) ≤ ((heuristicRankIdx nba dec σs w t i r hk_t : Fin _) : ℕ) := by
    by_contra hcon
    have hgt : ((heuristicRankIdx nba dec σs w t i r hk_t : Fin _) : ℕ) < (p : ℕ) := by
      omega
    have hbad := heuristicDetRightCore nba dec σs w i hdet hk_le hk_pool hno hnred
      hfrozen (heuristicRankIdx nba dec σs w t i r hk_t)
      (heuristicRankIdx_spec nba dec σs w t i r hk_t) p hgt hqred j' hqj'fc hk_t1
    rw [← hj'eq] at hbad
    exact (lt_irrefl _ hbad)
  have hpeq : p = heuristicRankIdx nba dec σs w t i r hk_t := Fin.ext (by omega)
  refine ⟨p0, ?_, htr⟩
  refine ⟨heuristicRankIdx nba dec σs w t i r hk_t,
    heuristicRankIdx_spec nba dec σs w t i r hk_t, ?_⟩
  rw [← hpeq]
  exact hp0


set_option maxHeartbeats 16000000 in
-- Large run/green terms.
/-- Deterministic green events frequently put an accepting state in the
successor component rank carrier. -/
theorem heuristicDetFrequentlyAcceptCompRankSet [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t0 r : ℕ)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hreg : ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i)
    (hgreen : ∃ᶠ n in atTop,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1) :
    ∃ᶠ d in atTop,
      (heuristicCompRankSet nba dec σs w (t0 + 1 + d) i r ∩ nba.accept).Nonempty := by
  classical
  have hg' : ∃ᶠ d in atTop,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w (d + t0)).pruneCompFam
          (heuristicFamily nba) nba (w (d + t0)) dec i)).1 :=
    (frequently_add_iff (fun n =>
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1) t0).mpr hgreen
  refine hg'.mono ?_
  intro d hg
  have hr := hreg (d + t0) (by omega)
  obtain ⟨hk_le, -, -, -, hfrozen, -, -⟩ := hr
  have hk' := hreg (d + t0 + 1) (by omega)
  have hk_t1 : ∃ p : Fin ((heuristicRun nba dec σs w (d + t0 + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (d + t0 + 1)).comps i).rank p).val = r :=
    hk'.2.2.2.2.2.1
  obtain ⟨e, he, her, q, hq, hqacc⟩ := heuristicDetExistsSliceEntryOfGreen nba
    (heuristicRun nba dec σs w (d + t0)) (w (d + t0)) dec i hdet hg
  have hm : 0 < ((heuristicRun nba dec σs w (d + t0)).pruneCompFam
      (heuristicFamily nba) nba (w (d + t0)) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  obtain ⟨sl, hsl, hse⟩ := List.mem_iff_getElem.mp he
  let kSlot : Fin ((heuristicRun nba dec σs w (d + t0)).pruneCompFam
      (heuristicFamily nba) nba (w (d + t0)) dec i).slice.length := ⟨sl, hsl⟩
  have hslot : (((heuristicRun nba dec σs w (d + t0)).pruneCompFam
      (heuristicFamily nba) nba (w (d + t0)) dec i).slice.get kSlot).r = r := by
    change (((heuristicRun nba dec σs w (d + t0)).pruneCompFam
      (heuristicFamily nba) nba (w (d + t0)) dec i).slice[sl]'hsl).r = r
    rw [hse, her]
  have hqslot : q ∈ (((heuristicRun nba dec σs w (d + t0)).pruneCompFam
      (heuristicFamily nba) nba (w (d + t0)) dec i).slice.get kSlot).s := by
    change q ∈ (((heuristicRun nba dec σs w (d + t0)).pruneCompFam
      (heuristicFamily nba) nba (w (d + t0)) dec i).slice[sl]'hsl).s
    rw [hse]
    exact hq
  have hq' := heuristicMemRankIdxSuccOfMemSlice nba dec σs w i hm hk_le hfrozen
    kSlot hslot hk_t1 hqslot
  have hmem : q ∈ heuristicCompRankSet nba dec σs w (d + t0 + 1) i r :=
    ⟨heuristicRankIdx nba dec σs w (d + t0 + 1) i r hk_t1,
      heuristicRankIdx_spec nba dec σs w (d + t0 + 1) i r hk_t1, hq'⟩
  have heq : d + t0 + 1 = t0 + 1 + d := by omega
  rw [← heq]
  exact ⟨q, hmem, hqacc⟩


set_option maxHeartbeats 16000000 in
-- Large run/tracking terms.
/-- Every later deterministic rank carrier is contained in the iterated
successor image of its initial carrier. -/
theorem heuristicDetCompRankSetSubsetIterImageSeq [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (t0 r : ℕ)
    (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hreg : ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i) :
    ∀ d, heuristicCompRankSet nba dec σs w (t0 + d) i r ⊆
      iterImageSeq nba ((extSetup nba).prt i)
        (heuristicCompRankSet nba dec σs w t0 i r) (fun d => w (t0 + d)) d := by
  intro d
  induction d with
  | zero =>
      intro q hq
      simpa only [Nat.add_zero, iterImageSeq] using hq
  | succ d ih =>
      intro q hq
      have heq : t0 + (d + 1) = (t0 + d) + 1 := by omega
      rw [heq] at hq
      obtain ⟨p, hp, htr⟩ := heuristicDetCompRankSetPred nba dec σs w i hdet
        (hreg (t0 + d) (by omega)) (hreg ((t0 + d) + 1) (by omega)) hq
      have hp' := ih hp
      obtain ⟨j, -, hqj⟩ := hq
      have hqQt : q ∈ ((heuristicRun nba dec σs w ((t0 + d) + 1)).comps i).Qt :=
        Set.mem_iUnion.mpr ⟨j, hqj⟩
      have hqD : q ∈ (extSetup nba).prt i :=
        heuristicRunCompsQtSubsetPrt nba dec σs w i ((t0 + d) + 1) hqQt
      refine ⟨?_, hqD⟩
      exact LTS.mem_setImage.mpr ⟨p, hp', htr⟩


/-- A tuple using the deterministic heuristic rule really is responsible for a
region that is deterministic on its inside successors. -/
lemma heuristicDeterministicOnInOfRule [Fintype Q] (nba : NA.Buchi Q Symbol)
    (x : Symbol) (i : Fin (extSetup nba).m)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule) :
    DeterministicOnIn nba ((extSetup nba).prt i) := by
  classical
  by_cases hd : DeterministicOnIn nba ((extSetup nba).prt i)
  · exact hd
  let c : MComponent Q 1 :=
    { arity := 1
      sets := fun _ => ∅
      rank := fun _ => ⟨0, by omega⟩
      rank_injective := by intro a b _; exact Subsingleton.elim _ _
      disjoint := by intro a b _; simp }
  have hc : 1 + 0 + c.arity ≤ 2 := by simp [c]
  have contra_std : standardComponentRule (Q := Q) (Symbol := Symbol) ≠
      deterministicComponentRule := by
    intro heq
    have ha := congrArg (fun rule : ComponentRule Q Symbol =>
      (rule.step nba c x 0 2 hc).arity) heq
    simp [standardComponentRule, deterministicComponentRule, MComponent.step, c] at ha
  have contra_brk : acceptingBreakpointComponentRule (Q := Q) (Symbol := Symbol)
      ((extSetup nba).prt i) ≠ deterministicComponentRule := by
    intro heq
    have ha := congrArg (fun rule : ComponentRule Q Symbol =>
      (rule.step nba c x 0 2 hc).arity) heq
    simp [acceptingBreakpointComponentRule, deterministicComponentRule, MComponent.step, c] at ha
  by_cases hi : i = extBufferIndex nba
  · subst i
    rw [heuristicFamily_ruleOf_buffer nba] at hdet
    exact (contra_std hdet).elim
  by_cases hacc : (extSetup nba).prt i ⊆ nba.accept
  · rw [heuristicFamily_ruleOf_active_of_not_det nba i hi hd hacc] at hdet
    exact (contra_brk hdet).elim
  · rw [heuristicFamily_ruleOf_active_of_not_det_of_not_acc nba i hi hd hacc] at hdet
    exact (contra_std hdet).elim


set_option maxHeartbeats 16000000 in
-- Large run/acceptance terms.
/-- **Deterministic transfer from a rank regime.**  Green witnesses in the
rank carrier yield an accepting tracked run by finite-set pigeonhole and König's
lemma; a reachable prefix extends it to an accepting NBA run. -/
theorem heuristicDetAcceptsOfRegime [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m) {r : ℕ}
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hreg : ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i)
    (hgreen : ∃ᶠ n in atTop,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1) :
    ωAcceptor.Accepts nba w := by
  classical
  obtain ⟨t0, hreg⟩ := hreg
  have hreg' : ∀ n ≥ t0 + 1, heuristicRegimeStep nba dec σs w r n i :=
    fun n hn => hreg n (by omega)
  have hsubset := heuristicDetCompRankSetSubsetIterImageSeq nba dec σs w (t0 + 1) r i
    hdet hreg'
  have hS : heuristicCompRankSet nba dec σs w (t0 + 1) i r ⊆ (extSetup nba).prt i := by
    rintro q ⟨j, -, hqj⟩
    exact heuristicRunCompsQtSubsetPrt nba dec σs w i (t0 + 1)
      (Set.mem_iUnion.mpr ⟨j, hqj⟩)
  have hfreq : ∃ᶠ d in atTop,
      (iterImageSeq nba ((extSetup nba).prt i)
        (heuristicCompRankSet nba dec σs w (t0 + 1) i r)
        (fun d => w (t0 + 1 + d)) d ∩ nba.accept).Nonempty := by
    refine (heuristicDetFrequentlyAcceptCompRankSet nba dec σs w t0 r i hdet hreg
      hgreen).mono ?_
    rintro d ⟨q, hq, hqacc⟩
    exact ⟨q, hsubset d hq, hqacc⟩
  have hD := heuristicDeterministicOnInOfRule nba (w 0) i hdet
  obtain ⟨u, hu0, -, hurun, huacc⟩ := existsAcceptingRunOfIterImageSeq nba hD hS
    (fun d => w (t0 + 1 + d)) hfreq
  obtain ⟨j, -, huj⟩ := hu0
  obtain ⟨p, hpstart, qs, hqs0, hqslen, hqsrun⟩ :=
    heuristicReachFromStartOfQs nba dec σs w (t0 + 1) huj
  let N := t0 + 1
  let v : ℕ → Q := fun n => if n ≤ N then qs n else u (n - N)
  have hv0 : v 0 = qs 0 := by simp [v, N]
  have hvN : v N = u 0 := by
    have h : v N = qs N := by simp [v]
    rw [h]
    exact hqslen
  have hvstep : ∀ n, nba.Tr (v n) (w n) (v (n + 1)) := by
    intro n
    by_cases hn : n < N
    · have h1 : n ≤ N := le_of_lt hn
      have h2 : n + 1 ≤ N := Nat.succ_le_of_lt hn
      have hvn : v n = qs n := by simp [v, h1]
      have hvn1 : v (n + 1) = qs (n + 1) := by simp [v, h2]
      rw [hvn, hvn1]
      exact hqsrun n hn
    · by_cases hnN : n = N
      · subst n
        have h2 : ¬ N + 1 ≤ N := by omega
        have hvn1 : v (N + 1) = u (N + 1 - N) := by simp [v, h2]
        rw [hvN, hvn1, show N + 1 - N = 1 from by omega]
        simpa [N, Nat.add_comm] using hurun 0
      · have hgt : N < n := by omega
        have h1 : ¬ n ≤ N := by omega
        have h2 : ¬ n + 1 ≤ N := by omega
        have hvn : v n = u (n - N) := by simp [v, h1]
        have hvn1 : v (n + 1) = u (n + 1 - N) := by simp [v, h2]
        rw [hvn, hvn1, show n + 1 - N = (n - N) + 1 from by omega]
        have h := hurun (n - N)
        simpa [N, show t0 + 1 + (n - (t0 + 1)) = n from by omega] using h
  refine ⟨v, ⟨?_, hvstep⟩, ?_⟩
  · change v 0 ∈ nba.start
    rw [hv0, hqs0]
    exact hpstart
  · rw [Filter.frequently_atTop] at huacc ⊢
    intro M
    obtain ⟨d, hdM, hdacc⟩ := huacc M
    refine ⟨N + d, by omega, ?_⟩
    change v (N + d) ∈ nba.accept
    by_cases hd0 : d = 0
    · subst d
      rw [Nat.add_zero, hvN]
      exact hdacc
    · have hnot : ¬ N + d ≤ N := by omega
      simp only [v, hnot, Nat.add_sub_cancel_left]
      exact hdacc


set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- **Old-rank deterministic completeness transfer.** -/
theorem heuristicDetTailCompleteTransferFamOld [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r)
    (hgreen_old : ∀ T : ℕ, ∃ n ≥ T,
      r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1
      ∧ r < (heuristicRun nba dec σs w n).poolSize) :
    ωAcceptor.Accepts nba w := by
  have hreg := heuristicDetRegimeOfTailCompleteFamOld nba dec σs w i j r hdet hT hgreen_old
  exact heuristicDetAcceptsOfRegime nba dec σs w i hdet hreg hT.2.2.1


set_option maxHeartbeats 8000000 in
-- Large merge/rank terms.
/-- A pruned rank slot has a successor component rank equal to its normalized
rank, without any old-rank or frozenness assumption. -/
lemma heuristicFinalCompExistsRankShiftOfSlice [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {r : ℕ}
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = r)) :
    ∃ p : Fin ((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).arity,
      (((s.finalStepFam (heuristicFamily nba) nba x dec σs).comps i).rank p).val =
        rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs) r := by
  classical
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let g : Fin (σm.grpMax + 1) :=
    ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩
  have har : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = σm.grpMax + 1 :=
    finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  let j : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨g.val, by rw [har]; exact g.isLt⟩
  have hmr := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm j g.isLt
  have hmerged : (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g).r = r := by
    apply mergedEntry_rank_eq_of_member σm hk_le kSlot
    rw [List.get_eq_getElem] at hslot
    exact hslot
  refine ⟨j, ?_⟩
  change rankShift (s.allRanksFam (heuristicFamily nba) nba x dec σs)
    ((s.mergedFam (heuristicFamily nba) nba x dec σs i).get j).r = _
  have hge : (⟨(j : ℕ), g.isLt⟩ : Fin (σm.grpMax + 1)) = g := Fin.ext rfl
  rw [hmr, hge, hmerged]


/-- Strict growth of a normalized rank count when all normalized old values and
the normalized boundary value survive below the cut. -/
lemma rankShiftLtOfImage {L L' : List ℕ} (hnod : L.Nodup) (hnod' : L'.Nodup)
    {r : ℕ} (hr : r ∈ L) (hKr : rankShift L r < r)
    (hsub : ∀ v ∈ L, rankShift L v < r → rankShift L v ∈ L') :
    rankShift L r < rankShift L' r := by
  classical
  let A := L.filter (· < r)
  let B := L'.filter (· < r)
  have hAB : A.toFinset.image (rankShift L) ⊆ B.toFinset := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨v, hvA, rfl⟩ := hm
    have hvL : v ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hvA)).1
    have hvr : v < r := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hvA)).2
    have hlt : rankShift L v < r :=
      lt_of_le_of_lt (rankShift_le_self_of_nodup hnod v) hvr
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hsub v hvL hlt, decide_eq_true hlt⟩
  have hnot : rankShift L r ∉ A.toFinset.image (rankShift L) := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨v, hvA, heq⟩ := hm
    have hvL : v ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hvA)).1
    have hvr : v < r := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hvA)).2
    have hlt : rankShift L v < rankShift L r := (rankShift_lt_iff_of_mem hvL hr).mpr hvr
    exact (ne_of_lt hlt) heq
  have hmem : rankShift L r ∈ B.toFinset := by
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hsub r hr hKr, decide_eq_true hKr⟩
  have hproper : A.toFinset.image (rankShift L) ⊂ B.toFinset := by
    refine ssubset_iff_subset_ne.mpr ⟨hAB, ?_⟩
    intro heq
    exact hnot (by rw [heq]; exact hmem)
  have hinj : Set.InjOn (rankShift L) ↑A.toFinset := by
    intro a ha b hb hab
    have haL : a ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hbL : b ∈ L := (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    exact rankShift_inj_of_mem haL hbL hab
  have hcard := Finset.card_lt_card hproper
  rw [Finset.card_image_of_injOn hinj,
    List.toFinset_card_of_nodup (hnod.filter _),
    List.toFinset_card_of_nodup (hnod'.filter _)] at hcard
  simpa only [rankShift, A, B] using hcard


set_option maxHeartbeats 8000000 in
-- Large run/rank-pool terms.
/-- The normalized rank of a merged boundary strictly increases the frozen
count when it lies below the cut and the next step has no smaller events. -/
lemma heuristicFrozenCountLtOfNormalizedRank [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (xstep xnext : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q) {r : ℕ}
    (hr : r ∈ s.allRanksFam (heuristicFamily nba) nba xstep dec σs)
    (hKr : rankShift (s.allRanksFam (heuristicFamily nba) nba xstep dec σs) r < r)
    (hK' : r ≤ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).mKFam
      (heuristicFamily nba) nba xnext dec)
    (hnotEv' : ∀ v : ℕ, v < r →
      v ∉ (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).eventsFam
        (heuristicFamily nba) nba xnext dec) :
    rankShift (s.allRanksFam (heuristicFamily nba) nba xstep dec σs) r <
      rankShift ((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
        (heuristicFamily nba) nba xnext dec σs) r := by
  classical
  let L := s.allRanksFam (heuristicFamily nba) nba xstep dec σs
  let L' := (s.finalStepFam (heuristicFamily nba) nba xstep dec σs).allRanksFam
    (heuristicFamily nba) nba xnext dec σs
  apply rankShiftLtOfImage (RawState.allRanksFam_nodup (heuristicFamily nba) nba s xstep dec σs)
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs) hr hKr
  intro v hvL hvlt
  obtain ⟨i, g, hrank⟩ := heuristicAllRanksMemFinalRank nba s xstep dec σs hvL
  have hmem : (((s.finalStepFam (heuristicFamily nba) nba xstep dec σs).comps i).rank g).val
      ∈ L' := by
    exact heuristicCompRankMemAllRanks nba
      (s.finalStepFam (heuristicFamily nba) nba xstep dec σs) xnext dec σs i hK' hnotEv' g
      (by simpa only [RawState.finalStepFam, hrank, L] using hvlt)
  simpa only [RawState.finalStepFam, hrank, L, L'] using hmem


set_option maxHeartbeats 8000000 in
-- Large merge/rank terms.
/-- A pruned slot's rank belongs to the global merged rank pool. -/
lemma heuristicRankMemAllRanksOfSlice [Fintype Q]
    (nba : NA.Buchi Q Symbol) (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (i : Fin (extSetup nba).m) {r : ℕ}
    (hm : 0 < (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length)
    (hk_le : r ≤ s.mKFam (heuristicFamily nba) nba x dec)
    (kSlot : Fin ((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.length))
    (hslot : (((s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.get kSlot).r = r)) :
    r ∈ s.allRanksFam (heuristicFamily nba) nba x dec σs := by
  classical
  let σm := σs.choose (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice
    (s.mKFam (heuristicFamily nba) nba x dec)
    (s.greenFam (heuristicFamily nba) nba x dec) hm
  let g : Fin (σm.grpMax + 1) :=
    ⟨σm.grp kSlot, Nat.lt_succ_of_le (σm.grp_le_grpMax kSlot)⟩
  have har : (s.mergedFam (heuristicFamily nba) nba x dec σs i).length = σm.grpMax + 1 :=
    finalCompCFam_arity_eq_grpMax nba s x dec σs i hm
  let j : Fin (s.mergedFam (heuristicFamily nba) nba x dec σs i).length :=
    ⟨g.val, by rw [har]; exact g.isLt⟩
  have hmr := heuristicMergedFam_get_rank_eq_mergedEntry nba s x dec σs i hm j g.isLt
  have hmerged : (mergedEntry
      (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice σm g).r = r := by
    apply mergedEntry_rank_eq_of_member σm hk_le kSlot
    rw [List.get_eq_getElem] at hslot
    exact hslot
  have hmem := RawState.memAllRanksGetFam s (heuristicFamily nba) nba x dec σs i j
  have hge : (⟨(j : ℕ), g.isLt⟩ : Fin (σm.grpMax + 1)) = g := Fin.ext rfl
  rwa [hmr, hge, hmerged] at hmem


set_option maxHeartbeats 16000000 in
-- Large run/regime terms.
/-- **Deterministic regime, including fresh green ranks.**  Once the frozen
rank count is stable, a green rank cannot normalize below itself: that would
strictly increase the count.  The green successor therefore carries the old
rank and starts the regime. -/
theorem heuristicDetRegimeOfTailCompleteFam [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ∃ t0, ∀ n ≥ t0, heuristicRegimeStep nba dec σs w r n i := by
  classical
  have hprio : ∀ᶠ n in atTop,
      2 * (r + 1) ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec :=
    MacroState.eventually_two_mul_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hT.2.2.2.2
  have hredEv : ∀ᶠ n in atTop,
      r ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    hT.2.1.mono (fun n hn => by simpa only [heuristicSignalRedEq nba i, heuristicRun] using hn)
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hprio.and hredEv)
  have hmin : ∀ n ≥ T, r ≤ (heuristicRun nba dec σs w n).mKFam
      (heuristicFamily nba) nba (w n) dec := by
    intro n hn
    exact le_mKFam_of_prioFamFaithful_ge nba _ _ _ (hT' n hn).1
  have hnotEv : ∀ n ≥ T, ∀ v : ℕ, v < r →
      v ∉ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
    intro n hn v hv hmem
    have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hmem
    have hge := hmin n hn
    omega
  obtain ⟨M, hM⟩ := heuristicFrozenCountStabilizes nba dec σs w T hmin hnotEv
  obtain ⟨n, hg, hn⟩ := (hT.2.2.1.and_eventually
    (Filter.eventually_atTop.2 ⟨max M T, fun m hm => hm⟩)).exists
  have hnM : n ≥ M := le_trans (le_max_left _ _) hn
  have hnT : n ≥ T := le_trans (le_max_right _ _) hn
  have hk_le := hmin n hnT
  obtain ⟨e, he, her, -⟩ := heuristicDetExistsSliceEntryOfGreen nba
    (heuristicRun nba dec σs w n) (w n) dec i hdet hg
  have hm : 0 < ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice.length :=
    List.length_pos_iff_exists_mem.mpr ⟨e, he⟩
  obtain ⟨sl, hsl, hse⟩ := List.mem_iff_getElem.mp he
  let kSlot : Fin ((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice.length := ⟨sl, hsl⟩
  have hslot : (((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice.get kSlot).r = r := by
    change (((heuristicRun nba dec σs w n).pruneCompFam
      (heuristicFamily nba) nba (w n) dec i).slice[sl]'hsl).r = r
    rw [hse, her]
  have hr := heuristicRankMemAllRanksOfSlice nba (heuristicRun nba dec σs w n)
    (w n) dec σs i hm hk_le kSlot hslot
  have hex := heuristicFinalCompExistsRankShiftOfSlice nba (heuristicRun nba dec σs w n)
    (w n) dec σs i hm hk_le kSlot hslot
  have hKle := rankShift_le_self_of_nodup
    (RawState.allRanksFam_nodup (heuristicFamily nba) nba
      (heuristicRun nba dec σs w n) (w n) dec σs) r
  have hK : rankShift ((heuristicRun nba dec σs w n).allRanksFam
      (heuristicFamily nba) nba (w n) dec σs) r = r := by
    by_contra hne
    have hKlt : rankShift ((heuristicRun nba dec σs w n).allRanksFam
        (heuristicFamily nba) nba (w n) dec σs) r < r := by omega
    have hnext : r ≤ ((heuristicRun nba dec σs w n).finalStepFam
        (heuristicFamily nba) nba (w n) dec σs).mKFam
        (heuristicFamily nba) nba (w (n + 1)) dec := by
      rw [← heuristicRun_succ]
      exact hmin (n + 1) (by omega)
    have hnotNext : ∀ v : ℕ, v < r →
        v ∉ ((heuristicRun nba dec σs w n).finalStepFam
          (heuristicFamily nba) nba (w n) dec σs).eventsFam
          (heuristicFamily nba) nba (w (n + 1)) dec := by
      intro v hv
      rw [← heuristicRun_succ]
      exact hnotEv (n + 1) (by omega) v hv
    have hstrict := heuristicFrozenCountLtOfNormalizedRank nba
      (heuristicRun nba dec σs w n) (w n) (w (n + 1)) dec σs hr hKlt hnext hnotNext
    have hstable := hM n hnM
    rw [heuristicRun_succ] at hstable
    rw [← hstable] at hstrict
    exact (lt_irrefl _ hstrict)
  rw [hK] at hex
  have hex' : ∃ p : Fin ((heuristicRun nba dec σs w (n + 1)).comps i).arity,
      (((heuristicRun nba dec σs w (n + 1)).comps i).rank p).val = r := by
    rw [heuristicRun_succ]
    exact hex
  exact ⟨n + 1, heuristicRegimeFromExists nba dec σs w i r (n + 1)
    (fun m hm => hT' m (by omega)) hex'⟩


set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- **Deterministic completeness transfer.** -/
theorem heuristicDetTailCompleteTransferFam [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol)
    (i : Fin (extSetup nba).m) (j r : ℕ)
    (hdet : (heuristicFamily nba).component.ruleOf i = deterministicComponentRule)
    (hT : TailCompleteFam (heuristicFamily nba) nba dec σs w i j r) :
    ωAcceptor.Accepts nba w := by
  have hreg := heuristicDetRegimeOfTailCompleteFam nba dec σs w i j r hdet hT
  exact heuristicDetAcceptsOfRegime nba dec σs w i hdet hreg hT.2.2.1


set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- **Family language theorem with settledness and all per-rule transfers
discharged.** -/
theorem heuristicDPAFam_language_of_settled_complete [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hsettled : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop, heuristicSettledAt nba dec σs w i n) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  exact heuristicDPAFam_language_of_settled_of_det nba dec σs w hne htotal hsettled
    (fun i j r hdet hT => heuristicDetTailCompleteTransferFam nba dec σs w i j r hdet hT)


set_option maxHeartbeats 8000000 in
-- Large rank/signal terms.
/-- A red signal in one tuple excludes the green signal of the same rank in
every tuple, including rule-specific green signals. -/
lemma heuristicSignalNotGreenOfRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i j : Fin (extSetup nba).m) {r : ℕ}
    (hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (((heuristicFamily nba).component.ruleOf j).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec j)).1 := by
  intro hgreen
  have hslice := heuristicSignalGreenMemSlice nba s x dec j hgreen
  by_cases hij : i = j
  · subst j
    have hred' : r ∈ (prune (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice
      (dec := dec)).red := hred
    exact ((red_iff (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice r).mp hred').2
      hslice
  · obtain ⟨a, ha⟩ := heuristicPruneRedRankOf
      (s.relocCompFam (heuristicFamily nba) nba x i) hred
    obtain ⟨b, hb⟩ := heuristicSliceRankRelocRank nba s x dec j hslice
    have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank a
        = (s.relocCompFam (heuristicFamily nba) nba x j).rank b := by
      apply Fin.ext
      omega
    exact (Set.disjoint_left.mp
      (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
          (fun i j hij => s.rank_disjoint i j hij)) i j hij))
      (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)


set_option maxHeartbeats 8000000 in
-- Large run/event terms.
/-- **Rank zero is eventually non-red from the minimal-priority condition.**
Unlike positive ranks, this needs no settledness hypothesis: red zero excludes
green zero in every tuple and therefore emits odd priority `1`. -/
theorem heuristicZeroRedFinOfNoSmaller [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (i : Fin (extSetup nba).m)
    (hno : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = p) :
    ∀ᶠ n in atTop,
      0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 := by
  classical
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = 1 := by
    refine hfreq.mono ?_
    intro n hred
    have hred' : 0 ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
      simpa only [heuristicSignalRedEq nba i] using hred
    have hev : 0 ∈ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      rw [RawState.eventsFam, Set.mem_union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hred⟩)
    have hmk0 : (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec = 0 := by
      have hle := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba _ _ dec hev
      omega
    have hng : (heuristicRun nba dec σs w n).mKFam
        (heuristicFamily nba) nba (w n) dec ∉
        (heuristicRun nba dec σs w n).greenFam
          (heuristicFamily nba) nba (w n) dec := by
      intro hg
      rw [hmk0, RawState.greenFam] at hg
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
      exact heuristicSignalNotGreenOfRed nba (heuristicRun nba dec σs w n) (w n) dec i j
        hred' hj
    rw [RawState.prioFamFaithful, ite_eq_right hng, hmk0]
  exact hno 1 (by omega) hodd


set_option maxHeartbeats 16000000 in
-- Large run/priority terms.
/-- **Unconditional completeness analysis:** DPA acceptance yields a family
`TailCompleteFam` witness, with rank-zero red finiteness proved directly from
red/green disjointness. -/
theorem heuristicTailCompleteOfAcceptsUnconditional [Fintype Q]
    (nba : NA.Buchi Q Symbol) (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts
      (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w) :
    ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r := by
  classical
  have hno2 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec = p := by
    obtain ⟨e, heven, hefreq, hemin⟩ := hacc
    obtain ⟨r, hr⟩ := heven
    subst hr
    have hrpos : 0 < r := by
      by_contra h
      push Not at h
      have hr0 : r = 0 := by omega
      subst hr0
      obtain ⟨n, hn⟩ := hefreq.exists
      have hge : 1 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec := by
        unfold RawState.prioFamFaithful
        dsimp only
        split <;> omega
      have hn' : (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec = 0 := by
        simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun, two_mul] using hn
      omega
    intro p hp hf
    apply hemin p (by omega)
    exact hf.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun] using hn)
  exact heuristicTailCompleteOfAccepts nba dec σs w hne htotal hacc
    (fun i _ => heuristicZeroRedFinOfNoSmaller nba dec σs w i hno2)


set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- **Language correctness of the thesis-faithful per-SCC heuristic family.**
No settledness, old-rank, or per-rule transfer assumptions remain. -/
theorem heuristicDPAFam_language [Fintype Q] (nba : NA.Buchi Q Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w ↔
      ωAcceptor.Accepts nba w := by
  apply heuristicDPAFam_language_of_complete nba dec σs w
  · intro hacc
    exact heuristicTailCompleteOfAcceptsUnconditional nba dec σs w hne htotal hacc
  · intro i j r hT
    rcases heuristicFamily_ruleOf_cases nba i with hstd | hdet | ⟨hacc, hbrk⟩
    · exact heuristicTailCompleteTransferFam nba dec σs w hne i hstd j r hT
    · exact heuristicDetTailCompleteTransferFam nba dec σs w i j r hdet hT
    · exact heuristicBreakpointTailCompleteTransferFam nba dec σs w i j r hbrk hacc htotal hT


set_option maxHeartbeats 16000000 in
-- Large run/completeness terms.
/-- Empty-start-safe total correctness, using the canonical `totalizeStart`. -/
theorem heuristicDPAFam_language_total_any [Fintype Q] (nba : NA.Buchi Q Symbol)
    (σs : MergeStrategy (Option Q)) (w : ωSequence Symbol) :
    ωAcceptor.Accepts
        (pluginDPAFamFaithful (heuristicFamily (totalizeStart nba))
          (totalizeStart nba) (ambientDec (Option Q)) σs) w ↔
      ωAcceptor.Accepts nba w := by
  exact (heuristicDPAFam_language (totalizeStart nba) (ambientDec (Option Q)) σs w
    (totalizeStart_start_nonempty nba) (totalizeStart_total nba)).trans
      (totalizeStart_accepts_iff nba w)




end LeanNbadet.Determinize
