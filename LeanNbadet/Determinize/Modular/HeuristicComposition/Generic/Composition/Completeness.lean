/-
Copyright (c) 2026 Anton Pirogov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Pirogov
-/

module

public import LeanNbadet.Determinize.Modular.HeuristicComposition.Generic.Composition.GoodPieces

/-!
# Generic composition: zero-red and completeness

The red/green priority analysis, rank-0 red finiteness, and the unconditional
completeness assembly.
-/

@[expose] public section

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata
variable {Q Symbol : Type*}

/-- Every rule's red signal is the component prune's red set. -/
lemma heuristicSignalRedEq (nba : NA.Buchi Q Symbol) [heuristicData : HeuristicData Q Symbol nba]
    (i : Fin (extSetup nba).m) (pr : PruneResult Q) :
    (((heuristicFamily nba).component.ruleOf i).signals nba pr).2 = pr.red := by
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [hstd, standardComponentRule]
  · rw [hdet, deterministicComponentRule]
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule]

/-- Every rule's green signal rank lies in the pruned slice. -/
lemma heuristicSignalGreenMemSlice [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
      (s.pruneCompFam (heuristicFamily nba) nba x dec i)).1) :
    r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r) := by
  rcases admissibleRuleCases nba i with hstd | hdet | ⟨_hacc, hbrk⟩
  · rw [hstd, standardComponentRule] at h
    exact ((green_iff_in_slice_and_ranksAtEmpty _ r).mp h).1
  · rw [hdet, deterministicComponentRule] at h
    obtain ⟨e, he, her, -⟩ := h
    exact List.mem_map.mpr ⟨e, he, her⟩
  · rw [hbrk, acceptingBreakpointComponentRule, deterministicComponentRule] at h
    obtain ⟨e, he, her, -⟩ := h
    exact List.mem_map.mpr ⟨e, he, her⟩

/-- A pruned-slice rank is the rank of a relocated component position. -/
lemma heuristicSliceRankRelocRank [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).slice.map (·.r)) :
    ∃ k : Fin (s.relocCompFam (heuristicFamily nba) nba x i).arity,
      ((s.relocCompFam (heuristicFamily nba) nba x i).rank k).val = r := by
  have hmem : r ∈ (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice.map (·.r) := by
    exact prune_slice_ranks_subset _ r h
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A family event rank bounds the emitted priority. -/
lemma heuristicPrioFamLeOfMemEvents [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {r : ℕ}
    (h : r ∈ s.eventsFam (heuristicFamily nba) nba x dec) :
    s.prioFamFaithful (heuristicFamily nba) nba x dec ≤ 2 * (r + 1) := by
  have hk := RawState.mKFam_le_of_mem_events (heuristicFamily nba) nba s x dec h
  unfold RawState.prioFamFaithful
  dsimp only
  by_cases hg : s.mKFam (heuristicFamily nba) nba x dec
      ∈ s.greenFam (heuristicFamily nba) nba x dec
  · rw [ite_eq_left hg]
    omega
  · rw [ite_eq_right hg]
    omega

/-- Same-tuple green/red disjointness (family). -/
lemma heuristicPruneNotMemGreenOfMemRed [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (i : Fin (extSetup nba).m) {r : ℕ}
    (h : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec i).green :=
  not_mem_green_of_mem_red (s.relocCompFam (heuristicFamily nba) nba x i).toPreSlice h

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}



/-- A red rank of a component's prune is the rank of one of its positions. -/
lemma heuristicPruneRedRankOf [Fintype Q] (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).red) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ (pruneWalk c.toPreSlice none [] ⟨[], [], []⟩).imgAlphaHat := by
    rw [MComponent.mPrune, prune_red, Set.mem_ofPred_eq] at hr
    exact (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := imgAlphaHat_rank_of_entry c.toPreSlice r hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- A green rank of a component's prune is the rank of one of its positions. -/
lemma heuristicPruneGreenRankOf [Fintype Q] (c : MComponent Q ps)
    [dec : ∀ (s : Set Q), Decidable s.Nonempty] {r : ℕ}
    (hr : r ∈ (MComponent.mPrune c).green) : ∃ k : Fin c.arity, (c.rank k).val = r := by
  have hmem : r ∈ c.toPreSlice.map (·.r) := by
    rw [MComponent.mPrune, prune_green, Set.mem_ofPred_eq] at hr
    exact prune_slice_ranks_subset c.toPreSlice r (List.mem_filter.mp hr).1
  obtain ⟨e, he, her⟩ := List.mem_map.mp hmem
  rw [MComponent.toPreSlice] at he
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp he
  exact ⟨k, by rw [← her, ← hk]⟩

/-- Cross-tuple green/red disjointness (family). -/
lemma heuristicPruneNotGreenOfRedOfNe [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (s : RawState Q (extSetup nba)) (x : Symbol)
    (dec : ∀ t : Set Q, Decidable t.Nonempty) {i j : Fin (extSetup nba).m}
    (hij : i ≠ j) {r : ℕ}
    (hred : r ∈ (s.pruneCompFam (heuristicFamily nba) nba x dec i).red) :
    r ∉ (s.pruneCompFam (heuristicFamily nba) nba x dec j).green := by
  intro hgreen
  obtain ⟨a, ha⟩ := heuristicPruneRedRankOf (s.relocCompFam (heuristicFamily nba) nba x i) hred
  obtain ⟨b, hb⟩ := heuristicPruneGreenRankOf (s.relocCompFam (heuristicFamily nba) nba x j) hgreen
  have heq : (s.relocCompFam (heuristicFamily nba) nba x i).rank a
      = (s.relocCompFam (heuristicFamily nba) nba x j).rank b := by
    apply Fin.ext
    omega
  exact (Set.disjoint_left.mp
    (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba s x
      (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba s x
        (fun i j hij => s.rank_disjoint i j hij)) i j hij))
    (Set.mem_range.mpr ⟨a, heq⟩) (Set.mem_range.mpr ⟨b, rfl⟩)

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
open MacroState
variable {Q Symbol : Type*}


/-- **Eventual non-red from the minimal-priority condition (family):** if no
priority below `2*(k+1)` occurs infinitely often, then rank `k` is eventually
not red in tuple `i`. -/
lemma heuristicRedFinOfNoSmaller [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) {i : Fin (extSetup nba).m} {k : ℕ} (_hkpos : 0 < k)
    (hno : ∀ p < 2 * (k + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∀ᶠ n in atTop,
      k ∉ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red := by
  classical
  have hno_small : ∀ s < k, ¬ ∃ᶠ n in atTop,
      s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
    intro s hsk hf
    have hshort : ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
          < 2 * (k + 1) := by
      refine hf.mono ?_
      intro n hn
      have hle := heuristicPrioFamLeOfMemEvents nba (heuristicRun nba dec σs w n) (w n) dec hn
      omega
    have hge := eventually_two_mul_add_two_le_of_forall_lt_not_frequently
      (fun n => (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec) hno
    obtain ⟨n, h1, h2⟩ := (hshort.and_eventually hge).exists
    omega
  have hno_active : ∀ᶠ n in atTop,
      ∀ s, s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec
        → k ≤ s := by
    have key : ∀ m, (∀ s < m, ¬ ∃ᶠ n in atTop,
          s ∈ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec) →
        ∀ᶠ n in atTop, ∀ s < m,
          s ∉ (heuristicRun nba dec σs w n).eventsFam (heuristicFamily nba) nba (w n) dec := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Filter.Eventually.of_forall (fun n s hs => absurd hs (Nat.not_lt_zero s))
      | succ m ih =>
        intro hm
        have h1 := ih (fun s hs => hm s (Nat.lt_succ_of_lt hs))
        have h2 : ∀ᶠ n in atTop,
            m ∉ (heuristicRun nba dec σs w n).eventsFam
              (heuristicFamily nba) nba (w n) dec :=
          Filter.not_frequently.mp (hm m (Nat.lt_succ_self m))
        exact (h1.and h2).mono (fun n hn s hs =>
          match Nat.lt_succ_iff_lt_or_eq.mp hs with
          | Or.inl hlt => hn.1 s hlt
          | Or.inr heq => heq ▸ hn.2)
    exact (key k hno_small).mono (fun n hn s hs => le_of_not_gt (fun hlt => hn s hlt hs))
  by_contra h
  have hfreq : ∃ᶠ n in atTop,
      k ∈ ((heuristicRun nba dec σs w n).pruneCompFam
        (heuristicFamily nba) nba (w n) dec i).red :=
    (Filter.not_eventually.mp h).mono (fun n hn => by simpa using hn)
  have hodd : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * k + 1 := by
    refine (hfreq.and_eventually hno_active).mono ?_
    intro n hn
    obtain ⟨hred, hna⟩ := hn
    have hmem : k ∈ (heuristicRun nba dec σs w n).eventsFam
        (heuristicFamily nba) nba (w n) dec := by
      rw [RawState.eventsFam_eq, Set.mem_union]
      refine Or.inr ?_
      rw [RawState.redFam_eq]
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rwa [heuristicSignalRedEq nba i]
    have hmkeq : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        = k := by
      unfold RawState.mKFam
      rw [dite_eq_left (show ((heuristicRun nba dec σs w n).eventsFam
          (heuristicFamily nba) nba (w n) dec).Nonempty from ⟨k, hmem⟩)]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k, hmem⟩ (fun b hb => hna b hb))
    have hnotg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∉ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      rw [hmkeq]
      intro hg
      rw [RawState.greenFam_eq, Set.mem_iUnion] at hg
      obtain ⟨j, hj⟩ := hg
      have hslice_j := heuristicSignalGreenMemSlice nba
        (heuristicRun nba dec σs w n) (w n) dec j hj
      by_cases hji : j = i
      · rw [hji] at hslice_j
        have hred' : k ∈ (prune ((heuristicRun nba dec σs w n).relocCompFam
            (heuristicFamily nba) nba (w n) i).toPreSlice (dec := dec)).red := hred
        exact ((red_iff ((heuristicRun nba dec σs w n).relocCompFam
          (heuristicFamily nba) nba (w n) i).toPreSlice k).mp hred').2 hslice_j
      · obtain ⟨a, ha⟩ := heuristicSliceRankRelocRank nba
          (heuristicRun nba dec σs w n) (w n) dec j hslice_j
        obtain ⟨b, hb⟩ := heuristicPruneRedRankOf
          ((heuristicRun nba dec σs w n).relocCompFam (heuristicFamily nba) nba (w n) i) hred
        have heq : ((heuristicRun nba dec σs w n).relocCompFam
              (heuristicFamily nba) nba (w n) i).rank b
            = ((heuristicRun nba dec σs w n).relocCompFam
              (heuristicFamily nba) nba (w n) j).rank a := by
          apply Fin.ext
          omega
        exact (Set.disjoint_left.mp
          (RawState.relocCompFam_rank_disjoint (heuristicFamily nba) nba
            (heuristicRun nba dec σs w n) (w n)
            (RawState.stepCompFam_rank_disjoint (heuristicFamily nba) nba
              (heuristicRun nba dec σs w n) (w n)
              (fun i j hij => (heuristicRun nba dec σs w n).rank_disjoint i j hij))
            i j (Ne.symm hji)))
          (Set.mem_range.mpr ⟨b, heq⟩) (Set.mem_range.mpr ⟨a, rfl⟩)
    rw [RawState.prioFamFaithful, ite_eq_right hnotg, hmkeq]
  exact hno (2 * k + 1) (by omega) hodd




/-- Totality and a nonempty start make the family run's tracked set nonempty at
every level. -/
lemma heuristicRunTrackedNonempty [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') :
    ∀ n, (heuristicRun nba dec σs w n).Tracked.Nonempty := by
  intro n
  induction n with
  | zero =>
    obtain ⟨q, hq⟩ := hne
    refine ⟨q, ?_⟩
    rw [heuristicRun_zero, admissibleStore,
      RawState.initFam_tracked nba (extSetup nba) (Set.univ : Set Q)]
    exact hq
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q', htr⟩ := htotal q (w n)
    exact ⟨q', heuristicTrackedStep nba (heuristicRun nba dec σs w n) (w n) dec σs hq htr⟩




/-- Frequent existence over a finite index set yields a frequently-occurring
index (pigeonhole). -/
lemma heuristicExistsFrequentlyOfFinset {ι : Type*} (s : Finset ι)
    {p : ι → ℕ → Prop}
    (h : ∃ᶠ n in atTop, ∃ i ∈ s, p i n) :
    ∃ i ∈ s, ∃ᶠ n in atTop, p i n := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨n, hn⟩ := h.exists
    simp at hn
  | insert a t ha ih =>
    have h' : ∃ᶠ n in atTop, p a n ∨ (∃ i ∈ t, p i n) :=
      h.mono fun n hn => by
        obtain ⟨i, hi, hpi⟩ := hn
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact Or.inl hpi
        · exact Or.inr ⟨i, hit, hpi⟩
    rcases Filter.frequently_or_distrib.mp h' with ha' | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
    · obtain ⟨i, hi, hf⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hf⟩

/-- **Completeness analysis, positive green rank (family):** if the dominating
rank `k > 0` is green infinitely often and no smaller priority is infinitely
often emitted, then `TailCompleteFam` holds for some tuple at rank `k`. -/
theorem heuristicTailCompleteOfGreenPos [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q') {k : ℕ} (hkpos : 0 < k)
    (hgreen_io : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = k ∧
      k ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec)
    (hno : ∀ p < 2 * (k + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∃ (i : Fin (extSetup nba).m) (j : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j k := by
  classical
  have hfreq : ∃ᶠ n in atTop, ∃ i : Fin (extSetup nba).m,
      k ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1 := by
    refine hgreen_io.mono ?_
    rintro n ⟨-, hg⟩
    rw [RawState.greenFam_eq, Set.mem_iUnion] at hg
    exact hg
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreq
  have hred := heuristicRedFinOfNoSmaller nba dec σs w hkpos hno (i := i)
  have hprio : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * k + 2 := by
    refine hgreen_io.mono ?_
    rintro n ⟨hmk, hg⟩
    rw [RawState.prioFamFaithful, ite_eq_left (hmk ▸ hg), hmk]
  have hred' : ∀ᶠ n in atTop,
      k ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2 := by
    refine hred.mono ?_
    intro n hn
    rwa [heuristicSignalRedEq nba i]
  have htracked := heuristicRunTrackedNonempty nba dec σs w hne htotal
  exact ⟨i, 0, fun n _ => htracked n, hred', hi, hprio, hno⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **Completeness analysis, green rank `0` (family):** if rank `0` is green
infinitely often in tuple `i`, red only finitely often there, and no priority
below `2` occurs infinitely often, then `TailCompleteFam` holds at rank `0`. -/
theorem heuristicTailCompleteOfGreenZeroOfSettled [Fintype Q]
    (nba : NA.Buchi Q Symbol)
        [heuristicData : HeuristicData Q Symbol nba] (dec : ∀ t : Set Q, Decidable t.Nonempty)
    (σs : MergeStrategy Q) (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (i : Fin (extSetup nba).m)
    (hgreen_i : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1)
    (hred : ∀ᶠ n in atTop,
      0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).2)
    (hno : ∀ p < 2, ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p) :
    ∃ j : ℕ, TailCompleteFam (heuristicFamily nba) nba dec σs w i j 0 := by
  classical
  have hgreen' : ∃ᶠ n in atTop,
      0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
        ((heuristicRun nba dec σs w n).pruneCompFam
          (heuristicFamily nba) nba (w n) dec i)).1 :=
    hgreen_i.mono (fun _ hn => hn.2)
  have hprio : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * (0 + 1) := by
    refine hgreen_i.mono ?_
    rintro n ⟨hmk, hg⟩
    have hmg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      rw [hmk]
      exact Set.mem_iUnion.mpr ⟨i, hg⟩
    rw [RawState.prioFamFaithful, ite_eq_left hmg, hmk]
  have htracked := heuristicRunTrackedNonempty nba dec σs w hne htotal
  exact ⟨0, fun n _ => htracked n, hred, hgreen', hprio, hno⟩

end LeanNbadet.Determinize.GenericHeuristic

namespace LeanNbadet.Determinize.GenericHeuristic
open Set Cslib Automata Filter
variable {Q Symbol : Type*}


/-- **Completeness analysis (family):** DPA acceptance yields a
`TailCompleteFam` witness, given the rank-`0` red-finiteness obligation. -/
theorem heuristicTailCompleteOfAccepts [Fintype Q] (nba : NA.Buchi Q Symbol)
    [heuristicData : HeuristicData Q Symbol nba]
    (dec : ∀ t : Set Q, Decidable t.Nonempty) (σs : MergeStrategy Q)
    (w : ωSequence Symbol) (hne : nba.start.Nonempty)
    (htotal : ∀ (q : Q) (x : Symbol), ∃ q', nba.Tr q x q')
    (hacc : ωAcceptor.Accepts
      (pluginDPAFamFaithful (heuristicFamily nba) nba dec σs) w)
    (hzero_red : ∀ i : Fin (extSetup nba).m,
      (∃ᶠ n in atTop,
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1) →
      ∀ᶠ n in atTop,
        0 ∉ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).2) :
    ∃ (i : Fin (extSetup nba).m) (j r : ℕ),
      TailCompleteFam (heuristicFamily nba) nba dec σs w i j r := by
  classical
  obtain ⟨e, heven, hefreq, hemin⟩ := hacc
  obtain ⟨r, hr⟩ := heven
  subst hr
  have hfreq : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec
        = 2 * r := by
    exact hefreq.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun, two_mul] using hn)
  have hrpos : 0 < r := by
    by_contra h
    push Not at h
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨n, hn⟩ := hfreq.exists
    have hge : 1 ≤ (heuristicRun nba dec σs w n).prioFamFaithful
        (heuristicFamily nba) nba (w n) dec := by
      unfold RawState.prioFamFaithful
      dsimp only
      split <;> omega
    omega
  have hgreen_io : ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = r - 1 ∧
      (r - 1) ∈ (heuristicRun nba dec σs w n).greenFam
        (heuristicFamily nba) nba (w n) dec := by
    refine hfreq.mono ?_
    intro n hn
    by_cases hg : (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec
        ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec
    · rw [RawState.prioFamFaithful, ite_eq_left hg] at hn
      have hk : (heuristicRun nba dec σs w n).mKFam
          (heuristicFamily nba) nba (w n) dec = r - 1 := by omega
      exact ⟨hk, hk ▸ hg⟩
    · rw [RawState.prioFamFaithful, ite_eq_right hg] at hn
      omega
  have hno : ∀ p < 2 * ((r - 1) + 1), ¬ ∃ᶠ n in atTop,
      (heuristicRun nba dec σs w n).prioFamFaithful (heuristicFamily nba) nba (w n) dec = p := by
    intro p hp hf
    apply hemin p (by omega)
    exact hf.mono (fun n hn => by
      simpa only [pluginDPAFamFaithful_prioSeq, heuristicRun] using hn)
  by_cases hr1 : r = 1
  · subst hr1
    have hgreen_io0 : ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
        0 ∈ (heuristicRun nba dec σs w n).greenFam (heuristicFamily nba) nba (w n) dec := by
      simpa using hgreen_io
    have hfreqG : ∃ᶠ n in atTop, ∃ i : Fin (extSetup nba).m,
        (heuristicRun nba dec σs w n).mKFam (heuristicFamily nba) nba (w n) dec = 0 ∧
        0 ∈ (((heuristicFamily nba).component.ruleOf i).signals nba
          ((heuristicRun nba dec σs w n).pruneCompFam
            (heuristicFamily nba) nba (w n) dec i)).1 := by
      refine hgreen_io0.mono ?_
      rintro n ⟨hmk, hg⟩
      rw [RawState.greenFam_eq, Set.mem_iUnion] at hg
      obtain ⟨i, hi⟩ := hg
      exact ⟨i, hmk, hi⟩
    obtain ⟨i, hi⟩ := Filter.frequently_exists.mp hfreqG
    have hred := hzero_red i (hi.mono (fun _ hn => hn.2))
    have hno2 : ∀ p < 2, ¬ ∃ᶠ n in atTop,
        (heuristicRun nba dec σs w n).prioFamFaithful
          (heuristicFamily nba) nba (w n) dec = p := by
      simpa using hno
    obtain ⟨j, hT⟩ := heuristicTailCompleteOfGreenZeroOfSettled nba dec σs w hne htotal i
      hi hred hno2
    exact ⟨i, j, 0, hT⟩
  · have hkpos : 0 < r - 1 := by omega
    obtain ⟨i, j, hT⟩ :=
      heuristicTailCompleteOfGreenPos nba dec σs w hne htotal hkpos hgreen_io hno
    exact ⟨i, j, r - 1, hT⟩




end LeanNbadet.Determinize.GenericHeuristic
